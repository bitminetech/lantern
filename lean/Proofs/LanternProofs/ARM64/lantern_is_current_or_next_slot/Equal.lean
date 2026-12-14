import LanternReference.IsWithinSlotRange
import LanternReference.IsCurrentOrNextSlot
import LanternModels.ARM64.lantern_is_within_slot_rangeImage
import LanternModels.ARM64.lantern_is_current_or_next_slotImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers
import LanternProofs.ARM64.lantern_is_within_slot_range.Equal

/-!
Formal verification of `lantern_is_current_or_next_slot` on ARM64
(`Armv8.0-A`, AAPCS64) for `gloas` across `mainnet`/`minimal` presets
and `linux`/`windows`/`macos` targets.
Composes `Lantern.ARM64.lantern_is_within_slot_range` at both `bl` call sites.
-/
namespace Lantern.Proofs.ARM64.lantern_is_current_or_next_slot

open Arm64
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_is_current_or_next_slot
open Lantern.Reference
open Lantern.Reference.IsCurrentOrNextSlot
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers

set_option maxRecDepth 262144
set_option maxHeartbeats 800000

abbrev spec := Lantern.Reference.IsCurrentOrNextSlot.spec
abbrev argsList := Lantern.Reference.IsCurrentOrNextSlot.argsList
abbrev cWords := Lantern.Models.ARM64.lantern_is_within_slot_range.words0

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 79

def mkEvent (inst : Arm64.Instr) (s : Arm64.State) : Event :=
  { pc := s.pc
    low := s.sp
    accesses := dataAccesses inst s
    target := match inst with
      | .bl offset => some (s.pc + offset)
      | .blr rn => some (s.readReg64 rn)
      | _ => none }

def blWord (imm26 : BitVec 26) : BitVec 32 :=
  (0b100101#6 : BitVec 6) ++ imm26

def callImm (site target : BitVec 64) : BitVec 26 :=
  ((target - site) >>> 2).extractLsb' 0 26

def CallReach (site target : BitVec 64) : Prop :=
  ((callImm site target).signExtend 64 <<< 2) = target - site

def linkedArr (base calleeBase : BitVec 64) : Array (BitVec 32) := #[
  words0[0], words0[1], words0[2], words0[3], words0[4], words0[5],
  blWord (callImm (base + 24#64) calleeBase),
  words0[7], words0[8], words0[9], words0[10], words0[11],
  blWord (callImm (base + 48#64) calleeBase),
  words0[13], words0[14]
]

def linkedWords (base calleeBase : BitVec 64) : List (BitVec 32) :=
  (linkedArr base calleeBase).toList

def HasImage (e : Contract.Env) : Prop :=
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.mkEvent = mkEvent ∧
  ∃ calleeBase : BitVec 64,
    e.prog = Arm64.Program.ofWords e.base (linkedWords e.base calleeBase) ∧
    CallReach (e.base + 24#64) calleeBase ∧
    CallReach (e.base + 48#64) calleeBase ∧
    e.calleeName calleeBase = "lantern_is_within_slot_range" ∧
    (Arm64.Program.ofWords calleeBase cWords.toList).CodeLoaded e.state.mem ∧
    calleeBase.toNat + 4 * cWords.size ≤ 2 ^ 64 ∧
    (∀ addr, Within calleeBase.toNat (4 * cWords.size) addr → ¬Contract.stack e addr)

def fixEnv (e : Contract.Env) : Prop :=
  HasImage e

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv

/-! ### Instruction Decodes & Linker Helpers -/

private theorem words0_size : words0.size = 15 := by decide
private theorem cWords_size : cWords.size = 34 := by decide

private def i0  : Arm64.Instr := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-48#64))
private def i1  : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false
private def i2  : Arm64.Instr := .stp .W64 (.gpr 0#5) (.gpr 1#5) (.Offset .sp 16#64)
private def i3  : Arm64.Instr := .str .X64 (.gpr 2#5) (.Offset .sp 32#64)
private def i4  : Arm64.Instr := .logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 2#5) .LSL 0
private def i5  : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 2#5) 0#16 0
private def i7  : Arm64.Instr := .cbz .W64 true (.gpr 0#5) 24#64
private def i8  : Arm64.Instr := .ldp .W64 false (.gpr 0#5) (.gpr 1#5) (.Offset .sp 16#64)
private def i9  : Arm64.Instr := .addSubImm .W64 .SUB (.gpr 1#5) (.gpr 1#5) 1#12 false
private def i10 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 2#5) 0#16 0
private def i11 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 3#5) (.Offset .sp 32#64)
private def i13 : Arm64.Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 48#64)
private def i14 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec0  : Arm64.decode words0[0]  = some i0  := by decide
private theorem dec1  : Arm64.decode words0[1]  = some i1  := by decide
private theorem dec2  : Arm64.decode words0[2]  = some i2  := by decide
private theorem dec3  : Arm64.decode words0[3]  = some i3  := by decide
private theorem dec4  : Arm64.decode words0[4]  = some i4  := by decide
private theorem dec5  : Arm64.decode words0[5]  = some i5  := by decide
private theorem dec7  : Arm64.decode words0[7]  = some i7  := by decide
private theorem dec8  : Arm64.decode words0[8]  = some i8  := by decide
private theorem dec9  : Arm64.decode words0[9]  = some i9  := by decide
private theorem dec10 : Arm64.decode words0[10] = some i10 := by decide
private theorem dec11 : Arm64.decode words0[11] = some i11 := by decide
private theorem dec13 : Arm64.decode words0[13] = some i13 := by decide
private theorem dec14 : Arm64.decode words0[14] = some i14 := by decide

private theorem blWord_top (imm : BitVec 26) : (blWord imm &&& 0xfc000000#32) = 0x94000000#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_and, blWord, BitVec.getLsbD_append]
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

private theorem callReach_add {site target : BitVec 64} (hr : CallReach site target) :
    site + (((callImm site target).signExtend 64) <<< 2) = target := by
  rw [hr]; bv_omega

/-! ### DWalk & Memory Helpers -/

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
    refine .step hrun hfetch2 (fun h => hinner ⟨h.1, by omega⟩) ?_
    rw [depthAfter_shift _ d k (fun h => hinner h), heval]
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

private theorem read8_write64_outside (m : Arm64.Memory) (a v p : BitVec 64)
    (h0 : p ≠ a) (h1 : p ≠ a + 1#64) (h2 : p ≠ a + 2#64) (h3 : p ≠ a + 3#64)
    (h4 : p ≠ a + 4#64) (h5 : p ≠ a + 5#64) (h6 : p ≠ a + 6#64) (h7 : p ≠ a + 7#64) :
    (m.write64 a v).read8 p = m.read8 p := by
  simp only [Arm64.Memory.write64, BitVec.add_zero]
  rw [read8_write8_ne _ _ h7, read8_write8_ne _ _ h6, read8_write8_ne _ _ h5,
    read8_write8_ne _ _ h4, read8_write8_ne _ _ h3, read8_write8_ne _ _ h2,
    read8_write8_ne _ _ h1, read8_write8_ne _ _ h0]

private theorem read8_write64_ne_of_forall (m : Arm64.Memory) (a v p : BitVec 64)
    (hne : ∀ j < 8, p ≠ a + BitVec.ofNat 64 j) :
    (m.write64 a v).read8 p = m.read8 p :=
  read8_write64_outside m a v p
    (by simpa using hne 0 (by omega)) (hne 1 (by omega)) (hne 2 (by omega)) (hne 3 (by omega))
    (hne 4 (by omega)) (hne 5 (by omega)) (hne 6 (by omega)) (hne 7 (by omega))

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

private theorem read8_write64_byte (m : Arm64.Memory) (a v : BitVec 64)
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

private theorem read64_of_read8_eq (m1 m2 : Arm64.Memory) (a : BitVec 64)
    (h : ∀ j < 8, m1.read8 (a + BitVec.ofNat 64 j) = m2.read8 (a + BitVec.ofNat 64 j)) :
    m1.read64 a = m2.read64 a := by
  simp only [Arm64.Memory.read64, h 0 (by omega),
    h 1 (by omega), h 2 (by omega), h 3 (by omega),
    h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]

private theorem spAligned_of_mod16 {sp : BitVec 64} (h : sp.toNat % 16 = 0) :
    (sp &&& 15#64 == 0#64) = true := by
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  by_cases hk4 : k < 4
  · have hmod : (sp.toNat % 2 ^ 4).testBit k = false := by rw [show (2 ^ 4 : Nat) = 16 from rfl, h]; exact Nat.zero_testBit k
    rw [Nat.testBit_mod_two_pow, decide_eq_true hk4, Bool.true_and] at hmod
    have hfalse : sp.getLsbD k = false := by
      rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]; exact hmod
    simp [hfalse]
  · have hfalse : (15#64 : BitVec 64).getLsbD k = false := by
      rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
      exact Nat.testBit_lt_two_pow (by rw [BitVec.toNat_ofNat]; exact Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) (by omega : 4 ≤ k)))
    simp [hfalse]

private theorem readReg64_writeReg64_sp (s : Arm64.State) (i : BitVec 5) (v : BitVec 64) :
    (s.writeReg64 .sp v).readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  simp [Arm64.State.writeReg64, Arm64.State.readReg64]

private theorem expectedFlag_lt_two (m : Lantern.Reference.Memory) (x : IsWithinSlotRange.Args) :
    IsWithinSlotRange.expectedFlag m x < 2 := by
  unfold IsWithinSlotRange.expectedFlag
  cases IsWithinSlotRange.ref m x with
  | error _ => simp; split <;> omega
  | ok b => cases b <;> simp

private theorem expectedFlag_congr_mem (m₁ m₂ : Lantern.Reference.Memory) (x : IsWithinSlotRange.Args)
    (hs : x.slot < 2 ^ 64) (hr : x.slot_range < 2 ^ 64) (hc : x.current_time_ms < 2 ^ 64)
    (hdur : IsWithinSlotRange.slotDurationMs m₁ x = IsWithinSlotRange.slotDurationMs m₂ x)
    (hgen : IsWithinSlotRange.genesisTimeMs m₁ x = IsWithinSlotRange.genesisTimeMs m₂ x)
    (hdisp : IsWithinSlotRange.disparity m₁ x = IsWithinSlotRange.disparity m₂ x) :
    IsWithinSlotRange.expectedFlag m₁ x = IsWithinSlotRange.expectedFlag m₂ x := by
  rw [IsWithinSlotRange.expectedFlag_eq _ _ hs hr hc, IsWithinSlotRange.expectedFlag_eq _ _ hs hr hc]
  have hiff : IsWithinSlotRange.isWithinSlotRangeNat m₁ x ↔ IsWithinSlotRange.isWithinSlotRangeNat m₂ x := by
    unfold IsWithinSlotRange.isWithinSlotRangeNat
    rw [hdur, hgen, hdisp]
  by_cases h1 : IsWithinSlotRange.isWithinSlotRangeNat m₁ x
  · simp only [h1, ↓reduceIte, hiff.mp h1]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, mt hiff.mpr h1]

private theorem bv_sub_sub48 (sp : BitVec 64) : sp - (sp - 48#64) = 48#64 := by bv_omega
private theorem bv_add24_4 (b : BitVec 64) : b + BitVec.ofNat 64 (4 * 6) + 4#64 = b + 28#64 := by bv_omega
private theorem bv_add28_24 (b : BitVec 64) : b + 28#64 + 24#64 = b + BitVec.ofNat 64 (4 * 13) := by bv_omega
private theorem bv_add28_4 (b : BitVec 64) : b + 28#64 + 4#64 = b + BitVec.ofNat 64 (4 * 8) := by bv_omega
private theorem bv_add48_4 (b : BitVec 64) : b + BitVec.ofNat 64 (4 * 12) + 4#64 = b + 52#64 := by bv_omega
private theorem bv_add52_eq (b : BitVec 64) : b + 52#64 = b + BitVec.ofNat 64 (4 * 13) := by bv_omega

private theorem writeReg64_mem (s : Arm64.State) (r : Arm64.Reg) (v : BitVec 64) :
    (s.writeReg64 r v).mem = s.mem := by
  cases r with
  | gpr idx => by_cases h : idx = 31#5 <;> simp [Arm64.State.writeReg64, h]
  | sp => rfl
  | xzr => rfl

private theorem advancePC_mem (s : Arm64.State) : s.advancePC.mem = s.mem := rfl
private theorem setPC_mem (s : Arm64.State) (pc : BitVec 64) : (s.setPC pc).mem = s.mem := rfl
private theorem setMem_mem (s : Arm64.State) (m : Arm64.Memory) : (s.setMem m).mem = m := rfl

private theorem advancePC_readReg64 (s : Arm64.State) (r : Arm64.Reg) :
    s.advancePC.readReg64 r = s.readReg64 r := rfl
private theorem setMem_readReg64 (s : Arm64.State) (m : Arm64.Memory) (r : Arm64.Reg) :
    (s.setMem m).readReg64 r = s.readReg64 r := rfl
private theorem setPC_readReg64 (s : Arm64.State) (pc : BitVec 64) (r : Arm64.Reg) :
    (s.setPC pc).readReg64 r = s.readReg64 r := rfl

private theorem dataBytes_append (e : Contract.Env) (w : Bool) (l1 l2 : List Event) :
    Contract.dataBytes e w (l1 ++ l2) = Contract.dataBytes e w l1 ++ Contract.dataBytes e w l2 := by
  simp [Contract.dataBytes, List.flatMap_append, List.filter_append]

private theorem calls_append (e : Contract.Env) (l1 l2 : List Event) :
    Contract.calls e (l1 ++ l2) = Contract.calls e l1 ++ Contract.calls e l2 := by
  simp [Contract.calls, List.filterMap_append]

private theorem dataBytes_eq_nil_of_acc (e : Contract.Env) (w : Bool) (evs : List Event)
    (h : ∀ acc ∈ evs.flatMap Event.accesses, acc.write = w →
      ∀ p ∈ acc.addresses, Contract.stack e p ∨ Contract.image e p) :
    Contract.dataBytes e w evs = [] := by
  unfold Contract.dataBytes
  rw [List.filter_eq_nil_iff]
  intro p hp
  obtain ⟨acc, hacc, hp'⟩ := List.mem_flatMap.mp hp
  rw [List.mem_filter] at hacc
  have hw : acc.write = w := by simpa using hacc.2
  rcases h acc hacc.1 hw p hp' with hs | hi
  · simp [hs]
  · simp [hi]

private theorem bv_add_neg48_eq (sp : BitVec 64) : sp + (-48#64) = sp - 48#64 := by bv_omega
private theorem bv_sub48_add_8 (sp : BitVec 64) : sp - 48#64 + 8#64 = sp - 40#64 := by bv_omega
private theorem bv_sub48_add_16 (sp : BitVec 64) : sp - 48#64 + 16#64 = sp - 32#64 := by bv_omega
private theorem bv_sub48_add_24 (sp : BitVec 64) : sp - 48#64 + 24#64 = sp - 24#64 := by bv_omega
private theorem bv_sub48_add_32 (sp : BitVec 64) : sp - 48#64 + 32#64 = sp - 16#64 := by bv_omega
private theorem bv_sub48_add_48 (sp : BitVec 64) : sp - 48#64 + 48#64 = sp := by bv_omega
private theorem bv_sub32_add_8 (sp : BitVec 64) : sp - 32#64 + 8#64 = sp - 24#64 := by bv_omega

private theorem sp_sub48_toNat (sp : BitVec 64) (h48 : 48 ≤ sp.toNat) :
    (sp - 48#64).toNat = sp.toNat - 48 := by bv_omega

private theorem sp_sub48_aligned16 (sp : BitVec 64) (h16 : sp.toNat % 16 = 0) (_h48 : 48 ≤ sp.toNat) :
    (sp - 48#64).toNat % 16 = 0 := by bv_omega

private theorem bv_sub_off_add_eq (sp : BitVec 64) (k j : Nat) (hk8 : 8 ≤ k) (hk : k ≤ 48) (hj : j < k)
    (h48 : 48 ≤ sp.toNat) :
    ((sp - BitVec.ofNat 64 k) + BitVec.ofNat 64 j).toNat = sp.toNat - k + j := by
  have hlt := sp.isLt
  have h1 : (sp - BitVec.ofNat 64 k).toNat = sp.toNat - k := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
    omega
  rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

private theorem bv_sub_off_add_lt (sp : BitVec 64) (k j : Nat) (hk : 8 ≤ k ∧ k ≤ 48) (hj : j < k)
    (h48 : 48 ≤ sp.toNat) :
    sp.toNat - 48 ≤ ((sp - BitVec.ofNat 64 k) + BitVec.ofNat 64 j).toNat ∧
    ((sp - BitVec.ofNat 64 k) + BitVec.ofNat 64 j).toNat < sp.toNat := by
  rw [bv_sub_off_add_eq sp k j hk.1 hk.2 hj h48]
  omega

private theorem bv_sub_slot_ne (sp : BitVec 64) {a b : Nat} (hne : a ≠ b)
    (ha8 : a % 8 = 0) (ha0 : 8 ≤ a) (ha : a ≤ 48)
    (hb8 : b % 8 = 0) (hb0 : 8 ≤ b) (hb : b ≤ 48)
    (j k : Nat) (hj : j < 8) (hk : k < 8) (h48 : 48 ≤ sp.toNat) :
    sp - BitVec.ofNat 64 a + BitVec.ofNat 64 j ≠ sp - BitVec.ofNat 64 b + BitVec.ofNat 64 k := by
  intro heq
  have h1 := congrArg BitVec.toNat heq
  have ha_nat : (sp - BitVec.ofNat 64 a + BitVec.ofNat 64 j).toNat = sp.toNat - a + j :=
    bv_sub_off_add_eq sp a j ha0 ha (by omega) h48
  have hb_nat : (sp - BitVec.ofNat 64 b + BitVec.ofNat 64 k).toNat = sp.toNat - b + k :=
    bv_sub_off_add_eq sp b k hb0 hb (by omega) h48
  rw [ha_nat, hb_nat] at h1
  omega

private theorem u64At_eq_of_agree {m₁ m₂ : Lantern.Reference.Memory} {base off : Nat}
    (hoff : off + 8 ≤ IsWithinSlotRange.STORE_FIXED)
    (hfit : Fits base IsWithinSlotRange.STORE_FIXED)
    (hagree : ∀ p, Within base IsWithinSlotRange.STORE_FIXED p → m₁ p = m₂ p) :
    u64At m₁ (base + off) = u64At m₂ (base + off) := by
  unfold u64At
  have hstep : ∀ w k, k + w ≤ 8 →
      readLE m₁ (base + off + k) w = readLE m₂ (base + off + k) w := by
    intro w
    induction w with
    | zero => intro _ _; rfl
    | succ w ih =>
      intro k hk
      unfold readLE byteAt
      have hp : Within base IsWithinSlotRange.STORE_FIXED (addr (base + off + k)) := by
        unfold Within addr
        unfold Fits IsWithinSlotRange.STORE_FIXED IsWithinSlotRange.STORE_CONFIG
          IsWithinSlotRange.CONFIG_SIZE at hfit
        unfold IsWithinSlotRange.STORE_FIXED IsWithinSlotRange.STORE_CONFIG
          IsWithinSlotRange.CONFIG_SIZE at hoff ⊢
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      rw [hagree _ hp]
      have ht := ih (k + 1) (by omega)
      rw [show base + off + (k + 1) = base + off + k + 1 by omega] at ht
      rw [ht]
  exact hstep 8 0 (by omega)


/-! ### Caller & Callee Execution Helpers -/

private theorem bv_sp_sub48_neg48 (sp : BitVec 64) :
    sp + (-48#64) = sp - 48#64 := by bv_omega

private theorem bv_sub48_add16_sub32 (sp : BitVec 64) :
    sp - 48#64 + 16#64 = sp - 32#64 := by bv_omega

private theorem bv_sub48_add32_sub16 (sp : BitVec 64) :
    sp - 48#64 + 32#64 = sp - 16#64 := by bv_omega

private theorem bv_sub48_add8 (sp : BitVec 64) :
    (sp - 48#64) + 8#64 = sp - 40#64 := by bv_omega

private theorem exec_stp_pre_29_30 (svc : Arm64.State → Arm64.State) (s : Arm64.State) (off : BitVec 64)
    (hsp : s.spAligned = true)
    (hcw0 : s.mem.canWrite (s.sp + off) 8 = true)
    (hcw1 : s.mem.canWrite (s.sp + off + 8#64) 8 = true) :
    Arm64.execInstWithSvc svc (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp off)) s =
      (((s.setMem ((s.mem.write64 (s.sp + off) (s.readReg64 (.gpr 29#5))).write64
        (s.sp + off + 8#64) (s.readReg64 (.gpr 30#5)))).writeReg64 .sp (s.sp + off)).advancePC) := by
  have hc : Arm64.checkAddrSPAligned s (.PreIndex .sp off) = true := by
    simpa [Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg] using hsp
  have hev : Arm64.evalAddrMode s (.PreIndex .sp off) = (s.sp + off, some (.sp, s.sp + off)) := rfl
  simp only [Arm64.execInstWithSvc, Arm64.execStp, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcw0, hcw1, Bool.and_self, Arm64.Memory.writeSized]

private theorem exec_stp_off (svc : Arm64.State → Arm64.State) (rt1 rt2 : BitVec 5) (s : Arm64.State) (off : BitVec 64)
    (hsp : s.spAligned = true)
    (hcw0 : s.mem.canWrite (s.sp + off) 8 = true)
    (hcw1 : s.mem.canWrite (s.sp + off + 8#64) 8 = true) :
    Arm64.execInstWithSvc svc (.stp .W64 (.gpr rt1) (.gpr rt2) (.Offset .sp off)) s =
      (s.setMem ((s.mem.write64 (s.sp + off) (s.readReg64 (.gpr rt1))).write64
        (s.sp + off + 8#64) (s.readReg64 (.gpr rt2)))).advancePC := by
  have hc : Arm64.checkAddrSPAligned s (.Offset .sp off) = true := by
    simpa [Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg] using hsp
  have hev : Arm64.evalAddrMode s (.Offset .sp off) = (s.sp + off, none) := rfl
  simp only [Arm64.execInstWithSvc, Arm64.execStp, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcw0, hcw1, Bool.and_self, Arm64.Memory.writeSized]

private theorem exec_add_add_0 (svc : Arm64.State → Arm64.State) (rd rn : Arm64.Reg) (s : Arm64.State) :
    Arm64.execInstWithSvc svc (.addSubImm .W64 .ADD rd rn 0#12 false) s =
      (s.writeReg64 rd (s.readReg64 rn)).advancePC := by
  simp [Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_false_res,
    State.writeReg, State.readReg]

private theorem exec_str_sp_x64 (svc : Arm64.State → Arm64.State) (rt : BitVec 5) (off : BitVec 64) (s : Arm64.State)
    (hsp : s.spAligned = true) (hcw : s.mem.canWrite (s.sp + off) 8 = true) :
    Arm64.execInstWithSvc svc (.str .X64 (.gpr rt) (.Offset .sp off)) s =
      (s.setMem (s.mem.write64 (s.sp + off) (s.readReg64 (.gpr rt)))).advancePC := by
  have hc : Arm64.checkAddrSPAligned s (.Offset .sp off) = true := by
    simpa [Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg] using hsp
  have hev : Arm64.evalAddrMode s (.Offset .sp off) = (s.sp + off, none) := rfl
  simp only [Arm64.execInstWithSvc, Arm64.execStr, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcw, Arm64.Memory.writeSized]

private theorem exec_orr_mov_64 (svc : Arm64.State → Arm64.State) (rd rm : Arm64.Reg) (s : Arm64.State) :
    Arm64.execInstWithSvc svc (.logicalShift .W64 .ORR rd .xzr rm .LSL 0) s =
      (s.writeReg64 rd (s.readReg64 rm)).advancePC := by
  have hxzr : s.readReg64 .xzr = 0#64 := rfl
  simp [Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical,
    Arm64.shiftVal, Arm64.shift64, State.writeReg, State.readReg, hxzr]

private theorem exec_movz_64 (svc : Arm64.State → Arm64.State) (rd : Arm64.Reg) (imm16 : BitVec 16) (s : Arm64.State) :
    Arm64.execInstWithSvc svc (.moveWide .W64 .MOVZ rd imm16 0) s =
      (s.writeReg64 rd (imm16.zeroExtend 64)).advancePC := by
  simp [Arm64.execInstWithSvc, Arm64.execMoveWide, State.writeReg]

private theorem exec_bl (svc : Arm64.State → Arm64.State) (off : BitVec 64) (s : Arm64.State) :
    Arm64.execInstWithSvc svc (.bl off) s =
      (s.writeReg64 (.gpr 30#5) (s.pc + 4#64)).setPC (s.pc + off) := rfl

private theorem exec_cbnz (svc : Arm64.State → Arm64.State) (rt : BitVec 5) (off : BitVec 64) (s : Arm64.State) :
    Arm64.execInstWithSvc svc (.cbz .W64 true (.gpr rt) off) s =
      (if s.readReg64 (.gpr rt) ≠ 0#64 then s.setPC (s.pc + off) else s.advancePC) := by
  by_cases hz : s.readReg64 (.gpr rt) = 0#64
  · simp [Arm64.execInstWithSvc, Arm64.State.readReg, hz]
  · simp [Arm64.execInstWithSvc, Arm64.State.readReg, hz]

private theorem exec_ldp_off (svc : Arm64.State → Arm64.State) (rt1 rt2 : BitVec 5) (s : Arm64.State) (off : BitVec 64)
    (hsp : s.spAligned = true)
    (hcr0 : s.mem.canRead (s.sp + off) 8 = true)
    (hcr1 : s.mem.canRead (s.sp + off + 8#64) 8 = true) :
    Arm64.execInstWithSvc svc (.ldp .W64 false (.gpr rt1) (.gpr rt2) (.Offset .sp off)) s =
      (((s.writeReg64 (.gpr rt1) (s.mem.read64 (s.sp + off))).writeReg64 (.gpr rt2)
        (s.mem.read64 (s.sp + off + 8#64))).advancePC) := by
  have hc : Arm64.checkAddrSPAligned s (.Offset .sp off) = true := by
    simpa [Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg] using hsp
  have hev : Arm64.evalAddrMode s (.Offset .sp off) = (s.sp + off, none) := rfl
  simp only [Arm64.execInstWithSvc, Arm64.execLdp, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcr0, hcr1, Bool.and_self, Arm64.Memory.readSized, State.writeReg]

private theorem sub_imm1_res (x : BitVec 64) :
    (AddWithCarry64 x 18446744073709551614#64 true).1 = x - 1#64 := by
  unfold AddWithCarry64
  dsimp only [BitVec.truncate, BitVec.zeroExtend]
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have hny65 : ((18446744073709551614#64 : BitVec 64).setWidth 65).toNat = 2 ^ 64 - 2 := by decide
  have hx65 : (x.setWidth 65).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hsum : ((1#65 : BitVec 65) + ((18446744073709551614#64 : BitVec 64).setWidth 65 + x.setWidth 65)).toNat =
      2 ^ 64 - 1 + x.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add, show (1#65 : BitVec 65).toNat = 1 from rfl,
      hny65, hx65, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [BitVec.toNat_setWidth, show (if true = true then (1#65 : BitVec 65) else 0#65) = 1#65 from rfl, hsum,
    BitVec.toNat_sub, BitVec.toNat_ofNat, show (1 : Nat) % 2 ^ 64 = 1 from rfl]

private theorem exec_sub_imm1 (svc : Arm64.State → Arm64.State) (rd rn : BitVec 5) (s : Arm64.State) :
    Arm64.execInstWithSvc svc (.addSubImm .W64 .SUB (.gpr rd) (.gpr rn) 1#12 false) s =
      (s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) - 1#64)).advancePC := by
  simp [Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, State.writeReg, State.readReg]
  rw [sub_imm1_res]

private theorem exec_ldr_sp_x64 (svc : Arm64.State → Arm64.State) (rt : BitVec 5) (off : BitVec 64) (s : Arm64.State)
    (hsp : s.spAligned = true) (hcr : s.mem.canRead (s.sp + off) 8 = true) :
    Arm64.execInstWithSvc svc (.ldr .W64 .X64 false (.gpr rt) (.Offset .sp off)) s =
      (s.writeReg64 (.gpr rt) (s.mem.read64 (s.sp + off))).advancePC := by
  have hc : Arm64.checkAddrSPAligned s (.Offset .sp off) = true := by
    simpa [Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg] using hsp
  have hev : Arm64.evalAddrMode s (.Offset .sp off) = (s.sp + off, none) := rfl
  simp only [Arm64.execInstWithSvc, Arm64.execLdr, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcr, Arm64.Memory.readSized, State.writeReg]

private theorem exec_ldp_post_29_30 (svc : Arm64.State → Arm64.State) (s : Arm64.State) (off : BitVec 64)
    (hsp : s.spAligned = true)
    (hcr0 : s.mem.canRead s.sp 8 = true)
    (hcr1 : s.mem.canRead (s.sp + 8#64) 8 = true) :
    Arm64.execInstWithSvc svc (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp off)) s =
      ((((s.writeReg64 (.gpr 29#5) (s.mem.read64 s.sp)).writeReg64 (.gpr 30#5)
        (s.mem.read64 (s.sp + 8#64))).writeReg64 .sp (s.sp + off)).advancePC) := by
  have hc : Arm64.checkAddrSPAligned s (.PostIndex .sp off) = true := by
    simpa [Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg] using hsp
  have hev : Arm64.evalAddrMode s (.PostIndex .sp off) = (s.sp, some (.sp, s.sp + off)) := rfl
  simp only [Arm64.execInstWithSvc, Arm64.execLdp, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcr0, hcr1, Bool.and_self, Arm64.Memory.readSized, State.writeReg]
  rfl

private theorem exec_ret_30 (svc : Arm64.State → Arm64.State) (s : Arm64.State) :
    Arm64.execInstWithSvc svc (.ret (.gpr 30#5)) s =
      s.setPC (s.readReg64 (.gpr 30#5)) := rfl

/-! ### Callee `DWalk` Invariant, Lifting, and Simulation -/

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

private def cInstrAt : Nat → Arm64.Instr
  | 0 => ci0   | 1 => ci1   | 2 => ci2   | 3 => ci3
  | 4 => ci4   | 5 => ci5   | 6 => ci6   | 7 => ci7
  | 8 => ci8   | 9 => ci9   | 10 => ci10 | 11 => ci11
  | 12 => ci12 | 13 => ci13 | 14 => ci14 | 15 => ci15
  | 16 => ci16 | 17 => ci17 | 18 => ci18 | 19 => ci19
  | 20 => ci20 | 21 => ci21 | 22 => ci22 | 23 => ci23
  | 24 => ci24 | 25 => ci25 | 26 => ci26 | 27 => ci27
  | 28 => ci28 | 29 => ci29 | 30 => ci30 | 31 => ci31
  | 32 => ci32 | _ => ci33

private theorem cdec0  : Arm64.decode cWords[0]  = some ci0  := by decide
private theorem cdec1  : Arm64.decode cWords[1]  = some ci1  := by decide
private theorem cdec2  : Arm64.decode cWords[2]  = some ci2  := by decide
private theorem cdec3  : Arm64.decode cWords[3]  = some ci3  := by decide
private theorem cdec4  : Arm64.decode cWords[4]  = some ci4  := by decide
private theorem cdec5  : Arm64.decode cWords[5]  = some ci5  := by decide
private theorem cdec6  : Arm64.decode cWords[6]  = some ci6  := by decide
private theorem cdec7  : Arm64.decode cWords[7]  = some ci7  := by decide
private theorem cdec8  : Arm64.decode cWords[8]  = some ci8  := by decide
private theorem cdec9  : Arm64.decode cWords[9]  = some ci9  := by decide
private theorem cdec10 : Arm64.decode cWords[10] = some ci10 := by decide
private theorem cdec11 : Arm64.decode cWords[11] = some ci11 := by decide
private theorem cdec12 : Arm64.decode cWords[12] = some ci12 := by decide
private theorem cdec13 : Arm64.decode cWords[13] = some ci13 := by decide
private theorem cdec14 : Arm64.decode cWords[14] = some ci14 := by decide
private theorem cdec15 : Arm64.decode cWords[15] = some ci15 := by decide
private theorem cdec16 : Arm64.decode cWords[16] = some ci16 := by decide
private theorem cdec17 : Arm64.decode cWords[17] = some ci17 := by decide
private theorem cdec18 : Arm64.decode cWords[18] = some ci18 := by decide
private theorem cdec19 : Arm64.decode cWords[19] = some ci19 := by decide
private theorem cdec20 : Arm64.decode cWords[20] = some ci20 := by decide
private theorem cdec21 : Arm64.decode cWords[21] = some ci21 := by decide
private theorem cdec22 : Arm64.decode cWords[22] = some ci22 := by decide
private theorem cdec23 : Arm64.decode cWords[23] = some ci23 := by decide
private theorem cdec24 : Arm64.decode cWords[24] = some ci24 := by decide
private theorem cdec25 : Arm64.decode cWords[25] = some ci25 := by decide
private theorem cdec26 : Arm64.decode cWords[26] = some ci26 := by decide
private theorem cdec27 : Arm64.decode cWords[27] = some ci27 := by decide
private theorem cdec28 : Arm64.decode cWords[28] = some ci28 := by decide
private theorem cdec29 : Arm64.decode cWords[29] = some ci29 := by decide
private theorem cdec30 : Arm64.decode cWords[30] = some ci30 := by decide
private theorem cdec31 : Arm64.decode cWords[31] = some ci31 := by decide
private theorem cdec32 : Arm64.decode cWords[32] = some ci32 := by decide
private theorem cdec33 : Arm64.decode cWords[33] = some ci33 := by decide

private theorem cWords_dec (k : Nat) (hk : k < 34) :
    Arm64.decode cWords[k] = some (cInstrAt k) := by
  rcases (by omega :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
      k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨
      k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨
      k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 ∨
      k = 32 ∨ k = 33) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · exact cdec0
  · exact cdec1
  · exact cdec2
  · exact cdec3
  · exact cdec4
  · exact cdec5
  · exact cdec6
  · exact cdec7
  · exact cdec8
  · exact cdec9
  · exact cdec10
  · exact cdec11
  · exact cdec12
  · exact cdec13
  · exact cdec14
  · exact cdec15
  · exact cdec16
  · exact cdec17
  · exact cdec18
  · exact cdec19
  · exact cdec20
  · exact cdec21
  · exact cdec22
  · exact cdec23
  · exact cdec24
  · exact cdec25
  · exact cdec26
  · exact cdec27
  · exact cdec28
  · exact cdec29
  · exact cdec30
  · exact cdec31
  · exact cdec32
  · exact cdec33

private theorem c_ldr_step_inv (prog : Arm64.Program) (s : Arm64.State) (off : BitVec 64)
    (halive : (prog.evalInst (.ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 0#5) off)) s).status = .Running) :
    let s' := prog.evalInst (.ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 0#5) off)) s
    s'.sp = s.sp ∧ s'.mem = s.mem ∧ s'.pc = s.pc + 4#64 := by
  have hc : Arm64.checkAddrSPAligned s (.Offset (.gpr 0#5) off) = true := rfl
  have hev : Arm64.evalAddrMode s (.Offset (.gpr 0#5) off) = (s.readReg64 (.gpr 0#5) + off, none) := rfl
  by_cases hcr : s.mem.canRead (s.readReg64 (.gpr 0#5) + off) 8 = true
  · simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execLdr, hc,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, hev, Arm64.MemWidth.bytes, hcr,
      Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.writeReg64]
    exact ⟨trivial, trivial, trivial⟩
  · exfalso
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execLdr, hc,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, hev, Arm64.MemWidth.bytes, hcr,
      Arm64.State.setStatus] at halive
    cases halive

private theorem c_dataProc3_step_inv (prog : Arm64.Program) (s : Arm64.State) (op : DataProc3Op)
    (rd : BitVec 5) (rn rm ra : Arm64.Reg) (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst (.dataProc3 .W64 op (.gpr rd) rn rm ra) s
    s'.sp = s.sp ∧ s'.mem = s.mem ∧ s'.pc = s.pc + 4#64 := by
  simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execDataProc3,
    Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.writeReg64, hrd]

private theorem c_addSubShift_step_inv (prog : Arm64.Program) (s : Arm64.State) (op : AddSubOp)
    (rd rn rm : Arm64.Reg) (hrd : ∀ idx, rd = .gpr idx → idx ≠ 31#5) (hrd_sp : rd ≠ .sp) :
    let s' := prog.evalInst (.addSubShift .W64 op rd rn rm .LSL 0) s
    s'.sp = s.sp ∧ s'.mem = s.mem ∧ s'.pc = s.pc + 4#64 := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execAddSubShift,
    Arm64.State.writeReg, Arm64.State.advancePC]
  cases hopt : (Arm64.evalAddSub .W64 op (s.readReg .W64 rn) (Arm64.shiftVal .W64 (s.readReg .W64 rm) .LSL 0) none).2 <;>
    (cases rd with
     | gpr idx => simp [Arm64.State.setPState, Arm64.State.writeReg64, hrd idx rfl]
     | xzr => simp [Arm64.State.setPState, Arm64.State.writeReg64]
     | sp => exact absurd rfl hrd_sp)

private theorem c_addSubImm_step_inv (prog : Arm64.Program) (s : Arm64.State) (op : AddSubOp)
    (rd : BitVec 5) (rn : Arm64.Reg) (imm : BitVec 12) (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst (.addSubImm .W64 op (.gpr rd) rn imm false) s
    s'.sp = s.sp ∧ s'.mem = s.mem ∧ s'.pc = s.pc + 4#64 := by
  cases op <;> simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.evalAddSub, Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.setPState,
    Arm64.State.writeReg64, hrd]

private theorem c_moveWide_step_inv (prog : Arm64.Program) (s : Arm64.State) (op : MoveWideOp)
    (rd : BitVec 5) (imm : BitVec 16) (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst (.moveWide .W64 op (.gpr rd) imm 0) s
    s'.sp = s.sp ∧ s'.mem = s.mem ∧ s'.pc = s.pc + 4#64 := by
  simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execMoveWide,
    Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.writeReg64, hrd]

private theorem c_condSelect_step_inv (prog : Arm64.Program) (s : Arm64.State) (op : CondSelectOp)
    (rd : BitVec 5) (rn rm : Arm64.Reg) (cond : Arm64.CondCode) (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst (.condSelect .W64 op (.gpr rd) rn rm cond) s
    s'.sp = s.sp ∧ s'.mem = s.mem ∧ s'.pc = s.pc + 4#64 := by
  simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execCondSelect,
    Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.writeReg64, hrd]

private theorem c_cbz_step_inv (prog : Arm64.Program) (s : Arm64.State) (rt : BitVec 5) (off : BitVec 64) :
    let s' := prog.evalInst (.cbz .W64 true (.gpr rt) off) s
    s'.sp = s.sp ∧ s'.mem = s.mem ∧ (s'.pc = s.pc + off ∨ s'.pc = s.pc + 4#64) := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc]
  by_cases hc : ((s.readReg .W64 (.gpr rt) == 0#64) != true) = true
  · simp [hc, Arm64.State.setPC]
  · simp [hc, Arm64.State.advancePC]

private theorem c_bCond_step_inv (prog : Arm64.Program) (s : Arm64.State) (cond : Arm64.CondCode) (off : BitVec 64) :
    let s' := prog.evalInst (.bCond cond off) s
    s'.sp = s.sp ∧ s'.mem = s.mem ∧ (s'.pc = s.pc + off ∨ s'.pc = s.pc + 4#64) := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc]
  by_cases hc : Arm64.ConditionHolds cond s.pstate = true
  · simp [hc, Arm64.State.setPC]
  · simp [hc, Arm64.State.advancePC]

private theorem cInstr_step_props (prog : Arm64.Program) (cBase : BitVec 64) (s : Arm64.State)
    (k : Nat) (hk : k < 34)
    (hpc : s.pc = cBase + BitVec.ofNat 64 (4 * k))
    (halive : (prog.evalInst (cInstrAt k) s).status = .Running) :
    let i := cInstrAt k
    let s' := prog.evalInst i s
    isCall i = false ∧
    mkEvent i s = Lantern.ARM64.lantern_is_within_slot_range.mkEv i s ∧
    s'.sp = s.sp ∧ s'.mem = s.mem ∧
    ((isReturn i = true ∧ (k = 31 ∨ k = 33)) ∨
     (isReturn i = false ∧ ∃ k' < 34, s'.pc = cBase + BitVec.ofNat 64 (4 * k'))) := by
  rcases (by omega :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
      k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨
      k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨
      k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 ∨
      k = 32 ∨ k = 33) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  all_goals simp only [cInstrAt, ci0, ci1, ci2, ci3, ci4, ci5, ci6, ci7, ci8, ci9, ci10,
    ci11, ci12, ci13, ci14, ci15, ci16, ci17, ci18, ci19, ci20, ci21, ci22, ci23, ci24, ci25,
    ci26, ci27, ci28, ci29, ci30, ci31, ci32, ci33] at halive ⊢
  · obtain ⟨h1, h2, h3⟩ := c_ldr_step_inv prog s 0x1a0#64 halive
    refine ⟨rfl, rfl, h1, h2, Or.inr ⟨rfl, 1, by omega, by rw [h3, hpc, BitVec.add_assoc]; rfl⟩⟩
  · obtain ⟨h1, h2, h3⟩ := c_dataProc3_step_inv prog s .UMULH 17#5 (.gpr 1#5) (.gpr 16#5) .xzr (by decide)
    refine ⟨rfl, rfl, h1, h2, Or.inr ⟨rfl, 2, by omega, by rw [h3, hpc, BitVec.add_assoc]; rfl⟩⟩
  · obtain ⟨h1, h2, h3⟩ := c_dataProc3_step_inv prog s .MADD 4#5 (.gpr 1#5) (.gpr 16#5) .xzr (by decide)
    refine ⟨rfl, rfl, h1, h2, Or.inr ⟨rfl, 3, by omega, by rw [h3, hpc, BitVec.add_assoc]; rfl⟩⟩
  · obtain ⟨h1, h2, h3⟩ := c_cbz_step_inv prog s 17#5 16#64
    refine ⟨rfl, rfl, h1, h2, Or.inr ⟨rfl, ?_⟩⟩
    rcases h3 with h3 | h3
    · exact ⟨7, by omega, by rw [h3, hpc, BitVec.add_assoc]; rfl⟩
    · exact ⟨4, by omega, by rw [h3, hpc, BitVec.add_assoc]; rfl⟩
  · obtain ⟨h1, h2, h3⟩ := c_ldr_step_inv prog s 0x10#64 halive
    refine ⟨rfl, rfl, h1, h2, Or.inr ⟨rfl, 5, by omega, by rw [h3, hpc, BitVec.add_assoc]; rfl⟩⟩
  · obtain ⟨h1, h2, h3⟩ := c_addSubShift_step_inv prog s .ADDS (.gpr 4#5) (.gpr 4#5) (.gpr 16#5) (fun _ h => by cases h; decide) (by intro h; cases h)
    refine ⟨rfl, rfl, h1, h2, Or.inr ⟨rfl, 6, by omega, by rw [h3, hpc, BitVec.add_assoc]; rfl⟩⟩
  · obtain ⟨h1, h2, h3⟩ := c_bCond_step_inv prog s .CC 8#64
    refine ⟨rfl, rfl, h1, h2, Or.inr ⟨rfl, ?_⟩⟩
    rcases h3 with h3 | h3
    · exact ⟨8, by omega, by rw [h3, hpc, BitVec.add_assoc]; rfl⟩
    · exact ⟨7, by omega, by rw [h3, hpc, BitVec.add_assoc]; rfl⟩
  · obtain ⟨h1, h2, h3⟩ := c_moveWide_step_inv prog s .MOVN 4#5 0#16 (by decide)
    refine ⟨rfl, rfl, h1, h2, Or.inr ⟨rfl, 8, by omega, by rw [h3, hpc, BitVec.add_assoc]; rfl⟩⟩
  · obtain ⟨h1, h2, h3⟩ := c_ldr_step_inv prog s 0x280#64 halive
    refine ⟨rfl, rfl, h1, h2, Or.inr ⟨rfl, 9, by omega, by rw [h3, hpc, BitVec.add_assoc]; rfl⟩⟩
  · obtain ⟨h1, h2, h3⟩ := c_addSubShift_step_inv prog s .ADDS (.gpr 5#5) (.gpr 3#5) (.gpr 16#5) (fun _ h => by cases h; decide) (by intro h; cases h)
    refine ⟨rfl, rfl, h1, h2, Or.inr ⟨rfl, 10, by omega, by rw [h3, hpc, BitVec.add_assoc]; rfl⟩⟩
  · obtain ⟨h1, h2, h3⟩ := c_condSelect_step_inv prog s .CSINV 5#5 (.gpr 5#5) .xzr .CC (by decide)
    refine ⟨rfl, rfl, h1, h2, Or.inr ⟨rfl, 11, by omega, by rw [h3, hpc, BitVec.add_assoc]; rfl⟩⟩
  · obtain ⟨h1, h2, h3⟩ := c_addSubShift_step_inv prog s .SUBS .xzr (.gpr 5#5) (.gpr 4#5) (fun _ h => by cases h) (by intro h; cases h)
    refine ⟨rfl, rfl, h1, h2, Or.inr ⟨rfl, 12, by omega, by rw [h3, hpc, BitVec.add_assoc]; rfl⟩⟩
  · obtain ⟨h1, h2, h3⟩ := c_bCond_step_inv prog s .CC 0x50#64
    refine ⟨rfl, rfl, h1, h2, Or.inr ⟨rfl, ?_⟩⟩
    rcases h3 with h3 | h3
    · exact ⟨32, by omega, by rw [h3, hpc, BitVec.add_assoc]; rfl⟩
    · exact ⟨13, by omega, by rw [h3, hpc, BitVec.add_assoc]; rfl⟩
  · obtain ⟨h1, h2, h3⟩ := c_addSubShift_step_inv prog s .ADDS (.gpr 6#5) (.gpr 1#5) (.gpr 2#5) (fun _ h => by cases h; decide) (by intro h; cases h)
    refine ⟨rfl, rfl, h1, h2, Or.inr ⟨rfl, 14, by omega, by rw [h3, hpc, BitVec.add_assoc]; rfl⟩⟩
  · obtain ⟨h1, h2, h3⟩ := c_bCond_step_inv prog s .CS 0x40#64
    refine ⟨rfl, rfl, h1, h2, Or.inr ⟨rfl, ?_⟩⟩
    rcases h3 with h3 | h3
    · exact ⟨30, by omega, by rw [h3, hpc, BitVec.add_assoc]; rfl⟩
    · exact ⟨15, by omega, by rw [h3, hpc, BitVec.add_assoc]; rfl⟩
  · obtain ⟨h1, h2, h3⟩ := c_addSubImm_step_inv prog s .ADDS 6#5 (.gpr 6#5) 1#12 (by decide)
    refine ⟨rfl, rfl, h1, h2, Or.inr ⟨rfl, 16, by omega, by rw [h3, hpc, BitVec.add_assoc]; rfl⟩⟩
  · obtain ⟨h1, h2, h3⟩ := c_bCond_step_inv prog s .CS 0x38#64
    refine ⟨rfl, rfl, h1, h2, Or.inr ⟨rfl, ?_⟩⟩
    rcases h3 with h3 | h3
    · exact ⟨30, by omega, by rw [h3, hpc, BitVec.add_assoc]; rfl⟩
    · exact ⟨17, by omega, by rw [h3, hpc, BitVec.add_assoc]; rfl⟩
  · obtain ⟨h1, h2, h3⟩ := c_ldr_step_inv prog s 0x1a0#64 halive
    refine ⟨rfl, rfl, h1, h2, Or.inr ⟨rfl, 18, by omega, by rw [h3, hpc, BitVec.add_assoc]; rfl⟩⟩
  · obtain ⟨h1, h2, h3⟩ := c_dataProc3_step_inv prog s .UMULH 17#5 (.gpr 6#5) (.gpr 16#5) .xzr (by decide)
    refine ⟨rfl, rfl, h1, h2, Or.inr ⟨rfl, 19, by omega, by rw [h3, hpc, BitVec.add_assoc]; rfl⟩⟩
  · obtain ⟨h1, h2, h3⟩ := c_dataProc3_step_inv prog s .MADD 4#5 (.gpr 6#5) (.gpr 16#5) .xzr (by decide)
    refine ⟨rfl, rfl, h1, h2, Or.inr ⟨rfl, 20, by omega, by rw [h3, hpc, BitVec.add_assoc]; rfl⟩⟩
  · obtain ⟨h1, h2, h3⟩ := c_cbz_step_inv prog s 17#5 16#64
    refine ⟨rfl, rfl, h1, h2, Or.inr ⟨rfl, ?_⟩⟩
    rcases h3 with h3 | h3
    · exact ⟨24, by omega, by rw [h3, hpc, BitVec.add_assoc]; rfl⟩
    · exact ⟨21, by omega, by rw [h3, hpc, BitVec.add_assoc]; rfl⟩
  · obtain ⟨h1, h2, h3⟩ := c_ldr_step_inv prog s 0x10#64 halive
    refine ⟨rfl, rfl, h1, h2, Or.inr ⟨rfl, 22, by omega, by rw [h3, hpc, BitVec.add_assoc]; rfl⟩⟩
  · obtain ⟨h1, h2, h3⟩ := c_addSubShift_step_inv prog s .ADDS (.gpr 4#5) (.gpr 4#5) (.gpr 16#5) (fun _ h => by cases h; decide) (by intro h; cases h)
    refine ⟨rfl, rfl, h1, h2, Or.inr ⟨rfl, 23, by omega, by rw [h3, hpc, BitVec.add_assoc]; rfl⟩⟩
  · obtain ⟨h1, h2, h3⟩ := c_bCond_step_inv prog s .CC 8#64
    refine ⟨rfl, rfl, h1, h2, Or.inr ⟨rfl, ?_⟩⟩
    rcases h3 with h3 | h3
    · exact ⟨25, by omega, by rw [h3, hpc, BitVec.add_assoc]; rfl⟩
    · exact ⟨24, by omega, by rw [h3, hpc, BitVec.add_assoc]; rfl⟩
  · obtain ⟨h1, h2, h3⟩ := c_moveWide_step_inv prog s .MOVN 4#5 0#16 (by decide)
    refine ⟨rfl, rfl, h1, h2, Or.inr ⟨rfl, 25, by omega, by rw [h3, hpc, BitVec.add_assoc]; rfl⟩⟩
  · obtain ⟨h1, h2, h3⟩ := c_ldr_step_inv prog s 0x280#64 halive
    refine ⟨rfl, rfl, h1, h2, Or.inr ⟨rfl, 26, by omega, by rw [h3, hpc, BitVec.add_assoc]; rfl⟩⟩
  · obtain ⟨h1, h2, h3⟩ := c_addSubShift_step_inv prog s .ADDS (.gpr 4#5) (.gpr 4#5) (.gpr 16#5) (fun _ h => by cases h; decide) (by intro h; cases h)
    refine ⟨rfl, rfl, h1, h2, Or.inr ⟨rfl, 27, by omega, by rw [h3, hpc, BitVec.add_assoc]; rfl⟩⟩
  · obtain ⟨h1, h2, h3⟩ := c_condSelect_step_inv prog s .CSINV 4#5 (.gpr 4#5) .xzr .CC (by decide)
    refine ⟨rfl, rfl, h1, h2, Or.inr ⟨rfl, 28, by omega, by rw [h3, hpc, BitVec.add_assoc]; rfl⟩⟩
  · obtain ⟨h1, h2, h3⟩ := c_addSubShift_step_inv prog s .SUBS .xzr (.gpr 4#5) (.gpr 3#5) (fun _ h => by cases h) (by intro h; cases h)
    refine ⟨rfl, rfl, h1, h2, Or.inr ⟨rfl, 29, by omega, by rw [h3, hpc, BitVec.add_assoc]; rfl⟩⟩
  · obtain ⟨h1, h2, h3⟩ := c_bCond_step_inv prog s .CC 12#64
    refine ⟨rfl, rfl, h1, h2, Or.inr ⟨rfl, ?_⟩⟩
    rcases h3 with h3 | h3
    · exact ⟨32, by omega, by rw [h3, hpc, BitVec.add_assoc]; rfl⟩
    · exact ⟨30, by omega, by rw [h3, hpc, BitVec.add_assoc]; rfl⟩
  · obtain ⟨h1, h2, h3⟩ := c_moveWide_step_inv prog s .MOVZ 0#5 1#16 (by decide)
    refine ⟨rfl, rfl, h1, h2, Or.inr ⟨rfl, 31, by omega, by rw [h3, hpc, BitVec.add_assoc]; rfl⟩⟩
  · exact ⟨rfl, rfl, rfl, rfl, Or.inl ⟨rfl, Or.inl trivial⟩⟩
  · obtain ⟨h1, h2, h3⟩ := c_moveWide_step_inv prog s .MOVZ 0#5 0#16 (by decide)
    refine ⟨rfl, rfl, h1, h2, Or.inr ⟨rfl, 33, by omega, by rw [h3, hpc, BitVec.add_assoc]; rfl⟩⟩
  · exact ⟨rfl, rfl, rfl, rfl, Or.inl ⟨rfl, Or.inr trivial⟩⟩

private theorem dwalk_start_running {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {d : Nat} {s t : Arm64.State} {evs : List Event} (w : DWalk prog mkEv d s t evs) :
    s.status = .Running := by
  cases w with
  | last h _ _ _ => exact h
  | step h _ _ _ => exact h

private theorem callee_dwalk_inv {cBase : BitVec 64} {d : Nat} {s t : Arm64.State} {evs : List Event}
    (hw : DWalk (Arm64.Program.ofWords cBase cWords.toList) Lantern.ARM64.lantern_is_within_slot_range.mkEv d s t evs) :
    ∀ k < 34, d = 0 →
      (Arm64.Program.ofWords cBase cWords.toList).CodeLoaded s.mem →
      s.pc = cBase + BitVec.ofNat 64 (4 * k) →
      DWalk (Arm64.Program.ofWords cBase cWords.toList) mkEvent 0 s t evs ∧
      t.sp = s.sp ∧ t.mem = s.mem ∧
      (∀ ev ∈ evs, ev.low = s.sp ∧ ev.target = none) := by
  induction hw with
  | @last s i hrun hfetch hisret halive =>
    intro k hk _ hcl hpc
    have hfw : (Arm64.Program.ofWords cBase cWords.toList).fetchMem s.mem s.pc = some (cInstrAt k) := by
      rw [hpc]
      exact (fetch_word_at cBase cWords s.mem hcl ⟨k, by rw [cWords_size]; exact hk⟩).trans (cWords_dec k hk)
    have hieq : i = cInstrAt k := by rw [hfw] at hfetch; exact (Option.some.inj hfetch).symm
    have halive' : ((Arm64.Program.ofWords cBase cWords.toList).evalInst (cInstrAt k) s).status = .Running := by
      rwa [← hieq]
    obtain ⟨_, hmk, hsp, hmem, _⟩ := cInstr_step_props (Arm64.Program.ofWords cBase cWords.toList) cBase s k hk hpc halive'
    refine ⟨?_, ?_, ?_, fun ev hev => ?_⟩
    · rw [hieq, ← hmk]
      exact .last hrun (by rw [← hieq]; exact hfetch) (by rwa [← hieq]) (by rwa [← hieq])
    · rw [hieq]; exact hsp
    · rw [hieq]; exact hmem
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      subst hev; exact ⟨rfl, rfl⟩
  | @step d s t i evs hrun hfetch hinner hrest ih =>
    intro k hk hd hcl hpc
    have hfw : (Arm64.Program.ofWords cBase cWords.toList).fetchMem s.mem s.pc = some (cInstrAt k) := by
      rw [hpc]
      exact (fetch_word_at cBase cWords s.mem hcl ⟨k, by rw [cWords_size]; exact hk⟩).trans (cWords_dec k hk)
    have hieq : i = cInstrAt k := by rw [hfw] at hfetch; exact (Option.some.inj hfetch).symm
    have halive' : ((Arm64.Program.ofWords cBase cWords.toList).evalInst (cInstrAt k) s).status = .Running := by
      rw [← hieq]
      exact dwalk_start_running hrest
    obtain ⟨hnc, hmk, hsp, hmem, hnext⟩ :=
      cInstr_step_props (Arm64.Program.ofWords cBase cWords.toList) cBase s k hk hpc halive'
    rcases hnext with ⟨hisret, _⟩ | ⟨hnr, k', hk', hpc'⟩
    · rw [← hieq] at hisret
      exact absurd ⟨hisret, hd⟩ hinner
    · have hda : depthAfter i d = 0 := by rw [hieq, hd]; exact depthAfter_flat 0 hnr hnc
      have hpc'' : ((Arm64.Program.ofWords cBase cWords.toList).evalInst i s).pc =
          cBase + BitVec.ofNat 64 (4 * k') := by
        rw [hieq]; exact hpc'
      have hsp' : ((Arm64.Program.ofWords cBase cWords.toList).evalInst i s).sp = s.sp := by
        rw [hieq]; exact hsp
      have hmem' : ((Arm64.Program.ofWords cBase cWords.toList).evalInst i s).mem = s.mem := by
        rw [hieq]; exact hmem
      have hcl' : (Arm64.Program.ofWords cBase cWords.toList).CodeLoaded
          ((Arm64.Program.ofWords cBase cWords.toList).evalInst i s).mem := by
        rw [hmem']; exact hcl
      obtain ⟨hw', htsp, htmem, hev_rest⟩ := ih k' hk' hda hcl' hpc''
      refine ⟨?_, htsp.trans hsp', htmem.trans hmem', fun ev hev => ?_⟩
      · have hmk' : mkEvent i s = Lantern.ARM64.lantern_is_within_slot_range.mkEv i s := by
          rw [hieq]; exact hmk
        rw [← hmk', ← hd]
        exact .step hrun hfetch hinner (by rwa [hda])
      · simp only [List.mem_cons] at hev
        rcases hev with rfl | hev
        · exact ⟨rfl, rfl⟩
        · obtain ⟨hlow, htgt⟩ := hev_rest ev hev
          exact ⟨hlow.trans hsp', htgt⟩


private theorem pc_step4 (b : BitVec 64) (k : Nat) :
    b + BitVec.ofNat 64 (4 * k) + 4#64 = b + BitVec.ofNat 64 (4 * (k + 1)) := by
  rw [BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
    ← BitVec.ofNat_add, show 4 * k + 4 = 4 * (k + 1) by omega]

private theorem cInstr_dataAccesses_read_store (s : Arm64.State) (storeAddr k : Nat)
    (hk : k < 34)
    (hx0 : k ≠ 31 → k ≠ 33 → s.readReg64 (.gpr 0#5) = addr storeAddr)
    (hfit : Fits storeAddr IsWithinSlotRange.STORE_FIXED) :
    ∀ acc ∈ dataAccesses (cInstrAt k) s,
      acc.write = false ∧ ∀ p ∈ acc.addresses, Within storeAddr IsWithinSlotRange.STORE_FIXED p := by
  have hwithin : ∀ off : Nat, off + 8 ≤ IsWithinSlotRange.STORE_FIXED →
      s.readReg64 (.gpr 0#5) = addr storeAddr →
      ∀ p ∈ (⟨false, s.readReg64 (.gpr 0#5) + BitVec.ofNat 64 off, 8⟩ : DataAccess).addresses,
        Within storeAddr IsWithinSlotRange.STORE_FIXED p := by
    intro off hoff hx0' p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    rw [hx0']
    unfold Within addr
    unfold Fits IsWithinSlotRange.STORE_FIXED IsWithinSlotRange.STORE_CONFIG IsWithinSlotRange.CONFIG_SIZE at hfit
    unfold IsWithinSlotRange.STORE_FIXED IsWithinSlotRange.STORE_CONFIG IsWithinSlotRange.CONFIG_SIZE at hoff ⊢
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hwithin16 := hwithin 16 (by unfold IsWithinSlotRange.STORE_FIXED IsWithinSlotRange.STORE_CONFIG IsWithinSlotRange.CONFIG_SIZE; omega)
  have hwithin416 := hwithin 416 (by unfold IsWithinSlotRange.STORE_FIXED IsWithinSlotRange.STORE_CONFIG IsWithinSlotRange.CONFIG_SIZE; omega)
  have hwithin640 := hwithin 640 (by unfold IsWithinSlotRange.STORE_FIXED IsWithinSlotRange.STORE_CONFIG IsWithinSlotRange.CONFIG_SIZE; omega)
  rcases (by omega :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
      k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨
      k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨
      k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 ∨
      k = 32 ∨ k = 33) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  all_goals (
    intro acc hacc
    simp [cInstrAt, ci0, ci1, ci2, ci3, ci4, ci5, ci6, ci7, ci8, ci9, ci10,
      ci11, ci12, ci13, ci14, ci15, ci16, ci17, ci18, ci19, ci20, ci21, ci22, ci23, ci24,
      ci25, ci26, ci27, ci28, ci29, ci30, ci31, ci32, ci33,
      dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes] at hacc
  )
  · rcases hacc with rfl; exact ⟨rfl, hwithin416 (hx0 (by decide) (by decide))⟩
  · rcases hacc with rfl; exact ⟨rfl, hwithin16 (hx0 (by decide) (by decide))⟩
  · rcases hacc with rfl; exact ⟨rfl, hwithin640 (hx0 (by decide) (by decide))⟩
  · rcases hacc with rfl; exact ⟨rfl, hwithin416 (hx0 (by decide) (by decide))⟩
  · rcases hacc with rfl; exact ⟨rfl, hwithin16 (hx0 (by decide) (by decide))⟩
  · rcases hacc with rfl; exact ⟨rfl, hwithin640 (hx0 (by decide) (by decide))⟩

private theorem dwalk0_elim {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s t : Arm64.State} {evs : List Event} (w : DWalk prog mkEv 0 s t evs) :
    (∃ i, s.status = .Running ∧ prog.fetchMem s.mem s.pc = some i ∧ isReturn i = true ∧
        (prog.evalInst i s).status = .Running ∧ t = prog.evalInst i s ∧ evs = [mkEv i s]) ∨
    (∃ i evs', s.status = .Running ∧ prog.fetchMem s.mem s.pc = some i ∧ isReturn i = false ∧
        DWalk prog mkEv (depthAfter i 0) (prog.evalInst i s) t evs' ∧ evs = mkEv i s :: evs') := by
  cases w with
  | last hr hf ir ha => exact Or.inl ⟨_, hr, hf, ir, ha, rfl, rfl⟩
  | @step _ _ _ i' evs' hr hf hnr rest =>
    have hf' : isReturn i' = false := by
      by_cases hr' : isReturn i' = true
      · exact absurd ⟨hr', rfl⟩ hnr
      · exact Bool.eq_false_iff.mpr hr'
    exact Or.inr ⟨i', evs', hr, hf, hf', rest, rfl⟩

private theorem cInstr_preserves_x0 (prog : Arm64.Program) (cBase : BitVec 64)
    (s : Arm64.State) (storeAddr k : Nat) (hk : k < 34)
    (hk31 : k ≠ 31) (hk33 : k ≠ 33)
    (hpc : s.pc = cBase + BitVec.ofNat 64 (4 * k))
    (hx0 : s.readReg64 (.gpr 0#5) = addr storeAddr)
    (halive : (prog.evalInst (cInstrAt k) s).status = .Running) :
    ∀ k' < 34, (prog.evalInst (cInstrAt k) s).pc = cBase + BitVec.ofNat 64 (4 * k') →
      k' ≠ 31 → k' ≠ 33 →
      (prog.evalInst (cInstrAt k) s).readReg64 (.gpr 0#5) = addr storeAddr := by
  intro k' hk'lt hpc' hk'31 hk'33
  rcases (by omega :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
      k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨
      k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨
      k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 ∨
      k = 32 ∨ k = 33) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · have hc : Arm64.checkAddrSPAligned s (.Offset (.gpr 0#5) 416#64) = true := rfl
    have hev : Arm64.evalAddrMode s (.Offset (.gpr 0#5) 416#64) = (s.readReg64 (.gpr 0#5) + 416#64, none) := rfl
    by_cases hcr : s.mem.canRead (s.readReg64 (.gpr 0#5) + 416#64) 8 = true
    · simp only [cInstrAt, ci0, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execLdr,
        hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hev, Arm64.MemWidth.bytes, hcr,
        Arm64.State.writeReg, Arm64.State.advancePC]
      exact (writeReg64_readReg64_diff _ 16#5 0#5 _ (by decide)).trans hx0
    · exfalso; simp [cInstrAt, ci0, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execLdr,
        hc, hev, Arm64.MemWidth.bytes, hcr, Arm64.State.setStatus] at halive
  · simp [cInstrAt, ci1, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execDataProc3,
      Arm64.State.writeReg, Arm64.State.advancePC]
    exact (writeReg64_readReg64_diff _ 17#5 0#5 _ (by decide)).trans hx0
  · simp [cInstrAt, ci2, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execDataProc3,
      Arm64.State.writeReg, Arm64.State.advancePC]
    exact (writeReg64_readReg64_diff _ 4#5 0#5 _ (by decide)).trans hx0
  · simp only [cInstrAt, ci3, Arm64.Program.evalInst, Arm64.execInstWithSvc, ↓reduceIte]
    cases (s.readReg .W64 (.gpr 17#5) == 0#64) <;>
      simp [Arm64.State.setPC, Arm64.State.advancePC] <;> exact hx0
  · have hc : Arm64.checkAddrSPAligned s (.Offset (.gpr 0#5) 16#64) = true := rfl
    have hev : Arm64.evalAddrMode s (.Offset (.gpr 0#5) 16#64) = (s.readReg64 (.gpr 0#5) + 16#64, none) := rfl
    by_cases hcr : s.mem.canRead (s.readReg64 (.gpr 0#5) + 16#64) 8 = true
    · simp only [cInstrAt, ci4, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execLdr,
        hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hev, Arm64.MemWidth.bytes, hcr,
        Arm64.State.writeReg, Arm64.State.advancePC]
      exact (writeReg64_readReg64_diff _ 16#5 0#5 _ (by decide)).trans hx0
    · exfalso; simp [cInstrAt, ci4, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execLdr,
        hc, hev, Arm64.MemWidth.bytes, hcr, Arm64.State.setStatus] at halive
  · simp [cInstrAt, ci5, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execAddSubShift,
      Arm64.evalAddSub, Arm64.State.writeReg, Arm64.State.advancePC]
    exact (writeReg64_readReg64_diff _ 4#5 0#5 _ (by decide)).trans hx0
  · simp only [cInstrAt, ci6, Arm64.Program.evalInst, Arm64.execInstWithSvc]
    cases Arm64.ConditionHolds .CC s.pstate <;>
      simp [Arm64.State.setPC, Arm64.State.advancePC] <;> exact hx0
  · simp [cInstrAt, ci7, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execMoveWide,
      Arm64.State.writeReg, Arm64.State.advancePC]
    exact (writeReg64_readReg64_diff _ 4#5 0#5 _ (by decide)).trans hx0
  · have hc : Arm64.checkAddrSPAligned s (.Offset (.gpr 0#5) 640#64) = true := rfl
    have hev : Arm64.evalAddrMode s (.Offset (.gpr 0#5) 640#64) = (s.readReg64 (.gpr 0#5) + 640#64, none) := rfl
    by_cases hcr : s.mem.canRead (s.readReg64 (.gpr 0#5) + 640#64) 8 = true
    · simp only [cInstrAt, ci8, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execLdr,
        hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hev, Arm64.MemWidth.bytes, hcr,
        Arm64.State.writeReg, Arm64.State.advancePC]
      exact (writeReg64_readReg64_diff _ 16#5 0#5 _ (by decide)).trans hx0
    · exfalso; simp [cInstrAt, ci8, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execLdr,
        hc, hev, Arm64.MemWidth.bytes, hcr, Arm64.State.setStatus] at halive
  · simp [cInstrAt, ci9, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execAddSubShift,
      Arm64.evalAddSub, Arm64.State.writeReg, Arm64.State.advancePC]
    exact (writeReg64_readReg64_diff _ 5#5 0#5 _ (by decide)).trans hx0
  · simp [cInstrAt, ci10, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execCondSelect,
      Arm64.State.writeReg, Arm64.State.advancePC]
    exact (writeReg64_readReg64_diff _ 5#5 0#5 _ (by decide)).trans hx0
  · simp [cInstrAt, ci11, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execAddSubShift,
      Arm64.evalAddSub, Arm64.State.writeReg, Arm64.State.advancePC]; exact hx0
  · simp only [cInstrAt, ci12, Arm64.Program.evalInst, Arm64.execInstWithSvc]
    cases Arm64.ConditionHolds .CC s.pstate <;>
      simp [Arm64.State.setPC, Arm64.State.advancePC] <;> exact hx0
  · simp [cInstrAt, ci13, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execAddSubShift,
      Arm64.evalAddSub, Arm64.State.writeReg, Arm64.State.advancePC]
    exact (writeReg64_readReg64_diff _ 6#5 0#5 _ (by decide)).trans hx0
  · simp only [cInstrAt, ci14, Arm64.Program.evalInst, Arm64.execInstWithSvc]
    cases Arm64.ConditionHolds .CS s.pstate <;>
      simp [Arm64.State.setPC, Arm64.State.advancePC] <;> exact hx0
  · simp [cInstrAt, ci15, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execAddSubImm,
      Arm64.evalAddSub, Arm64.State.writeReg, Arm64.State.advancePC]
    exact (writeReg64_readReg64_diff _ 6#5 0#5 _ (by decide)).trans hx0
  · simp only [cInstrAt, ci16, Arm64.Program.evalInst, Arm64.execInstWithSvc]
    cases Arm64.ConditionHolds .CS s.pstate <;>
      simp [Arm64.State.setPC, Arm64.State.advancePC] <;> exact hx0
  · have hc : Arm64.checkAddrSPAligned s (.Offset (.gpr 0#5) 416#64) = true := rfl
    have hev : Arm64.evalAddrMode s (.Offset (.gpr 0#5) 416#64) = (s.readReg64 (.gpr 0#5) + 416#64, none) := rfl
    by_cases hcr : s.mem.canRead (s.readReg64 (.gpr 0#5) + 416#64) 8 = true
    · simp only [cInstrAt, ci17, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execLdr,
        hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hev, Arm64.MemWidth.bytes, hcr,
        Arm64.State.writeReg, Arm64.State.advancePC]
      exact (writeReg64_readReg64_diff _ 16#5 0#5 _ (by decide)).trans hx0
    · exfalso; simp [cInstrAt, ci17, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execLdr,
        hc, hev, Arm64.MemWidth.bytes, hcr, Arm64.State.setStatus] at halive
  · simp [cInstrAt, ci18, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execDataProc3,
      Arm64.State.writeReg, Arm64.State.advancePC]
    exact (writeReg64_readReg64_diff _ 17#5 0#5 _ (by decide)).trans hx0
  · simp [cInstrAt, ci19, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execDataProc3,
      Arm64.State.writeReg, Arm64.State.advancePC]
    exact (writeReg64_readReg64_diff _ 4#5 0#5 _ (by decide)).trans hx0
  · simp only [cInstrAt, ci20, Arm64.Program.evalInst, Arm64.execInstWithSvc, ↓reduceIte]
    cases (s.readReg .W64 (.gpr 17#5) == 0#64) <;>
      simp [Arm64.State.setPC, Arm64.State.advancePC] <;> exact hx0
  · have hc : Arm64.checkAddrSPAligned s (.Offset (.gpr 0#5) 16#64) = true := rfl
    have hev : Arm64.evalAddrMode s (.Offset (.gpr 0#5) 16#64) = (s.readReg64 (.gpr 0#5) + 16#64, none) := rfl
    by_cases hcr : s.mem.canRead (s.readReg64 (.gpr 0#5) + 16#64) 8 = true
    · simp only [cInstrAt, ci21, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execLdr,
        hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hev, Arm64.MemWidth.bytes, hcr,
        Arm64.State.writeReg, Arm64.State.advancePC]
      exact (writeReg64_readReg64_diff _ 16#5 0#5 _ (by decide)).trans hx0
    · exfalso; simp [cInstrAt, ci21, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execLdr,
        hc, hev, Arm64.MemWidth.bytes, hcr, Arm64.State.setStatus] at halive
  · simp [cInstrAt, ci22, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execAddSubShift,
      Arm64.evalAddSub, Arm64.State.writeReg, Arm64.State.advancePC]
    exact (writeReg64_readReg64_diff _ 4#5 0#5 _ (by decide)).trans hx0
  · simp only [cInstrAt, ci23, Arm64.Program.evalInst, Arm64.execInstWithSvc]
    cases Arm64.ConditionHolds .CC s.pstate <;>
      simp [Arm64.State.setPC, Arm64.State.advancePC] <;> exact hx0
  · simp [cInstrAt, ci24, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execMoveWide,
      Arm64.State.writeReg, Arm64.State.advancePC]
    exact (writeReg64_readReg64_diff _ 4#5 0#5 _ (by decide)).trans hx0
  · have hc : Arm64.checkAddrSPAligned s (.Offset (.gpr 0#5) 640#64) = true := rfl
    have hev : Arm64.evalAddrMode s (.Offset (.gpr 0#5) 640#64) = (s.readReg64 (.gpr 0#5) + 640#64, none) := rfl
    by_cases hcr : s.mem.canRead (s.readReg64 (.gpr 0#5) + 640#64) 8 = true
    · simp only [cInstrAt, ci25, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execLdr,
        hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hev, Arm64.MemWidth.bytes, hcr,
        Arm64.State.writeReg, Arm64.State.advancePC]
      exact (writeReg64_readReg64_diff _ 16#5 0#5 _ (by decide)).trans hx0
    · exfalso; simp [cInstrAt, ci25, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execLdr,
        hc, hev, Arm64.MemWidth.bytes, hcr, Arm64.State.setStatus] at halive
  · simp [cInstrAt, ci26, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execAddSubShift,
      Arm64.evalAddSub, Arm64.State.writeReg, Arm64.State.advancePC]
    exact (writeReg64_readReg64_diff _ 4#5 0#5 _ (by decide)).trans hx0
  · simp [cInstrAt, ci27, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execCondSelect,
      Arm64.State.writeReg, Arm64.State.advancePC]
    exact (writeReg64_readReg64_diff _ 4#5 0#5 _ (by decide)).trans hx0
  · simp [cInstrAt, ci28, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execAddSubShift,
      Arm64.evalAddSub, Arm64.State.writeReg, Arm64.State.advancePC]; exact hx0
  · simp only [cInstrAt, ci29, Arm64.Program.evalInst, Arm64.execInstWithSvc]
    cases Arm64.ConditionHolds .CC s.pstate <;>
      simp [Arm64.State.setPC, Arm64.State.advancePC] <;> exact hx0
  · exfalso
    have hpc31 : (prog.evalInst (cInstrAt 30) s).pc = cBase + BitVec.ofNat 64 (4 * 31) := by
      simp only [cInstrAt, ci30, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execMoveWide,
        Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.writeReg64]
      rw [hpc, pc_step4]
    rw [hpc31] at hpc'
    have hdiff : BitVec.ofNat 64 (4 * 31) = BitVec.ofNat 64 (4 * k') := by bv_omega
    have hnat := congrArg BitVec.toNat hdiff
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
    exact hk'31 (by omega)
  · exact absurd rfl hk31
  · exfalso
    have hpc33 : (prog.evalInst (cInstrAt 32) s).pc = cBase + BitVec.ofNat 64 (4 * 33) := by
      simp only [cInstrAt, ci32, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execMoveWide,
        Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.writeReg64]
      rw [hpc, pc_step4]
    rw [hpc33] at hpc'
    have hdiff : BitVec.ofNat 64 (4 * 33) = BitVec.ofNat 64 (4 * k') := by bv_omega
    have hnat := congrArg BitVec.toNat hdiff
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
    exact hk'33 (by omega)
  · exact absurd rfl hk33

private theorem callee_dwalk_reads_within {cBase : BitVec 64} {storeAddr : Nat}
    {d : Nat} {s t : Arm64.State} {evs : List Event}
    (w : DWalk (Arm64.Program.ofWords cBase cWords.toList) Lantern.ARM64.lantern_is_within_slot_range.mkEv d s t evs) :
    ∀ k < 34, d = 0 →
      (Arm64.Program.ofWords cBase cWords.toList).CodeLoaded s.mem →
      s.pc = cBase + BitVec.ofNat 64 (4 * k) →
      (k ≠ 31 → k ≠ 33 → s.readReg64 (.gpr 0#5) = addr storeAddr) →
      Fits storeAddr IsWithinSlotRange.STORE_FIXED →
      ∀ ev ∈ evs, ∀ acc ∈ ev.accesses,
        acc.write = false ∧ ∀ p ∈ acc.addresses, Within storeAddr IsWithinSlotRange.STORE_FIXED p := by
  induction w with
  | @last s i hrun hfetch hisret halive =>
    intro k hk _ hcl hpc hx0 hfit ev hev acc hacc
    have hfw : (Arm64.Program.ofWords cBase cWords.toList).fetchMem s.mem s.pc = some (cInstrAt k) := by
      rw [hpc]
      exact (fetch_word_at cBase cWords s.mem hcl ⟨k, by rw [cWords_size]; exact hk⟩).trans (cWords_dec k hk)
    have hieq : i = cInstrAt k := by rw [hfw] at hfetch; exact (Option.some.inj hfetch).symm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    subst hev
    change acc ∈ dataAccesses i s at hacc
    rw [hieq] at hacc
    exact cInstr_dataAccesses_read_store s storeAddr k hk hx0 hfit acc hacc
  | @step d s t i evs' hrun hfetch hinner hrest ih =>
    intro k hk hd hcl hpc hx0 hfit ev hev acc hacc
    have hfw : (Arm64.Program.ofWords cBase cWords.toList).fetchMem s.mem s.pc = some (cInstrAt k) := by
      rw [hpc]
      exact (fetch_word_at cBase cWords s.mem hcl ⟨k, by rw [cWords_size]; exact hk⟩).trans (cWords_dec k hk)
    have hieq : i = cInstrAt k := by rw [hfw] at hfetch; exact (Option.some.inj hfetch).symm
    have halive : ((Arm64.Program.ofWords cBase cWords.toList).evalInst (cInstrAt k) s).status = .Running := by
      rw [← hieq]; exact dwalk_start_running hrest
    have hp := cInstr_step_props (Arm64.Program.ofWords cBase cWords.toList) cBase s k hk hpc halive
    have hnotret : isReturn i = false := by
      by_cases hr : isReturn i = true
      · exact absurd ⟨hr, hd⟩ hinner
      · exact Bool.eq_false_iff.mpr hr
    have hk_nr : k ≠ 31 ∧ k ≠ 33 := by
      rw [hieq] at hnotret
      constructor <;> rintro rfl <;> simp [cInstrAt, ci31, ci33, isReturn] at hnotret
    simp only [List.mem_cons] at hev
    rcases hev with rfl | hev'
    · change acc ∈ dataAccesses i s at hacc
      rw [hieq] at hacc
      exact cInstr_dataAccesses_read_store s storeAddr k hk hx0 hfit acc hacc
    · have hda : depthAfter i d = 0 := by rw [hd]; exact depthAfter_flat 0 hnotret (hieq ▸ hp.1)
      have hm' : ((Arm64.Program.ofWords cBase cWords.toList).evalInst i s).mem = s.mem := by
        rw [hieq]; exact hp.2.2.2.1
      have hcl' : (Arm64.Program.ofWords cBase cWords.toList).CodeLoaded
          ((Arm64.Program.ofWords cBase cWords.toList).evalInst i s).mem := by
        rw [hm']; exact hcl
      rcases hp.2.2.2.2 with ⟨hr', _⟩ | ⟨_, k', hk', hpc'⟩
      · rw [hieq, hr'] at hnotret; cases hnotret
      · have hpc'' : ((Arm64.Program.ofWords cBase cWords.toList).evalInst i s).pc = cBase + BitVec.ofNat 64 (4 * k') := by
          rw [hieq]; exact hpc'
        have hx0' : k' ≠ 31 → k' ≠ 33 →
            ((Arm64.Program.ofWords cBase cWords.toList).evalInst i s).readReg64 (.gpr 0#5) = addr storeAddr := by
          rw [hieq]
          exact cInstr_preserves_x0 (Arm64.Program.ofWords cBase cWords.toList) cBase s storeAddr k hk
            hk_nr.1 hk_nr.2 hpc (hx0 hk_nr.1 hk_nr.2) halive k' hk' hpc'
        exact ih k' hk' hda hcl' hpc'' hx0' hfit ev hev' acc hacc

private def CalleeRegsOnlyEq (k : Nat) (s1 s2 : Arm64.State) : Prop :=
  (∀ r ∈ ([1, 2, 3] : List Nat), s1.readReg64 (.gpr (BitVec.ofNat 5 r)) = s2.readReg64 (.gpr (BitVec.ofNat 5 r))) ∧
  (k ≠ 31 → k ≠ 33 → s1.readReg64 (.gpr 0#5) = s2.readReg64 (.gpr 0#5)) ∧
  (k ∈ ([1, 2, 3, 5, 6, 9, 10, 18, 19, 20, 22, 23, 26, 27] : List Nat) →
    s1.readReg64 (.gpr 16#5) = s2.readReg64 (.gpr 16#5)) ∧
  (k ∈ ([2, 3, 19, 20] : List Nat) →
    s1.readReg64 (.gpr 17#5) = s2.readReg64 (.gpr 17#5)) ∧
  (k ∈ ([3, 4, 5, 6, 8, 9, 10, 11, 20, 21, 22, 23, 25, 26, 27, 28] : List Nat) →
    s1.readReg64 (.gpr 4#5) = s2.readReg64 (.gpr 4#5)) ∧
  (k ∈ ([10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List Nat) →
    s1.readReg64 (.gpr 5#5) = s2.readReg64 (.gpr 5#5)) ∧
  (k ∈ ([14, 15, 16, 17, 18, 19, 20] : List Nat) →
    s1.readReg64 (.gpr 6#5) = s2.readReg64 (.gpr 6#5))

private def CalleeRegsEq (k : Nat) (s1 s2 : Arm64.State) : Prop :=
  CalleeRegsOnlyEq k s1 s2 ∧
  (k ∈ ([6, 10, 12, 14, 16, 23, 27, 29] : List Nat) → s1.pstate = s2.pstate)

private theorem calleeRegsEq_entry {s1 s2 : Arm64.State}
    (h0 : s1.readReg64 (.gpr 0#5) = s2.readReg64 (.gpr 0#5))
    (h1 : s1.readReg64 (.gpr 1#5) = s2.readReg64 (.gpr 1#5))
    (h2 : s1.readReg64 (.gpr 2#5) = s2.readReg64 (.gpr 2#5))
    (h3 : s1.readReg64 (.gpr 3#5) = s2.readReg64 (.gpr 3#5)) :
    CalleeRegsEq 0 s1 s2 := by
  refine ⟨⟨fun r hr => ?_, fun _ _ => h0,
    (fun h => absurd h (by decide)), (fun h => absurd h (by decide)), (fun h => absurd h (by decide)),
    (fun h => absurd h (by decide)), (fun h => absurd h (by decide))⟩, (fun h => absurd h (by decide))⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> assumption

private theorem calleeRegsEq_advancePC {k : Nat} {s1 s2 : Arm64.State}
    (hr : CalleeRegsEq k s1 s2) :
    CalleeRegsEq k s1.advancePC s2.advancePC := hr

private theorem calleeRegsOnlyEq_write {k k' : Nat} {s1 s2 : Arm64.State}
    (hr : CalleeRegsOnlyEq k s1 s2) (rd : BitVec 5) (hrd : rd ≠ 31#5) (v : BitVec 64)
    (hk_nr : k ≠ 31 ∧ k ≠ 33)
    (h123 : ¬(rd.toNat ∈ ([1, 2, 3] : List Nat)))
    (hk0 : rd = 0#5 → k' = 31 ∨ k' = 33)
    (hk16 : k' ∈ ([1, 2, 3, 5, 6, 9, 10, 18, 19, 20, 22, 23, 26, 27] : List Nat) →
      rd = 16#5 ∨ k ∈ ([1, 2, 3, 5, 6, 9, 10, 18, 19, 20, 22, 23, 26, 27] : List Nat))
    (hk17 : k' ∈ ([2, 3, 19, 20] : List Nat) → rd = 17#5 ∨ k ∈ ([2, 3, 19, 20] : List Nat))
    (hk4 : k' ∈ ([3, 4, 5, 6, 8, 9, 10, 11, 20, 21, 22, 23, 25, 26, 27, 28] : List Nat) →
      rd = 4#5 ∨ k ∈ ([3, 4, 5, 6, 8, 9, 10, 11, 20, 21, 22, 23, 25, 26, 27, 28] : List Nat))
    (hk5 : k' ∈ ([10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List Nat) →
      rd = 5#5 ∨ k ∈ ([10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List Nat))
    (hk6 : k' ∈ ([14, 15, 16, 17, 18, 19, 20] : List Nat) → rd = 6#5 ∨ k ∈ ([14, 15, 16, 17, 18, 19, 20] : List Nat)) :
    CalleeRegsOnlyEq k' (s1.writeReg64 (.gpr rd) v) (s2.writeReg64 (.gpr rd) v) := by
  have hkeep : ∀ g : BitVec 5, (g ≠ rd → s1.readReg64 (.gpr g) = s2.readReg64 (.gpr g)) →
      (s1.writeReg64 (.gpr rd) v).readReg64 (.gpr g) = (s2.writeReg64 (.gpr rd) v).readReg64 (.gpr g) := by
    intro g hg
    by_cases hgrd : g = rd
    · subst hgrd; rw [writeReg64_readReg64_same _ _ hrd, writeReg64_readReg64_same _ _ hrd]
    · rw [writeReg64_readReg64_diff _ _ _ _ hgrd, writeReg64_readReg64_diff _ _ _ _ hgrd]; exact hg hgrd
  refine ⟨fun r hrm => ?_, fun h31 h33 => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hne : BitVec.ofNat 5 r ≠ rd := by
      intro heq; apply h123
      have := congrArg BitVec.toNat heq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrm
      rcases hrm with rfl | rfl | rfl <;> (rw [BitVec.toNat_ofNat] at this; simp [← this])
    rw [writeReg64_readReg64_diff _ _ _ _ hne, writeReg64_readReg64_diff _ _ _ _ hne]
    exact hr.1 r hrm
  · have hne : 0#5 ≠ rd := by
      intro heq
      rcases hk0 heq.symm with rfl | rfl
      · exact h31 rfl
      · exact h33 rfl
    rw [writeReg64_readReg64_diff _ _ _ _ hne, writeReg64_readReg64_diff _ _ _ _ hne]
    exact hr.2.1 hk_nr.1 hk_nr.2
  · intro h; apply hkeep; intro hne
    rcases hk16 h with rfl | hk'
    · exact absurd rfl hne
    · exact hr.2.2.1 hk'
  · intro h; apply hkeep; intro hne
    rcases hk17 h with rfl | hk'
    · exact absurd rfl hne
    · exact hr.2.2.2.1 hk'
  · intro h; apply hkeep; intro hne
    rcases hk4 h with rfl | hk'
    · exact absurd rfl hne
    · exact hr.2.2.2.2.1 hk'
  · intro h; apply hkeep; intro hne
    rcases hk5 h with rfl | hk'
    · exact absurd rfl hne
    · exact hr.2.2.2.2.2.1 hk'
  · intro h; apply hkeep; intro hne
    rcases hk6 h with rfl | hk'
    · exact absurd rfl hne
    · exact hr.2.2.2.2.2.2 hk'

private theorem calleeRegsOnlyEq_branch {k k' : Nat} {s1 s2 : Arm64.State}
    (hr : CalleeRegsOnlyEq k s1 s2) (hk_nr : k ≠ 31 ∧ k ≠ 33)
    (hk16 : k' ∈ ([1, 2, 3, 5, 6, 9, 10, 18, 19, 20, 22, 23, 26, 27] : List Nat) →
      k ∈ ([1, 2, 3, 5, 6, 9, 10, 18, 19, 20, 22, 23, 26, 27] : List Nat))
    (hk17 : k' ∈ ([2, 3, 19, 20] : List Nat) → k ∈ ([2, 3, 19, 20] : List Nat))
    (hk4 : k' ∈ ([3, 4, 5, 6, 8, 9, 10, 11, 20, 21, 22, 23, 25, 26, 27, 28] : List Nat) →
      k ∈ ([3, 4, 5, 6, 8, 9, 10, 11, 20, 21, 22, 23, 25, 26, 27, 28] : List Nat))
    (hk5 : k' ∈ ([10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List Nat) →
      k ∈ ([10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List Nat))
    (hk6 : k' ∈ ([14, 15, 16, 17, 18, 19, 20] : List Nat) → k ∈ ([14, 15, 16, 17, 18, 19, 20] : List Nat)) :
    CalleeRegsOnlyEq k' s1 s2 :=
  ⟨hr.1, fun _ _ => hr.2.1 hk_nr.1 hk_nr.2,
   fun h => hr.2.2.1 (hk16 h), fun h => hr.2.2.2.1 (hk17 h),
   fun h => hr.2.2.2.2.1 (hk4 h), fun h => hr.2.2.2.2.2.1 (hk5 h),
   fun h => hr.2.2.2.2.2.2 (hk6 h)⟩

private theorem read64_store_off_eq {s1 s2 : Arm64.State} {storeAddr off : Nat}
    (hoff : off + 8 ≤ IsWithinSlotRange.STORE_FIXED)
    (hfit : Fits storeAddr IsWithinSlotRange.STORE_FIXED)
    (hmem_eq : ∀ p, Within storeAddr IsWithinSlotRange.STORE_FIXED p → s1.mem.read8 p = s2.mem.read8 p)
    (hx1 : s1.readReg64 (.gpr 0#5) = addr storeAddr)
    (hx2 : s2.readReg64 (.gpr 0#5) = addr storeAddr) :
    s1.mem.read64 (s1.readReg64 (.gpr 0#5) + BitVec.ofNat 64 off) =
    s2.mem.read64 (s2.readReg64 (.gpr 0#5) + BitVec.ofNat 64 off) := by
  rw [hx1, hx2]
  apply read64_of_read8_eq
  intro j _
  apply hmem_eq
  unfold Within addr
  unfold Fits IsWithinSlotRange.STORE_FIXED IsWithinSlotRange.STORE_CONFIG IsWithinSlotRange.CONFIG_SIZE at hfit
  unfold IsWithinSlotRange.STORE_FIXED IsWithinSlotRange.STORE_CONFIG IsWithinSlotRange.CONFIG_SIZE at hoff ⊢
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem c_same_ldr {cb1 cb2 : BitVec 64} {storeAddr off k : Nat}
    {prog1 prog2 : Arm64.Program} {s1 s2 : Arm64.State}
    (hoff : off + 8 ≤ IsWithinSlotRange.STORE_FIXED)
    (hfit : Fits storeAddr IsWithinSlotRange.STORE_FIXED)
    (hmem_eq : ∀ p, Within storeAddr IsWithinSlotRange.STORE_FIXED p → s1.mem.read8 p = s2.mem.read8 p)
    (hx0 : s1.readReg64 (.gpr 0#5) = addr storeAddr)
    (hregs : CalleeRegsEq k s1 s2)
    (hk_nr : k ≠ 31 ∧ k ≠ 33)
    (hk17 : k + 1 ∈ ([2, 3, 19, 20] : List Nat) → k ∈ ([2, 3, 19, 20] : List Nat))
    (hk4 : k + 1 ∈ ([3, 4, 5, 6, 8, 9, 10, 11, 20, 21, 22, 23, 25, 26, 27, 28] : List Nat) →
      k ∈ ([3, 4, 5, 6, 8, 9, 10, 11, 20, 21, 22, 23, 25, 26, 27, 28] : List Nat))
    (hk5 : k + 1 ∈ ([10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List Nat) →
      k ∈ ([10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List Nat))
    (hk6 : k + 1 ∈ ([14, 15, 16, 17, 18, 19, 20] : List Nat) → k ∈ ([14, 15, 16, 17, 18, 19, 20] : List Nat))
    (hkps : k + 1 ∈ ([6, 10, 12, 14, 16, 23, 27, 29] : List Nat) → k ∈ ([6, 10, 12, 14, 16, 23, 27, 29] : List Nat))
    (hpc1 : s1.pc = cb1 + BitVec.ofNat 64 (4 * k))
    (hpc2 : s2.pc = cb2 + BitVec.ofNat 64 (4 * k))
    (ha1 : (prog1.evalInst (.ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 0#5) (BitVec.ofNat 64 off))) s1).status = .Running)
    (ha2 : (prog2.evalInst (.ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 0#5) (BitVec.ofNat 64 off))) s2).status = .Running) :
    let i := .ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 0#5) (BitVec.ofNat 64 off))
    let s1' := prog1.evalInst i s1
    let s2' := prog2.evalInst i s2
    dataAccesses i s1 = dataAccesses i s2 ∧
    s1'.pc = cb1 + BitVec.ofNat 64 (4 * (k + 1)) ∧
    s2'.pc = cb2 + BitVec.ofNat 64 (4 * (k + 1)) ∧
    CalleeRegsEq (k + 1) s1' s2' ∧
    s1'.readReg64 (.gpr 0#5) = addr storeAddr ∧
    (∀ p, Within storeAddr IsWithinSlotRange.STORE_FIXED p → s1'.mem.read8 p = s2'.mem.read8 p) := by
  have hx0_2 : s2.readReg64 (.gpr 0#5) = addr storeAddr := by rw [← hx0]; exact (hregs.1.2.1 hk_nr.1 hk_nr.2).symm
  have hc1 : Arm64.checkAddrSPAligned s1 (.Offset (.gpr 0#5) (BitVec.ofNat 64 off)) = true := rfl
  have hc2 : Arm64.checkAddrSPAligned s2 (.Offset (.gpr 0#5) (BitVec.ofNat 64 off)) = true := rfl
  have hev1 : Arm64.evalAddrMode s1 (.Offset (.gpr 0#5) (BitVec.ofNat 64 off)) =
      (s1.readReg64 (.gpr 0#5) + BitVec.ofNat 64 off, none) := rfl
  have hev2 : Arm64.evalAddrMode s2 (.Offset (.gpr 0#5) (BitVec.ofNat 64 off)) =
      (s2.readReg64 (.gpr 0#5) + BitVec.ofNat 64 off, none) := rfl
  by_cases hcr1 : s1.mem.canRead (s1.readReg64 (.gpr 0#5) + BitVec.ofNat 64 off) 8 = true
  · by_cases hcr2 : s2.mem.canRead (s2.readReg64 (.gpr 0#5) + BitVec.ofNat 64 off) 8 = true
    · have hreq := read64_store_off_eq hoff hfit hmem_eq hx0 hx0_2
      refine ⟨by simp [dataAccesses, Arm64.evalAddrMode, hx0, hx0_2], ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execLdr, hc1,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte, hev1, Arm64.MemWidth.bytes, hcr1,
          Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.writeReg64]
        rw [hpc1, pc_step4]
      · simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execLdr, hc2,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte, hev2, Arm64.MemWidth.bytes, hcr2,
          Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.writeReg64]
        rw [hpc2, pc_step4]
      · simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execLdr, hc1, hc2,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte, hev1, hev2, Arm64.MemWidth.bytes, hcr1, hcr2,
          Arm64.Memory.readSized, Arm64.State.writeReg, Arm64.State.advancePC]
        rw [hreq]
        refine ⟨calleeRegsOnlyEq_write hregs.1 16#5 (by decide) _ hk_nr (by decide)
          (fun h => by cases h) (fun _ => Or.inl rfl)
          (fun h => Or.inr (hk17 h)) (fun h => Or.inr (hk4 h)) (fun h => Or.inr (hk5 h)) (fun h => Or.inr (hk6 h)),
          fun h => hregs.2 (hkps h)⟩
      · simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execLdr, hc1,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte, hev1, Arm64.MemWidth.bytes, hcr1,
          Arm64.State.writeReg, Arm64.State.advancePC]
        exact (writeReg64_readReg64_diff _ 16#5 0#5 _ (by decide)).trans hx0
      · intro p hp
        simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execLdr, hc1, hc2,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte, hev1, hev2, Arm64.MemWidth.bytes, hcr1, hcr2,
          Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.writeReg64]
        exact hmem_eq p hp
    · exfalso; simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execLdr, hc2, hev2, hcr2, Arm64.State.setStatus] at ha2
  · exfalso; simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execLdr, hc1, hev1, hcr1, Arm64.State.setStatus] at ha1

private theorem c_same_dp3 {cb1 cb2 : BitVec 64} {storeAddr k : Nat}
    {prog1 prog2 : Arm64.Program} {s1 s2 : Arm64.State}
    (op : DataProc3Op) (rd rn rm : BitVec 5) (hrd0 : rd ≠ 0#5) (hrd31 : rd ≠ 31#5)
    (h123 : ¬(rd.toNat ∈ ([1, 2, 3] : List Nat)))
    (hmem_eq : ∀ p, Within storeAddr IsWithinSlotRange.STORE_FIXED p → s1.mem.read8 p = s2.mem.read8 p)
    (hx0 : s1.readReg64 (.gpr 0#5) = addr storeAddr)
    (hregs : CalleeRegsEq k s1 s2)
    (hk_nr : k ≠ 31 ∧ k ≠ 33)
    (h1n : s1.readReg64 (.gpr rn) = s2.readReg64 (.gpr rn))
    (h1m : s1.readReg64 (.gpr rm) = s2.readReg64 (.gpr rm))
    (hk16 : k + 1 ∈ ([1, 2, 3, 5, 6, 9, 10, 18, 19, 20, 22, 23, 26, 27] : List Nat) →
      rd = 16#5 ∨ k ∈ ([1, 2, 3, 5, 6, 9, 10, 18, 19, 20, 22, 23, 26, 27] : List Nat))
    (hk17 : k + 1 ∈ ([2, 3, 19, 20] : List Nat) → rd = 17#5 ∨ k ∈ ([2, 3, 19, 20] : List Nat))
    (hk4 : k + 1 ∈ ([3, 4, 5, 6, 8, 9, 10, 11, 20, 21, 22, 23, 25, 26, 27, 28] : List Nat) →
      rd = 4#5 ∨ k ∈ ([3, 4, 5, 6, 8, 9, 10, 11, 20, 21, 22, 23, 25, 26, 27, 28] : List Nat))
    (hk5 : k + 1 ∈ ([10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List Nat) →
      rd = 5#5 ∨ k ∈ ([10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List Nat))
    (hk6 : k + 1 ∈ ([14, 15, 16, 17, 18, 19, 20] : List Nat) → rd = 6#5 ∨ k ∈ ([14, 15, 16, 17, 18, 19, 20] : List Nat))
    (hkps : k + 1 ∈ ([6, 10, 12, 14, 16, 23, 27, 29] : List Nat) → k ∈ ([6, 10, 12, 14, 16, 23, 27, 29] : List Nat))
    (hpc1 : s1.pc = cb1 + BitVec.ofNat 64 (4 * k))
    (hpc2 : s2.pc = cb2 + BitVec.ofNat 64 (4 * k)) :
    let i := .dataProc3 .W64 op (.gpr rd) (.gpr rn) (.gpr rm) .xzr
    let s1' := prog1.evalInst i s1
    let s2' := prog2.evalInst i s2
    dataAccesses i s1 = dataAccesses i s2 ∧
    s1'.pc = cb1 + BitVec.ofNat 64 (4 * (k + 1)) ∧
    s2'.pc = cb2 + BitVec.ofNat 64 (4 * (k + 1)) ∧
    CalleeRegsEq (k + 1) s1' s2' ∧
    s1'.readReg64 (.gpr 0#5) = addr storeAddr ∧
    (∀ p, Within storeAddr IsWithinSlotRange.STORE_FIXED p → s1'.mem.read8 p = s2'.mem.read8 p) := by
  have h1n32 : s1.readReg32 (.gpr rn) = s2.readReg32 (.gpr rn) := by
    change (s1.readReg64 (.gpr rn)).truncate 32 = (s2.readReg64 (.gpr rn)).truncate 32
    rw [h1n]
  have h1m32 : s1.readReg32 (.gpr rm) = s2.readReg32 (.gpr rm) := by
    change (s1.readReg64 (.gpr rm)).truncate 32 = (s2.readReg64 (.gpr rm)).truncate 32
    rw [h1m]
  have hxzn : s1.readReg64 .xzr = s2.readReg64 .xzr := rfl
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execDataProc3,
      Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.writeReg64]
    rw [hpc1, pc_step4]
  · simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execDataProc3,
      Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.writeReg64]
    rw [hpc2, pc_step4]
  · simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execDataProc3,
      Arm64.State.writeReg, Arm64.State.advancePC, h1n, h1m, h1n32, h1m32, hxzn]
    refine ⟨calleeRegsOnlyEq_write hregs.1 rd hrd31 _ hk_nr h123 (fun h => absurd h hrd0) hk16 hk17 hk4 hk5 hk6,
      fun h => hregs.2 (hkps h)⟩
  · simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execDataProc3,
      Arm64.State.writeReg, Arm64.State.advancePC]
    exact (writeReg64_readReg64_diff _ rd 0#5 _ hrd0.symm).trans hx0
  · intro p hp; exact hmem_eq p hp

private theorem c_same_adds_gpr {cb1 cb2 : BitVec 64} {storeAddr k : Nat}
    {prog1 prog2 : Arm64.Program} {s1 s2 : Arm64.State}
    (rd rn rm : BitVec 5) (hrd0 : rd ≠ 0#5) (hrd31 : rd ≠ 31#5)
    (h123 : ¬(rd.toNat ∈ ([1, 2, 3] : List Nat)))
    (hmem_eq : ∀ p, Within storeAddr IsWithinSlotRange.STORE_FIXED p → s1.mem.read8 p = s2.mem.read8 p)
    (hx0 : s1.readReg64 (.gpr 0#5) = addr storeAddr)
    (hregs : CalleeRegsEq k s1 s2)
    (hk_nr : k ≠ 31 ∧ k ≠ 33)
    (h1n : s1.readReg .W64 (.gpr rn) = s2.readReg .W64 (.gpr rn))
    (h1m : s1.readReg .W64 (.gpr rm) = s2.readReg .W64 (.gpr rm))
    (hk16 : k + 1 ∈ ([1, 2, 3, 5, 6, 9, 10, 18, 19, 20, 22, 23, 26, 27] : List Nat) →
      rd = 16#5 ∨ k ∈ ([1, 2, 3, 5, 6, 9, 10, 18, 19, 20, 22, 23, 26, 27] : List Nat))
    (hk17 : k + 1 ∈ ([2, 3, 19, 20] : List Nat) → rd = 17#5 ∨ k ∈ ([2, 3, 19, 20] : List Nat))
    (hk4 : k + 1 ∈ ([3, 4, 5, 6, 8, 9, 10, 11, 20, 21, 22, 23, 25, 26, 27, 28] : List Nat) →
      rd = 4#5 ∨ k ∈ ([3, 4, 5, 6, 8, 9, 10, 11, 20, 21, 22, 23, 25, 26, 27, 28] : List Nat))
    (hk5 : k + 1 ∈ ([10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List Nat) →
      rd = 5#5 ∨ k ∈ ([10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List Nat))
    (hk6 : k + 1 ∈ ([14, 15, 16, 17, 18, 19, 20] : List Nat) → rd = 6#5 ∨ k ∈ ([14, 15, 16, 17, 18, 19, 20] : List Nat))
    (hpc1 : s1.pc = cb1 + BitVec.ofNat 64 (4 * k))
    (hpc2 : s2.pc = cb2 + BitVec.ofNat 64 (4 * k)) :
    let i := .addSubShift .W64 .ADDS (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0
    let s1' := prog1.evalInst i s1
    let s2' := prog2.evalInst i s2
    dataAccesses i s1 = dataAccesses i s2 ∧
    s1'.pc = cb1 + BitVec.ofNat 64 (4 * (k + 1)) ∧
    s2'.pc = cb2 + BitVec.ofNat 64 (4 * (k + 1)) ∧
    CalleeRegsEq (k + 1) s1' s2' ∧
    s1'.readReg64 (.gpr 0#5) = addr storeAddr ∧
    (∀ p, Within storeAddr IsWithinSlotRange.STORE_FIXED p → s1'.mem.read8 p = s2'.mem.read8 p) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execAddSubShift,
      Arm64.State.writeReg, Arm64.State.advancePC]
    cases (Arm64.evalAddSub .W64 .ADDS (s1.readReg .W64 (.gpr rn)) (Arm64.shiftVal .W64 (s1.readReg .W64 (.gpr rm)) .LSL 0) none).2 <;>
      (simp only [Arm64.State.setPState, Arm64.State.writeReg64]; rw [hpc1, pc_step4])
  · simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execAddSubShift,
      Arm64.State.writeReg, Arm64.State.advancePC]
    cases (Arm64.evalAddSub .W64 .ADDS (s2.readReg .W64 (.gpr rn)) (Arm64.shiftVal .W64 (s2.readReg .W64 (.gpr rm)) .LSL 0) none).2 <;>
      (simp only [Arm64.State.setPState, Arm64.State.writeReg64]; rw [hpc2, pc_step4])
  · simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execAddSubShift, Arm64.evalAddSub,
      Arm64.State.writeReg, Arm64.State.advancePC, h1n, h1m]
    refine ⟨calleeRegsOnlyEq_write hregs.1 rd hrd31 _ hk_nr h123 (fun h => absurd h hrd0) hk16 hk17 hk4 hk5 hk6,
      fun _ => rfl⟩
  · simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execAddSubShift,
      Arm64.State.writeReg, Arm64.State.advancePC]
    cases (Arm64.evalAddSub .W64 .ADDS (s1.readReg .W64 (.gpr rn)) (Arm64.shiftVal .W64 (s1.readReg .W64 (.gpr rm)) .LSL 0) none).2 <;>
      (simp only [Arm64.State.setPState]; exact (writeReg64_readReg64_diff _ rd 0#5 _ hrd0.symm).trans hx0)
  · intro p hp; exact hmem_eq p hp

private theorem c_same_subs_xzr {cb1 cb2 : BitVec 64} {storeAddr k : Nat}
    {prog1 prog2 : Arm64.Program} {s1 s2 : Arm64.State}
    (rn rm : BitVec 5)
    (hmem_eq : ∀ p, Within storeAddr IsWithinSlotRange.STORE_FIXED p → s1.mem.read8 p = s2.mem.read8 p)
    (hx0 : s1.readReg64 (.gpr 0#5) = addr storeAddr)
    (hregs : CalleeRegsEq k s1 s2)
    (hk_nr : k ≠ 31 ∧ k ≠ 33)
    (h1n : s1.readReg .W64 (.gpr rn) = s2.readReg .W64 (.gpr rn))
    (h1m : s1.readReg .W64 (.gpr rm) = s2.readReg .W64 (.gpr rm))
    (hk16 : k + 1 ∈ ([1, 2, 3, 5, 6, 9, 10, 18, 19, 20, 22, 23, 26, 27] : List Nat) →
      k ∈ ([1, 2, 3, 5, 6, 9, 10, 18, 19, 20, 22, 23, 26, 27] : List Nat))
    (hk17 : k + 1 ∈ ([2, 3, 19, 20] : List Nat) → k ∈ ([2, 3, 19, 20] : List Nat))
    (hk4 : k + 1 ∈ ([3, 4, 5, 6, 8, 9, 10, 11, 20, 21, 22, 23, 25, 26, 27, 28] : List Nat) →
      k ∈ ([3, 4, 5, 6, 8, 9, 10, 11, 20, 21, 22, 23, 25, 26, 27, 28] : List Nat))
    (hk5 : k + 1 ∈ ([10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List Nat) →
      k ∈ ([10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List Nat))
    (hk6 : k + 1 ∈ ([14, 15, 16, 17, 18, 19, 20] : List Nat) → k ∈ ([14, 15, 16, 17, 18, 19, 20] : List Nat))
    (hpc1 : s1.pc = cb1 + BitVec.ofNat 64 (4 * k))
    (hpc2 : s2.pc = cb2 + BitVec.ofNat 64 (4 * k)) :
    let i := .addSubShift .W64 .SUBS .xzr (.gpr rn) (.gpr rm) .LSL 0
    let s1' := prog1.evalInst i s1
    let s2' := prog2.evalInst i s2
    dataAccesses i s1 = dataAccesses i s2 ∧
    s1'.pc = cb1 + BitVec.ofNat 64 (4 * (k + 1)) ∧
    s2'.pc = cb2 + BitVec.ofNat 64 (4 * (k + 1)) ∧
    CalleeRegsEq (k + 1) s1' s2' ∧
    s1'.readReg64 (.gpr 0#5) = addr storeAddr ∧
    (∀ p, Within storeAddr IsWithinSlotRange.STORE_FIXED p → s1'.mem.read8 p = s2'.mem.read8 p) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execAddSubShift,
      Arm64.State.writeReg, Arm64.State.advancePC]
    cases (Arm64.evalAddSub .W64 .SUBS (s1.readReg .W64 (.gpr rn)) (Arm64.shiftVal .W64 (s1.readReg .W64 (.gpr rm)) .LSL 0) none).2 <;>
      (simp only [Arm64.State.setPState, Arm64.State.writeReg64]; rw [hpc1, pc_step4])
  · simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execAddSubShift,
      Arm64.State.writeReg, Arm64.State.advancePC]
    cases (Arm64.evalAddSub .W64 .SUBS (s2.readReg .W64 (.gpr rn)) (Arm64.shiftVal .W64 (s2.readReg .W64 (.gpr rm)) .LSL 0) none).2 <;>
      (simp only [Arm64.State.setPState, Arm64.State.writeReg64]; rw [hpc2, pc_step4])
  · simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execAddSubShift, Arm64.evalAddSub,
      Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.writeReg64, Arm64.State.setPState, h1n, h1m]
    exact ⟨calleeRegsOnlyEq_branch hregs.1 hk_nr hk16 hk17 hk4 hk5 hk6, fun _ => rfl⟩
  · simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execAddSubShift,
      Arm64.State.writeReg, Arm64.State.advancePC]
    cases (Arm64.evalAddSub .W64 .SUBS (s1.readReg .W64 (.gpr rn)) (Arm64.shiftVal .W64 (s1.readReg .W64 (.gpr rm)) .LSL 0) none).2 with
    | none => exact hx0
    | some _ => exact hx0
  · intro p hp; exact hmem_eq p hp

private theorem c_same_adds_imm1 {cb1 cb2 : BitVec 64} {storeAddr k : Nat}
    {prog1 prog2 : Arm64.Program} {s1 s2 : Arm64.State}
    (hmem_eq : ∀ p, Within storeAddr IsWithinSlotRange.STORE_FIXED p → s1.mem.read8 p = s2.mem.read8 p)
    (hx0 : s1.readReg64 (.gpr 0#5) = addr storeAddr)
    (hregs : CalleeRegsEq k s1 s2)
    (hk_nr : k ≠ 31 ∧ k ≠ 33)
    (h16 : s1.readReg .W64 (.gpr 6#5) = s2.readReg .W64 (.gpr 6#5))
    (hk16 : k + 1 ∈ ([1, 2, 3, 5, 6, 9, 10, 18, 19, 20, 22, 23, 26, 27] : List Nat) →
      k ∈ ([1, 2, 3, 5, 6, 9, 10, 18, 19, 20, 22, 23, 26, 27] : List Nat))
    (hk17 : k + 1 ∈ ([2, 3, 19, 20] : List Nat) → k ∈ ([2, 3, 19, 20] : List Nat))
    (hk4 : k + 1 ∈ ([3, 4, 5, 6, 8, 9, 10, 11, 20, 21, 22, 23, 25, 26, 27, 28] : List Nat) →
      k ∈ ([3, 4, 5, 6, 8, 9, 10, 11, 20, 21, 22, 23, 25, 26, 27, 28] : List Nat))
    (hk5 : k + 1 ∈ ([10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List Nat) →
      k ∈ ([10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List Nat))
    (hpc1 : s1.pc = cb1 + BitVec.ofNat 64 (4 * k))
    (hpc2 : s2.pc = cb2 + BitVec.ofNat 64 (4 * k)) :
    let i := .addSubImm .W64 .ADDS (.gpr 6#5) (.gpr 6#5) 1#12 false
    let s1' := prog1.evalInst i s1
    let s2' := prog2.evalInst i s2
    dataAccesses i s1 = dataAccesses i s2 ∧
    s1'.pc = cb1 + BitVec.ofNat 64 (4 * (k + 1)) ∧
    s2'.pc = cb2 + BitVec.ofNat 64 (4 * (k + 1)) ∧
    CalleeRegsEq (k + 1) s1' s2' ∧
    s1'.readReg64 (.gpr 0#5) = addr storeAddr ∧
    (∀ p, Within storeAddr IsWithinSlotRange.STORE_FIXED p → s1'.mem.read8 p = s2'.mem.read8 p) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execAddSubImm,
      Bool.false_eq_true, ↓reduceIte, Arm64.State.writeReg, Arm64.State.advancePC]
    cases (Arm64.evalAddSub .W64 .ADDS (s1.readReg .W64 (.gpr 6#5)) (BitVec.zeroExtend 64 1#12)).2 <;>
      (simp only [Arm64.State.setPState, Arm64.State.writeReg64]; rw [hpc1, pc_step4])
  · simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execAddSubImm,
      Bool.false_eq_true, ↓reduceIte, Arm64.State.writeReg, Arm64.State.advancePC]
    cases (Arm64.evalAddSub .W64 .ADDS (s2.readReg .W64 (.gpr 6#5)) (BitVec.zeroExtend 64 1#12)).2 <;>
      (simp only [Arm64.State.setPState, Arm64.State.writeReg64]; rw [hpc2, pc_step4])
  · simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
      Arm64.State.writeReg, Arm64.State.advancePC, h16]
    refine ⟨calleeRegsOnlyEq_write hregs.1 6#5 (by decide) _ hk_nr (by decide)
      (fun h => by cases h) (fun h => Or.inr (hk16 h)) (fun h => Or.inr (hk17 h))
      (fun h => Or.inr (hk4 h)) (fun h => Or.inr (hk5 h)) (fun _ => Or.inl rfl), fun _ => rfl⟩
  · simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
      Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.setPState]
    exact (writeReg64_readReg64_diff _ 6#5 0#5 _ (by decide)).trans hx0
  · intro p hp; exact hmem_eq p hp

private theorem c_same_mw {cb1 cb2 : BitVec 64} {storeAddr k : Nat}
    {prog1 prog2 : Arm64.Program} {s1 s2 : Arm64.State}
    (op : MoveWideOp) (hop : op = .MOVZ ∨ op = .MOVN) (rd : BitVec 5) (imm : BitVec 16) (hrd31 : rd ≠ 31#5)
    (h123 : ¬(rd.toNat ∈ ([1, 2, 3] : List Nat)))
    (hmem_eq : ∀ p, Within storeAddr IsWithinSlotRange.STORE_FIXED p → s1.mem.read8 p = s2.mem.read8 p)
    (hx0 : s1.readReg64 (.gpr 0#5) = addr storeAddr)
    (hregs : CalleeRegsEq k s1 s2)
    (hk_nr : k ≠ 31 ∧ k ≠ 33)
    (hk0 : rd = 0#5 → k + 1 = 31 ∨ k + 1 = 33)
    (hk16 : k + 1 ∈ ([1, 2, 3, 5, 6, 9, 10, 18, 19, 20, 22, 23, 26, 27] : List Nat) →
      rd = 16#5 ∨ k ∈ ([1, 2, 3, 5, 6, 9, 10, 18, 19, 20, 22, 23, 26, 27] : List Nat))
    (hk17 : k + 1 ∈ ([2, 3, 19, 20] : List Nat) → rd = 17#5 ∨ k ∈ ([2, 3, 19, 20] : List Nat))
    (hk4 : k + 1 ∈ ([3, 4, 5, 6, 8, 9, 10, 11, 20, 21, 22, 23, 25, 26, 27, 28] : List Nat) →
      rd = 4#5 ∨ k ∈ ([3, 4, 5, 6, 8, 9, 10, 11, 20, 21, 22, 23, 25, 26, 27, 28] : List Nat))
    (hk5 : k + 1 ∈ ([10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List Nat) →
      rd = 5#5 ∨ k ∈ ([10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List Nat))
    (hk6 : k + 1 ∈ ([14, 15, 16, 17, 18, 19, 20] : List Nat) → rd = 6#5 ∨ k ∈ ([14, 15, 16, 17, 18, 19, 20] : List Nat))
    (hkps : k + 1 ∈ ([6, 10, 12, 14, 16, 23, 27, 29] : List Nat) → k ∈ ([6, 10, 12, 14, 16, 23, 27, 29] : List Nat))
    (hpc1 : s1.pc = cb1 + BitVec.ofNat 64 (4 * k))
    (hpc2 : s2.pc = cb2 + BitVec.ofNat 64 (4 * k)) :
    let i := .moveWide .W64 op (.gpr rd) imm 0
    let s1' := prog1.evalInst i s1
    let s2' := prog2.evalInst i s2
    dataAccesses i s1 = dataAccesses i s2 ∧
    s1'.pc = cb1 + BitVec.ofNat 64 (4 * (k + 1)) ∧
    s2'.pc = cb2 + BitVec.ofNat 64 (4 * (k + 1)) ∧
    CalleeRegsEq (k + 1) s1' s2' ∧
    (rd ≠ 0#5 → s1'.readReg64 (.gpr 0#5) = addr storeAddr) ∧
    (∀ p, Within storeAddr IsWithinSlotRange.STORE_FIXED p → s1'.mem.read8 p = s2'.mem.read8 p) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execMoveWide,
      Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.writeReg64]
    rw [hpc1, pc_step4]
  · simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execMoveWide,
      Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.writeReg64]
    rw [hpc2, pc_step4]
  · rcases hop with rfl | rfl <;>
    · simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execMoveWide,
        Arm64.State.writeReg, Arm64.State.advancePC]
      refine ⟨calleeRegsOnlyEq_write hregs.1 rd hrd31 _ hk_nr h123 hk0 hk16 hk17 hk4 hk5 hk6,
        fun h => hregs.2 (hkps h)⟩
  · intro hne
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execMoveWide,
      Arm64.State.writeReg, Arm64.State.advancePC]
    exact (writeReg64_readReg64_diff _ rd 0#5 _ hne.symm).trans hx0
  · intro p hp; exact hmem_eq p hp

private theorem c_same_csinv {cb1 cb2 : BitVec 64} {storeAddr k : Nat}
    {prog1 prog2 : Arm64.Program} {s1 s2 : Arm64.State}
    (rd rn : BitVec 5) (hrd0 : rd ≠ 0#5) (hrd31 : rd ≠ 31#5)
    (h123 : ¬(rd.toNat ∈ ([1, 2, 3] : List Nat)))
    (hmem_eq : ∀ p, Within storeAddr IsWithinSlotRange.STORE_FIXED p → s1.mem.read8 p = s2.mem.read8 p)
    (hx0 : s1.readReg64 (.gpr 0#5) = addr storeAddr)
    (hregs : CalleeRegsEq k s1 s2)
    (hk_nr : k ≠ 31 ∧ k ≠ 33)
    (hps : s1.pstate = s2.pstate)
    (h1n : s1.readReg .W64 (.gpr rn) = s2.readReg .W64 (.gpr rn))
    (hk16 : k + 1 ∈ ([1, 2, 3, 5, 6, 9, 10, 18, 19, 20, 22, 23, 26, 27] : List Nat) →
      rd = 16#5 ∨ k ∈ ([1, 2, 3, 5, 6, 9, 10, 18, 19, 20, 22, 23, 26, 27] : List Nat))
    (hk17 : k + 1 ∈ ([2, 3, 19, 20] : List Nat) → rd = 17#5 ∨ k ∈ ([2, 3, 19, 20] : List Nat))
    (hk4 : k + 1 ∈ ([3, 4, 5, 6, 8, 9, 10, 11, 20, 21, 22, 23, 25, 26, 27, 28] : List Nat) →
      rd = 4#5 ∨ k ∈ ([3, 4, 5, 6, 8, 9, 10, 11, 20, 21, 22, 23, 25, 26, 27, 28] : List Nat))
    (hk5 : k + 1 ∈ ([10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List Nat) →
      rd = 5#5 ∨ k ∈ ([10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List Nat))
    (hk6 : k + 1 ∈ ([14, 15, 16, 17, 18, 19, 20] : List Nat) → rd = 6#5 ∨ k ∈ ([14, 15, 16, 17, 18, 19, 20] : List Nat))
    (hkps : k + 1 ∈ ([6, 10, 12, 14, 16, 23, 27, 29] : List Nat) → k ∈ ([6, 10, 12, 14, 16, 23, 27, 29] : List Nat))
    (hpc1 : s1.pc = cb1 + BitVec.ofNat 64 (4 * k))
    (hpc2 : s2.pc = cb2 + BitVec.ofNat 64 (4 * k)) :
    let i := .condSelect .W64 .CSINV (.gpr rd) (.gpr rn) .xzr .CC
    let s1' := prog1.evalInst i s1
    let s2' := prog2.evalInst i s2
    dataAccesses i s1 = dataAccesses i s2 ∧
    s1'.pc = cb1 + BitVec.ofNat 64 (4 * (k + 1)) ∧
    s2'.pc = cb2 + BitVec.ofNat 64 (4 * (k + 1)) ∧
    CalleeRegsEq (k + 1) s1' s2' ∧
    s1'.readReg64 (.gpr 0#5) = addr storeAddr ∧
    (∀ p, Within storeAddr IsWithinSlotRange.STORE_FIXED p → s1'.mem.read8 p = s2'.mem.read8 p) := by
  have hxzr : s1.readReg .W64 .xzr = s2.readReg .W64 .xzr := rfl
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execCondSelect,
      Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.writeReg64]
    rw [hpc1, pc_step4]
  · simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execCondSelect,
      Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.writeReg64]
    rw [hpc2, pc_step4]
  · simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execCondSelect,
      Arm64.State.writeReg, Arm64.State.advancePC, hps, h1n, hxzr]
    refine ⟨calleeRegsOnlyEq_write hregs.1 rd hrd31 _ hk_nr h123 (fun h => absurd h hrd0) hk16 hk17 hk4 hk5 hk6,
      fun h => hregs.2 (hkps h)⟩
  · simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execCondSelect,
      Arm64.State.writeReg, Arm64.State.advancePC]
    exact (writeReg64_readReg64_diff _ rd 0#5 _ hrd0.symm).trans hx0
  · intro p hp; exact hmem_eq p hp

private theorem c_same_cbnz {cb1 cb2 : BitVec 64} {storeAddr k kBr : Nat}
    {prog1 prog2 : Arm64.Program} {s1 s2 : Arm64.State}
    (hbr : 4 * k + 16 = 4 * kBr) (hkBr : kBr < 34) (hk1 : k + 1 < 34)
    (hmem_eq : ∀ p, Within storeAddr IsWithinSlotRange.STORE_FIXED p → s1.mem.read8 p = s2.mem.read8 p)
    (hx0 : s1.readReg64 (.gpr 0#5) = addr storeAddr)
    (hregs : CalleeRegsEq k s1 s2) (hk_nr : k ≠ 31 ∧ k ≠ 33)
    (hx17 : s1.readReg .W64 (.gpr 17#5) = s2.readReg .W64 (.gpr 17#5))
    (hbr16 : kBr ∈ ([1, 2, 3, 5, 6, 9, 10, 18, 19, 20, 22, 23, 26, 27] : List Nat) →
      k ∈ ([1, 2, 3, 5, 6, 9, 10, 18, 19, 20, 22, 23, 26, 27] : List Nat))
    (hbr17 : kBr ∈ ([2, 3, 19, 20] : List Nat) → k ∈ ([2, 3, 19, 20] : List Nat))
    (hbr4 : kBr ∈ ([3, 4, 5, 6, 8, 9, 10, 11, 20, 21, 22, 23, 25, 26, 27, 28] : List Nat) →
      k ∈ ([3, 4, 5, 6, 8, 9, 10, 11, 20, 21, 22, 23, 25, 26, 27, 28] : List Nat))
    (hbr5 : kBr ∈ ([10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List Nat) →
      k ∈ ([10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List Nat))
    (hbr6 : kBr ∈ ([14, 15, 16, 17, 18, 19, 20] : List Nat) → k ∈ ([14, 15, 16, 17, 18, 19, 20] : List Nat))
    (hbrps : kBr ∈ ([6, 10, 12, 14, 16, 23, 27, 29] : List Nat) → k ∈ ([6, 10, 12, 14, 16, 23, 27, 29] : List Nat))
    (hf16 : k + 1 ∈ ([1, 2, 3, 5, 6, 9, 10, 18, 19, 20, 22, 23, 26, 27] : List Nat) →
      k ∈ ([1, 2, 3, 5, 6, 9, 10, 18, 19, 20, 22, 23, 26, 27] : List Nat))
    (hf17 : k + 1 ∈ ([2, 3, 19, 20] : List Nat) → k ∈ ([2, 3, 19, 20] : List Nat))
    (hf4 : k + 1 ∈ ([3, 4, 5, 6, 8, 9, 10, 11, 20, 21, 22, 23, 25, 26, 27, 28] : List Nat) →
      k ∈ ([3, 4, 5, 6, 8, 9, 10, 11, 20, 21, 22, 23, 25, 26, 27, 28] : List Nat))
    (hf5 : k + 1 ∈ ([10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List Nat) →
      k ∈ ([10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List Nat))
    (hf6 : k + 1 ∈ ([14, 15, 16, 17, 18, 19, 20] : List Nat) → k ∈ ([14, 15, 16, 17, 18, 19, 20] : List Nat))
    (hfps : k + 1 ∈ ([6, 10, 12, 14, 16, 23, 27, 29] : List Nat) → k ∈ ([6, 10, 12, 14, 16, 23, 27, 29] : List Nat))
    (hpc1 : s1.pc = cb1 + BitVec.ofNat 64 (4 * k))
    (hpc2 : s2.pc = cb2 + BitVec.ofNat 64 (4 * k)) :
    let i := .cbz .W64 true (.gpr 17#5) 16#64
    let s1' := prog1.evalInst i s1
    let s2' := prog2.evalInst i s2
    dataAccesses i s1 = dataAccesses i s2 ∧
    ∃ k' < 34, s1'.pc = cb1 + BitVec.ofNat 64 (4 * k') ∧
               s2'.pc = cb2 + BitVec.ofNat 64 (4 * k') ∧
               CalleeRegsEq k' s1' s2' ∧
               s1'.readReg64 (.gpr 0#5) = addr storeAddr ∧
               (∀ p, Within storeAddr IsWithinSlotRange.STORE_FIXED p → s1'.mem.read8 p = s2'.mem.read8 p) := by
  refine ⟨rfl, ?_⟩
  by_cases hc : ((s1.readReg .W64 (.gpr 17#5) == 0#64) != true) = true
  · have hc2 : ((s2.readReg .W64 (.gpr 17#5) == 0#64) != true) = true := by rwa [← hx17]
    refine ⟨kBr, hkBr, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, hc, ↓reduceIte, Arm64.State.setPC]
      rw [hpc1, BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add, hbr]
    · simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, hc2, ↓reduceIte, Arm64.State.setPC]
      rw [hpc2, BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add, hbr]
    · simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, hc, hc2, ↓reduceIte]
      exact ⟨calleeRegsOnlyEq_branch hregs.1 hk_nr hbr16 hbr17 hbr4 hbr5 hbr6, fun h => hregs.2 (hbrps h)⟩
    · simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, hc, ↓reduceIte]; exact hx0
    · intro p hp; simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, hc, hc2, ↓reduceIte]; exact hmem_eq p hp
  · have hc2 : ((s2.readReg .W64 (.gpr 17#5) == 0#64) != true) = false := by
      have : ((s2.readReg .W64 (.gpr 17#5) == 0#64) != true) ≠ true := by rwa [← hx17]
      exact Bool.eq_false_iff.mpr this
    refine ⟨k + 1, hk1, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, hc, Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC]
      rw [hpc1, pc_step4]
    · simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, hc2, Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC]
      rw [hpc2, pc_step4]
    · simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, hc, hc2, Bool.false_eq_true, ↓reduceIte]
      exact ⟨calleeRegsOnlyEq_branch hregs.1 hk_nr hf16 hf17 hf4 hf5 hf6, fun h => hregs.2 (hfps h)⟩
    · simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, hc, Bool.false_eq_true, ↓reduceIte]; exact hx0
    · intro p hp; simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, hc, hc2, Bool.false_eq_true, ↓reduceIte]; exact hmem_eq p hp

private theorem c_same_bCond {cb1 cb2 : BitVec 64} {storeAddr k kBr : Nat}
    {prog1 prog2 : Arm64.Program} {s1 s2 : Arm64.State}
    (cond : Arm64.CondCode) (off : BitVec 64)
    (hoff : off = BitVec.ofNat 64 (4 * kBr - 4 * k)) (hk_le : k ≤ kBr)
    (hkBr : kBr < 34) (hk1 : k + 1 < 34)
    (hmem_eq : ∀ p, Within storeAddr IsWithinSlotRange.STORE_FIXED p → s1.mem.read8 p = s2.mem.read8 p)
    (hx0 : s1.readReg64 (.gpr 0#5) = addr storeAddr)
    (hregs : CalleeRegsEq k s1 s2) (hk_nr : k ≠ 31 ∧ k ≠ 33)
    (hps : s1.pstate = s2.pstate)
    (hbr16 : kBr ∈ ([1, 2, 3, 5, 6, 9, 10, 18, 19, 20, 22, 23, 26, 27] : List Nat) →
      k ∈ ([1, 2, 3, 5, 6, 9, 10, 18, 19, 20, 22, 23, 26, 27] : List Nat))
    (hbr17 : kBr ∈ ([2, 3, 19, 20] : List Nat) → k ∈ ([2, 3, 19, 20] : List Nat))
    (hbr4 : kBr ∈ ([3, 4, 5, 6, 8, 9, 10, 11, 20, 21, 22, 23, 25, 26, 27, 28] : List Nat) →
      k ∈ ([3, 4, 5, 6, 8, 9, 10, 11, 20, 21, 22, 23, 25, 26, 27, 28] : List Nat))
    (hbr5 : kBr ∈ ([10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List Nat) →
      k ∈ ([10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List Nat))
    (hbr6 : kBr ∈ ([14, 15, 16, 17, 18, 19, 20] : List Nat) → k ∈ ([14, 15, 16, 17, 18, 19, 20] : List Nat))
    (hbrps : kBr ∈ ([6, 10, 12, 14, 16, 23, 27, 29] : List Nat) → k ∈ ([6, 10, 12, 14, 16, 23, 27, 29] : List Nat))
    (hf16 : k + 1 ∈ ([1, 2, 3, 5, 6, 9, 10, 18, 19, 20, 22, 23, 26, 27] : List Nat) →
      k ∈ ([1, 2, 3, 5, 6, 9, 10, 18, 19, 20, 22, 23, 26, 27] : List Nat))
    (hf17 : k + 1 ∈ ([2, 3, 19, 20] : List Nat) → k ∈ ([2, 3, 19, 20] : List Nat))
    (hf4 : k + 1 ∈ ([3, 4, 5, 6, 8, 9, 10, 11, 20, 21, 22, 23, 25, 26, 27, 28] : List Nat) →
      k ∈ ([3, 4, 5, 6, 8, 9, 10, 11, 20, 21, 22, 23, 25, 26, 27, 28] : List Nat))
    (hf5 : k + 1 ∈ ([10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List Nat) →
      k ∈ ([10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List Nat))
    (hf6 : k + 1 ∈ ([14, 15, 16, 17, 18, 19, 20] : List Nat) → k ∈ ([14, 15, 16, 17, 18, 19, 20] : List Nat))
    (hfps : k + 1 ∈ ([6, 10, 12, 14, 16, 23, 27, 29] : List Nat) → k ∈ ([6, 10, 12, 14, 16, 23, 27, 29] : List Nat))
    (hpc1 : s1.pc = cb1 + BitVec.ofNat 64 (4 * k))
    (hpc2 : s2.pc = cb2 + BitVec.ofNat 64 (4 * k)) :
    let i := .bCond cond off
    let s1' := prog1.evalInst i s1
    let s2' := prog2.evalInst i s2
    dataAccesses i s1 = dataAccesses i s2 ∧
    ∃ k' < 34, s1'.pc = cb1 + BitVec.ofNat 64 (4 * k') ∧
               s2'.pc = cb2 + BitVec.ofNat 64 (4 * k') ∧
               CalleeRegsEq k' s1' s2' ∧
               s1'.readReg64 (.gpr 0#5) = addr storeAddr ∧
               (∀ p, Within storeAddr IsWithinSlotRange.STORE_FIXED p → s1'.mem.read8 p = s2'.mem.read8 p) := by
  have hbr : 4 * k + (4 * kBr - 4 * k) = 4 * kBr := by omega
  refine ⟨rfl, ?_⟩
  by_cases hc : Arm64.ConditionHolds cond s1.pstate = true
  · have hc2 : Arm64.ConditionHolds cond s2.pstate = true := by rwa [← hps]
    refine ⟨kBr, hkBr, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, hc, ↓reduceIte, Arm64.State.setPC]
      rw [hpc1, hoff, BitVec.add_assoc, ← BitVec.ofNat_add, hbr]
    · simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, hc2, ↓reduceIte, Arm64.State.setPC]
      rw [hpc2, hoff, BitVec.add_assoc, ← BitVec.ofNat_add, hbr]
    · simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, hc, hc2, ↓reduceIte]
      exact ⟨calleeRegsOnlyEq_branch hregs.1 hk_nr hbr16 hbr17 hbr4 hbr5 hbr6, fun h => hregs.2 (hbrps h)⟩
    · simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, hc, ↓reduceIte]; exact hx0
    · intro p hp; simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, hc, hc2, ↓reduceIte]; exact hmem_eq p hp
  · have hc2 : Arm64.ConditionHolds cond s2.pstate = false := by
      have : Arm64.ConditionHolds cond s2.pstate ≠ true := by rwa [← hps]
      exact Bool.eq_false_iff.mpr this
    refine ⟨k + 1, hk1, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, hc, Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC]
      rw [hpc1, pc_step4]
    · simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, hc2, Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC]
      rw [hpc2, pc_step4]
    · simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, hc, hc2, Bool.false_eq_true, ↓reduceIte]
      exact ⟨calleeRegsOnlyEq_branch hregs.1 hk_nr hf16 hf17 hf4 hf5 hf6, fun h => hregs.2 (hfps h)⟩
    · simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, hc, Bool.false_eq_true, ↓reduceIte]; exact hx0
    · intro p hp; simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, hc, hc2, Bool.false_eq_true, ↓reduceIte]; exact hmem_eq p hp

private theorem callee_same_step {cb1 cb2 : BitVec 64} {storeAddr : Nat}
    {prog1 prog2 : Arm64.Program} {s1 s2 : Arm64.State} (k : Nat) (hk : k < 34)
    (hmem_eq : ∀ p, Within storeAddr IsWithinSlotRange.STORE_FIXED p → s1.mem.read8 p = s2.mem.read8 p)
    (hfit : Fits storeAddr IsWithinSlotRange.STORE_FIXED)
    (hx0 : s1.readReg64 (.gpr 0#5) = addr storeAddr)
    (hregs : CalleeRegsEq k s1 s2)
    (hpc1 : s1.pc = cb1 + BitVec.ofNat 64 (4 * k))
    (hpc2 : s2.pc = cb2 + BitVec.ofNat 64 (4 * k))
    (ha1 : (prog1.evalInst (cInstrAt k) s1).status = .Running)
    (ha2 : (prog2.evalInst (cInstrAt k) s2).status = .Running) :
    let i := cInstrAt k
    let s1' := prog1.evalInst i s1
    let s2' := prog2.evalInst i s2
    dataAccesses i s1 = dataAccesses i s2 ∧
    (isReturn i = true ∨
      ∃ k' < 34, s1'.pc = cb1 + BitVec.ofNat 64 (4 * k') ∧
                 s2'.pc = cb2 + BitVec.ofNat 64 (4 * k') ∧
                 CalleeRegsEq k' s1' s2' ∧
                 (k' ≠ 31 → k' ≠ 33 → s1'.readReg64 (.gpr 0#5) = addr storeAddr) ∧
                 (∀ p, Within storeAddr IsWithinSlotRange.STORE_FIXED p → s1'.mem.read8 p = s2'.mem.read8 p)) := by
  rcases (by omega :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
      k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨
      k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨
      k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 ∨
      k = 32 ∨ k = 33) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · obtain ⟨hd, hp1, hp2, hr, hx, hm⟩ := c_same_ldr (off := 0x1a0)
      (by unfold IsWithinSlotRange.STORE_FIXED IsWithinSlotRange.STORE_CONFIG IsWithinSlotRange.CONFIG_SIZE; omega)
      hfit hmem_eq hx0 hregs (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      hpc1 hpc2 ha1 ha2
    exact ⟨hd, Or.inr ⟨1, by omega, hp1, hp2, hr, fun _ _ => hx, hm⟩⟩
  · obtain ⟨hd, hp1, hp2, hr, hx, hm⟩ := c_same_dp3 .UMULH 17#5 1#5 16#5 (by decide) (by decide) (by decide)
      hmem_eq hx0 hregs (by omega) (hregs.1.1 1 (by simp)) (hregs.1.2.2.1 (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpc1 hpc2
    exact ⟨hd, Or.inr ⟨2, by omega, hp1, hp2, hr, fun _ _ => hx, hm⟩⟩
  · obtain ⟨hd, hp1, hp2, hr, hx, hm⟩ := c_same_dp3 .MADD 4#5 1#5 16#5 (by decide) (by decide) (by decide)
      hmem_eq hx0 hregs (by omega) (hregs.1.1 1 (by simp)) (hregs.1.2.2.1 (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpc1 hpc2
    exact ⟨hd, Or.inr ⟨3, by omega, hp1, hp2, hr, fun _ _ => hx, hm⟩⟩
  · obtain ⟨hd, k', hk', hp1, hp2, hr, hx, hm⟩ := c_same_cbnz (kBr := 7) (by omega) (by omega) (by omega)
      hmem_eq hx0 hregs (by omega) (hregs.1.2.2.2.1 (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpc1 hpc2
    exact ⟨hd, Or.inr ⟨k', hk', hp1, hp2, hr, fun _ _ => hx, hm⟩⟩
  · obtain ⟨hd, hp1, hp2, hr, hx, hm⟩ := c_same_ldr (off := 0x10)
      (by unfold IsWithinSlotRange.STORE_FIXED IsWithinSlotRange.STORE_CONFIG IsWithinSlotRange.CONFIG_SIZE; omega)
      hfit hmem_eq hx0 hregs (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      hpc1 hpc2 ha1 ha2
    exact ⟨hd, Or.inr ⟨5, by omega, hp1, hp2, hr, fun _ _ => hx, hm⟩⟩
  · obtain ⟨hd, hp1, hp2, hr, hx, hm⟩ := c_same_adds_gpr 4#5 4#5 16#5 (by decide) (by decide) (by decide)
      hmem_eq hx0 hregs (by omega) (hregs.1.2.2.2.2.1 (by decide)) (hregs.1.2.2.1 (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) hpc1 hpc2
    exact ⟨hd, Or.inr ⟨6, by omega, hp1, hp2, hr, fun _ _ => hx, hm⟩⟩
  · obtain ⟨hd, k', hk', hp1, hp2, hr, hx, hm⟩ := c_same_bCond .CC 8#64 (kBr := 8) rfl (by omega) (by omega) (by omega)
      hmem_eq hx0 hregs (by omega) (hregs.2 (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpc1 hpc2
    exact ⟨hd, Or.inr ⟨k', hk', hp1, hp2, hr, fun _ _ => hx, hm⟩⟩
  · obtain ⟨hd, hp1, hp2, hr, hx, hm⟩ := c_same_mw .MOVN (Or.inr rfl) 4#5 0#16 (by decide) (by decide)
      hmem_eq hx0 hregs (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpc1 hpc2
    exact ⟨hd, Or.inr ⟨8, by omega, hp1, hp2, hr, fun _ _ => hx (by decide), hm⟩⟩
  · obtain ⟨hd, hp1, hp2, hr, hx, hm⟩ := c_same_ldr (off := 0x280)
      (by unfold IsWithinSlotRange.STORE_FIXED IsWithinSlotRange.STORE_CONFIG IsWithinSlotRange.CONFIG_SIZE; omega)
      hfit hmem_eq hx0 hregs (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      hpc1 hpc2 ha1 ha2
    exact ⟨hd, Or.inr ⟨9, by omega, hp1, hp2, hr, fun _ _ => hx, hm⟩⟩
  · obtain ⟨hd, hp1, hp2, hr, hx, hm⟩ := c_same_adds_gpr 5#5 3#5 16#5 (by decide) (by decide) (by decide)
      hmem_eq hx0 hregs (by omega) (hregs.1.1 3 (by simp)) (hregs.1.2.2.1 (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) hpc1 hpc2
    exact ⟨hd, Or.inr ⟨10, by omega, hp1, hp2, hr, fun _ _ => hx, hm⟩⟩
  · obtain ⟨hd, hp1, hp2, hr, hx, hm⟩ := c_same_csinv 5#5 5#5 (by decide) (by decide) (by decide)
      hmem_eq hx0 hregs (by omega) (hregs.2 (by decide)) (hregs.1.2.2.2.2.2.1 (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpc1 hpc2
    exact ⟨hd, Or.inr ⟨11, by omega, hp1, hp2, hr, fun _ _ => hx, hm⟩⟩
  · obtain ⟨hd, hp1, hp2, hr, hx, hm⟩ := c_same_subs_xzr 5#5 4#5
      hmem_eq hx0 hregs (by omega) (hregs.1.2.2.2.2.2.1 (by decide)) (hregs.1.2.2.2.2.1 (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) hpc1 hpc2
    exact ⟨hd, Or.inr ⟨12, by omega, hp1, hp2, hr, fun _ _ => hx, hm⟩⟩
  · obtain ⟨hd, k', hk', hp1, hp2, hr, hx, hm⟩ := c_same_bCond .CC 0x50#64 (kBr := 32) rfl (by omega) (by omega) (by omega)
      hmem_eq hx0 hregs (by omega) (hregs.2 (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpc1 hpc2
    exact ⟨hd, Or.inr ⟨k', hk', hp1, hp2, hr, fun _ _ => hx, hm⟩⟩
  · obtain ⟨hd, hp1, hp2, hr, hx, hm⟩ := c_same_adds_gpr 6#5 1#5 2#5 (by decide) (by decide) (by decide)
      hmem_eq hx0 hregs (by omega) (hregs.1.1 1 (by simp)) (hregs.1.1 2 (by simp))
      (by decide) (by decide) (by decide) (by decide) (by decide) hpc1 hpc2
    exact ⟨hd, Or.inr ⟨14, by omega, hp1, hp2, hr, fun _ _ => hx, hm⟩⟩
  · obtain ⟨hd, k', hk', hp1, hp2, hr, hx, hm⟩ := c_same_bCond .CS 0x40#64 (kBr := 30) rfl (by omega) (by omega) (by omega)
      hmem_eq hx0 hregs (by omega) (hregs.2 (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpc1 hpc2
    exact ⟨hd, Or.inr ⟨k', hk', hp1, hp2, hr, fun _ _ => hx, hm⟩⟩
  · obtain ⟨hd, hp1, hp2, hr, hx, hm⟩ := c_same_adds_imm1
      hmem_eq hx0 hregs (by omega) (hregs.1.2.2.2.2.2.2 (by decide))
      (by decide) (by decide) (by decide) (by decide) hpc1 hpc2
    exact ⟨hd, Or.inr ⟨16, by omega, hp1, hp2, hr, fun _ _ => hx, hm⟩⟩
  · obtain ⟨hd, k', hk', hp1, hp2, hr, hx, hm⟩ := c_same_bCond .CS 0x38#64 (kBr := 30) rfl (by omega) (by omega) (by omega)
      hmem_eq hx0 hregs (by omega) (hregs.2 (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpc1 hpc2
    exact ⟨hd, Or.inr ⟨k', hk', hp1, hp2, hr, fun _ _ => hx, hm⟩⟩
  · obtain ⟨hd, hp1, hp2, hr, hx, hm⟩ := c_same_ldr (off := 0x1a0)
      (by unfold IsWithinSlotRange.STORE_FIXED IsWithinSlotRange.STORE_CONFIG IsWithinSlotRange.CONFIG_SIZE; omega)
      hfit hmem_eq hx0 hregs (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      hpc1 hpc2 ha1 ha2
    exact ⟨hd, Or.inr ⟨18, by omega, hp1, hp2, hr, fun _ _ => hx, hm⟩⟩
  · obtain ⟨hd, hp1, hp2, hr, hx, hm⟩ := c_same_dp3 .UMULH 17#5 6#5 16#5 (by decide) (by decide) (by decide)
      hmem_eq hx0 hregs (by omega) (hregs.1.2.2.2.2.2.2 (by decide)) (hregs.1.2.2.1 (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpc1 hpc2
    exact ⟨hd, Or.inr ⟨19, by omega, hp1, hp2, hr, fun _ _ => hx, hm⟩⟩
  · obtain ⟨hd, hp1, hp2, hr, hx, hm⟩ := c_same_dp3 .MADD 4#5 6#5 16#5 (by decide) (by decide) (by decide)
      hmem_eq hx0 hregs (by omega) (hregs.1.2.2.2.2.2.2 (by decide)) (hregs.1.2.2.1 (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpc1 hpc2
    exact ⟨hd, Or.inr ⟨20, by omega, hp1, hp2, hr, fun _ _ => hx, hm⟩⟩
  · obtain ⟨hd, k', hk', hp1, hp2, hr, hx, hm⟩ := c_same_cbnz (kBr := 24) (by omega) (by omega) (by omega)
      hmem_eq hx0 hregs (by omega) (hregs.1.2.2.2.1 (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpc1 hpc2
    exact ⟨hd, Or.inr ⟨k', hk', hp1, hp2, hr, fun _ _ => hx, hm⟩⟩
  · obtain ⟨hd, hp1, hp2, hr, hx, hm⟩ := c_same_ldr (off := 0x10)
      (by unfold IsWithinSlotRange.STORE_FIXED IsWithinSlotRange.STORE_CONFIG IsWithinSlotRange.CONFIG_SIZE; omega)
      hfit hmem_eq hx0 hregs (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      hpc1 hpc2 ha1 ha2
    exact ⟨hd, Or.inr ⟨22, by omega, hp1, hp2, hr, fun _ _ => hx, hm⟩⟩
  · obtain ⟨hd, hp1, hp2, hr, hx, hm⟩ := c_same_adds_gpr 4#5 4#5 16#5 (by decide) (by decide) (by decide)
      hmem_eq hx0 hregs (by omega) (hregs.1.2.2.2.2.1 (by decide)) (hregs.1.2.2.1 (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) hpc1 hpc2
    exact ⟨hd, Or.inr ⟨23, by omega, hp1, hp2, hr, fun _ _ => hx, hm⟩⟩
  · obtain ⟨hd, k', hk', hp1, hp2, hr, hx, hm⟩ := c_same_bCond .CC 8#64 (kBr := 25) rfl (by omega) (by omega) (by omega)
      hmem_eq hx0 hregs (by omega) (hregs.2 (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpc1 hpc2
    exact ⟨hd, Or.inr ⟨k', hk', hp1, hp2, hr, fun _ _ => hx, hm⟩⟩
  · obtain ⟨hd, hp1, hp2, hr, hx, hm⟩ := c_same_mw .MOVN (Or.inr rfl) 4#5 0#16 (by decide) (by decide)
      hmem_eq hx0 hregs (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpc1 hpc2
    exact ⟨hd, Or.inr ⟨25, by omega, hp1, hp2, hr, fun _ _ => hx (by decide), hm⟩⟩
  · obtain ⟨hd, hp1, hp2, hr, hx, hm⟩ := c_same_ldr (off := 0x280)
      (by unfold IsWithinSlotRange.STORE_FIXED IsWithinSlotRange.STORE_CONFIG IsWithinSlotRange.CONFIG_SIZE; omega)
      hfit hmem_eq hx0 hregs (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      hpc1 hpc2 ha1 ha2
    exact ⟨hd, Or.inr ⟨26, by omega, hp1, hp2, hr, fun _ _ => hx, hm⟩⟩
  · obtain ⟨hd, hp1, hp2, hr, hx, hm⟩ := c_same_adds_gpr 4#5 4#5 16#5 (by decide) (by decide) (by decide)
      hmem_eq hx0 hregs (by omega) (hregs.1.2.2.2.2.1 (by decide)) (hregs.1.2.2.1 (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) hpc1 hpc2
    exact ⟨hd, Or.inr ⟨27, by omega, hp1, hp2, hr, fun _ _ => hx, hm⟩⟩
  · obtain ⟨hd, hp1, hp2, hr, hx, hm⟩ := c_same_csinv 4#5 4#5 (by decide) (by decide) (by decide)
      hmem_eq hx0 hregs (by omega) (hregs.2 (by decide)) (hregs.1.2.2.2.2.1 (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpc1 hpc2
    exact ⟨hd, Or.inr ⟨28, by omega, hp1, hp2, hr, fun _ _ => hx, hm⟩⟩
  · obtain ⟨hd, hp1, hp2, hr, hx, hm⟩ := c_same_subs_xzr 4#5 3#5
      hmem_eq hx0 hregs (by omega) (hregs.1.2.2.2.2.1 (by decide)) (hregs.1.1 3 (by simp))
      (by decide) (by decide) (by decide) (by decide) (by decide) hpc1 hpc2
    exact ⟨hd, Or.inr ⟨29, by omega, hp1, hp2, hr, fun _ _ => hx, hm⟩⟩
  · obtain ⟨hd, k', hk', hp1, hp2, hr, hx, hm⟩ := c_same_bCond .CC 12#64 (kBr := 32) rfl (by omega) (by omega) (by omega)
      hmem_eq hx0 hregs (by omega) (hregs.2 (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpc1 hpc2
    exact ⟨hd, Or.inr ⟨k', hk', hp1, hp2, hr, fun _ _ => hx, hm⟩⟩
  · obtain ⟨hd, hp1, hp2, hr, _, hm⟩ := c_same_mw .MOVZ (Or.inl rfl) 0#5 1#16 (by decide) (by decide)
      hmem_eq hx0 hregs (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpc1 hpc2
    exact ⟨hd, Or.inr ⟨31, by omega, hp1, hp2, hr, fun h _ => absurd rfl h, hm⟩⟩
  · exact ⟨rfl, Or.inl rfl⟩
  · obtain ⟨hd, hp1, hp2, hr, _, hm⟩ := c_same_mw .MOVZ (Or.inl rfl) 0#5 0#16 (by decide) (by decide)
      hmem_eq hx0 hregs (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpc1 hpc2
    exact ⟨hd, Or.inr ⟨33, by omega, hp1, hp2, hr, fun _ h => absurd rfl h, hm⟩⟩
  · exact ⟨rfl, Or.inl rfl⟩

private theorem callee_sim {cb1 cb2 : BitVec 64} {storeAddr : Nat}
    {d : Nat} {s1 t1 : Arm64.State} {evs1 : List Event}
    (hw1 : DWalk (Arm64.Program.ofWords cb1 cWords.toList) Lantern.ARM64.lantern_is_within_slot_range.mkEv d s1 t1 evs1) :
    ∀ k < 34, d = 0 →
      ∀ s2 t2 evs2,
        DWalk (Arm64.Program.ofWords cb2 cWords.toList) Lantern.ARM64.lantern_is_within_slot_range.mkEv 0 s2 t2 evs2 →
        (Arm64.Program.ofWords cb1 cWords.toList).CodeLoaded s1.mem →
        (Arm64.Program.ofWords cb2 cWords.toList).CodeLoaded s2.mem →
        s1.pc = cb1 + BitVec.ofNat 64 (4 * k) →
        s2.pc = cb2 + BitVec.ofNat 64 (4 * k) →
        (∀ p, Within storeAddr IsWithinSlotRange.STORE_FIXED p → s1.mem.read8 p = s2.mem.read8 p) →
        Fits storeAddr IsWithinSlotRange.STORE_FIXED →
        (k ≠ 31 → k ≠ 33 → s1.readReg64 (.gpr 0#5) = addr storeAddr) →
        CalleeRegsEq k s1 s2 →
        evs1.length = evs2.length ∧ evs1.flatMap Event.accesses = evs2.flatMap Event.accesses := by
  induction hw1 with
  | @last s1 i1 hrun1 hfetch1 hisret1 halive1 =>
    intro k hk _ s2 t2 evs2 hw2 hcl1 hcl2 hpc1 hpc2 _ _ _ _
    have hfw1 : (Arm64.Program.ofWords cb1 cWords.toList).fetchMem s1.mem s1.pc = some (cInstrAt k) := by
      rw [hpc1]
      exact (fetch_word_at cb1 cWords s1.mem hcl1 ⟨k, by rw [cWords_size]; exact hk⟩).trans (cWords_dec k hk)
    have hfw2 : (Arm64.Program.ofWords cb2 cWords.toList).fetchMem s2.mem s2.pc = some (cInstrAt k) := by
      rw [hpc2]
      exact (fetch_word_at cb2 cWords s2.mem hcl2 ⟨k, by rw [cWords_size]; exact hk⟩).trans (cWords_dec k hk)
    have hieq1 : i1 = cInstrAt k := by rw [hfw1] at hfetch1; exact (Option.some.inj hfetch1).symm
    rcases dwalk0_elim hw2 with ⟨i2, _, hfetch2, _, _, _, rfl⟩ | ⟨i2, _, _, hfetch2, hisnr2, _, _⟩
    · have hieq2 : i2 = cInstrAt k := by rw [hfw2] at hfetch2; exact (Option.some.inj hfetch2).symm
      rw [hieq1, hieq2]
      have hacc_ret : dataAccesses (cInstrAt k) s1 = [] ∧ dataAccesses (cInstrAt k) s2 = [] := by
        rw [hieq1] at hisret1
        rcases (by omega : k = 31 ∨ k = 33 ∨ (k ≠ 31 ∧ k ≠ 33)) with rfl | rfl | ⟨_, _⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exfalso
          rcases (by omega :
            k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
            k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨
            k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨
            k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 32) with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals (simp [cInstrAt, ci0, ci1, ci2, ci3, ci4, ci5, ci6, ci7, ci8, ci9, ci10,
            ci11, ci12, ci13, ci14, ci15, ci16, ci17, ci18, ci19, ci20, ci21, ci22, ci23, ci24,
            ci25, ci26, ci27, ci28, ci29, ci30, ci32, isReturn] at hisret1)
      simp [Lantern.ARM64.lantern_is_within_slot_range.mkEv, hacc_ret.1, hacc_ret.2]
    · have hieq2 : i2 = cInstrAt k := by rw [hfw2] at hfetch2; exact (Option.some.inj hfetch2).symm
      rw [hieq1, ← hieq2, hisnr2] at hisret1
      cases hisret1
  | @step d s1 t1 i1 evs1' hrun1 hfetch1 hinner1 hrest1 ih =>
    intro k hk hd s2 t2 evs2 hw2 hcl1 hcl2 hpc1 hpc2 hmem_eq hfit hx0 hregs
    have hfw1 : (Arm64.Program.ofWords cb1 cWords.toList).fetchMem s1.mem s1.pc = some (cInstrAt k) := by
      rw [hpc1]
      exact (fetch_word_at cb1 cWords s1.mem hcl1 ⟨k, by rw [cWords_size]; exact hk⟩).trans (cWords_dec k hk)
    have hfw2 : (Arm64.Program.ofWords cb2 cWords.toList).fetchMem s2.mem s2.pc = some (cInstrAt k) := by
      rw [hpc2]
      exact (fetch_word_at cb2 cWords s2.mem hcl2 ⟨k, by rw [cWords_size]; exact hk⟩).trans (cWords_dec k hk)
    have hieq1 : i1 = cInstrAt k := by rw [hfw1] at hfetch1; exact (Option.some.inj hfetch1).symm
    have hnotret : isReturn (cInstrAt k) = false := by
      by_cases hr : isReturn (cInstrAt k) = true
      · rw [← hieq1] at hr; exact absurd ⟨hr, hd⟩ hinner1
      · exact Bool.eq_false_iff.mpr hr
    have hk_nr : k ≠ 31 ∧ k ≠ 33 := by
      constructor <;> rintro rfl <;> simp [cInstrAt, ci31, ci33, isReturn] at hnotret
    rcases dwalk0_elim hw2 with ⟨i2, _, hfetch2, hisret2, _, _, _⟩ | ⟨i2, evs2', _, hfetch2, _, hrest2, rfl⟩
    · have hieq2 : i2 = cInstrAt k := by rw [hfw2] at hfetch2; exact (Option.some.inj hfetch2).symm
      rw [hieq2, hnotret] at hisret2
      cases hisret2
    · have hieq2 : i2 = cInstrAt k := by rw [hfw2] at hfetch2; exact (Option.some.inj hfetch2).symm
      have ha1 : ((Arm64.Program.ofWords cb1 cWords.toList).evalInst (cInstrAt k) s1).status = .Running := by
        rw [← hieq1]; exact dwalk_start_running hrest1
      have ha2 : ((Arm64.Program.ofWords cb2 cWords.toList).evalInst (cInstrAt k) s2).status = .Running := by
        rw [← hieq2]; exact dwalk_start_running hrest2
      obtain ⟨hacc_eq, hstep_res⟩ :=
        callee_same_step k hk hmem_eq hfit (hx0 hk_nr.1 hk_nr.2) hregs hpc1 hpc2 ha1 ha2
      rcases hstep_res with hr | ⟨k', hk', hpc1', hpc2', hregs', hx0', hmem_eq'⟩
      · rw [hr] at hnotret; cases hnotret
      · have hnc1 : isCall i1 = false := by
          rw [hieq1]
          exact (cInstr_step_props (Arm64.Program.ofWords cb1 cWords.toList) cb1 s1 k hk hpc1 ha1).1
        have hnc2 : isCall i2 = false := by
          rw [hieq2]
          exact (cInstr_step_props (Arm64.Program.ofWords cb2 cWords.toList) cb2 s2 k hk hpc2 ha2).1
        have hnr1 : isReturn i1 = false := by rw [hieq1]; exact hnotret
        have hnr2 : isReturn i2 = false := by rw [hieq2]; exact hnotret
        have hda1 : depthAfter i1 d = 0 := by rw [hd]; exact depthAfter_flat 0 hnr1 hnc1
        have hda2 : depthAfter i2 0 = 0 := depthAfter_flat 0 hnr2 hnc2
        have hm1' : ((Arm64.Program.ofWords cb1 cWords.toList).evalInst i1 s1).mem = s1.mem := by
          rw [hieq1]; exact (cInstr_step_props (Arm64.Program.ofWords cb1 cWords.toList) cb1 s1 k hk hpc1 ha1).2.2.2.1
        have hm2' : ((Arm64.Program.ofWords cb2 cWords.toList).evalInst i2 s2).mem = s2.mem := by
          rw [hieq2]; exact (cInstr_step_props (Arm64.Program.ofWords cb2 cWords.toList) cb2 s2 k hk hpc2 ha2).2.2.2.1
        have hrest2' : DWalk (Arm64.Program.ofWords cb2 cWords.toList) Lantern.ARM64.lantern_is_within_slot_range.mkEv
            0 ((Arm64.Program.ofWords cb2 cWords.toList).evalInst i2 s2) t2 evs2' := by
          rwa [hda2] at hrest2
        have hcl1' : (Arm64.Program.ofWords cb1 cWords.toList).CodeLoaded
            ((Arm64.Program.ofWords cb1 cWords.toList).evalInst i1 s1).mem := by
          rw [hm1']; exact hcl1
        have hcl2' : (Arm64.Program.ofWords cb2 cWords.toList).CodeLoaded
            ((Arm64.Program.ofWords cb2 cWords.toList).evalInst i2 s2).mem := by
          rw [hm2']; exact hcl2
        have hpc1'' : ((Arm64.Program.ofWords cb1 cWords.toList).evalInst i1 s1).pc = cb1 + BitVec.ofNat 64 (4 * k') := by
          rw [hieq1]; exact hpc1'
        have hpc2'' : ((Arm64.Program.ofWords cb2 cWords.toList).evalInst i2 s2).pc = cb2 + BitVec.ofNat 64 (4 * k') := by
          rw [hieq2]; exact hpc2'
        have hregs'' : CalleeRegsEq k' ((Arm64.Program.ofWords cb1 cWords.toList).evalInst i1 s1)
            ((Arm64.Program.ofWords cb2 cWords.toList).evalInst i2 s2) := by
          rw [hieq1, hieq2]; exact hregs'
        have hmem_eq'' : ∀ p, Within storeAddr IsWithinSlotRange.STORE_FIXED p →
            ((Arm64.Program.ofWords cb1 cWords.toList).evalInst i1 s1).mem.read8 p =
            ((Arm64.Program.ofWords cb2 cWords.toList).evalInst i2 s2).mem.read8 p := by
          intro p hp; rw [hieq1, hieq2]; exact hmem_eq' p hp
        have hx0'' : k' ≠ 31 → k' ≠ 33 →
            ((Arm64.Program.ofWords cb1 cWords.toList).evalInst i1 s1).readReg64 (.gpr 0#5) = addr storeAddr := by
          intro h31 h33; rw [hieq1]; exact hx0' h31 h33
        obtain ⟨hlen, hfl⟩ := ih k' hk' hda1 _ _ _ hrest2' hcl1' hcl2' hpc1'' hpc2'' hmem_eq'' hfit hx0'' hregs''
        refine ⟨by simp [hlen], ?_⟩
        simp only [List.flatMap_cons, Lantern.ARM64.lantern_is_within_slot_range.mkEv]
        rw [hfl, hieq1, hieq2, hacc_eq]

/-! ### Main Caller Symbolic Execution (`eval_fn`) -/

private theorem linkedWords_length (b cb : BitVec 64) : (linkedWords b cb).length = 15 := rfl

private theorem linkedArr_size (b cb : BitVec 64) : (linkedArr b cb).size = 15 := rfl

private def callerInstr (b cb : BitVec 64) (k : Nat) : Arm64.Instr :=
  match k with
  | 0 => i0 | 1 => i1 | 2 => i2 | 3 => i3 | 4 => i4 | 5 => i5
  | 6 => .bl (((callImm (b + 24#64) cb).signExtend 64) <<< 2)
  | 7 => i7 | 8 => i8 | 9 => i9 | 10 => i10 | 11 => i11
  | 12 => .bl (((callImm (b + 48#64) cb).signExtend 64) <<< 2)
  | 13 => i13 | _ => i14

private theorem caller_dec (b cb : BitVec 64) (k : Nat) (hk : k < 15) :
    Arm64.decode (linkedArr b cb)[k]! = some (callerInstr b cb k) := by
  rcases (by omega :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
      k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dec0
  · exact dec1
  · exact dec2
  · exact dec3
  · exact dec4
  · exact dec5
  · exact decode_blWord (callImm (b + 24#64) cb)
  · exact dec7
  · exact dec8
  · exact dec9
  · exact dec10
  · exact dec11
  · exact decode_blWord (callImm (b + 48#64) cb)
  · exact dec13
  · exact dec14

private theorem fetch_caller_at (b cb : BitVec 64) (m : Arm64.Memory)
    (hcl : (Arm64.Program.ofWords b (linkedWords b cb)).CodeLoaded m)
    (s : Arm64.State) (hm : s.mem = m) (k : Nat) (hk : k < 15)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * k)) :
    (Arm64.Program.ofWords b (linkedWords b cb)).fetchMem s.mem s.pc = some (callerInstr b cb k) := by
  subst hm
  have hdec := caller_dec b cb k hk
  rw [getElem!_pos (linkedArr b cb) k (by rw [linkedArr_size]; exact hk)] at hdec
  have hfw : (Arm64.Program.ofWords b (linkedWords b cb)).fetchMem s.mem s.pc = Arm64.decode (linkedArr b cb)[k] := by
    rw [hpc]
    exact fetch_word_at b (linkedArr b cb) s.mem hcl ⟨k, by rw [linkedArr_size]; exact hk⟩
  exact hfw.trans hdec

private theorem read64_write64_ne (m : Arm64.Memory) (a b v : BitVec 64)
    (hne : ∀ j k : Nat, j < 8 → k < 8 → b + BitVec.ofNat 64 j ≠ a + BitVec.ofNat 64 k) :
    (m.write64 a v).read64 b = m.read64 b := by
  apply read64_of_read8_eq
  intro j hj
  exact read8_write64_ne_of_forall m a v (b + BitVec.ofNat 64 j) fun k hk => hne j k hj hk

private theorem eval_pre_s7
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (_hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Contract.Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ (calleeBase : BitVec 64) (s7 : Arm64.State) (evsPre : List Event),
      let sp0 := e.state.sp
      let sp1 := sp0 - 48#64
      e.prog = Arm64.Program.ofWords e.base (linkedWords e.base calleeBase) ∧
      e.mkEvent = mkEvent ∧
      CallReach (e.base + 24#64) calleeBase ∧
      CallReach (e.base + 48#64) calleeBase ∧
      e.calleeName calleeBase = "lantern_is_within_slot_range" ∧
      calleeBase.toNat + 4 * cWords.size ≤ 2 ^ 64 ∧
      48 ≤ sp0.toNat ∧
      sp1.toNat % 16 = 0 ∧
      (sp1 &&& 15#64 == 0#64) = true ∧
      (∀ (off j : Nat), 8 ≤ off → off ≤ 48 → j < 8 →
        Contract.stack e (sp0 - BitVec.ofNat 64 off + BitVec.ofNat 64 j)) ∧
      (∀ (off : Nat), 8 ≤ off → off ≤ 48 →
        e.state.mem.canRead (sp0 - BitVec.ofNat 64 off) 8 = true) ∧
      (Arm64.Program.ofWords e.base (linkedWords e.base calleeBase)).CodeLoaded s7.mem ∧
      (Arm64.Program.ofWords calleeBase cWords.toList).CodeLoaded s7.mem ∧
      (∀ p, s7.mem.perm p = e.state.mem.perm p) ∧
      (∀ p, e.state.mem.isLazyFree p = false → s7.mem.isLazyFree p = false) ∧
      s7.status = .Running ∧
      s7.pc = calleeBase ∧
      s7.sp = sp1 ∧
      s7.readReg64 (.gpr 0#5) = addr a.store ∧
      s7.readReg64 (.gpr 1#5) = addr a.slot ∧
      s7.readReg64 (.gpr 2#5) = 0#64 ∧
      s7.readReg64 (.gpr 3#5) = addr a.current_time_ms ∧
      s7.readReg64 (.gpr 30#5) = e.base + 28#64 ∧
      s7.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      (∀ k, 19 ≤ k → k ≤ 28 → s7.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      (∀ p, ¬Contract.stack e p → s7.mem.read8 p = e.state.mem.read8 p) ∧
      (∀ p, Within a.store IsWithinSlotRange.STORE_FIXED p → s7.mem.read8 p = m p) ∧
      s7.mem.read64 (sp0 - 32#64) = addr a.store ∧
      s7.mem.read64 (sp0 - 24#64) = addr a.slot ∧
      s7.mem.read64 (sp0 - 16#64) = addr a.current_time_ms ∧
      s7.mem.read64 sp1 = e.state.readReg64 (.gpr 29#5) ∧
      s7.mem.read64 (sp1 + 8#64) = e.state.readReg64 (.gpr 30#5) ∧
      (∀ {fFinal : Arm64.State} {evsPost : List Event},
        DWalk e.prog e.mkEvent 1 s7 fFinal evsPost →
        DWalk e.prog e.mkEvent 0 e.state fFinal (evsPre ++ evsPost)) ∧
      (∀ ev ∈ evsPre, ev.low = sp1 ∨ ev.low = sp0) ∧
      Contract.calls e evsPre = ["lantern_is_within_slot_range"] ∧
      (∀ w, Contract.dataBytes e w evsPre = []) ∧
      evsPre.length = 7 := by
  rcases hfix with ⟨htext, heoff, hmk, calleeBase, hprog, hreach1, hreach2, hcname, hcl_callee0, hcallee_placed, hstk_nc⟩
  let sp0 := e.state.sp
  let sp1 := sp0 - 48#64
  have hsb : e.stackBytes = 48 := by
    have h := hadm.stackBytes
    unfold spec IsCurrentOrNextSlot.spec stackBytes at h
    exact h
  have h48 : 48 ≤ sp0.toNat := by
    have h := hadm.stackRoom
    unfold spec IsCurrentOrNextSlot.spec stackBytes at h
    exact h
  have hsp1_nat : sp1.toNat = sp0.toNat - 48 := sp_sub48_toNat sp0 h48
  have hsp0_al : e.state.spAligned = true := spAligned_of_mod16 hadm.spAligned
  have hsp1_al_nat : sp1.toNat % 16 = 0 := sp_sub48_aligned16 sp0 hadm.spAligned h48
  have hsp1_al : (sp1 &&& 15#64 == 0#64) = true := spAligned_of_mod16 hsp1_al_nat
  have hcl_caller0 : (Arm64.Program.ofWords e.base (linkedWords e.base calleeBase)).CodeLoaded e.state.mem := by
    rw [← hprog]; exact hadm.loaded
  have hrun0 : e.state.status = .Running := hadm.running
  have hpc0 : e.state.pc = e.base + BitVec.ofNat 64 (4 * 0) := by
    rw [hadm.pc, heoff]
  have hx0_0 : e.state.readReg64 (.gpr 0#5) = addr a.store := by
    simpa [argsList, IsCurrentOrNextSlot.argsList, argReg] using
      hadm.argRegs 0 (by simp [argsList, IsCurrentOrNextSlot.argsList])
  have hx1_0 : e.state.readReg64 (.gpr 1#5) = addr a.slot := by
    simpa [argsList, IsCurrentOrNextSlot.argsList, argReg] using
      hadm.argRegs 1 (by simp [argsList, IsCurrentOrNextSlot.argsList])
  have hx2_0 : e.state.readReg64 (.gpr 2#5) = addr a.current_time_ms := by
    simpa [argsList, IsCurrentOrNextSlot.argsList, argReg] using
      hadm.argRegs 2 (by simp [argsList, IsCurrentOrNextSlot.argsList])
  have hstk_in : ∀ (off j : Nat), 8 ≤ off → off ≤ 48 → j < 8 →
      Contract.stack e (sp0 - BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    intro off j ho8 ho48 hj
    unfold Contract.stack
    rw [hsb]
    exact bv_sub_off_add_lt sp0 off j ⟨ho8, ho48⟩ (by omega) h48
  have hcw0 : ∀ (off : Nat), 8 ≤ off → off ≤ 48 →
      e.state.mem.canWrite (sp0 - BitVec.ofNat 64 off) 8 = true := by
    intro off ho8 ho48
    apply canWrite8_of_canWrite1
    intro j hj
    exact (hadm.stackPerm _ (hstk_in off j ho8 ho48 hj)).2
  have hcr0 : ∀ (off : Nat), 8 ≤ off → off ≤ 48 →
      e.state.mem.canRead (sp0 - BitVec.ofNat 64 off) 8 = true := by
    intro off ho8 ho48
    apply canRead8_of_canRead1
    intro j hj
    exact (hadm.stackPerm _ (hstk_in off j ho8 ho48 hj)).1
  have hnot_stk_out : ∀ (off : Nat), 8 ≤ off → off ≤ 48 → ∀ p, ¬Contract.stack e p →
      ∀ j < 8, p ≠ sp0 - BitVec.ofNat 64 off + BitVec.ofNat 64 j := by
    intro off ho8 ho48 p hns j hj heq
    rw [heq] at hns
    exact hns (hstk_in off j ho8 ho48 hj)
  -- Step 0: i0 = stp x29, x30, [sp, #-48]!
  let i6 := Arm64.Instr.bl (((callImm (e.base + 24#64) calleeBase).signExtend 64) <<< 2)
  let i12 := Arm64.Instr.bl (((callImm (e.base + 48#64) calleeBase).signExtend 64) <<< 2)
  have hf0 : e.prog.fetchMem e.state.mem e.state.pc = some i0 := by
    rw [hprog]; exact fetch_caller_at e.base calleeBase e.state.mem hcl_caller0 e.state rfl 0 (by omega) hpc0
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = e.prog.evalInst i0 e.state := ⟨_, rfl⟩
  have hcw0_48 : e.state.mem.canWrite (e.state.sp + (-48#64)) 8 = true := by
    rw [bv_sp_sub48_neg48]; exact hcw0 48 (by omega) (by omega)
  have hcw0_40 : e.state.mem.canWrite (e.state.sp + (-48#64) + 8#64) 8 = true := by
    rw [bv_sp_sub48_neg48, bv_sub48_add_8]; exact hcw0 40 (by omega) (by omega)
  have hs1_eq : s1 = (((e.state.setMem ((e.state.mem.write64 sp1 (e.state.readReg64 (.gpr 29#5))).write64
      (sp1 + 8#64) (e.state.readReg64 (.gpr 30#5)))).writeReg64 .sp sp1).advancePC) := by
    rw [hs1_def, hprog]; unfold Arm64.Program.evalInst
    have hstep0 := exec_stp_pre_29_30
      (evalSvc (Arm64.Program.ofWords e.base (linkedWords e.base calleeBase)).svc)
      e.state (-48#64) hsp0_al hcw0_48 hcw0_40
    rw [bv_sp_sub48_neg48] at hstep0
    exact hstep0
  have hs1_run : s1.status = .Running := by rw [hs1_eq]; exact hrun0
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by
    rw [hs1_eq]; simp only [Arm64.State.advancePC, Arm64.State.writeReg64, Arm64.State.setMem]
    rw [hpc0, pc_step4]
  have hs1_sp : s1.sp = sp1 := by rw [hs1_eq]; rfl
  have hs1_spAl : s1.spAligned = true := by unfold Arm64.State.spAligned; rw [hs1_sp]; exact hsp1_al
  have hs1_mem_eq : s1.mem = (e.state.mem.write64 sp1 (e.state.readReg64 (.gpr 29#5))).write64
      (sp1 + 8#64) (e.state.readReg64 (.gpr 30#5)) := by
    rw [hs1_eq, advancePC_mem, writeReg64_mem, setMem_mem]
  have hs1_perm : ∀ p, s1.mem.perm p = e.state.mem.perm p := fun p => by
    rw [hs1_mem_eq, perm_write64, perm_write64]
  have hs1_lazy : ∀ p, e.state.mem.isLazyFree p = false → s1.mem.isLazyFree p = false := fun p hp => by
    rw [hs1_mem_eq]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hp)
  have hcw1_8 : (e.state.mem.write64 sp1 (e.state.readReg64 (.gpr 29#5))).canWrite (sp1 + 8#64) 8 = true := by
    rw [canWrite_of_perm_eq (fun p => perm_write64 e.state.mem sp1 p (e.state.readReg64 (.gpr 29#5)))]
    rw [show sp1 + 8#64 = sp0 - 40#64 from bv_sub48_add_8 sp0]
    exact hcw0 40 (by omega) (by omega)
  have hs1_caller : (Arm64.Program.ofWords e.base (linkedWords e.base calleeBase)).CodeLoaded s1.mem := by
    rw [hs1_mem_eq]
    exact codeLoaded_write64_of_canWrite _ _ (sp1 + 8#64) (e.state.readReg64 (.gpr 30#5))
      (codeLoaded_write64_of_canWrite _ e.state.mem sp1 (e.state.readReg64 (.gpr 29#5)) hcl_caller0 (hcw0 48 (by omega) (by omega)))
      hcw1_8
  have hs1_callee : (Arm64.Program.ofWords calleeBase cWords.toList).CodeLoaded s1.mem := by
    rw [hs1_mem_eq]
    exact codeLoaded_write64_of_canWrite _ _ (sp1 + 8#64) (e.state.readReg64 (.gpr 30#5))
      (codeLoaded_write64_of_canWrite _ e.state.mem sp1 (e.state.readReg64 (.gpr 29#5)) hcl_callee0 (hcw0 48 (by omega) (by omega)))
      hcw1_8
  -- Step 1: i1 = mov x29, sp
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [hprog]; exact fetch_caller_at e.base calleeBase s1.mem hs1_caller s1 rfl 1 (by omega) hs1_pc
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  have hs2_eq : s2 = (s1.writeReg64 (.gpr 29#5) sp1).advancePC := by
    rw [hs2_def, hprog]; unfold Arm64.Program.evalInst
    have hstep1 := exec_add_add_0
      (evalSvc (Arm64.Program.ofWords e.base (linkedWords e.base calleeBase)).svc)
      (.gpr 29#5) .sp s1
    have hsp1_r : s1.readReg64 .sp = sp1 := hs1_sp
    rw [hsp1_r] at hstep1
    exact hstep1
  have hs2_run : s2.status = .Running := by rw [hs2_eq]; exact hs1_run
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by
    rw [hs2_eq]; simp only [Arm64.State.advancePC, Arm64.State.writeReg64]; rw [hs1_pc, pc_step4]
  have hs2_sp : s2.sp = sp1 := by rw [hs2_eq]; exact hs1_sp
  have hs2_spAl : s2.spAligned = true := by unfold Arm64.State.spAligned; rw [hs2_sp]; exact hsp1_al
  have hs2_mem : s2.mem = s1.mem := by rw [hs2_eq]; rfl
  -- Step 2: i2 = stp x0, x1, [sp, #16]
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    rw [hprog]; exact fetch_caller_at e.base calleeBase s2.mem (hs2_mem ▸ hs1_caller) s2 rfl 2 (by omega) hs2_pc
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
  have hs3_x0 : s2.readReg64 (.gpr 0#5) = addr a.store := by
    rw [hs2_eq, advancePC_readReg64, writeReg64_readReg64_diff _ 29#5 0#5 _ (by decide), hs1_eq]
    exact hx0_0
  have hs3_x1 : s2.readReg64 (.gpr 1#5) = addr a.slot := by
    rw [hs2_eq, advancePC_readReg64, writeReg64_readReg64_diff _ 29#5 1#5 _ (by decide), hs1_eq]
    exact hx1_0
  have hs3_x2 : s2.readReg64 (.gpr 2#5) = addr a.current_time_ms := by
    rw [hs2_eq, advancePC_readReg64, writeReg64_readReg64_diff _ 29#5 2#5 _ (by decide), hs1_eq]
    exact hx2_0
  have hcw2_0 : s2.mem.canWrite (sp1 + 16#64) 8 = true := by
    rw [hs2_mem, canWrite_of_perm_eq hs1_perm]
    rw [show sp1 + 16#64 = sp0 - 32#64 from bv_sub48_add_16 sp0]
    exact hcw0 32 (by omega) (by omega)
  have hcw2_1 : s2.mem.canWrite (sp1 + 16#64 + 8#64) 8 = true := by
    rw [hs2_mem, canWrite_of_perm_eq hs1_perm]
    rw [show sp1 + 16#64 = sp0 - 32#64 from bv_sub48_add_16 sp0, bv_sub32_add_8 sp0]
    exact hcw0 24 (by omega) (by omega)
  have hcw2_0_s2 : s2.mem.canWrite (s2.sp + 16#64) 8 = true := by rw [hs2_sp]; exact hcw2_0
  have hcw2_1_s2 : s2.mem.canWrite (s2.sp + 16#64 + 8#64) 8 = true := by rw [hs2_sp]; exact hcw2_1
  have hs3_eq : s3 = (s2.setMem ((s2.mem.write64 (sp0 - 32#64) (addr a.store)).write64
      (sp0 - 24#64) (addr a.slot))).advancePC := by
    rw [hs3_def, hprog]; unfold Arm64.Program.evalInst
    have hstep2 := exec_stp_off
      (evalSvc (Arm64.Program.ofWords e.base (linkedWords e.base calleeBase)).svc)
      0#5 1#5 s2 16#64 hs2_spAl hcw2_0_s2 hcw2_1_s2
    rw [hs2_sp, hs3_x0, hs3_x1, bv_sub48_add_16 sp0, bv_sub32_add_8 sp0] at hstep2
    exact hstep2
  have hs3_run : s3.status = .Running := by rw [hs3_eq]; exact hs2_run
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by
    rw [hs3_eq]; simp only [Arm64.State.advancePC, Arm64.State.setMem]; rw [hs2_pc, pc_step4]
  have hs3_sp : s3.sp = sp1 := by rw [hs3_eq]; exact hs2_sp
  have hs3_spAl : s3.spAligned = true := by unfold Arm64.State.spAligned; rw [hs3_sp]; exact hsp1_al
  have hs3_mem_eq : s3.mem = (s2.mem.write64 (sp0 - 32#64) (addr a.store)).write64 (sp0 - 24#64) (addr a.slot) := by
    rw [hs3_eq, advancePC_mem, setMem_mem]
  have hs3_perm : ∀ p, s3.mem.perm p = e.state.mem.perm p := fun p => by
    rw [hs3_mem_eq, perm_write64, perm_write64, hs2_mem, hs1_perm]
  have hs3_lazy : ∀ p, e.state.mem.isLazyFree p = false → s3.mem.isLazyFree p = false := fun p hp => by
    rw [hs3_mem_eq]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ (hs2_mem ▸ hs1_lazy p hp))
  have hcw2_1' : (s2.mem.write64 (sp0 - 32#64) (addr a.store)).canWrite (sp0 - 24#64) 8 = true := by
    rw [canWrite_of_perm_eq (fun p => perm_write64 s2.mem (sp0 - 32#64) p (addr a.store))]
    rw [← bv_sub32_add_8 sp0, ← bv_sub48_add_16 sp0]
    exact hcw2_1
  have hcw2_0' : s2.mem.canWrite (sp0 - 32#64) 8 = true := by
    rw [← bv_sub48_add_16 sp0]; exact hcw2_0
  have hs3_caller : (Arm64.Program.ofWords e.base (linkedWords e.base calleeBase)).CodeLoaded s3.mem := by
    rw [hs3_mem_eq]
    exact codeLoaded_write64_of_canWrite _ _ (sp0 - 24#64) (addr a.slot)
      (codeLoaded_write64_of_canWrite _ s2.mem (sp0 - 32#64) (addr a.store) (hs2_mem ▸ hs1_caller) hcw2_0')
      hcw2_1'
  have hs3_callee : (Arm64.Program.ofWords calleeBase cWords.toList).CodeLoaded s3.mem := by
    rw [hs3_mem_eq]
    exact codeLoaded_write64_of_canWrite _ _ (sp0 - 24#64) (addr a.slot)
      (codeLoaded_write64_of_canWrite _ s2.mem (sp0 - 32#64) (addr a.store) (hs2_mem ▸ hs1_callee) hcw2_0')
      hcw2_1'
  -- Step 3: i3 = str x2, [sp, #32]
  have hf3 : e.prog.fetchMem s3.mem s3.pc = some i3 := by
    rw [hprog]; exact fetch_caller_at e.base calleeBase s3.mem hs3_caller s3 rfl 3 (by omega) hs3_pc
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = e.prog.evalInst i3 s3 := ⟨_, rfl⟩
  have hcw3 : s3.mem.canWrite (sp1 + 32#64) 8 = true := by
    rw [canWrite_of_perm_eq hs3_perm]
    rw [show sp1 + 32#64 = sp0 - 16#64 from bv_sub48_add_32 sp0]
    exact hcw0 16 (by omega) (by omega)
  have hs3_x2_s3 : s3.readReg64 (.gpr 2#5) = addr a.current_time_ms := by
    rw [hs3_eq]; exact hs3_x2
  have hcw3_s3 : s3.mem.canWrite (s3.sp + 32#64) 8 = true := by rw [hs3_sp]; exact hcw3
  have hs4_eq : s4 = (s3.setMem (s3.mem.write64 (sp0 - 16#64) (addr a.current_time_ms))).advancePC := by
    rw [hs4_def, hprog]; unfold Arm64.Program.evalInst
    have hstep3 := exec_str_sp_x64
      (evalSvc (Arm64.Program.ofWords e.base (linkedWords e.base calleeBase)).svc)
      2#5 32#64 s3 hs3_spAl hcw3_s3
    rw [hs3_sp, hs3_x2_s3, bv_sub48_add_32 sp0] at hstep3
    exact hstep3
  have hs4_run : s4.status = .Running := by rw [hs4_eq]; exact hs3_run
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by
    rw [hs4_eq]; simp only [Arm64.State.advancePC, Arm64.State.setMem]; rw [hs3_pc, pc_step4]
  have hs4_sp : s4.sp = sp1 := by rw [hs4_eq]; exact hs3_sp
  have hs4_mem_eq : s4.mem = s3.mem.write64 (sp0 - 16#64) (addr a.current_time_ms) := by
    rw [hs4_eq, advancePC_mem, setMem_mem]
  have hs4_perm : ∀ p, s4.mem.perm p = e.state.mem.perm p := fun p => by
    rw [hs4_mem_eq, perm_write64, hs3_perm]
  have hs4_lazy : ∀ p, e.state.mem.isLazyFree p = false → s4.mem.isLazyFree p = false := fun p hp => by
    rw [hs4_mem_eq]; exact isLazyFree_write64_false _ _ _ _ (hs3_lazy p hp)
  have hcw3' : s3.mem.canWrite (sp0 - 16#64) 8 = true := by
    rw [← bv_sub48_add_32 sp0]; exact hcw3
  have hs4_caller : (Arm64.Program.ofWords e.base (linkedWords e.base calleeBase)).CodeLoaded s4.mem := by
    rw [hs4_mem_eq]; exact codeLoaded_write64_of_canWrite _ s3.mem (sp0 - 16#64) (addr a.current_time_ms) hs3_caller hcw3'
  have hs4_callee : (Arm64.Program.ofWords calleeBase cWords.toList).CodeLoaded s4.mem := by
    rw [hs4_mem_eq]; exact codeLoaded_write64_of_canWrite _ s3.mem (sp0 - 16#64) (addr a.current_time_ms) hs3_callee hcw3'
  -- Step 4: i4 = mov x3, x2
  have hf4 : e.prog.fetchMem s4.mem s4.pc = some i4 := by
    rw [hprog]; exact fetch_caller_at e.base calleeBase s4.mem hs4_caller s4 rfl 4 (by omega) hs4_pc
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = e.prog.evalInst i4 s4 := ⟨_, rfl⟩
  have hs4_x2 : s4.readReg64 (.gpr 2#5) = addr a.current_time_ms := by
    rw [hs4_eq]; exact hs3_x2_s3
  have hs5_eq : s5 = (s4.writeReg64 (.gpr 3#5) (addr a.current_time_ms)).advancePC := by
    rw [hs5_def, hprog]; unfold Arm64.Program.evalInst
    simpa [i4, hs4_x2] using exec_orr_mov_64 _ (.gpr 3#5) (.gpr 2#5) s4
  have hs5_run : s5.status = .Running := by rw [hs5_eq]; exact hs4_run
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by
    rw [hs5_eq]; simp only [Arm64.State.advancePC, Arm64.State.writeReg64]; rw [hs4_pc, pc_step4]
  have hs5_sp : s5.sp = sp1 := by rw [hs5_eq]; exact hs4_sp
  have hs5_mem : s5.mem = s4.mem := by rw [hs5_eq]; rfl
  -- Step 5: i5 = mov x2, #0
  have hf5 : e.prog.fetchMem s5.mem s5.pc = some i5 := by
    rw [hprog]; exact fetch_caller_at e.base calleeBase s5.mem (hs5_mem ▸ hs4_caller) s5 rfl 5 (by omega) hs5_pc
  obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = e.prog.evalInst i5 s5 := ⟨_, rfl⟩
  have hs6_eq : s6 = (s5.writeReg64 (.gpr 2#5) 0#64).advancePC := by
    rw [hs6_def, hprog]; unfold Arm64.Program.evalInst
    simpa [i5] using exec_movz_64 _ (.gpr 2#5) 0#16 s5
  have hs6_run : s6.status = .Running := by rw [hs6_eq]; exact hs5_run
  have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 6) := by
    rw [hs6_eq]; simp only [Arm64.State.advancePC, Arm64.State.writeReg64]; rw [hs5_pc, pc_step4]
  have hs6_sp : s6.sp = sp1 := by rw [hs6_eq]; exact hs5_sp
  have hs6_mem : s6.mem = s4.mem := by rw [hs6_eq]; exact hs5_mem
  -- Step 6: i6 = bl calleeBase
  have hf6 : e.prog.fetchMem s6.mem s6.pc = some i6 := by
    rw [hprog]; exact fetch_caller_at e.base calleeBase s6.mem (hs6_mem ▸ hs4_caller) s6 rfl 6 (by omega) hs6_pc
  obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = e.prog.evalInst i6 s6 := ⟨_, rfl⟩
  have hs7_eq : s7 = (s6.writeReg64 (.gpr 30#5) (e.base + 28#64)).setPC calleeBase := by
    rw [hs7_def, hprog]; unfold Arm64.Program.evalInst
    have hpc6' : s6.pc + 4#64 = e.base + 28#64 := by rw [hs6_pc]; exact bv_add24_4 e.base
    have htgt : s6.pc + (((callImm (e.base + 24#64) calleeBase).signExtend 64) <<< 2) = calleeBase := by
      rw [hs6_pc]; exact callReach_add hreach1
    have hstep6 := exec_bl (evalSvc (Arm64.Program.ofWords e.base (linkedWords e.base calleeBase)).svc)
      (((callImm (e.base + 24#64) calleeBase).signExtend 64) <<< 2) s6
    rw [hpc6', htgt] at hstep6
    exact hstep6
  have hs7_run : s7.status = .Running := by rw [hs7_eq]; exact hs6_run
  have hs7_pc : s7.pc = calleeBase := by rw [hs7_eq]; rfl
  have hs7_sp : s7.sp = sp1 := by rw [hs7_eq]; exact hs6_sp
  have hs7_mem : s7.mem = s4.mem := by rw [hs7_eq]; exact hs6_mem
  have hs7_x0 : s7.readReg64 (.gpr 0#5) = addr a.store := by
    rw [hs7_eq, setPC_readReg64, writeReg64_readReg64_diff _ 30#5 0#5 _ (by decide),
      hs6_eq, advancePC_readReg64, writeReg64_readReg64_diff _ 2#5 0#5 _ (by decide),
      hs5_eq, advancePC_readReg64, writeReg64_readReg64_diff _ 3#5 0#5 _ (by decide),
      hs4_eq, advancePC_readReg64, setMem_readReg64,
      hs3_eq, advancePC_readReg64, setMem_readReg64, hs3_x0]
  have hs7_x1 : s7.readReg64 (.gpr 1#5) = addr a.slot := by
    rw [hs7_eq, setPC_readReg64, writeReg64_readReg64_diff _ 30#5 1#5 _ (by decide),
      hs6_eq, advancePC_readReg64, writeReg64_readReg64_diff _ 2#5 1#5 _ (by decide),
      hs5_eq, advancePC_readReg64, writeReg64_readReg64_diff _ 3#5 1#5 _ (by decide),
      hs4_eq, advancePC_readReg64, setMem_readReg64,
      hs3_eq, advancePC_readReg64, setMem_readReg64, hs3_x1]
  have hs7_x2 : s7.readReg64 (.gpr 2#5) = 0#64 := by
    rw [hs7_eq, setPC_readReg64, writeReg64_readReg64_diff _ 30#5 2#5 _ (by decide),
      hs6_eq, advancePC_readReg64, writeReg64_readReg64_same _ 2#5 (by decide)]
  have hs7_x3 : s7.readReg64 (.gpr 3#5) = addr a.current_time_ms := by
    rw [hs7_eq, setPC_readReg64, writeReg64_readReg64_diff _ 30#5 3#5 _ (by decide),
      hs6_eq, advancePC_readReg64, writeReg64_readReg64_diff _ 2#5 3#5 _ (by decide),
      hs5_eq, advancePC_readReg64, writeReg64_readReg64_same _ 3#5 (by decide)]
  have hs7_x30 : s7.readReg64 (.gpr 30#5) = e.base + 28#64 := by
    rw [hs7_eq, setPC_readReg64, writeReg64_readReg64_same _ 30#5 (by decide)]
  have hs7_x18 : s7.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
    rw [hs7_eq]; change (s6.writeReg64 (.gpr 30#5) _).readReg64 (.gpr 18#5) = _
    rw [writeReg64_readReg64_diff _ 30#5 18#5 _ (by decide), hs6_eq, advancePC_readReg64,
      writeReg64_readReg64_diff _ 2#5 18#5 _ (by decide), hs5_eq, advancePC_readReg64,
      writeReg64_readReg64_diff _ 3#5 18#5 _ (by decide), hs4_eq, advancePC_readReg64, setMem_readReg64,
      hs3_eq, advancePC_readReg64, setMem_readReg64, hs2_eq, advancePC_readReg64,
      writeReg64_readReg64_diff _ 29#5 18#5 _ (by decide), hs1_eq, advancePC_readReg64]
    rfl
  have hs7_cs : ∀ k, 19 ≤ k → k ≤ 28 → s7.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hne (c : Nat) (hc : c ∈ [2, 3, 29, 30]) : BitVec.ofNat 5 k ≠ BitVec.ofNat 5 c := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> intro heq <;>
        (have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega)
    rw [hs7_eq]; change (s6.writeReg64 (.gpr 30#5) _).readReg64 (.gpr (BitVec.ofNat 5 k)) = _
    rw [writeReg64_readReg64_diff _ 30#5 _ _ (hne 30 (by simp)), hs6_eq, advancePC_readReg64,
      writeReg64_readReg64_diff _ 2#5 _ _ (hne 2 (by simp)), hs5_eq, advancePC_readReg64,
      writeReg64_readReg64_diff _ 3#5 _ _ (hne 3 (by simp)), hs4_eq, advancePC_readReg64, setMem_readReg64,
      hs3_eq, advancePC_readReg64, setMem_readReg64, hs2_eq, advancePC_readReg64,
      writeReg64_readReg64_diff _ 29#5 _ _ (hne 29 (by simp)), hs1_eq, advancePC_readReg64]
    rfl
  have hs7_nonstk : ∀ p, ¬Contract.stack e p → s7.mem.read8 p = e.state.mem.read8 p := by
    intro p hp
    rw [hs7_mem, hs4_mem_eq,
      read8_write64_ne_of_forall _ _ _ _ (hnot_stk_out 16 (by omega) (by omega) p hp),
      hs3_mem_eq,
      read8_write64_ne_of_forall _ _ _ _ (hnot_stk_out 24 (by omega) (by omega) p hp),
      read8_write64_ne_of_forall _ _ _ _ (hnot_stk_out 32 (by omega) (by omega) p hp),
      hs2_mem, hs1_mem_eq,
      read8_write64_ne_of_forall _ _ _ _ (by rw [show sp1 + 8#64 = sp0 - 40#64 from bv_sub48_add_8 sp0]; exact hnot_stk_out 40 (by omega) (by omega) p hp),
      read8_write64_ne_of_forall _ _ _ _ (hnot_stk_out 48 (by omega) (by omega) p hp)]
  have hs7_store : ∀ p, Within a.store IsWithinSlotRange.STORE_FIXED p → s7.mem.read8 p = m p := by
    intro p hp
    have hns : ¬Contract.stack e p := fun hs => (hadm.stackApart p hs).2.1 hp
    rw [hs7_nonstk p hns, hadm.memory p]
  have hs7_slot_store : s7.mem.read64 (sp0 - 32#64) = addr a.store := by
    rw [hs7_mem, hs4_mem_eq,
      read64_write64_ne _ _ _ _ (bv_sub_slot_ne sp0 (by omega) (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) · · · · h48),
      hs3_mem_eq,
      read64_write64_ne _ _ _ _ (bv_sub_slot_ne sp0 (by omega) (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) · · · · h48),
      read64_write64]
  have hs7_slot_slot : s7.mem.read64 (sp0 - 24#64) = addr a.slot := by
    rw [hs7_mem, hs4_mem_eq,
      read64_write64_ne _ _ _ _ (bv_sub_slot_ne sp0 (by omega) (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) · · · · h48),
      hs3_mem_eq, read64_write64]
  have hs7_slot_time : s7.mem.read64 (sp0 - 16#64) = addr a.current_time_ms := by
    rw [hs7_mem, hs4_mem_eq, read64_write64]
  have hs7_slot_fp : s7.mem.read64 sp1 = e.state.readReg64 (.gpr 29#5) := by
    rw [hs7_mem, hs4_mem_eq,
      read64_write64_ne _ _ _ _ (bv_sub_slot_ne sp0 (by omega) (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) · · · · h48),
      hs3_mem_eq,
      read64_write64_ne _ _ _ _ (bv_sub_slot_ne sp0 (by omega) (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) · · · · h48),
      read64_write64_ne _ _ _ _ (bv_sub_slot_ne sp0 (by omega) (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) · · · · h48),
      hs2_mem, hs1_mem_eq,
      read64_write64_ne _ _ _ _ (by rw [show sp1 + 8#64 = sp0 - 40#64 from bv_sub48_add_8 sp0]; exact bv_sub_slot_ne sp0 (by omega) (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) · · · · h48),
      read64_write64]
  have hs7_slot_lr : s7.mem.read64 (sp1 + 8#64) = e.state.readReg64 (.gpr 30#5) := by
    rw [hs7_mem, hs4_mem_eq,
      read64_write64_ne _ _ _ _ (by rw [show sp1 + 8#64 = sp0 - 40#64 from bv_sub48_add_8 sp0]; exact bv_sub_slot_ne sp0 (by omega) (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) · · · · h48),
      hs3_mem_eq,
      read64_write64_ne _ _ _ _ (by rw [show sp1 + 8#64 = sp0 - 40#64 from bv_sub48_add_8 sp0]; exact bv_sub_slot_ne sp0 (by omega) (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) · · · · h48),
      read64_write64_ne _ _ _ _ (by rw [show sp1 + 8#64 = sp0 - 40#64 from bv_sub48_add_8 sp0]; exact bv_sub_slot_ne sp0 (by omega) (by decide) (by omega) (by omega) (by decide) (by omega) (by omega) · · · · h48),
      hs2_mem, hs1_mem_eq, read64_write64]
  let evsPre := [e.mkEvent i0 e.state, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3,
    e.mkEvent i4 s4, e.mkEvent i5 s5, e.mkEvent i6 s6]
  have hevsPre_ev : ∀ ev ∈ evsPre, ev.low = sp1 ∨ ev.low = sp0 := by
    intro ev hev
    simp only [evsPre, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hmk] <;> dsimp only [mkEvent]
    · exact Or.inr rfl
    · exact Or.inl hs1_sp
    · exact Or.inl hs2_sp
    · exact Or.inl hs3_sp
    · exact Or.inl hs4_sp
    · exact Or.inl hs5_sp
    · exact Or.inl hs6_sp
  have hevsPre_calls : Contract.calls e evsPre = ["lantern_is_within_slot_range"] := by
    simp only [evsPre, hmk]
    dsimp only [Contract.calls, List.filterMap_cons, List.filterMap_nil, mkEvent, i0, i1, i2, i3, i4, i5, i6]
    have htgt : s6.pc + (((callImm (e.base + 24#64) calleeBase).signExtend 64) <<< 2) = calleeBase := by
      rw [hs6_pc]; exact callReach_add hreach1
    simp [htgt, hcname]
  have hevsPre_acc : evsPre.flatMap Event.accesses =
      [⟨true, sp0 - 48#64, 8⟩, ⟨true, sp0 - 40#64, 8⟩,
       ⟨true, sp0 - 32#64, 8⟩, ⟨true, sp0 - 24#64, 8⟩,
       ⟨true, sp0 - 16#64, 8⟩] := by
    simp only [evsPre, hmk, mkEvent, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes, i0, i1, i2, i3, i4, i5, i6]
    have hsp0r : e.state.readReg64 .sp = sp0 := rfl
    have hsp2r : s2.readReg64 .sp = sp1 := hs2_sp
    have hsp3r : s3.readReg64 .sp = sp1 := hs3_sp
    rw [hsp0r, hsp2r, hsp3r, bv_sp_sub48_neg48 sp0, show sp0 - 48#64 + 8#64 = sp0 - 40#64 from bv_sub48_add_8 sp0,
      show sp1 + 16#64 = sp0 - 32#64 from bv_sub48_add_16 sp0, bv_sub32_add_8 sp0,
      show sp1 + 32#64 = sp0 - 16#64 from bv_sub48_add_32 sp0]
    simp
  have hpre_dataBytes_nil : ∀ w, Contract.dataBytes e w evsPre = [] := by
    intro w; apply dataBytes_eq_nil_of_acc
    intro acc hacc _ p hp
    rw [hevsPre_acc] at hacc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    left
    rcases hacc with rfl | rfl | rfl | rfl | rfl
    · exact hstk_in 48 j (by omega) (by omega) hj
    · exact hstk_in 40 j (by omega) (by omega) hj
    · exact hstk_in 32 j (by omega) (by omega) hj
    · exact hstk_in 24 j (by omega) (by omega) hj
    · exact hstk_in 16 j (by omega) (by omega) hj

  have hs7_caller : (Arm64.Program.ofWords e.base (linkedWords e.base calleeBase)).CodeLoaded s7.mem :=
    hs7_mem ▸ hs4_caller
  have hs7_callee : (Arm64.Program.ofWords calleeBase cWords.toList).CodeLoaded s7.mem :=
    hs7_mem ▸ hs4_callee
  have hs7_perm : ∀ p, s7.mem.perm p = e.state.mem.perm p := fun p => by
    rw [hs7_mem]; exact hs4_perm p
  have hs7_lazy : ∀ p, e.state.mem.isLazyFree p = false → s7.mem.isLazyFree p = false := fun p hp => by
    rw [hs7_mem]; exact hs4_lazy p hp
  have hpre_lift : ∀ {fFinal : Arm64.State} {evsPost : List Event},
      DWalk e.prog e.mkEvent 1 s7 fFinal evsPost →
      DWalk e.prog e.mkEvent 0 e.state fFinal (evsPre ++ evsPost) := by
    intro fFinal evsPost hpost
    dsimp only [evsPre]
    simp only [List.cons_append, List.nil_append]
    refine .step hrun0 hf0 (by simp [i0, isReturn]) ?_
    rw [depthAfter_flat 0 (by simp [i0, isReturn]) (by simp [i0, isCall]), ← hs1_def]
    refine .step hs1_run hf1 (by simp [i1, isReturn]) ?_
    rw [depthAfter_flat 0 (by simp [i1, isReturn]) (by simp [i1, isCall]), ← hs2_def]
    refine .step hs2_run hf2 (by simp [i2, isReturn]) ?_
    rw [depthAfter_flat 0 (by simp [i2, isReturn]) (by simp [i2, isCall]), ← hs3_def]
    refine .step hs3_run hf3 (by simp [i3, isReturn]) ?_
    rw [depthAfter_flat 0 (by simp [i3, isReturn]) (by simp [i3, isCall]), ← hs4_def]
    refine .step hs4_run hf4 (by simp [i4, isReturn]) ?_
    rw [depthAfter_flat 0 (by simp [i4, isReturn]) (by simp [i4, isCall]), ← hs5_def]
    refine .step hs5_run hf5 (by simp [i5, isReturn]) ?_
    rw [depthAfter_flat 0 (by simp [i5, isReturn]) (by simp [i5, isCall]), ← hs6_def]
    refine .step hs6_run hf6 (by simp [i6, isReturn]) ?_
    rw [depthAfter_call 0 (by simp [i6, isCall]), ← hs7_def]
    exact hpost
  exact ⟨calleeBase, s7, evsPre, hprog, hmk, hreach1, hreach2, hcname, hcallee_placed,
    h48, hsp1_al_nat, hsp1_al, hstk_in, hcr0,
    hs7_caller, hs7_callee, hs7_perm, hs7_lazy,
    hs7_run, hs7_pc, hs7_sp, hs7_x0, hs7_x1, hs7_x2, hs7_x3, hs7_x30, hs7_x18, hs7_cs,
    hs7_nonstk, hs7_store, hs7_slot_store, hs7_slot_slot, hs7_slot_time, hs7_slot_fp, hs7_slot_lr,
    hpre_lift, hevsPre_ev, hevsPre_calls, hpre_dataBytes_nil, rfl⟩

private theorem eval_fn
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Contract.Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ (evs : List Event) (f : Arm64.State),
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (Contract.stack e) m a (Contract.project e f evs) ∧
      Contract.Returned e f ∧
      ∃ (calleeBase : BitVec 64) (s7 s13 fc1 fc2 : Arm64.State) (evsC1 evsC2 : List Event),
        (Arm64.Program.ofWords calleeBase cWords.toList).CodeLoaded s7.mem ∧
        DWalk (Arm64.Program.ofWords calleeBase cWords.toList)
          Lantern.ARM64.lantern_is_within_slot_range.mkEv 0 s7 fc1 evsC1 ∧
        s7.pc = calleeBase ∧
        s7.readReg64 (.gpr 0#5) = addr a.store ∧
        s7.readReg64 (.gpr 1#5) = addr a.slot ∧
        s7.readReg64 (.gpr 2#5) = 0#64 ∧
        s7.readReg64 (.gpr 3#5) = addr a.current_time_ms ∧
        (∀ p, Within a.store IsWithinSlotRange.STORE_FIXED p → s7.mem.read8 p = m p) ∧
        ((IsWithinSlotRange.expectedFlag m (toCurrArgs a) ≠ 0 ∧
          Contract.dataBytes e false evs =
            ((evsC1.flatMap Event.accesses).filter (fun a => a.write == false) |>.flatMap DataAccess.addresses).filter
              (fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) ∧
          Contract.dataBytes e true evs = [] ∧
          Contract.calls e evs = ["lantern_is_within_slot_range"] ∧
          evs.length = 10 + evsC1.length) ∨
         (IsWithinSlotRange.expectedFlag m (toCurrArgs a) = 0 ∧
          (Arm64.Program.ofWords calleeBase cWords.toList).CodeLoaded s13.mem ∧
          DWalk (Arm64.Program.ofWords calleeBase cWords.toList)
            Lantern.ARM64.lantern_is_within_slot_range.mkEv 0 s13 fc2 evsC2 ∧
          s13.pc = calleeBase ∧
          s13.readReg64 (.gpr 0#5) = addr a.store ∧
          s13.readReg64 (.gpr 1#5) = addr (a.slot - 1) ∧
          s13.readReg64 (.gpr 2#5) = 0#64 ∧
          s13.readReg64 (.gpr 3#5) = addr a.current_time_ms ∧
          (∀ p, Within a.store IsWithinSlotRange.STORE_FIXED p → s13.mem.read8 p = m p) ∧
          Contract.dataBytes e false evs =
            (((evsC1.flatMap Event.accesses ++ evsC2.flatMap Event.accesses).filter (fun a => a.write == false))
              |>.flatMap DataAccess.addresses).filter
              (fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) ∧
          Contract.dataBytes e true evs = [] ∧
          Contract.calls e evs = ["lantern_is_within_slot_range", "lantern_is_within_slot_range"] ∧
          evs.length = 15 + evsC1.length + evsC2.length)) := by
  obtain ⟨calleeBase, s7, evsPre,
    hprog, hmk, hreach1, hreach2, hcname, hcallee_placed,
    h48, hsp1_al_nat, hsp1_al, hstk_in, hcr0,
    hs7_caller, hs7_callee, hs7_perm, hs7_lazy,
    hs7_run, hs7_pc, hs7_sp, hs7_x0, hs7_x1, hs7_x2, hs7_x3, hs7_x30, hs7_x18, hs7_cs,
    hs7_nonstk, hs7_store, hs7_slot_store, hs7_slot_slot, hs7_slot_time, hs7_slot_fp, hs7_slot_lr,
    hpre_lift, hevsPre_ev, hevsPre_calls, hpre_dataBytes_nil, hevsPre_len⟩ :=
    eval_pre_s7 e m a hent hfix hadm
  let sp0 := e.state.sp
  let sp1 := sp0 - 48#64
  let i12 := Arm64.Instr.bl (((callImm (e.base + 48#64) calleeBase).signExtend 64) <<< 2)
  -- Call 1: lantern_is_within_slot_range at s7
  let eC1 : Contract.Env :=
    { state := s7
      prog := Arm64.Program.ofWords calleeBase cWords.toList
      base := calleeBase
      textBytes := 4 * cWords.size
      calleeName := fun _ => ""
      mkEvent := Lantern.ARM64.lantern_is_within_slot_range.mkEv
      stackBytes := 0
      entryOffset := 0 }
  have hcEnt1 : IsWithinSlotRange.spec.entry s7.mem.read8 (toCurrArgs a) := by
    have hbase := IsCurrentOrNextSlot.entry_toCurr hent
    refine ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1, ?_, ?_⟩
    · have hdur : IsWithinSlotRange.slotDurationMs s7.mem.read8 (toCurrArgs a) =
          IsWithinSlotRange.slotDurationMs m (toCurrArgs a) :=
        u64At_eq_of_agree (by unfold IsWithinSlotRange.STORE_SLOT_DURATION_MS IsWithinSlotRange.STORE_CONFIG IsWithinSlotRange.CONFIG_SLOT_DURATION_MS IsWithinSlotRange.STORE_FIXED IsWithinSlotRange.CONFIG_SIZE; omega)
          hent.2.1 hs7_store
      rw [hdur]; exact hent.2.2.2.2.2.1
    · have hdisp : IsWithinSlotRange.disparity s7.mem.read8 (toCurrArgs a) =
          IsWithinSlotRange.disparity m (toCurrArgs a) :=
        u64At_eq_of_agree (by unfold IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY IsWithinSlotRange.STORE_CONFIG IsWithinSlotRange.CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY IsWithinSlotRange.STORE_FIXED IsWithinSlotRange.CONFIG_SIZE; omega)
          hent.2.1 hs7_store
      rw [hdisp]; exact hent.2.2.2.2.2.2
  have hcAdm1 : Lantern.ARM64.lantern_is_within_slot_range.machine.admissible eC1 s7.mem.read8 (toCurrArgs a) := by
    refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_⟩
    refine
      { loaded := hs7_callee
        placed := hcallee_placed
        running := hs7_run
        pc := by dsimp [eC1]; rw [hs7_pc, BitVec.add_zero]
        memory := fun _ => rfl
        argCount := by simp [Lantern.ARM64.lantern_is_within_slot_range.argsList, IsWithinSlotRange.argsList]
        argRegs := fun i hi => by
          have hi4 : i < 4 := by simpa [IsWithinSlotRange.argsList] using hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
          · exact hs7_x0
          · exact hs7_x1
          · exact hs7_x2
          · exact hs7_x3
        argFit := fun x hx => by
          simp only [IsWithinSlotRange.argsList, toCurrArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact hadm.argFit a.store (by simp [argsList, IsCurrentOrNextSlot.argsList])
          · exact hadm.argFit a.slot (by simp [argsList, IsCurrentOrNextSlot.argsList])
          · decide
          · exact hadm.argFit a.current_time_ms (by simp [argsList, IsCurrentOrNextSlot.argsList])
        spAligned := by dsimp [eC1]; rw [hs7_sp]; exact hsp1_al_nat
        stackBytes := rfl
        stackRoom := Nat.zero_le _
        stackApart := fun _ h => by dsimp only [Contract.stack, eC1] at h; omega
        dataApart := fun _ h => False.elim h
        stackPerm := fun _ h => by dsimp only [Contract.stack, eC1] at h; omega
        readPerm := fun p hp => by
          dsimp [eC1]
          exact canRead_of_perm_mono hs7_perm hs7_lazy p 1 (hadm.readPerm p hp)
        writePerm := fun _ h => False.elim h }
  obtain ⟨⟨fc1, runC1, evsC1, hwC1, rfl⟩, hForallC1⟩ :=
    Lantern.ARM64.lantern_is_within_slot_range.equal eC1 s7.mem.read8 (toCurrArgs a) hcEnt1 hcAdm1
  obtain ⟨hGC1, hRetC1⟩ := hForallC1 fc1 (Contract.project eC1 fc1 evsC1) ⟨evsC1, hwC1, rfl⟩
  change Arm64.State at fc1
  obtain ⟨hwC1_mk, hfc1_sp, hfc1_mem, hfc1_evs⟩ :=
    callee_dwalk_inv hwC1 0 (by omega) rfl (hs7_callee) (by rw [hs7_pc]; exact (BitVec.add_zero _).symm)
  have hfc1_reads_only : ∀ ev ∈ evsC1, ∀ acc ∈ ev.accesses,
      acc.write = false ∧ ∀ p ∈ acc.addresses, Within a.store IsWithinSlotRange.STORE_FIXED p :=
    callee_dwalk_reads_within hwC1 0 (by omega) rfl (hs7_callee)
      (by rw [hs7_pc]; exact (BitVec.add_zero _).symm) (fun _ _ => hs7_x0) hent.2.1
  have hfc1_run : fc1.status = .Running := hwC1.alive
  have hfc1_pc : fc1.pc = e.base + 28#64 := by
    have h1 := hRetC1.1; unfold Contract.ret at h1; dsimp [eC1, argReg] at h1; rw [h1, hs7_x30]
  have hfc1_sp' : fc1.sp = sp1 := by rw [hfc1_sp, hs7_sp]
  have hfc1_spAl : fc1.spAligned = true := by unfold Arm64.State.spAligned; rw [hfc1_sp']; exact hsp1_al
  have hfc1_mem' : fc1.mem = s7.mem := hfc1_mem
  have hfc1_x0_val : (fc1.readReg64 (.gpr 0#5)).toNat = IsWithinSlotRange.expectedFlag m (toCurrArgs a) := by
    have h1 : (fc1.readReg64 (.gpr 0#5)).toNat = IsWithinSlotRange.expectedFlag s7.mem.read8 (toCurrArgs a) := hGC1.result.2
    have hdur1 : IsWithinSlotRange.slotDurationMs s7.mem.read8 (toCurrArgs a) =
        IsWithinSlotRange.slotDurationMs m (toCurrArgs a) :=
      u64At_eq_of_agree (by unfold IsWithinSlotRange.STORE_SLOT_DURATION_MS IsWithinSlotRange.STORE_CONFIG IsWithinSlotRange.CONFIG_SLOT_DURATION_MS IsWithinSlotRange.STORE_FIXED IsWithinSlotRange.CONFIG_SIZE; omega)
        hent.2.1 hs7_store
    have hgen1 : IsWithinSlotRange.genesisTimeMs s7.mem.read8 (toCurrArgs a) =
        IsWithinSlotRange.genesisTimeMs m (toCurrArgs a) :=
      u64At_eq_of_agree (by unfold IsWithinSlotRange.STORE_GENESIS_TIME_MS IsWithinSlotRange.STORE_FIXED IsWithinSlotRange.CONFIG_SIZE; omega)
        hent.2.1 hs7_store
    have hdisp1 : IsWithinSlotRange.disparity s7.mem.read8 (toCurrArgs a) =
        IsWithinSlotRange.disparity m (toCurrArgs a) :=
      u64At_eq_of_agree (by unfold IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY IsWithinSlotRange.STORE_CONFIG IsWithinSlotRange.CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY IsWithinSlotRange.STORE_FIXED IsWithinSlotRange.CONFIG_SIZE; omega)
        hent.2.1 hs7_store
    rw [h1]
    exact expectedFlag_congr_mem _ _ (toCurrArgs a) hent.2.2.2.1 (by simp [toCurrArgs]) hent.2.2.2.2.1
      hdur1 hgen1 hdisp1
  have hfc1_x18 : fc1.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) :=
    hRetC1.2.2.2.trans hs7_x18
  have hfc1_cs : ∀ k, 19 ≤ k → k ≤ 28 → fc1.readReg64 (argReg k) = e.state.readReg64 (argReg k) :=
    fun k hk1 hk2 => (hRetC1.2.2.1 k hk1 (by omega)).trans (hs7_cs k hk1 hk2)
  have hfc1_len : evsC1.length ≤ 32 := hGC1.steps
  have hfc1_calls : Contract.calls e evsC1 = [] :=
    calls_eq_nil_of_all e evsC1 fun ev hev => (hfc1_evs ev hev).2
  have hc1_writes_nil : Contract.dataBytes e true evsC1 = [] := by
    apply dataBytes_eq_nil_of_acc
    intro acc hacc hw
    obtain ⟨ev, hev, hmem⟩ := List.mem_flatMap.mp hacc
    have hro := (hfc1_reads_only ev hev acc hmem).1
    rw [hw] at hro; cases hro
  -- Step 7: i7 = cbnz x0, +24
  have hf7 : e.prog.fetchMem fc1.mem fc1.pc = some i7 := by
    rw [hprog]; exact fetch_caller_at e.base calleeBase fc1.mem (hfc1_mem' ▸ hs7_caller) fc1 rfl 7 (by omega) hfc1_pc
  obtain ⟨s8, hs8_def⟩ : ∃ s8, s8 = e.prog.evalInst i7 fc1 := ⟨_, rfl⟩
  have hfc1_cr0 : fc1.mem.canRead fc1.sp 8 = true := by
    rw [hfc1_mem', hfc1_sp', canRead_of_perm_mono hs7_perm hs7_lazy]
    exact hcr0 48 (by omega) (by omega)
  have hfc1_cr1 : fc1.mem.canRead (fc1.sp + 8#64) 8 = true := by
    rw [hfc1_mem', hfc1_sp', canRead_of_perm_mono hs7_perm hs7_lazy]
    rw [show sp1 + 8#64 = sp0 - 40#64 from bv_sub48_add_8 sp0]
    exact hcr0 40 (by omega) (by omega)
  by_cases hcurr : IsWithinSlotRange.expectedFlag m (toCurrArgs a) ≠ 0
  · -- Branch 1
    have hx0_nz : fc1.readReg64 (.gpr 0#5) ≠ 0#64 := by
      intro hz; apply hcurr
      have := congrArg BitVec.toNat hz
      rw [hfc1_x0_val] at this; exact this
    have hs8_eq : s8 = fc1.setPC (e.base + BitVec.ofNat 64 (4 * 13)) := by
      rw [hs8_def, hprog]; unfold Arm64.Program.evalInst
      have hpc13 : fc1.pc + 24#64 = e.base + BitVec.ofNat 64 (4 * 13) := by
        rw [hfc1_pc]; exact bv_add28_24 e.base
      simpa [i7, hx0_nz, hpc13] using exec_cbnz _ 0#5 24#64 fc1
    have hs8_run : s8.status = .Running := by rw [hs8_eq]; exact hfc1_run
    have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 13) := by rw [hs8_eq]; rfl
    have hs8_sp : s8.sp = sp1 := by rw [hs8_eq]; exact hfc1_sp'
    have hs8_spAl : s8.spAligned = true := by unfold Arm64.State.spAligned; rw [hs8_sp]; exact hsp1_al
    have hs8_mem : s8.mem = s7.mem := by rw [hs8_eq]; exact hfc1_mem'
    -- Step 8: i13 = ldp x29, x30, [sp], #48
    have hf8 : e.prog.fetchMem s8.mem s8.pc = some i13 := by
      rw [hprog]; exact fetch_caller_at e.base calleeBase s8.mem (hs8_mem ▸ hs7_caller) s8 rfl 13 (by omega) hs8_pc
    obtain ⟨s9, hs9_def⟩ : ∃ s9, s9 = e.prog.evalInst i13 s8 := ⟨_, rfl⟩
    have hs9_eq : s9 = (((s8.writeReg64 (.gpr 29#5) (e.state.readReg64 (.gpr 29#5))).writeReg64 (.gpr 30#5)
        (e.state.readReg64 (.gpr 30#5))).writeReg64 .sp sp0).advancePC := by
      rw [hs9_def, hprog]; unfold Arm64.Program.evalInst
      have hcr8_0 : s8.mem.canRead s8.sp 8 = true := by rw [hs8_mem, hs8_sp, ← hfc1_mem', ← hfc1_sp']; exact hfc1_cr0
      have hcr8_1 : s8.mem.canRead (s8.sp + 8#64) 8 = true := by rw [hs8_mem, hs8_sp, ← hfc1_mem', ← hfc1_sp']; exact hfc1_cr1
      have hstep13 := exec_ldp_post_29_30 (evalSvc (Arm64.Program.ofWords e.base (linkedWords e.base calleeBase)).svc) s8 48#64 hs8_spAl hcr8_0 hcr8_1
      rw [hs8_mem, hs8_sp, hs7_slot_fp, hs7_slot_lr, bv_sub48_add_48] at hstep13
      exact hstep13
    have hs9_run : s9.status = .Running := by rw [hs9_eq]; exact hs8_run
    have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (4 * 14) := by
      rw [hs9_eq]; simp only [Arm64.State.advancePC, Arm64.State.writeReg64]; rw [hs8_pc, pc_step4]
    have hs9_sp : s9.sp = sp0 := by rw [hs9_eq]; rfl
    have hs9_mem : s9.mem = s7.mem := by rw [hs9_eq]; exact hs8_mem
    -- Step 9: i14 = ret x30
    have hf9 : e.prog.fetchMem s9.mem s9.pc = some i14 := by
      rw [hprog]; exact fetch_caller_at e.base calleeBase s9.mem (hs9_mem ▸ hs7_caller) s9 rfl 14 (by omega) hs9_pc
    obtain ⟨fFinal, hfFinal_def⟩ : ∃ fFinal, fFinal = e.prog.evalInst i14 s9 := ⟨_, rfl⟩
    have hfFinal_eq : fFinal = s9.setPC (e.state.readReg64 (.gpr 30#5)) := by
      rw [hfFinal_def, hprog]; unfold Arm64.Program.evalInst
      have hx30 : s9.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
        rw [hs9_eq, advancePC_readReg64, readReg64_writeReg64_sp, writeReg64_readReg64_same _ 30#5 (by decide)]
      simpa [i14, hx30] using exec_ret_30 (evalSvc (Arm64.Program.ofWords e.base (linkedWords e.base calleeBase)).svc) s9
    have hfFinal_run : fFinal.status = .Running := by rw [hfFinal_eq]; exact hs9_run
    have hfFinal_pc : fFinal.pc = Contract.ret e := by rw [hfFinal_eq]; rfl
    have hfFinal_sp : fFinal.sp = e.state.sp := by rw [hfFinal_eq]; exact hs9_sp
    have hfFinal_mem : fFinal.mem = s7.mem := by rw [hfFinal_eq]; exact hs9_mem
    have hfFinal_x0 : (fFinal.readReg64 (argReg 0)).toNat = expectedFlag m a := by
      have hx0f : fFinal.readReg64 (.gpr 0#5) = fc1.readReg64 (.gpr 0#5) := by
        rw [hfFinal_eq]; change s9.readReg64 (.gpr 0#5) = _
        rw [hs9_eq, advancePC_readReg64, readReg64_writeReg64_sp,
          writeReg64_readReg64_diff _ 30#5 0#5 _ (by decide),
          writeReg64_readReg64_diff _ 29#5 0#5 _ (by decide), hs8_eq]
        rfl
      rw [show (argReg 0 : Arm64.Reg) = .gpr 0#5 from rfl, hx0f, hfc1_x0_val,
        expectedFlag_eq_compose m a hent.2.2.1 hent.2.2.2.1 hent.2.2.2.2.1]
      have h1 : IsWithinSlotRange.expectedFlag m (toCurrArgs a) = 1 := by
        have := expectedFlag_lt_two m (toCurrArgs a); omega
      simp [h1]
    have hfFinal_ret : Contract.Returned e fFinal := by
      refine ⟨hfFinal_pc, hfFinal_sp, fun k hk1 hk2 => ?_, ?_⟩
      · rcases (by omega : (19 ≤ k ∧ k ≤ 28) ∨ k = 29) with ⟨hk1', hk2'⟩ | rfl
        · have hne (c : Nat) (hc : c ∈ [29, 30]) : BitVec.ofNat 5 k ≠ BitVec.ofNat 5 c := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl <;> intro heq <;>
              (have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega)
          rw [hfFinal_eq]; change s9.readReg64 (.gpr (BitVec.ofNat 5 k)) = _
          rw [hs9_eq, advancePC_readReg64, readReg64_writeReg64_sp,
            writeReg64_readReg64_diff _ 30#5 _ _ (hne 30 (by simp)),
            writeReg64_readReg64_diff _ 29#5 _ _ (hne 29 (by simp)), hs8_eq]
          exact hfc1_cs k hk1' hk2'
        · rw [hfFinal_eq]; change s9.readReg64 (.gpr 29#5) = _
          rw [hs9_eq, advancePC_readReg64, readReg64_writeReg64_sp,
            writeReg64_readReg64_diff _ 30#5 29#5 _ (by decide),
            writeReg64_readReg64_same _ 29#5 (by decide)]
          rfl
      · rw [hfFinal_eq]; change s9.readReg64 (.gpr 18#5) = _
        rw [hs9_eq, advancePC_readReg64, readReg64_writeReg64_sp,
          writeReg64_readReg64_diff _ 30#5 18#5 _ (by decide),
          writeReg64_readReg64_diff _ 29#5 18#5 _ (by decide), hs8_eq]
        exact hfc1_x18
    let evsTail := [e.mkEvent i7 fc1, e.mkEvent i13 s8, e.mkEvent i14 s9]
    let evsAll := evsPre ++ evsC1 ++ evsTail
    have hwTail : DWalk e.prog e.mkEvent 0 fc1 fFinal evsTail := by
      refine .step hfc1_run hf7 (by simp [i7, isReturn]) ?_
      have hda7 : depthAfter i7 0 = 0 := by simp [depthAfter, isCall, isReturn, i7]
      rw [hda7, ← hs8_def]
      refine .step hs8_run hf8 (by simp [i13, isReturn]) ?_
      have hda13 : depthAfter i13 0 = 0 := by simp [depthAfter, isCall, isReturn, i13]
      rw [hda13, ← hs9_def, hfFinal_def]
      exact .last hs9_run hf9 (by simp [i14, isReturn]) (by rw [← hfFinal_def]; exact hfFinal_run)
    have hwMid : DWalk e.prog e.mkEvent 1 s7 fFinal (evsC1 ++ evsTail) := by
      have hwC1' : DWalk (Arm64.Program.ofWords calleeBase cWords.toList) e.mkEvent 0 s7 fc1 evsC1 := by
        rw [hmk]; exact hwC1_mk
      have hwTail' : DWalk (Arm64.Program.ofWords e.base (linkedWords e.base calleeBase)) e.mkEvent (1 - 1) fc1 fFinal evsTail := by
        rw [← hprog]; exact hwTail
      rw [hprog]
      exact dwalk_compose_call (by omega) hwC1' hwTail'
    have hwAll : DWalk e.prog e.mkEvent 0 e.state fFinal evsAll := by
      dsimp only [evsAll]
      rw [List.append_assoc]
      exact hpre_lift hwMid
    have htail_ev : ∀ ev ∈ evsTail, ev.low = sp1 ∨ ev.low = sp0 := by
      intro ev hev
      simp only [evsTail, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl <;> rw [hmk] <;> dsimp only [mkEvent]
      · exact Or.inl hfc1_sp'
      · exact Or.inl hs8_sp
      · exact Or.inr hs9_sp
    have htail_acc : evsTail.flatMap Event.accesses =
        [⟨false, sp0 - 48#64, 8⟩, ⟨false, sp0 - 40#64, 8⟩] := by
      simp only [evsTail, hmk, mkEvent, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes, i7, i13, i14,
        Bool.false_eq_true, ↓reduceIte]
      have hsp8r : s8.readReg64 .sp = sp1 := hs8_sp
      rw [hsp8r, show sp1 = sp0 - 48#64 from rfl, bv_sub48_add_8 sp0]
      simp
    have htail_dataBytes_nil : ∀ w, Contract.dataBytes e w evsTail = [] := by
      intro w; apply dataBytes_eq_nil_of_acc
      intro acc hacc _ p hp
      rw [htail_acc] at hacc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      left
      rcases hacc with rfl | rfl
      · exact hstk_in 48 j (by omega) (by omega) hj
      · exact hstk_in 40 j (by omega) (by omega) hj
    have htail_calls : Contract.calls e evsTail = [] := by
      simp [evsTail, hmk, mkEvent, Contract.calls, i7, i13, i14]
    have hreads_eq : Contract.dataBytes e false evsAll =
        ((evsC1.flatMap Event.accesses).filter (fun a => a.write == false) |>.flatMap DataAccess.addresses).filter
          (fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) := by
      dsimp only [evsAll]
      rw [dataBytes_append, dataBytes_append,
        hpre_dataBytes_nil false, htail_dataBytes_nil false, List.nil_append, List.append_nil]
      rfl
    have hwrites_eq : Contract.dataBytes e true evsAll = [] := by
      dsimp only [evsAll]
      rw [dataBytes_append, dataBytes_append,
        hpre_dataBytes_nil true, htail_dataBytes_nil true, hc1_writes_nil, List.nil_append, List.nil_append]
    have hcalls_eq : Contract.calls e evsAll = ["lantern_is_within_slot_range"] := by
      dsimp only [evsAll]
      rw [calls_append, calls_append, hevsPre_calls, hfc1_calls, htail_calls, List.append_nil, List.append_nil]
    have hlen_eq : evsAll.length = 10 + evsC1.length := by
      simp only [evsAll, List.length_append, hevsPre_len, evsTail, List.length_cons, List.length_nil]
      omega
    have hGuar : spec.Guarantees .arm64 stepBound (Contract.stack e) m a (Contract.project e fFinal evsAll) := by
      refine
        { result := hfFinal_x0
          writes := fun p hp => by
            change p ∈ Contract.dataBytes e true evsAll at hp
            rw [hwrites_eq] at hp; cases hp
          reads := fun p hp => by
            change p ∈ Contract.dataBytes e false evsAll at hp
            rw [hreads_eq] at hp
            rw [List.mem_filter] at hp
            obtain ⟨acc, hacc', hp'⟩ := List.mem_flatMap.mp hp.1
            rw [List.mem_filter] at hacc'
            obtain ⟨ev, hev, hmem⟩ := List.mem_flatMap.mp hacc'.1
            exact Or.inl ((hfc1_reads_only ev hev acc hmem).2 p hp')
          unchanged := fun p _ _ hns => by
            change fFinal.mem.read8 p = m p
            rw [hfFinal_mem, hs7_nonstk p hns, hadm.memory p]
          rollback := fun _ p hst => by cases hst
          noFailedEffects := fun _ => rfl
          calls := fun c hc => by
            dsimp only [Contract.project] at hc
            rw [hcalls_eq] at hc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            subst hc; simp [spec, IsCurrentOrNextSlot.spec]
          stack := by
            change Contract.stackUse e evsAll ≤ spec.stackBound .arm64 m a
            apply stackUse_le_of_all
            intro ev hev
            dsimp only [evsAll] at hev
            simp only [List.mem_append] at hev
            rcases hev with (h | h) | h
            · rcases hevsPre_ev ev h with hlow | hlow
              · rw [hlow]; change (sp0 - sp1).toNat ≤ 48; rw [bv_sub_sub48]; decide
              · rw [hlow, BitVec.sub_self]; exact Nat.zero_le _
            · rw [(hfc1_evs ev h).1, hs7_sp]; change (sp0 - sp1).toNat ≤ 48; rw [bv_sub_sub48]; decide
            · rcases htail_ev ev h with hlow | hlow
              · rw [hlow]; change (sp0 - sp1).toNat ≤ 48; rw [bv_sub_sub48]; decide
              · rw [hlow, BitVec.sub_self]; exact Nat.zero_le _
          steps := by
            change evsAll.length ≤ stepBound m a
            rw [hlen_eq]; unfold stepBound; omega
          effects := rfl }
    exact ⟨evsAll, fFinal, hwAll, hGuar, hfFinal_ret,
      calleeBase, s7, s7, fc1, fc1, evsC1, [], hs7_callee, hwC1, hs7_pc,
      hs7_x0, hs7_x1, hs7_x2, hs7_x3, hs7_store,
      Or.inl ⟨hcurr, hreads_eq, hwrites_eq, hcalls_eq, hlen_eq⟩⟩
  · -- Branch 2
    have hcurr0 : IsWithinSlotRange.expectedFlag m (toCurrArgs a) = 0 := by omega
    have hx0_z : fc1.readReg64 (.gpr 0#5) = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [hfc1_x0_val, hcurr0]; rfl
    have hs8_eq : s8 = fc1.advancePC := by
      rw [hs8_def, hprog]; unfold Arm64.Program.evalInst
      simpa [i7, hx0_z] using exec_cbnz _ 0#5 24#64 fc1
    have hs8_run : s8.status = .Running := by rw [hs8_eq]; exact hfc1_run
    have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 8) := by
      rw [hs8_eq]; simp only [Arm64.State.advancePC]; rw [hfc1_pc]; exact bv_add28_4 e.base
    have hs8_sp : s8.sp = sp1 := by rw [hs8_eq]; exact hfc1_sp'
    have hs8_spAl : s8.spAligned = true := by unfold Arm64.State.spAligned; rw [hs8_sp]; exact hsp1_al
    have hs8_mem : s8.mem = s7.mem := by rw [hs8_eq]; exact hfc1_mem'
    -- Step 8: i8 = ldp x0, x1, [sp, #16]
    have hf8 : e.prog.fetchMem s8.mem s8.pc = some i8 := by
      rw [hprog]; exact fetch_caller_at e.base calleeBase s8.mem (hs8_mem ▸ hs7_caller) s8 rfl 8 (by omega) hs8_pc
    obtain ⟨s9, hs9_def⟩ : ∃ s9, s9 = e.prog.evalInst i8 s8 := ⟨_, rfl⟩
    have hcr8_0 : s8.mem.canRead (s8.sp + 16#64) 8 = true := by
      rw [hs8_mem, hs8_sp, canRead_of_perm_mono hs7_perm hs7_lazy]
      rw [bv_sub48_add_16 sp0]; exact hcr0 32 (by omega) (by omega)
    have hcr8_1 : s8.mem.canRead (s8.sp + 16#64 + 8#64) 8 = true := by
      rw [hs8_mem, hs8_sp, canRead_of_perm_mono hs7_perm hs7_lazy]
      rw [bv_sub48_add_16 sp0, bv_sub32_add_8 sp0]; exact hcr0 24 (by omega) (by omega)
    have hs9_eq : s9 = ((s8.writeReg64 (.gpr 0#5) (addr a.store)).writeReg64 (.gpr 1#5) (addr a.slot)).advancePC := by
      rw [hs9_def, hprog]; unfold Arm64.Program.evalInst
      have hstep8 := exec_ldp_off (evalSvc (Arm64.Program.ofWords e.base (linkedWords e.base calleeBase)).svc) 0#5 1#5 s8 16#64 hs8_spAl hcr8_0 hcr8_1
      rw [hs8_mem, hs8_sp, bv_sub48_add_16 sp0, hs7_slot_store, bv_sub32_add_8 sp0, hs7_slot_slot] at hstep8
      exact hstep8
    have hs9_run : s9.status = .Running := by rw [hs9_eq]; exact hs8_run
    have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (4 * 9) := by
      rw [hs9_eq]; simp only [Arm64.State.advancePC, Arm64.State.writeReg64]; rw [hs8_pc, pc_step4]
    have hs9_sp : s9.sp = sp1 := by rw [hs9_eq]; exact hs8_sp
    have hs9_spAl : s9.spAligned = true := by unfold Arm64.State.spAligned; rw [hs9_sp]; exact hsp1_al
    have hs9_mem : s9.mem = s7.mem := by rw [hs9_eq]; exact hs8_mem
    -- Step 9: i9 = sub x1, x1, #1
    have hf9 : e.prog.fetchMem s9.mem s9.pc = some i9 := by
      rw [hprog]; exact fetch_caller_at e.base calleeBase s9.mem (hs9_mem ▸ hs7_caller) s9 rfl 9 (by omega) hs9_pc
    obtain ⟨s10, hs10_def⟩ : ∃ s10, s10 = e.prog.evalInst i9 s9 := ⟨_, rfl⟩
    have hs9_x1 : s9.readReg64 (.gpr 1#5) = addr a.slot := by
      rw [hs9_eq, advancePC_readReg64, writeReg64_readReg64_same _ 1#5 (by decide)]
    have hs10_eq : s10 = (s9.writeReg64 (.gpr 1#5) (addr (a.slot - 1))).advancePC := by
      rw [hs10_def, hprog]; unfold Arm64.Program.evalInst
      have hsub1 : addr a.slot - 1#64 = addr (a.slot - 1) := by
        unfold addr
        have hpos : 0 < a.slot := hent.2.2.1
        have hlt : a.slot < 2 ^ 64 := hent.2.2.2.1
        have hle1 : (1#64 : BitVec 64) ≤ BitVec.ofNat 64 a.slot := by
          show 1 ≤ (BitVec.ofNat 64 a.slot).toNat
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hpos
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub_of_le hle1, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : a.slot - 1 < 2 ^ 64),
          show (1#64 : BitVec 64).toNat = 1 from rfl]
      simpa [i9, hs9_x1, hsub1] using exec_sub_imm1 _ 1#5 1#5 s9
    have hs10_run : s10.status = .Running := by rw [hs10_eq]; exact hs9_run
    have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (4 * 10) := by
      rw [hs10_eq]; simp only [Arm64.State.advancePC, Arm64.State.writeReg64]; rw [hs9_pc, pc_step4]
    have hs10_sp : s10.sp = sp1 := by rw [hs10_eq]; exact hs9_sp
    have hs10_spAl : s10.spAligned = true := by unfold Arm64.State.spAligned; rw [hs10_sp]; exact hsp1_al
    have hs10_mem : s10.mem = s7.mem := by rw [hs10_eq]; exact hs9_mem
    -- Step 10: i10 = mov x2, #0
    have hf10 : e.prog.fetchMem s10.mem s10.pc = some i10 := by
      rw [hprog]; exact fetch_caller_at e.base calleeBase s10.mem (hs10_mem ▸ hs7_caller) s10 rfl 10 (by omega) hs10_pc
    obtain ⟨s11, hs11_def⟩ : ∃ s11, s11 = e.prog.evalInst i10 s10 := ⟨_, rfl⟩
    have hs11_eq : s11 = (s10.writeReg64 (.gpr 2#5) 0#64).advancePC := by
      rw [hs11_def, hprog]; unfold Arm64.Program.evalInst
      simpa [i10] using exec_movz_64 _ (.gpr 2#5) 0#16 s10
    have hs11_run : s11.status = .Running := by rw [hs11_eq]; exact hs10_run
    have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 (4 * 11) := by
      rw [hs11_eq]; simp only [Arm64.State.advancePC, Arm64.State.writeReg64]; rw [hs10_pc, pc_step4]
    have hs11_sp : s11.sp = sp1 := by rw [hs11_eq]; exact hs10_sp
    have hs11_spAl : s11.spAligned = true := by unfold Arm64.State.spAligned; rw [hs11_sp]; exact hsp1_al
    have hs11_mem : s11.mem = s7.mem := by rw [hs11_eq]; exact hs10_mem
    -- Step 11: i11 = ldr x3, [sp, #32]
    have hf11 : e.prog.fetchMem s11.mem s11.pc = some i11 := by
      rw [hprog]; exact fetch_caller_at e.base calleeBase s11.mem (hs11_mem ▸ hs7_caller) s11 rfl 11 (by omega) hs11_pc
    obtain ⟨s12, hs12_def⟩ : ∃ s12, s12 = e.prog.evalInst i11 s11 := ⟨_, rfl⟩
    have hcr11 : s11.mem.canRead (s11.sp + 32#64) 8 = true := by
      rw [hs11_mem, hs11_sp, canRead_of_perm_mono hs7_perm hs7_lazy]
      rw [bv_sub48_add_32 sp0]; exact hcr0 16 (by omega) (by omega)
    have hs12_eq : s12 = (s11.writeReg64 (.gpr 3#5) (addr a.current_time_ms)).advancePC := by
      rw [hs12_def, hprog]; unfold Arm64.Program.evalInst
      have hstep11 := exec_ldr_sp_x64 (evalSvc (Arm64.Program.ofWords e.base (linkedWords e.base calleeBase)).svc) 3#5 32#64 s11 hs11_spAl hcr11
      rw [hs11_mem, hs11_sp, bv_sub48_add_32 sp0, hs7_slot_time] at hstep11
      exact hstep11
    have hs12_run : s12.status = .Running := by rw [hs12_eq]; exact hs11_run
    have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 (4 * 12) := by
      rw [hs12_eq]; simp only [Arm64.State.advancePC, Arm64.State.writeReg64]; rw [hs11_pc, pc_step4]
    have hs12_sp : s12.sp = sp1 := by rw [hs12_eq]; exact hs11_sp
    have hs12_mem : s12.mem = s7.mem := by rw [hs12_eq]; exact hs11_mem
    -- Step 12: i12 = bl calleeBase
    have hf12 : e.prog.fetchMem s12.mem s12.pc = some i12 := by
      rw [hprog]; exact fetch_caller_at e.base calleeBase s12.mem (hs12_mem ▸ hs7_caller) s12 rfl 12 (by omega) hs12_pc
    obtain ⟨s13, hs13_def⟩ : ∃ s13, s13 = e.prog.evalInst i12 s12 := ⟨_, rfl⟩
    have hs13_eq : s13 = (s12.writeReg64 (.gpr 30#5) (e.base + 52#64)).setPC calleeBase := by
      rw [hs13_def, hprog]; unfold Arm64.Program.evalInst
      have hpc12' : s12.pc + 4#64 = e.base + 52#64 := by rw [hs12_pc]; exact bv_add48_4 e.base
      have htgt : s12.pc + (((callImm (e.base + 48#64) calleeBase).signExtend 64) <<< 2) = calleeBase := by
        rw [hs12_pc]; exact callReach_add hreach2
      have hstep12 := exec_bl (evalSvc (Arm64.Program.ofWords e.base (linkedWords e.base calleeBase)).svc)
        (((callImm (e.base + 48#64) calleeBase).signExtend 64) <<< 2) s12
      rw [hpc12', htgt] at hstep12
      exact hstep12
    have hs13_run : s13.status = .Running := by rw [hs13_eq]; exact hs12_run
    have hs13_pc : s13.pc = calleeBase := by rw [hs13_eq]; rfl
    have hs13_sp : s13.sp = sp1 := by rw [hs13_eq]; exact hs12_sp
    have hs13_mem : s13.mem = s7.mem := by rw [hs13_eq]; exact hs12_mem
    have hs13_x0 : s13.readReg64 (.gpr 0#5) = addr a.store := by
      rw [hs13_eq]; change (s12.writeReg64 (.gpr 30#5) _).readReg64 (.gpr 0#5) = _
      rw [writeReg64_readReg64_diff _ 30#5 0#5 _ (by decide), hs12_eq, advancePC_readReg64,
        writeReg64_readReg64_diff _ 3#5 0#5 _ (by decide), hs11_eq, advancePC_readReg64,
        writeReg64_readReg64_diff _ 2#5 0#5 _ (by decide), hs10_eq, advancePC_readReg64,
        writeReg64_readReg64_diff _ 1#5 0#5 _ (by decide), hs9_eq, advancePC_readReg64,
        writeReg64_readReg64_diff _ 1#5 0#5 _ (by decide), writeReg64_readReg64_same _ 0#5 (by decide)]
    have hs13_x1 : s13.readReg64 (.gpr 1#5) = addr (a.slot - 1) := by
      rw [hs13_eq]; change (s12.writeReg64 (.gpr 30#5) _).readReg64 (.gpr 1#5) = _
      rw [writeReg64_readReg64_diff _ 30#5 1#5 _ (by decide), hs12_eq, advancePC_readReg64,
        writeReg64_readReg64_diff _ 3#5 1#5 _ (by decide), hs11_eq, advancePC_readReg64,
        writeReg64_readReg64_diff _ 2#5 1#5 _ (by decide), hs10_eq, advancePC_readReg64,
        writeReg64_readReg64_same _ 1#5 (by decide)]
    have hs13_x2 : s13.readReg64 (.gpr 2#5) = 0#64 := by
      rw [hs13_eq]; change (s12.writeReg64 (.gpr 30#5) _).readReg64 (.gpr 2#5) = _
      rw [writeReg64_readReg64_diff _ 30#5 2#5 _ (by decide), hs12_eq, advancePC_readReg64,
        writeReg64_readReg64_diff _ 3#5 2#5 _ (by decide), hs11_eq, advancePC_readReg64,
        writeReg64_readReg64_same _ 2#5 (by decide)]
    have hs13_x3 : s13.readReg64 (.gpr 3#5) = addr a.current_time_ms := by
      rw [hs13_eq]; change (s12.writeReg64 (.gpr 30#5) _).readReg64 (.gpr 3#5) = _
      rw [writeReg64_readReg64_diff _ 30#5 3#5 _ (by decide), hs12_eq, advancePC_readReg64,
        writeReg64_readReg64_same _ 3#5 (by decide)]
    have hs13_x30 : s13.readReg64 (.gpr 30#5) = e.base + 52#64 := by
      rw [hs13_eq]; change (s12.writeReg64 (.gpr 30#5) _).readReg64 (.gpr 30#5) = _
      rw [writeReg64_readReg64_same _ 30#5 (by decide)]
    have hs13_x18 : s13.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
      rw [hs13_eq]; change (s12.writeReg64 (.gpr 30#5) _).readReg64 (.gpr 18#5) = _
      rw [writeReg64_readReg64_diff _ 30#5 18#5 _ (by decide), hs12_eq, advancePC_readReg64,
        writeReg64_readReg64_diff _ 3#5 18#5 _ (by decide), hs11_eq, advancePC_readReg64,
        writeReg64_readReg64_diff _ 2#5 18#5 _ (by decide), hs10_eq, advancePC_readReg64,
        writeReg64_readReg64_diff _ 1#5 18#5 _ (by decide), hs9_eq, advancePC_readReg64,
        writeReg64_readReg64_diff _ 1#5 18#5 _ (by decide),
        writeReg64_readReg64_diff _ 0#5 18#5 _ (by decide), hs8_eq, advancePC_readReg64]
      exact hfc1_x18
    have hs13_cs : ∀ k, 19 ≤ k → k ≤ 28 → s13.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
      intro k hk1 hk2
      have hne (c : Nat) (hc : c ∈ [0, 1, 2, 3, 30]) : BitVec.ofNat 5 k ≠ BitVec.ofNat 5 c := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl <;> intro heq <;>
          (have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega)
      rw [hs13_eq]; change (s12.writeReg64 (.gpr 30#5) _).readReg64 (.gpr (BitVec.ofNat 5 k)) = _
      rw [writeReg64_readReg64_diff _ 30#5 _ _ (hne 30 (by simp)), hs12_eq, advancePC_readReg64,
        writeReg64_readReg64_diff _ 3#5 _ _ (hne 3 (by simp)), hs11_eq, advancePC_readReg64,
        writeReg64_readReg64_diff _ 2#5 _ _ (hne 2 (by simp)), hs10_eq, advancePC_readReg64,
        writeReg64_readReg64_diff _ 1#5 _ _ (hne 1 (by simp)), hs9_eq, advancePC_readReg64,
        writeReg64_readReg64_diff _ 1#5 _ _ (hne 1 (by simp)),
        writeReg64_readReg64_diff _ 0#5 _ _ (hne 0 (by simp)), hs8_eq, advancePC_readReg64]
      exact hfc1_cs k hk1 hk2
    have hs13_store : ∀ p, Within a.store IsWithinSlotRange.STORE_FIXED p → s13.mem.read8 p = m p := by
      intro p hp; rw [hs13_mem]; exact hs7_store p hp
    -- Call 2: lantern_is_within_slot_range at s13
    let eC2 : Contract.Env :=
      { state := s13
        prog := Arm64.Program.ofWords calleeBase cWords.toList
        base := calleeBase
        textBytes := 4 * cWords.size
        calleeName := fun _ => ""
        mkEvent := Lantern.ARM64.lantern_is_within_slot_range.mkEv
        stackBytes := 0
        entryOffset := 0 }
    have hcEnt2 : IsWithinSlotRange.spec.entry s13.mem.read8 (toPrevArgs a) := by
      have hbase := IsCurrentOrNextSlot.entry_toPrev hent
      refine ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1, ?_, ?_⟩
      · have hdur : IsWithinSlotRange.slotDurationMs s13.mem.read8 (toPrevArgs a) =
            IsWithinSlotRange.slotDurationMs m (toPrevArgs a) :=
          u64At_eq_of_agree (by unfold IsWithinSlotRange.STORE_SLOT_DURATION_MS IsWithinSlotRange.STORE_CONFIG IsWithinSlotRange.CONFIG_SLOT_DURATION_MS IsWithinSlotRange.STORE_FIXED IsWithinSlotRange.CONFIG_SIZE; omega)
            hent.2.1 hs13_store
        rw [hdur]; exact hent.2.2.2.2.2.1
      · have hdisp : IsWithinSlotRange.disparity s13.mem.read8 (toPrevArgs a) =
            IsWithinSlotRange.disparity m (toPrevArgs a) :=
          u64At_eq_of_agree (by unfold IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY IsWithinSlotRange.STORE_CONFIG IsWithinSlotRange.CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY IsWithinSlotRange.STORE_FIXED IsWithinSlotRange.CONFIG_SIZE; omega)
            hent.2.1 hs13_store
        rw [hdisp]; exact hent.2.2.2.2.2.2
    have hcAdm2 : Lantern.ARM64.lantern_is_within_slot_range.machine.admissible eC2 s13.mem.read8 (toPrevArgs a) := by
      refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_⟩
      refine
        { loaded := hs13_mem ▸ hs7_callee
          placed := hcallee_placed
          running := hs13_run
          pc := by dsimp [eC2]; rw [hs13_pc, BitVec.add_zero]
          memory := fun _ => rfl
          argCount := by simp [Lantern.ARM64.lantern_is_within_slot_range.argsList, IsWithinSlotRange.argsList]
          argRegs := fun i hi => by
            have hi4 : i < 4 := by simpa [IsWithinSlotRange.argsList] using hi
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
            · exact hs13_x0
            · exact hs13_x1
            · exact hs13_x2
            · exact hs13_x3
          argFit := fun x hx => by
            simp only [IsWithinSlotRange.argsList, toPrevArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl
            · exact hadm.argFit a.store (by simp [argsList, IsCurrentOrNextSlot.argsList])
            · have := hadm.argFit a.slot (by simp [argsList, IsCurrentOrNextSlot.argsList]); omega
            · decide
            · exact hadm.argFit a.current_time_ms (by simp [argsList, IsCurrentOrNextSlot.argsList])
          spAligned := by dsimp [eC2]; rw [hs13_sp]; exact hsp1_al_nat
          stackBytes := rfl
          stackRoom := Nat.zero_le _
          stackApart := fun _ h => by dsimp only [Contract.stack, eC2] at h; omega
          dataApart := fun _ h => False.elim h
          stackPerm := fun _ h => by dsimp only [Contract.stack, eC2] at h; omega
          readPerm := fun p hp => by
            dsimp [eC2]
            rw [hs13_mem]
            exact canRead_of_perm_mono hs7_perm hs7_lazy p 1 (hadm.readPerm p hp)
          writePerm := fun _ h => False.elim h }
    obtain ⟨⟨fc2, runC2, evsC2, hwC2, rfl⟩, hForallC2⟩ :=
      Lantern.ARM64.lantern_is_within_slot_range.equal eC2 s13.mem.read8 (toPrevArgs a) hcEnt2 hcAdm2
    obtain ⟨hGC2, hRetC2⟩ := hForallC2 fc2 (Contract.project eC2 fc2 evsC2) ⟨evsC2, hwC2, rfl⟩
    change Arm64.State at fc2
    obtain ⟨hwC2_mk, hfc2_sp, hfc2_mem, hfc2_evs⟩ :=
      callee_dwalk_inv hwC2 0 (by omega) rfl (hs13_mem ▸ hs7_callee) (by rw [hs13_pc]; exact (BitVec.add_zero _).symm)
    have hfc2_reads_only : ∀ ev ∈ evsC2, ∀ acc ∈ ev.accesses,
        acc.write = false ∧ ∀ p ∈ acc.addresses, Within a.store IsWithinSlotRange.STORE_FIXED p :=
      callee_dwalk_reads_within hwC2 0 (by omega) rfl (hs13_mem ▸ hs7_callee)
        (by rw [hs13_pc]; exact (BitVec.add_zero _).symm) (fun _ _ => hs13_x0) hent.2.1
    have hfc2_run : fc2.status = .Running := hwC2.alive
    have hfc2_pc : fc2.pc = e.base + BitVec.ofNat 64 (4 * 13) := by
      have h1 := hRetC2.1; unfold Contract.ret at h1; dsimp [eC2, argReg] at h1; rw [h1, hs13_x30]
    have hfc2_sp' : fc2.sp = sp1 := by rw [hfc2_sp, hs13_sp]
    have hfc2_spAl : fc2.spAligned = true := by unfold Arm64.State.spAligned; rw [hfc2_sp']; exact hsp1_al
    have hfc2_mem' : fc2.mem = s7.mem := hfc2_mem.trans hs13_mem
    have hfc2_x0_val : (fc2.readReg64 (.gpr 0#5)).toNat = IsWithinSlotRange.expectedFlag m (toPrevArgs a) := by
      have h1 : (fc2.readReg64 (.gpr 0#5)).toNat = IsWithinSlotRange.expectedFlag s13.mem.read8 (toPrevArgs a) := hGC2.result.2
      have hdur2 : IsWithinSlotRange.slotDurationMs s13.mem.read8 (toPrevArgs a) =
          IsWithinSlotRange.slotDurationMs m (toPrevArgs a) :=
        u64At_eq_of_agree (by unfold IsWithinSlotRange.STORE_SLOT_DURATION_MS IsWithinSlotRange.STORE_CONFIG IsWithinSlotRange.CONFIG_SLOT_DURATION_MS IsWithinSlotRange.STORE_FIXED IsWithinSlotRange.CONFIG_SIZE; omega)
          hent.2.1 hs13_store
      have hgen2 : IsWithinSlotRange.genesisTimeMs s13.mem.read8 (toPrevArgs a) =
          IsWithinSlotRange.genesisTimeMs m (toPrevArgs a) :=
        u64At_eq_of_agree (by unfold IsWithinSlotRange.STORE_GENESIS_TIME_MS IsWithinSlotRange.STORE_FIXED IsWithinSlotRange.CONFIG_SIZE; omega)
          hent.2.1 hs13_store
      have hdisp2 : IsWithinSlotRange.disparity s13.mem.read8 (toPrevArgs a) =
          IsWithinSlotRange.disparity m (toPrevArgs a) :=
        u64At_eq_of_agree (by unfold IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY IsWithinSlotRange.STORE_CONFIG IsWithinSlotRange.CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY IsWithinSlotRange.STORE_FIXED IsWithinSlotRange.CONFIG_SIZE; omega)
          hent.2.1 hs13_store
      rw [h1]
      exact expectedFlag_congr_mem _ _ (toPrevArgs a)
        (by have := hent.2.2.1; have := hent.2.2.2.1; simp [toPrevArgs]; omega)
        (by simp [toPrevArgs]) hent.2.2.2.2.1 hdur2 hgen2 hdisp2
    have hfc2_x18 : fc2.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) :=
      hRetC2.2.2.2.trans hs13_x18
    have hfc2_cs : ∀ k, 19 ≤ k → k ≤ 28 → fc2.readReg64 (argReg k) = e.state.readReg64 (argReg k) :=
      fun k hk1 hk2 => (hRetC2.2.2.1 k hk1 (by omega)).trans (hs13_cs k hk1 hk2)
    have hfc2_len : evsC2.length ≤ 32 := hGC2.steps
    have hfc2_calls : Contract.calls e evsC2 = [] :=
      calls_eq_nil_of_all e evsC2 fun ev hev => (hfc2_evs ev hev).2
    have hc2_writes_nil : Contract.dataBytes e true evsC2 = [] := by
      apply dataBytes_eq_nil_of_acc
      intro acc hacc hw
      obtain ⟨ev, hev, hmem⟩ := List.mem_flatMap.mp hacc
      have hro := (hfc2_reads_only ev hev acc hmem).1
      rw [hw] at hro; cases hro
    -- Step 13: i13 = ldp x29, x30, [sp], #48
    have hf13 : e.prog.fetchMem fc2.mem fc2.pc = some i13 := by
      rw [hprog]; exact fetch_caller_at e.base calleeBase fc2.mem (hfc2_mem' ▸ hs7_caller) fc2 rfl 13 (by omega) hfc2_pc
    obtain ⟨s14, hs14_def⟩ : ∃ s14, s14 = e.prog.evalInst i13 fc2 := ⟨_, rfl⟩
    have hcr13_0 : fc2.mem.canRead fc2.sp 8 = true := by
      rw [hfc2_mem', hfc2_sp', canRead_of_perm_mono hs7_perm hs7_lazy]
      exact hcr0 48 (by omega) (by omega)
    have hcr13_1 : fc2.mem.canRead (fc2.sp + 8#64) 8 = true := by
      rw [hfc2_mem', hfc2_sp', canRead_of_perm_mono hs7_perm hs7_lazy]
      rw [show sp1 + 8#64 = sp0 - 40#64 from bv_sub48_add_8 sp0]
      exact hcr0 40 (by omega) (by omega)
    have hs14_eq : s14 = (((fc2.writeReg64 (.gpr 29#5) (e.state.readReg64 (.gpr 29#5))).writeReg64 (.gpr 30#5)
        (e.state.readReg64 (.gpr 30#5))).writeReg64 .sp sp0).advancePC := by
      rw [hs14_def, hprog]; unfold Arm64.Program.evalInst
      have hstep13 := exec_ldp_post_29_30 (evalSvc (Arm64.Program.ofWords e.base (linkedWords e.base calleeBase)).svc) fc2 48#64 hfc2_spAl hcr13_0 hcr13_1
      rw [hfc2_mem', hfc2_sp', hs7_slot_fp, hs7_slot_lr, bv_sub48_add_48] at hstep13
      exact hstep13
    have hs14_run : s14.status = .Running := by rw [hs14_eq]; exact hfc2_run
    have hs14_pc : s14.pc = e.base + BitVec.ofNat 64 (4 * 14) := by
      rw [hs14_eq]; simp only [Arm64.State.advancePC, Arm64.State.writeReg64]; rw [hfc2_pc, pc_step4]
    have hs14_sp : s14.sp = sp0 := by rw [hs14_eq]; rfl
    have hs14_mem : s14.mem = s7.mem := by rw [hs14_eq]; exact hfc2_mem'
    -- Step 14: i14 = ret x30
    have hf14 : e.prog.fetchMem s14.mem s14.pc = some i14 := by
      rw [hprog]; exact fetch_caller_at e.base calleeBase s14.mem (hs14_mem ▸ hs7_caller) s14 rfl 14 (by omega) hs14_pc
    obtain ⟨fFinal, hfFinal_def⟩ : ∃ fFinal, fFinal = e.prog.evalInst i14 s14 := ⟨_, rfl⟩
    have hfFinal_eq : fFinal = s14.setPC (e.state.readReg64 (.gpr 30#5)) := by
      rw [hfFinal_def, hprog]; unfold Arm64.Program.evalInst
      have hx30 : s14.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
        rw [hs14_eq, advancePC_readReg64, readReg64_writeReg64_sp, writeReg64_readReg64_same _ 30#5 (by decide)]
      simpa [i14, hx30] using exec_ret_30 (evalSvc (Arm64.Program.ofWords e.base (linkedWords e.base calleeBase)).svc) s14
    have hfFinal_run : fFinal.status = .Running := by rw [hfFinal_eq]; exact hs14_run
    have hfFinal_pc : fFinal.pc = Contract.ret e := by rw [hfFinal_eq]; rfl
    have hfFinal_sp : fFinal.sp = e.state.sp := by rw [hfFinal_eq]; exact hs14_sp
    have hfFinal_mem : fFinal.mem = s7.mem := by rw [hfFinal_eq]; exact hs14_mem
    have hfFinal_x0 : (fFinal.readReg64 (argReg 0)).toNat = expectedFlag m a := by
      have hx0f : fFinal.readReg64 (.gpr 0#5) = fc2.readReg64 (.gpr 0#5) := by
        rw [hfFinal_eq]; change s14.readReg64 (.gpr 0#5) = _
        rw [hs14_eq, advancePC_readReg64, readReg64_writeReg64_sp,
          writeReg64_readReg64_diff _ 30#5 0#5 _ (by decide),
          writeReg64_readReg64_diff _ 29#5 0#5 _ (by decide)]
      rw [show (argReg 0 : Arm64.Reg) = .gpr 0#5 from rfl, hx0f, hfc2_x0_val,
        expectedFlag_eq_compose m a hent.2.2.1 hent.2.2.2.1 hent.2.2.2.2.1, hcurr0]
      rfl
    have hfFinal_ret : Contract.Returned e fFinal := by
      refine ⟨hfFinal_pc, hfFinal_sp, fun k hk1 hk2 => ?_, ?_⟩
      · rcases (by omega : (19 ≤ k ∧ k ≤ 28) ∨ k = 29) with ⟨hk1', hk2'⟩ | rfl
        · have hne (c : Nat) (hc : c ∈ [29, 30]) : BitVec.ofNat 5 k ≠ BitVec.ofNat 5 c := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl <;> intro heq <;>
              (have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega)
          rw [hfFinal_eq]; change s14.readReg64 (.gpr (BitVec.ofNat 5 k)) = _
          rw [hs14_eq, advancePC_readReg64, readReg64_writeReg64_sp,
            writeReg64_readReg64_diff _ 30#5 _ _ (hne 30 (by simp)),
            writeReg64_readReg64_diff _ 29#5 _ _ (hne 29 (by simp))]
          exact hfc2_cs k hk1' hk2'
        · rw [hfFinal_eq]; change s14.readReg64 (.gpr 29#5) = _
          rw [hs14_eq, advancePC_readReg64, readReg64_writeReg64_sp,
            writeReg64_readReg64_diff _ 30#5 29#5 _ (by decide),
            writeReg64_readReg64_same _ 29#5 (by decide)]
          rfl
      · rw [hfFinal_eq]; change s14.readReg64 (.gpr 18#5) = _
        rw [hs14_eq, advancePC_readReg64, readReg64_writeReg64_sp,
          writeReg64_readReg64_diff _ 30#5 18#5 _ (by decide),
          writeReg64_readReg64_diff _ 29#5 18#5 _ (by decide)]
        exact hfc2_x18
    let evsMid := [e.mkEvent i7 fc1, e.mkEvent i8 s8, e.mkEvent i9 s9,
      e.mkEvent i10 s10, e.mkEvent i11 s11, e.mkEvent i12 s12]
    let evsTail := [e.mkEvent i13 fc2, e.mkEvent i14 s14]
    let evsAll := evsPre ++ evsC1 ++ evsMid ++ evsC2 ++ evsTail
    have hwTail : DWalk e.prog e.mkEvent 0 fc2 fFinal evsTail := by
      refine .step hfc2_run hf13 (by simp [i13, isReturn]) ?_
      have hda13 : depthAfter i13 0 = 0 := by simp [depthAfter, isCall, isReturn, i13]
      rw [hda13, ← hs14_def, hfFinal_def]
      exact .last hs14_run hf14 (by simp [i14, isReturn]) (by rw [← hfFinal_def]; exact hfFinal_run)
    have hwC2Mid : DWalk e.prog e.mkEvent 1 s13 fFinal (evsC2 ++ evsTail) := by
      have hwC2' : DWalk (Arm64.Program.ofWords calleeBase cWords.toList) e.mkEvent 0 s13 fc2 evsC2 := by
        rw [hmk]; exact hwC2_mk
      have hwTail' : DWalk (Arm64.Program.ofWords e.base (linkedWords e.base calleeBase)) e.mkEvent (1 - 1) fc2 fFinal evsTail := by
        rw [← hprog]; exact hwTail
      rw [hprog]
      exact dwalk_compose_call (by omega) hwC2' hwTail'
    have hwMidTail : DWalk e.prog e.mkEvent 0 fc1 fFinal (evsMid ++ evsC2 ++ evsTail) := by
      dsimp only [evsMid]
      simp only [List.cons_append, List.nil_append]
      refine .step hfc1_run hf7 (by simp [i7, isReturn]) ?_
      rw [depthAfter_flat 0 (by simp [i7, isReturn]) (by simp [i7, isCall]), ← hs8_def]
      refine .step hs8_run hf8 (by simp [i8, isReturn]) ?_
      rw [depthAfter_flat 0 (by simp [i8, isReturn]) (by simp [i8, isCall]), ← hs9_def]
      refine .step hs9_run hf9 (by simp [i9, isReturn]) ?_
      rw [depthAfter_flat 0 (by simp [i9, isReturn]) (by simp [i9, isCall]), ← hs10_def]
      refine .step hs10_run hf10 (by simp [i10, isReturn]) ?_
      rw [depthAfter_flat 0 (by simp [i10, isReturn]) (by simp [i10, isCall]), ← hs11_def]
      refine .step hs11_run hf11 (by simp [i11, isReturn]) ?_
      rw [depthAfter_flat 0 (by simp [i11, isReturn]) (by simp [i11, isCall]), ← hs12_def]
      refine .step hs12_run hf12 (by simp [i12, isReturn]) ?_
      rw [depthAfter_call 0 (by simp [i12, isCall]), ← hs13_def]
      exact hwC2Mid
    have hwC1Tail : DWalk e.prog e.mkEvent 1 s7 fFinal (evsC1 ++ (evsMid ++ evsC2 ++ evsTail)) := by
      have hwC1' : DWalk (Arm64.Program.ofWords calleeBase cWords.toList) e.mkEvent 0 s7 fc1 evsC1 := by
        rw [hmk]; exact hwC1_mk
      have hwMT' : DWalk (Arm64.Program.ofWords e.base (linkedWords e.base calleeBase)) e.mkEvent (1 - 1) fc1 fFinal (evsMid ++ evsC2 ++ evsTail) := by
        rw [← hprog]; exact hwMidTail
      rw [hprog]
      exact dwalk_compose_call (by omega) hwC1' hwMT'
    have hwAll : DWalk e.prog e.mkEvent 0 e.state fFinal evsAll := by
      have hassoc : evsAll =
          evsPre ++ (evsC1 ++ (evsMid ++ evsC2 ++ evsTail)) := by
        dsimp only [evsAll]; simp only [List.append_assoc]
      rw [hassoc]
      exact hpre_lift hwC1Tail
    have hevsMid_ev : ∀ ev ∈ evsMid, ev.low = sp1 ∨ ev.low = sp0 := by
      intro ev hev
      simp only [evsMid, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hmk] <;> dsimp only [mkEvent]
      · exact Or.inl hfc1_sp'
      · exact Or.inl hs8_sp
      · exact Or.inl hs9_sp
      · exact Or.inl hs10_sp
      · exact Or.inl hs11_sp
      · exact Or.inl hs12_sp
    have hevsTail_ev : ∀ ev ∈ evsTail, ev.low = sp1 ∨ ev.low = sp0 := by
      intro ev hev
      simp only [evsTail, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl <;> rw [hmk] <;> dsimp only [mkEvent]
      · exact Or.inl hfc2_sp'
      · exact Or.inr hs14_sp
    have hevsMid_acc : evsMid.flatMap Event.accesses =
        [⟨false, sp0 - 32#64, 8⟩, ⟨false, sp0 - 24#64, 8⟩, ⟨false, sp0 - 16#64, 8⟩] := by
      simp only [evsMid, hmk, mkEvent, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes, i7, i8, i9, i10, i11, i12,
        Bool.false_eq_true, ↓reduceIte]
      have hsp8r : s8.readReg64 .sp = sp1 := hs8_sp
      have hsp11r : s11.readReg64 .sp = sp1 := hs11_sp
      rw [hsp8r, hsp11r, show sp1 = sp0 - 48#64 from rfl, bv_sub48_add_16 sp0, bv_sub32_add_8 sp0, bv_sub48_add_32 sp0]
      simp
    have hmid_dataBytes_nil : ∀ w, Contract.dataBytes e w evsMid = [] := by
      intro w; apply dataBytes_eq_nil_of_acc
      intro acc hacc _ p hp
      rw [hevsMid_acc] at hacc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      left
      rcases hacc with rfl | rfl | rfl
      · exact hstk_in 32 j (by omega) (by omega) hj
      · exact hstk_in 24 j (by omega) (by omega) hj
      · exact hstk_in 16 j (by omega) (by omega) hj
    have hevsTail_acc : evsTail.flatMap Event.accesses =
        [⟨false, sp0 - 48#64, 8⟩, ⟨false, sp0 - 40#64, 8⟩] := by
      simp only [evsTail, hmk, mkEvent, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes, i13, i14,
        Bool.false_eq_true, ↓reduceIte]
      have hspfc2r : fc2.readReg64 .sp = sp1 := hfc2_sp'
      rw [hspfc2r, show sp1 = sp0 - 48#64 from rfl, bv_sub48_add_8 sp0]
    have htail_dataBytes_nil : ∀ w, Contract.dataBytes e w evsTail = [] := by
      intro w; apply dataBytes_eq_nil_of_acc
      intro acc hacc _ p hp
      rw [hevsTail_acc] at hacc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      left
      rcases hacc with rfl | rfl
      · exact hstk_in 48 j (by omega) (by omega) hj
      · exact hstk_in 40 j (by omega) (by omega) hj
    have hmid_calls : Contract.calls e evsMid = ["lantern_is_within_slot_range"] := by
      simp only [evsMid, hmk]
      dsimp only [Contract.calls, List.filterMap_cons, List.filterMap_nil, mkEvent, i7, i8, i9, i10, i11, i12]
      have htgt : s12.pc + (((callImm (e.base + 48#64) calleeBase).signExtend 64) <<< 2) = calleeBase := by
        rw [hs12_pc]; exact callReach_add hreach2
      simp [htgt, hcname]
    have htail_calls : Contract.calls e evsTail = [] := by
      simp [evsTail, hmk, mkEvent, Contract.calls, i13, i14]
    have hreads_eq : Contract.dataBytes e false evsAll =
        (((evsC1.flatMap Event.accesses ++ evsC2.flatMap Event.accesses).filter (fun a => a.write == false))
          |>.flatMap DataAccess.addresses).filter
          (fun p => !decide (Contract.stack e p) && !decide (Contract.image e p)) := by
      dsimp only [evsAll]
      rw [dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
        hpre_dataBytes_nil false, hmid_dataBytes_nil false, htail_dataBytes_nil false]
      simp [Contract.dataBytes, List.filter_append, List.flatMap_append]
    have hwrites_eq : Contract.dataBytes e true evsAll = [] := by
      dsimp only [evsAll]
      rw [dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
        hpre_dataBytes_nil true, hc1_writes_nil, hmid_dataBytes_nil true, hc2_writes_nil, htail_dataBytes_nil true]
      rfl
    have hcalls_eq : Contract.calls e evsAll = ["lantern_is_within_slot_range", "lantern_is_within_slot_range"] := by
      dsimp only [evsAll]
      rw [calls_append, calls_append, calls_append, calls_append,
        hevsPre_calls, hfc1_calls, hmid_calls, hfc2_calls, htail_calls]
      rfl
    have hlen_eq : evsAll.length = 15 + evsC1.length + evsC2.length := by
      simp only [evsAll, List.length_append, hevsPre_len, evsMid, evsTail, List.length_cons, List.length_nil]
      omega
    have hGuar : spec.Guarantees .arm64 stepBound (Contract.stack e) m a (Contract.project e fFinal evsAll) := by
      refine
        { result := hfFinal_x0
          writes := fun p hp => by
            change p ∈ Contract.dataBytes e true evsAll at hp
            rw [hwrites_eq] at hp; cases hp
          reads := fun p hp => by
            change p ∈ Contract.dataBytes e false evsAll at hp
            rw [hreads_eq] at hp
            rw [List.mem_filter] at hp
            obtain ⟨acc, hacc', hp'⟩ := List.mem_flatMap.mp hp.1
            rw [List.mem_filter] at hacc'
            have hmem := List.mem_append.mp hacc'.1
            rcases hmem with hmem1 | hmem2
            · obtain ⟨ev, hev, hacc1⟩ := List.mem_flatMap.mp hmem1
              exact Or.inl ((hfc1_reads_only ev hev acc hacc1).2 p hp')
            · obtain ⟨ev, hev, hacc2⟩ := List.mem_flatMap.mp hmem2
              exact Or.inl ((hfc2_reads_only ev hev acc hacc2).2 p hp')
          unchanged := fun p _ _ hns => by
            change fFinal.mem.read8 p = m p
            rw [hfFinal_mem, hs7_nonstk p hns, hadm.memory p]
          rollback := fun _ p hst => by cases hst
          noFailedEffects := fun _ => rfl
          calls := fun c hc => by
            dsimp only [Contract.project] at hc
            rw [hcalls_eq] at hc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl <;> simp [spec, IsCurrentOrNextSlot.spec]
          stack := by
            change Contract.stackUse e evsAll ≤ spec.stackBound .arm64 m a
            apply stackUse_le_of_all
            intro ev hev
            dsimp only [evsAll] at hev
            simp only [List.mem_append] at hev
            rcases hev with (((h | h) | h) | h) | h
            · rcases hevsPre_ev ev h with hlow | hlow
              · rw [hlow]; change (sp0 - sp1).toNat ≤ 48; rw [bv_sub_sub48]; decide
              · rw [hlow, BitVec.sub_self]; exact Nat.zero_le _
            · rw [(hfc1_evs ev h).1, hs7_sp]; change (sp0 - sp1).toNat ≤ 48; rw [bv_sub_sub48]; decide
            · rcases hevsMid_ev ev h with hlow | hlow
              · rw [hlow]; change (sp0 - sp1).toNat ≤ 48; rw [bv_sub_sub48]; decide
              · rw [hlow, BitVec.sub_self]; exact Nat.zero_le _
            · rw [(hfc2_evs ev h).1, hs13_sp]; change (sp0 - sp1).toNat ≤ 48; rw [bv_sub_sub48]; decide
            · rcases hevsTail_ev ev h with hlow | hlow
              · rw [hlow]; change (sp0 - sp1).toNat ≤ 48; rw [bv_sub_sub48]; decide
              · rw [hlow, BitVec.sub_self]; exact Nat.zero_le _
          steps := by
            change evsAll.length ≤ stepBound m a
            rw [hlen_eq]; unfold stepBound; omega
          effects := rfl }
    exact ⟨evsAll, fFinal, hwAll, hGuar, hfFinal_ret,
      calleeBase, s7, s13, fc1, fc2, evsC1, evsC2, hs7_callee, hwC1, hs7_pc,
      hs7_x0, hs7_x1, hs7_x2, hs7_x3, hs7_store,
      Or.inr ⟨hcurr0, hs13_mem ▸ hs7_callee, hwC2, hs13_pc,
        hs13_x0, hs13_x1, hs13_x2, hs13_x3, hs13_store,
        hreads_eq, hwrites_eq, hcalls_eq, hlen_eq⟩⟩

/-! ### Top-Level Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm⟩
  change Contract.Env at e
  obtain ⟨evs, f, hdw, hGuar, hRet, _⟩ := eval_fn e m a hent hfix hadm
  refine ⟨⟨f, Contract.project e f evs, evs, hdw, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hdw', hproj⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hdw hdw'
  rw [hproj]
  exact ⟨hGuar, hRet⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1⟩ ⟨hfix2, hadm2⟩ hpub hnonsec hex1 hex2
  change Contract.Env at e₁ e₂
  rcases hpub with ⟨hbase_eq, htb_eq, heoff_eq, hsb_eq, _, hsp_eq, _⟩
  have hfilt_eq :
      (fun p : BitVec 64 => !(decide (Contract.stack e₁ p)) && !(decide (Contract.image e₁ p))) =
      (fun p : BitVec 64 => !(decide (Contract.stack e₂ p)) && !(decide (Contract.image e₂ p))) := by
    funext p
    have hstk : decide (Contract.stack e₁ p) = decide (Contract.stack e₂ p) :=
      decide_eq_decide.mpr (by simp [Contract.stack, hsp_eq, hsb_eq])
    have himg : decide (Contract.image e₁ p) = decide (Contract.image e₂ p) :=
      decide_eq_decide.mpr (by simp [Contract.image, hbase_eq, htb_eq])
    rw [hstk, himg]
  obtain ⟨evs₁, hdw₁, hr₁⟩ := hex1
  obtain ⟨evs₂, hdw₂, hr₂⟩ := hex2
  obtain ⟨evs1', f1', hdw1', _, _, cb1, s7_1, s13_1, fc1_1, fc2_1, evsC1_1, evsC2_1,
    hcl1, hwC1_1, hpc7_1, hx0_1, hx1_1, hx2_1, hx3_1, hst1, hbr1⟩ := eval_fn e₁ m₁ a hent1 hfix1 hadm1
  obtain ⟨evs2', f2', hdw2', _, _, cb2, s7_2, s13_2, fc1_2, fc2_2, evsC1_2, evsC2_2,
    hcl2, hwC1_2, hpc7_2, hx0_2, hx1_2, hx2_2, hx3_2, hst2, hbr2⟩ := eval_fn e₂ m₂ a hent2 hfix2 hadm2
  obtain ⟨rfl, rfl⟩ := DWalk.unique hdw₁ hdw1'
  obtain ⟨rfl, rfl⟩ := DWalk.unique hdw₂ hdw2'
  have hagree : ∀ p, Within a.store IsWithinSlotRange.STORE_FIXED p → m₁ p = m₂ p :=
    fun p hp => hnonsec p hp (by simp [spec, IsCurrentOrNextSlot.spec])
  have hdur_eq : IsWithinSlotRange.slotDurationMs m₁ (toCurrArgs a) =
      IsWithinSlotRange.slotDurationMs m₂ (toCurrArgs a) :=
    u64At_eq_of_agree (by unfold IsWithinSlotRange.STORE_SLOT_DURATION_MS IsWithinSlotRange.STORE_CONFIG IsWithinSlotRange.CONFIG_SLOT_DURATION_MS IsWithinSlotRange.STORE_FIXED IsWithinSlotRange.CONFIG_SIZE; omega)
      hent1.2.1 hagree
  have hgen_eq : IsWithinSlotRange.genesisTimeMs m₁ (toCurrArgs a) =
      IsWithinSlotRange.genesisTimeMs m₂ (toCurrArgs a) :=
    u64At_eq_of_agree (by unfold IsWithinSlotRange.STORE_GENESIS_TIME_MS IsWithinSlotRange.STORE_FIXED IsWithinSlotRange.CONFIG_SIZE; omega)
      hent1.2.1 hagree
  have hdisp_eq : IsWithinSlotRange.disparity m₁ (toCurrArgs a) =
      IsWithinSlotRange.disparity m₂ (toCurrArgs a) :=
    u64At_eq_of_agree (by unfold IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY IsWithinSlotRange.STORE_CONFIG IsWithinSlotRange.CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY IsWithinSlotRange.STORE_FIXED IsWithinSlotRange.CONFIG_SIZE; omega)
      hent1.2.1 hagree
  have hexp_eq : IsWithinSlotRange.expectedFlag m₁ (toCurrArgs a) =
      IsWithinSlotRange.expectedFlag m₂ (toCurrArgs a) :=
    expectedFlag_congr_mem m₁ m₂ (toCurrArgs a) hent1.2.2.2.1 (by simp [toCurrArgs])
      hent1.2.2.2.2.1 hdur_eq hgen_eq hdisp_eq
  have hsim1 : evsC1_1.length = evsC1_2.length ∧ evsC1_1.flatMap Event.accesses = evsC1_2.flatMap Event.accesses := by
    have hmem_eq1 : ∀ p, Within a.store IsWithinSlotRange.STORE_FIXED p → s7_1.mem.read8 p = s7_2.mem.read8 p := by
      intro p hp; rw [hst1 p hp, hst2 p hp]; exact hagree p hp
    have hregs1 := calleeRegsEq_entry (hx0_1.trans hx0_2.symm) (hx1_1.trans hx1_2.symm)
      (hx2_1.trans hx2_2.symm) (hx3_1.trans hx3_2.symm)
    exact callee_sim hwC1_1 0 (by omega) rfl s7_2 fc1_2 evsC1_2 hwC1_2 hcl1 hcl2
      (hpc7_1.trans (BitVec.add_zero _).symm) (hpc7_2.trans (BitVec.add_zero _).symm)
      hmem_eq1 hent1.2.1 (fun _ _ => hx0_1) hregs1
  rw [hr₁, hr₂]
  dsimp only [Contract.project]
  rcases hbr1 with ⟨hc1_nz, hr1_eq, hw1_eq, hca1_eq, hl1_eq⟩ |
      ⟨hc1_z, hcl2_1, hwC2_1, hpc13_1, hx0'_1, hx1'_1, hx2'_1, hx3'_1, hst'_1, hr1_eq, hw1_eq, hca1_eq, hl1_eq⟩
  · rcases hbr2 with ⟨_, hr2_eq, hw2_eq, hca2_eq, hl2_eq⟩ | ⟨hc2_z, _⟩
    · refine ⟨?_, ?_, ?_, rfl, ?_⟩
      · rw [hr1_eq, hr2_eq, hsim1.2, hfilt_eq]
      · rw [hw1_eq, hw2_eq]
      · rw [hca1_eq, hca2_eq]
      · rw [hl1_eq, hl2_eq, hsim1.1]
    · exfalso; rw [← hexp_eq] at hc2_z; exact hc1_nz hc2_z
  · rcases hbr2 with ⟨hc2_nz, _⟩ |
        ⟨_, hcl2_2, hwC2_2, hpc13_2, hx0'_2, hx1'_2, hx2'_2, hx3'_2, hst'_2, hr2_eq, hw2_eq, hca2_eq, hl2_eq⟩
    · exfalso; rw [hexp_eq] at hc1_z; exact hc2_nz hc1_z
    · have hsim2 : evsC2_1.length = evsC2_2.length ∧ evsC2_1.flatMap Event.accesses = evsC2_2.flatMap Event.accesses := by
        have hmem_eq2 : ∀ p, Within a.store IsWithinSlotRange.STORE_FIXED p → s13_1.mem.read8 p = s13_2.mem.read8 p := by
          intro p hp; rw [hst'_1 p hp, hst'_2 p hp]; exact hagree p hp
        have hregs2 := calleeRegsEq_entry (hx0'_1.trans hx0'_2.symm) (hx1'_1.trans hx1'_2.symm)
          (hx2'_1.trans hx2'_2.symm) (hx3'_1.trans hx3'_2.symm)
        exact callee_sim hwC2_1 0 (by omega) rfl s13_2 fc2_2 evsC2_2 hwC2_2 hcl2_1 hcl2_2
          (hpc13_1.trans (BitVec.add_zero _).symm) (hpc13_2.trans (BitVec.add_zero _).symm)
          hmem_eq2 hent1.2.1 (fun _ _ => hx0'_1) hregs2
      refine ⟨?_, ?_, ?_, rfl, ?_⟩
      · rw [hr1_eq, hr2_eq, hsim1.2, hsim2.2, hfilt_eq]
      · rw [hw1_eq, hw2_eq]
      · rw [hca1_eq, hca2_eq]
      · rw [hl1_eq, hl2_eq, hsim1.1, hsim2.1]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨0x20000, 10, 200000⟩
  let base : BitVec 64 := 0x1000#64
  let calleeBase : BitVec 64 := 0x2000#64
  let prog := Arm64.Program.ofWords base (linkedWords base calleeBase)
  let cProg := Arm64.Program.ofWords calleeBase cWords.toList
  let codeMem := mkCodeMem base prog
  let cCodeMem := mkCodeMem calleeBase cProg
  let sp0 : BitVec 64 := 0x10000#64
  let mem : Arm64.Memory :=
    { cells := fun p =>
        if base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length then
          codeMem.cells p
        else if calleeBase.toNat ≤ p.toNat ∧ p.toNat < calleeBase.toNat + cProg.code.length then
          cCodeMem.cells p
        else if sp0.toNat - 48 ≤ p.toNat ∧ p.toNat < sp0.toNat then
          some (some Perm.rw, 0#8)
        else if p = addr (a.store + IsWithinSlotRange.STORE_SLOT_DURATION_MS) then
          some (some Perm.ro, 1#8)
        else if 0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + IsWithinSlotRange.STORE_FIXED then
          some (some Perm.ro, 0#8)
        else
          none }
  let regs0 := ((({ regs := fun _ => 0#64 } : Arm64.RegFile).write 0#5 (addr a.store)).write 1#5
    (addr a.slot)).write 2#5 (addr a.current_time_ms)
  let regs1 := regs0.write 30#5 0x4000#64
  let s : Arm64.State :=
    { regs := regs1
      pc := base
      sp := sp0
      pstate := {}
      mem := mem
      status := .Running }
  let e : Contract.Env :=
    { state := s
      prog := prog
      base := base
      textBytes := bytes0.size
      calleeName := fun q => if q = calleeBase then "lantern_is_within_slot_range" else ""
      mkEvent := mkEvent
      stackBytes := 48
      entryOffset := 0 }
  have hlen_caller : prog.code.length = 60 := by
    change (Arm64.Program.ofWords base (linkedWords base calleeBase)).code.length = 60
    rw [ofWords_code_length, linkedWords_length]
  have hlen_callee : cProg.code.length = 4 * cWords.size := by
    change (Arm64.Program.ofWords calleeBase cWords.toList).code.length = 4 * cWords.size
    rw [ofWords_code_length]; simp [cWords_size]
  have hcl_caller : prog.CodeLoaded mem := by
    have hcm := mkCodeMem_codeLoaded base (linkedArr base calleeBase) (by decide) (by decide)
    rw [Arm64.Program.CodeLoaded] at hcm ⊢
    rcases hcm with ⟨h1, h2, hcode⟩
    refine ⟨h1, h2, fun i hi => ?_⟩
    obtain ⟨hr, hp, hl⟩ := hcode i hi
    have hi60 : i < 60 := by simpa [hlen_caller] using hi
    have hsub : (prog.base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
      change (0x1000#64 + BitVec.ofNat 64 i).toNat = 0x1000 + i
      have hb0 : (0x1000#64 : BitVec 64).toNat = 0x1000 := rfl
      rw [BitVec.toNat_add, hb0, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x1000 + i < 2 ^ 64)]
    have hcond : base.toNat ≤ (prog.base + BitVec.ofNat 64 i).toNat ∧
        (prog.base + BitVec.ofNat 64 i).toNat < base.toNat + prog.code.length := by
      rw [hsub, hlen_caller]; exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi60 _⟩
    have hcell : mem.cells (prog.base + BitVec.ofNat 64 i) = codeMem.cells (prog.base + BitVec.ofNat 64 i) := by
      dsimp only [mem]; simp only [hcond, and_self, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · change mem.read8 _ = _; simp only [Arm64.Memory.read8, hcell]; exact hr
    · change mem.perm _ = _; simp only [Arm64.Memory.perm, hcell]; exact hp
    · change mem.isLazyFree _ = _; simp only [Arm64.Memory.isLazyFree, hcell]; exact hl
  have hcl_callee : cProg.CodeLoaded mem := by
    have hcm := mkCodeMem_codeLoaded calleeBase cWords (by decide) (by decide)
    rw [Arm64.Program.CodeLoaded] at hcm ⊢
    rcases hcm with ⟨h1, h2, hcode⟩
    refine ⟨h1, h2, fun i hi => ?_⟩
    obtain ⟨hr, hp, hl⟩ := hcode i hi
    have hi136 : i < 136 := by rw [hlen_callee, cWords_size] at hi; exact hi
    have hsub : (cProg.base + BitVec.ofNat 64 i).toNat = calleeBase.toNat + i := by
      change (0x2000#64 + BitVec.ofNat 64 i).toNat = 0x2000 + i
      have hb0 : (0x2000#64 : BitVec 64).toNat = 0x2000 := rfl
      rw [BitVec.toNat_add, hb0, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x2000 + i < 2 ^ 64)]
    have hnot_caller : ¬(base.toNat ≤ (cProg.base + BitVec.ofNat 64 i).toNat ∧
        (cProg.base + BitVec.ofNat 64 i).toNat < base.toNat + prog.code.length) := by
      rw [hsub, hlen_caller]; change ¬(0x1000 ≤ 0x2000 + i ∧ 0x2000 + i < 0x1000 + 60); omega
    have hcond : calleeBase.toNat ≤ (cProg.base + BitVec.ofNat 64 i).toNat ∧
        (cProg.base + BitVec.ofNat 64 i).toNat < calleeBase.toNat + cProg.code.length := by
      rw [hsub, hlen_callee, cWords_size]; exact ⟨Nat.le_add_right _ _, by omega⟩
    have hcell : mem.cells (cProg.base + BitVec.ofNat 64 i) = cCodeMem.cells (cProg.base + BitVec.ofNat 64 i) := by
      dsimp only [mem]; rw [ite_eq_right hnot_caller, ite_eq_left hcond]
    refine ⟨?_, ?_, ?_⟩
    · change mem.read8 _ = _; simp only [Arm64.Memory.read8, hcell]; exact hr
    · change mem.perm _ = _; simp only [Arm64.Memory.perm, hcell]; exact hp
    · change mem.isLazyFree _ = _; simp only [Arm64.Memory.isLazyFree, hcell]; exact hl
  have hnot_code_store : ∀ p : BitVec 64, 0x20000 ≤ p.toNat →
      p.toNat < 0x20000 + IsWithinSlotRange.STORE_FIXED →
      ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) ∧
      ¬(calleeBase.toNat ≤ p.toNat ∧ p.toNat < calleeBase.toNat + cProg.code.length) ∧
      ¬(sp0.toNat - 48 ≤ p.toNat ∧ p.toNat < sp0.toNat) := by
    intro p hp1 hp2
    rw [hlen_caller, hlen_callee, cWords_size]
    have hb : base.toNat = 0x1000 := rfl
    have hcb : calleeBase.toNat = 0x2000 := rfl
    have hsp : sp0.toNat = 0x10000 := rfl
    omega
  have hdur_nz : 0 < IsWithinSlotRange.slotDurationMs (fun p => mem.read8 p) (toCurrArgs a) := by
    have h1 : 0x20000 ≤ (addr (a.store + IsWithinSlotRange.STORE_SLOT_DURATION_MS)).toNat := by
      rw [BitVec.toNat_ofNat]; simp only [a, IsWithinSlotRange.STORE_SLOT_DURATION_MS,
        IsWithinSlotRange.STORE_CONFIG, IsWithinSlotRange.CONFIG_SLOT_DURATION_MS]; omega
    have h2 : (addr (a.store + IsWithinSlotRange.STORE_SLOT_DURATION_MS)).toNat <
        0x20000 + IsWithinSlotRange.STORE_FIXED := by
      rw [BitVec.toNat_ofNat]; simp only [a, IsWithinSlotRange.STORE_SLOT_DURATION_MS,
        IsWithinSlotRange.STORE_CONFIG, IsWithinSlotRange.CONFIG_SLOT_DURATION_MS,
        IsWithinSlotRange.STORE_FIXED, IsWithinSlotRange.CONFIG_SIZE]; omega
    obtain ⟨hnc1, hnc2, hns⟩ := hnot_code_store _ h1 h2
    have hcell : mem.cells (addr (a.store + IsWithinSlotRange.STORE_SLOT_DURATION_MS)) = some (some Perm.ro, 1#8) := by
      dsimp only [mem]; rw [ite_eq_right hnc1, ite_eq_right hnc2, ite_eq_right hns, ite_eq_left rfl]
    have h0 : mem.read8 (addr (a.store + IsWithinSlotRange.STORE_SLOT_DURATION_MS)) = 1#8 := by
      simp [Arm64.Memory.read8, hcell]
    have hbyte0 : (byteAt (fun p => mem.read8 p) ((toCurrArgs a).store + IsWithinSlotRange.STORE_SLOT_DURATION_MS)).toNat = 1 := by
      change (mem.read8 (addr (a.store + IsWithinSlotRange.STORE_SLOT_DURATION_MS))).toNat = 1
      rw [h0]; rfl
    change 0 < readLE (fun p => mem.read8 p) ((toCurrArgs a).store + IsWithinSlotRange.STORE_SLOT_DURATION_MS) 8
    have hle : (byteAt (fun p => mem.read8 p) ((toCurrArgs a).store + IsWithinSlotRange.STORE_SLOT_DURATION_MS)).toNat +
        256 * readLE (fun p => mem.read8 p) ((toCurrArgs a).store + IsWithinSlotRange.STORE_SLOT_DURATION_MS + 1) 7 =
        readLE (fun p => mem.read8 p) ((toCurrArgs a).store + IsWithinSlotRange.STORE_SLOT_DURATION_MS) 8 := rfl
    rw [← hle, hbyte0]; omega
  have hdisp_zero : IsWithinSlotRange.disparity (fun p => mem.read8 p) (toCurrArgs a) = 0 := by
    unfold IsWithinSlotRange.disparity u64At
    have hbyte : ∀ k < 8,
        (byteAt (fun p => mem.read8 p) ((toCurrArgs a).store + IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k)).toNat = 0 := by
      intro k hk
      change (mem.read8 (addr (a.store + IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k))).toNat = 0
      have h1 : 0x20000 ≤ (addr (a.store + IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k)).toNat := by
        rw [BitVec.toNat_ofNat]; simp only [a, IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY,
          IsWithinSlotRange.STORE_CONFIG, IsWithinSlotRange.CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY]; omega
      have h2 : (addr (a.store + IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k)).toNat <
          0x20000 + IsWithinSlotRange.STORE_FIXED := by
        rw [BitVec.toNat_ofNat]; simp only [a, IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY,
          IsWithinSlotRange.STORE_CONFIG, IsWithinSlotRange.CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY,
          IsWithinSlotRange.STORE_FIXED, IsWithinSlotRange.CONFIG_SIZE]; omega
      obtain ⟨hnc1, hnc2, hns⟩ := hnot_code_store _ h1 h2
      have hne : addr (a.store + IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k) ≠
          addr (a.store + IsWithinSlotRange.STORE_SLOT_DURATION_MS) := by
        intro heq
        have ht := congrArg BitVec.toNat heq
        simp only [a, IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY,
          IsWithinSlotRange.STORE_SLOT_DURATION_MS, IsWithinSlotRange.STORE_CONFIG,
          IsWithinSlotRange.CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY,
          IsWithinSlotRange.CONFIG_SLOT_DURATION_MS] at ht
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at ht; omega
      have hcell : mem.cells (addr (a.store + IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k)) =
          some (some Perm.ro, 0#8) := by
        dsimp only [mem]
        rw [ite_eq_right hnc1, ite_eq_right hnc2, ite_eq_right hns, ite_eq_right hne, ite_eq_left ⟨h1, h2⟩]
      simp [Arm64.Memory.read8, hcell]
    have hstep : ∀ w k, k + w ≤ 8 →
        readLE (fun p => mem.read8 p) ((toCurrArgs a).store + IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k) w = 0 := by
      intro w
      induction w with
      | zero => intro k _; rfl
      | succ w ih =>
        intro k hk
        unfold readLE
        rw [hbyte k (by omega)]
        have htail := ih (k + 1) (by omega)
        rw [← Nat.add_assoc] at htail
        rw [htail]
    exact hstep 8 0 (by omega)
  have hclk_lt : a.current_time_ms + IsWithinSlotRange.disparity (fun p => mem.read8 p) (toCurrArgs a) < 2 ^ 64 - 1 := by
    rw [hdisp_zero]; simp only [a]; omega
  have hent : spec.entry (fun p => mem.read8 p) a :=
    ⟨by decide, by unfold Fits IsWithinSlotRange.STORE_FIXED IsWithinSlotRange.STORE_CONFIG IsWithinSlotRange.CONFIG_SIZE; decide,
     by decide, by decide, by decide, hdur_nz, hclk_lt⟩
  have hfix : fixEnv e := by
    refine ⟨by decide, rfl, rfl, calleeBase, rfl, by unfold CallReach; dsimp [e]; decide, by unfold CallReach; dsimp [e]; decide, rfl, hcl_callee, by decide, ?_⟩
    intro q hq hstk
    dsimp [Contract.stack, e, s] at hstk
    dsimp [Within] at hq
    rw [cWords_size] at hq
    have hcb : calleeBase.toNat = 0x2000 := rfl
    have hsp : sp0.toNat = 0x10000 := rfl
    omega
  refine ⟨e, fun p => mem.read8 p, a, hent, ⟨hfix, ?_⟩⟩
  refine
    { loaded := hcl_caller
      placed := by decide
      running := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argRegs := fun i hi => by
        have hi3 : i < 3 := by simpa [argsList, IsCurrentOrNextSlot.argsList] using hi
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
          simp [e, s, regs1, regs0, argReg, argsList, IsCurrentOrNextSlot.argsList, a, addr,
            Arm64.State.readReg64, Arm64.RegFile.write, Arm64.RegFile.read]
      argFit := fun x hx => by
        simp [argsList, IsCurrentOrNextSlot.argsList, a] at hx
        rcases hx with rfl | rfl | rfl <;> decide
      spAligned := by decide
      stackBytes := rfl
      stackRoom := by decide
      stackApart := fun p hp => by
        change sp0.toNat - 48 ≤ p.toNat ∧ p.toNat < sp0.toNat at hp
        have hsp : sp0.toNat = 0x10000 := rfl
        refine ⟨?_, ?_, False.elim⟩
        · change ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + bytes0.size)
          have hb : base.toNat = 0x1000 := rfl
          have hbs : bytes0.size = 60 := by decide
          omega
        · change ¬(0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + IsWithinSlotRange.STORE_FIXED)
          unfold IsWithinSlotRange.STORE_FIXED IsWithinSlotRange.STORE_CONFIG IsWithinSlotRange.CONFIG_SIZE
          omega
      dataApart := fun _ hw => by cases hw
      stackPerm := fun p hp => by
        change sp0.toNat - 48 ≤ p.toNat ∧ p.toNat < sp0.toNat at hp
        have hsp : sp0.toNat = 0x10000 := rfl
        have hb : base.toNat = 0x1000 := rfl
        have hcb : calleeBase.toNat = 0x2000 := rfl
        have hnc1 : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
          rw [hlen_caller]; omega
        have hnc2 : ¬(calleeBase.toNat ≤ p.toNat ∧ p.toNat < calleeBase.toNat + cProg.code.length) := by
          rw [hlen_callee, cWords_size]; omega
        have hcell : mem.cells p = some (some Perm.rw, 0#8) := by
          dsimp only [mem]; rw [ite_eq_right hnc1, ite_eq_right hnc2, ite_eq_left hp]
        refine ⟨?_, ?_⟩
        · dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
          rw [hcell]; decide
        · dsimp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.perm, e, s]
          rw [hcell]; decide
      readPerm := fun p hp => by
        change 0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + IsWithinSlotRange.STORE_FIXED at hp
        obtain ⟨hnc1, hnc2, hns⟩ := hnot_code_store p hp.1 hp.2
        by_cases heq : p = addr (a.store + IsWithinSlotRange.STORE_SLOT_DURATION_MS)
        · have hcell : mem.cells p = some (some Perm.ro, 1#8) := by
            dsimp only [mem]; rw [ite_eq_right hnc1, ite_eq_right hnc2, ite_eq_right hns, ite_eq_left heq]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
          rw [hcell]; decide
        · have hcell : mem.cells p = some (some Perm.ro, 0#8) := by
            dsimp only [mem]
            rw [ite_eq_right hnc1, ite_eq_right hnc2, ite_eq_right hns, ite_eq_right heq, ite_eq_left hp]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
          rw [hcell]; decide
      writePerm := fun _ hw => by cases hw }

end Lantern.Proofs.ARM64.lantern_is_current_or_next_slot

namespace Lantern.ARM64.lantern_is_current_or_next_slot

abbrev machine : Lantern.Contract.Machine Lantern.Reference.IsCurrentOrNextSlot.Args :=
  Lantern.Proofs.ARM64.lantern_is_current_or_next_slot.machine

abbrev stepBound :
    Lantern.Reference.Memory → Lantern.Reference.IsCurrentOrNextSlot.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_is_current_or_next_slot.stepBound

abbrev equal :
    Lantern.Reference.IsCurrentOrNextSlot.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_is_current_or_next_slot.equal

abbrev publicTrace :
    Lantern.Reference.IsCurrentOrNextSlot.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_is_current_or_next_slot.publicTrace

abbrev nonVacuity :
    ∃ e m a,
      Lantern.Reference.IsCurrentOrNextSlot.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_is_current_or_next_slot.nonVacuity

end Lantern.ARM64.lantern_is_current_or_next_slot
