import LanternReference.IsCompoundingWithdrawalCredential
import LanternReference.HasCompoundingWithdrawalCredential
import LanternModels.ARM64.lantern_is_compounding_withdrawal_credentialImage
import LanternModels.ARM64.lantern_has_compounding_withdrawal_credentialImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers
import LanternProofs.ARM64.lantern_is_compounding_withdrawal_credential.Equal

/-!
ARM64 (`Armv8.0-A`, AAPCS64) `equal`, `publicTrace`, and `nonVacuity`
proofs for `lantern_has_compounding_withdrawal_credential`.

Composes the pre-verified `Lantern.ARM64.lantern_is_compounding_withdrawal_credential`
contract across the `bl lantern_is_compounding_withdrawal_credential` call at `+0xc`.
-/
namespace Lantern.Proofs.ARM64.lantern_has_compounding_withdrawal_credential

open Arm64
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_has_compounding_withdrawal_credential
open Lantern.Reference
open Lantern.Reference.HasCompoundingWithdrawalCredential
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers

def stepBound : Lantern.Reference.Memory → Args → Nat := fun _ _ => 12

def mkEvent (inst : Arm64.Instr) (s : Arm64.State) : Event :=
  { pc := s.pc
    low := s.sp
    accesses := dataAccesses inst s
    target := match inst with
      | .bl offset => some (s.pc + offset)
      | .blr rn => some (s.readReg64 rn)
      | _ => none }

def linkedWords (base calleeBase : BitVec 64) : List (BitVec 32) :=
  [words0[0], words0[1], words0[2], blWord (callImm (base + 12#64) calleeBase), words0[4], words0[5]]

def fixEnv (e : Contract.Env) : Prop :=
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.mkEvent = mkEvent ∧
  ∃ calleeBase : BitVec 64,
    e.prog = Arm64.Program.ofWords e.base (linkedWords e.base calleeBase) ∧
    CallReach (e.base + 12#64) calleeBase ∧
    e.calleeName calleeBase = "lantern_is_compounding_withdrawal_credential" ∧
    (Arm64.Program.ofWords calleeBase
      Lantern.Proofs.ARM64.lantern_is_compounding_withdrawal_credential.imageWords).CodeLoaded e.state.mem ∧
    (∀ p, Within calleeBase.toNat
      Lantern.Models.ARM64.lantern_is_compounding_withdrawal_credential.bytes0.size p → ¬stack e p)

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv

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

private theorem sub_sub_16_toNat (sp : BitVec 64) : (sp - (sp - 16#64)).toNat = 16 := by
  bv_omega

private theorem sub_self_toNat (sp : BitVec 64) : (sp - sp).toNat = 0 := by
  bv_omega

private theorem callee_trace_info {calleeBase : BitVec 64}
    {s f : Arm64.State} {evs : List Event}
    (hload : (Arm64.Program.ofWords calleeBase
      Lantern.Proofs.ARM64.lantern_is_compounding_withdrawal_credential.imageWords).CodeLoaded s.mem)
    (hpc : s.pc = calleeBase)
    (hw : DWalk (Arm64.Program.ofWords calleeBase
      Lantern.Proofs.ARM64.lantern_is_compounding_withdrawal_credential.imageWords)
      Lantern.Proofs.ARM64.lantern_is_compounding_withdrawal_credential.mkEvent 0 s f evs) :
    (∀ p, f.mem.perm p = s.mem.perm p) ∧
    (∀ p, s.mem.isLazyFree p = false → f.mem.isLazyFree p = false) ∧
    evs.length = 6 ∧
    (∀ ev ∈ evs, ev.target = none) ∧
    (evs.flatMap Event.accesses).filter (fun da => da.write == false) =
      [{ write := false, address := s.readReg64 (argReg 0), bytes := 1 }] ∧
    (evs.flatMap Event.accesses).filter (fun da => da.write == true) =
      [{ write := true, address := s.readReg64 (argReg 1), bytes := 8 }] := by
  let prog := Arm64.Program.ofWords calleeBase
    Lantern.Proofs.ARM64.lantern_is_compounding_withdrawal_credential.imageWords
  let cwords := Lantern.Models.ARM64.lantern_is_compounding_withdrawal_credential.words0
  have hwords : Lantern.Proofs.ARM64.lantern_is_compounding_withdrawal_credential.imageWords = cwords.toList := rfl
  have hf0 : prog.fetchMem s.mem calleeBase = Arm64.decode cwords[0] := by
    have := fetch_word_at calleeBase cwords s.mem hload ⟨0, by decide⟩
    simpa [prog, hwords] using this
  have hdec0 : Arm64.decode cwords[0] =
      some (.ldr .W32 .B8 false (.gpr 2#5) (.Offset (.gpr 0#5) 0#64)) := by decide
  rcases hw with ⟨_, hfetch0, hisret0, _⟩ | ⟨_, hfetch0, _, hw1⟩
  · rw [hpc, hf0, hdec0] at hfetch0; cases hfetch0; simp [isReturn] at hisret0
  · rw [hpc, hf0, hdec0] at hfetch0; cases hfetch0
    let ci0 : Arm64.Instr := .ldr .W32 .B8 false (.gpr 2#5) (.Offset (.gpr 0#5) 0#64)
    let s1 := prog.evalInst ci0 s
    have hs1_mem : s1.mem = s.mem := by
      dsimp only [s1, ci0, Arm64.Program.evalInst, execInstWithSvc, execLdr]
      by_cases h1 : (!checkAddrSPAligned s (.Offset (.gpr 0#5) 0#64)) = true
      · simp only [h1, ↓reduceIte]; rfl
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (!s.mem.canRead (evalAddrMode s (.Offset (.gpr 0#5) 0#64)).1 MemWidth.B8.bytes) = true
        · simp only [h2, ↓reduceIte]; rfl
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]; rfl
    have hs1_x1 : s1.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) := by
      dsimp only [s1, ci0, Arm64.Program.evalInst, execInstWithSvc, execLdr]
      by_cases h1 : (!checkAddrSPAligned s (.Offset (.gpr 0#5) 0#64)) = true
      · simp only [h1, ↓reduceIte]; rfl
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (!s.mem.canRead (evalAddrMode s (.Offset (.gpr 0#5) 0#64)).1 MemWidth.B8.bytes) = true
        · simp only [h2, ↓reduceIte]; rfl
        · simp only [h2, Bool.false_eq_true, ↓reduceIte, readReg64_advancePC]
          exact writeReg64_readReg64_diff s 2#5 1#5 _ (by decide)
    have hs1_pc : s1.pc = calleeBase + 4#64 ∨ s1.status ≠ .Running := by
      dsimp only [s1, ci0, Arm64.Program.evalInst, execInstWithSvc, execLdr]
      by_cases h1 : (!checkAddrSPAligned s (.Offset (.gpr 0#5) 0#64)) = true
      · right; simp [h1, State.setStatus]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (!s.mem.canRead (evalAddrMode s (.Offset (.gpr 0#5) 0#64)).1 MemWidth.B8.bytes) = true
        · right; simp [h2, State.setStatus]
        · left; simp only [h2, Bool.false_eq_true, ↓reduceIte]; simp [evalAddrMode, State.advancePC, State.writeReg, State.writeReg64, hpc]
    rcases hw1 with ⟨hrun1, hfetch1, hisret1, _⟩ | ⟨hrun1, hfetch1, _, hw2⟩
    · rcases hs1_pc with hpc1 | hnr1
      · have hf1 : prog.fetchMem s1.mem (calleeBase + 4#64) = Arm64.decode cwords[1] := by
          rw [hs1_mem]
          simpa [prog, hwords] using fetch_word_at calleeBase cwords s.mem hload ⟨1, by decide⟩
        have hdec1 : Arm64.decode cwords[1] =
            some (.addSubImm .W32 .SUBS .xzr (.gpr 2#5) 2#12 false) := by decide
        rw [hpc1, hf1, hdec1] at hfetch1; cases hfetch1; simp [isReturn] at hisret1
      · exact absurd hrun1 hnr1
    · rcases hs1_pc with hpc1 | hnr1
      · have hf1 : prog.fetchMem s1.mem (calleeBase + 4#64) = Arm64.decode cwords[1] := by
          rw [hs1_mem]
          simpa [prog, hwords] using fetch_word_at calleeBase cwords s.mem hload ⟨1, by decide⟩
        have hdec1 : Arm64.decode cwords[1] =
            some (.addSubImm .W32 .SUBS .xzr (.gpr 2#5) 2#12 false) := by decide
        rw [hpc1, hf1, hdec1] at hfetch1; cases hfetch1
        let ci1 : Arm64.Instr := .addSubImm .W32 .SUBS .xzr (.gpr 2#5) 2#12 false
        let s2 := prog.evalInst ci1 s1
        have hs2_mem : s2.mem = s.mem := by
          dsimp only [s2, ci1, Arm64.Program.evalInst, execInstWithSvc, execAddSubImm]
          generalize (evalAddSub .W32 .SUBS (s1.readReg .W32 (.gpr 2#5)) _).2 = ps
          cases ps <;> simpa [State.advancePC, State.setPState, State.writeReg, State.writeReg64, State.writeReg32] using hs1_mem
        have hs2_x1 : s2.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) := by
          dsimp only [s2, ci1, Arm64.Program.evalInst, execInstWithSvc, execAddSubImm]
          generalize (evalAddSub .W32 .SUBS (s1.readReg .W32 (.gpr 2#5)) _).2 = ps
          cases ps <;> simpa [State.advancePC, State.setPState, State.writeReg, State.writeReg64, State.writeReg32,
              State.readReg64, Reg.xzr] using hs1_x1
        have hs2_pc : s2.pc = calleeBase + 8#64 := by
          dsimp only [s2, ci1, Arm64.Program.evalInst, execInstWithSvc, execAddSubImm]
          generalize (evalAddSub .W32 .SUBS (s1.readReg .W32 (.gpr 2#5)) _).2 = ps
          cases ps <;> · simp [State.advancePC, State.setPState, State.writeReg, State.writeReg64, hpc1]; bv_omega
        rcases hw2 with ⟨_, hfetch2, hisret2, _⟩ | ⟨_, hfetch2, _, hw3⟩
        · have hf2 : prog.fetchMem s2.mem (calleeBase + 8#64) = Arm64.decode cwords[2] := by
            rw [hs2_mem]
            simpa [prog, hwords] using fetch_word_at calleeBase cwords s.mem hload ⟨2, by decide⟩
          have hdec2 : Arm64.decode cwords[2] =
              some (.condSelect .W64 .CSINC (.gpr 3#5) .xzr .xzr .NE) := by decide
          rw [hs2_pc, hf2, hdec2] at hfetch2; cases hfetch2; simp [isReturn] at hisret2
        · have hf2 : prog.fetchMem s2.mem (calleeBase + 8#64) = Arm64.decode cwords[2] := by
            rw [hs2_mem]
            simpa [prog, hwords] using fetch_word_at calleeBase cwords s.mem hload ⟨2, by decide⟩
          have hdec2 : Arm64.decode cwords[2] =
              some (.condSelect .W64 .CSINC (.gpr 3#5) .xzr .xzr .NE) := by decide
          rw [hs2_pc, hf2, hdec2] at hfetch2; cases hfetch2
          let ci2 : Arm64.Instr := .condSelect .W64 .CSINC (.gpr 3#5) .xzr .xzr .NE
          let s3 := prog.evalInst ci2 s2
          have hs3_mem : s3.mem = s.mem := by
            simpa [s3, ci2, Arm64.Program.evalInst, execInstWithSvc, execCondSelect, State.advancePC,
              State.writeReg, State.writeReg64] using hs2_mem
          have hs3_x1 : s3.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) := by
            dsimp only [s3, ci2, Arm64.Program.evalInst, execInstWithSvc, execCondSelect]
            rw [readReg64_advancePC]
            exact (writeReg64_readReg64_diff s2 3#5 1#5 _ (by decide)).trans hs2_x1
          have hs3_pc : s3.pc = calleeBase + 12#64 := by
            dsimp only [s3, ci2, Arm64.Program.evalInst, execInstWithSvc, execCondSelect]
            simp [State.advancePC, State.writeReg, State.writeReg64, hs2_pc]
            bv_omega
          rcases hw3 with ⟨_, hfetch3, hisret3, _⟩ | ⟨_, hfetch3, _, hw4⟩
          · have hf3 : prog.fetchMem s3.mem (calleeBase + 12#64) = Arm64.decode cwords[3] := by
              rw [hs3_mem]
              simpa [prog, hwords] using fetch_word_at calleeBase cwords s.mem hload ⟨3, by decide⟩
            have hdec3 : Arm64.decode cwords[3] =
                some (.str .X64 (.gpr 3#5) (.Offset (.gpr 1#5) 0#64)) := by decide
            rw [hs3_pc, hf3, hdec3] at hfetch3; cases hfetch3; simp [isReturn] at hisret3
          · have hf3 : prog.fetchMem s3.mem (calleeBase + 12#64) = Arm64.decode cwords[3] := by
              rw [hs3_mem]
              simpa [prog, hwords] using fetch_word_at calleeBase cwords s.mem hload ⟨3, by decide⟩
            have hdec3 : Arm64.decode cwords[3] =
                some (.str .X64 (.gpr 3#5) (.Offset (.gpr 1#5) 0#64)) := by decide
            rw [hs3_pc, hf3, hdec3] at hfetch3; cases hfetch3
            let ci3 : Arm64.Instr := .str .X64 (.gpr 3#5) (.Offset (.gpr 1#5) 0#64)
            let s4 := prog.evalInst ci3 s3
            have hs4_perm : ∀ p, s4.mem.perm p = s.mem.perm p := by
              intro p
              dsimp only [s4, ci3, Arm64.Program.evalInst, execInstWithSvc, execStr, MemWidth.bytes]
              by_cases hsp : (!checkAddrSPAligned s3 (.Offset (.gpr 1#5) 0#64)) = true
              · simp only [hsp, ↓reduceIte, State.setStatus, hs3_mem]
              · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
                by_cases hcw : (!s3.mem.canWrite (evalAddrMode s3 (.Offset (.gpr 1#5) 0#64)).1 8) = true
                · simp only [hcw, ↓reduceIte]; simp [State.setStatus, hs3_mem]
                · simp only [hcw, Bool.false_eq_true, ↓reduceIte]
                  cases (evalAddrMode s3 (.Offset (.gpr 1#5) 0#64)).2 <;>
                    simp [State.advancePC, State.setMem, State.writeReg64,
                      Arm64.Memory.writeSized, perm_write64, hs3_mem]
            have hs4_lazy : ∀ p, s.mem.isLazyFree p = false → s4.mem.isLazyFree p = false := by
              intro p hp
              dsimp only [s4, ci3, Arm64.Program.evalInst, execInstWithSvc, execStr, MemWidth.bytes]
              by_cases hsp : (!checkAddrSPAligned s3 (.Offset (.gpr 1#5) 0#64)) = true
              · simp only [hsp, ↓reduceIte, State.setStatus, hs3_mem, hp]
              · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
                by_cases hcw : (!s3.mem.canWrite (evalAddrMode s3 (.Offset (.gpr 1#5) 0#64)).1 8) = true
                · simp only [hcw, ↓reduceIte]; simp [State.setStatus, hs3_mem, hp]
                · simp only [hcw, Bool.false_eq_true, ↓reduceIte]
                  cases (evalAddrMode s3 (.Offset (.gpr 1#5) 0#64)).2 <;>
                    · simp only [State.advancePC, State.setMem, State.writeReg64,
                        Arm64.Memory.writeSized, hs3_mem]
                      exact isLazyFree_write64_false _ _ _ _ hp
            have hstep4 :
                (s4.status ≠ .Running) ∨
                (s4.pc = calleeBase + 16#64 ∧ prog.CodeLoaded s4.mem) := by
              dsimp only [s4, ci3, Arm64.Program.evalInst, execInstWithSvc, execStr, MemWidth.bytes]
              by_cases hsp : (!checkAddrSPAligned s3 (.Offset (.gpr 1#5) 0#64)) = true
              · left; simp [hsp, State.setStatus]
              · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
                by_cases hcw : (!s3.mem.canWrite (evalAddrMode s3 (.Offset (.gpr 1#5) 0#64)).1 8) = true
                · left; simp [hcw, State.setStatus]
                · simp only [hcw, Bool.false_eq_true, ↓reduceIte]
                  right
                  refine ⟨by dsimp only [evalAddrMode]; simp [State.advancePC, State.setMem, hs3_pc]; bv_omega, ?_⟩
                  have hcanW : s3.mem.canWrite (evalAddrMode s3 (.Offset (.gpr 1#5) 0#64)).1 8 = true := by
                    by_cases hcwT : s3.mem.canWrite (evalAddrMode s3 (.Offset (.gpr 1#5) 0#64)).1 8 = true
                    · exact hcwT
                    · exfalso; apply hcw; simp [hcwT]
                  refine codeLoaded_of_mem_eq hload ?_ ?_ ?_
                  · intro i hi
                    have hcl := hload
                    rw [Arm64.Program.CodeLoaded] at hcl
                    have hprx : s.mem.perm (prog.base + BitVec.ofNat 64 i) = some Perm.rx :=
                      (hcl.2.2 i hi).2.1
                    have hne : ∀ k < 8, prog.base + BitVec.ofNat 64 i ≠
                        (evalAddrMode s3 (.Offset (.gpr 1#5) 0#64)).1 + BitVec.ofNat 64 k := by
                      intro k hk heq
                      have hcw3 : s3.mem.canWrite (evalAddrMode s3 (.Offset (.gpr 1#5) 0#64)).1 8 = true := hcanW
                      simp only [Arm64.Memory.canWrite] at hcw3
                      obtain ⟨q, hq1, _, hq3⟩ := allPerm_w_at 8 k hk hcw3
                      rw [← heq, hs3_mem, hprx] at hq1
                      cases hq1
                      simp [Perm.rx] at hq3
                    simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs3_mem]
                    exact read8_write64_ne_of_forall s.mem _ _ _ hne
                  · intro p
                    simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs3_mem]
                    exact perm_write64 _ _ _ _
                  · intro p hp
                    simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs3_mem]
                    exact isLazyFree_write64_false _ _ _ _ hp
            rcases hstep4 with hnr4 | ⟨hpc4, hload4⟩
            · rcases hw4 with ⟨hrun4, _, _, _⟩ | ⟨hrun4, _, _, _⟩ <;> exact absurd hrun4 hnr4
            · rcases hw4 with ⟨_, hfetch4, hisret4, _⟩ | ⟨_, hfetch4, _, hw5⟩
              · have hf4 : prog.fetchMem s4.mem (calleeBase + 16#64) = Arm64.decode cwords[4] := by
                  simpa [prog, hwords] using fetch_word_at calleeBase cwords s4.mem hload4 ⟨4, by decide⟩
                have hdec4 : Arm64.decode cwords[4] =
                    some (.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0) := by decide
                rw [hpc4, hf4, hdec4] at hfetch4; cases hfetch4; simp [isReturn] at hisret4
              · have hf4 : prog.fetchMem s4.mem (calleeBase + 16#64) = Arm64.decode cwords[4] := by
                  simpa [prog, hwords] using fetch_word_at calleeBase cwords s4.mem hload4 ⟨4, by decide⟩
                have hdec4 : Arm64.decode cwords[4] =
                    some (.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0) := by decide
                rw [hpc4, hf4, hdec4] at hfetch4; cases hfetch4
                let ci4 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
                let s5 := prog.evalInst ci4 s4
                have hs5_mem : s5.mem = s4.mem := by
                  simp [s5, ci4, Arm64.Program.evalInst, execInstWithSvc, execMoveWide, State.advancePC,
                    State.writeReg, State.writeReg64]
                have hs5_pc : s5.pc = calleeBase + 20#64 := by
                  dsimp only [s5, ci4, Arm64.Program.evalInst, execInstWithSvc, execMoveWide]
                  simp [State.advancePC, State.writeReg, State.writeReg64, hpc4]
                  bv_omega
                have hf5 : prog.fetchMem s5.mem (calleeBase + 20#64) = Arm64.decode cwords[5] := by
                  rw [hs5_mem]
                  simpa [prog, hwords] using fetch_word_at calleeBase cwords s4.mem hload4 ⟨5, by decide⟩
                have hdec5 : Arm64.decode cwords[5] = some (.ret (.gpr 30#5)) := by decide
                rcases hw5 with ⟨_, hfetch5, _, _⟩ | ⟨_, hfetch5, hinner5, _⟩
                · rw [hs5_pc, hf5, hdec5] at hfetch5; cases hfetch5
                  have hf_mem : (prog.evalInst (.ret (.gpr 30#5)) s5).mem = s5.mem := rfl
                  refine ⟨?_, ?_, rfl, ?_, ?_, ?_⟩
                  · rw [hf_mem, hs5_mem]; exact hs4_perm
                  · rw [hf_mem, hs5_mem]; exact hs4_lazy
                  · intro ev hev
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
                    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
                  · simp [Lantern.Proofs.ARM64.lantern_is_compounding_withdrawal_credential.mkEvent,
                      dataAccesses, evalAddrMode, argReg]
                  · simp [Lantern.Proofs.ARM64.lantern_is_compounding_withdrawal_credential.mkEvent,
                      dataAccesses, evalAddrMode, argReg]
                    exact hs3_x1
                · rw [hs5_pc, hf5, hdec5] at hfetch5; cases hfetch5
                  exact absurd ⟨by simp [isReturn], rfl⟩ hinner5
      · exact absurd hrun1 hnr1

private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hFix : fixEnv e)
    (hadm : Admissible (argsList a) 16 (spec.readable m a) (spec.writable m a) e m)
    (hEnt : spec.entry m a) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      Returned e f ∧
      (f.readReg64 (argReg 0)).toNat = Status.OK ∧
      HoldsU64 f.mem.read8 a.out (if hasCompoundingBool m a then 1 else 0) ∧
      (∀ p, ¬spec.writable m a p → ¬stack e p → f.mem.read8 p = m p) ∧
      (∀ p ∈ dataBytes e false evs, spec.readable m a p ∨ spec.writable m a p) ∧
      (∀ p ∈ dataBytes e true evs, spec.writable m a p) ∧
      (∀ c ∈ calls e evs, c ∈ spec.callees) ∧
      stackUse e evs ≤ 16 ∧
      evs.length ≤ 12 ∧
      (evs.flatMap Event.accesses).filter (fun da => da.write == false) =
        [{ write := false, address := addr (a.validator + 48), bytes := 1 },
         { write := false, address := e.state.sp - 16#64, bytes := 8 },
         { write := false, address := e.state.sp - 8#64, bytes := 8 }] ∧
      (evs.flatMap Event.accesses).filter (fun da => da.write == true) =
        [{ write := true, address := e.state.sp - 16#64, bytes := 8 },
         { write := true, address := e.state.sp - 8#64, bytes := 8 },
         { write := true, address := addr a.out, bytes := 8 }] ∧
      calls e evs = ["lantern_is_compounding_withdrawal_credential"] ∧
      evs.length = 12 := by
  rcases hFix with ⟨hText, hEntry, hMkEv, calleeBase, hProg, hReach, hCalleeName, hCalleeLoad, hCalleeApartStack⟩
  have hwords : linkedWords e.base calleeBase =
      #[words0[0], words0[1], words0[2], blWord (callImm (e.base + 12#64) calleeBase), words0[4], words0[5]].toList := rfl
  have hfetchAt (k : Fin 6) (mem : Arm64.Memory)
      (hloadM : (Arm64.Program.ofWords e.base (linkedWords e.base calleeBase)).CodeLoaded mem) :
      e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * k.val)) =
        Arm64.decode #[words0[0], words0[1], words0[2], blWord (callImm (e.base + 12#64) calleeBase), words0[4], words0[5]][k.val] := by
    have hloadM' : (Arm64.Program.ofWords e.base
        #[words0[0], words0[1], words0[2], blWord (callImm (e.base + 12#64) calleeBase), words0[4], words0[5]].toList).CodeLoaded mem := by
      simpa [hwords] using hloadM
    rw [hProg]
    exact fetch_word_at e.base _ mem hloadM' k
  have hsp16 : 16 ≤ e.state.sp.toNat := by simpa [hadm.stackBytes] using hadm.stackRoom
  have hspAligned : checkRegSPAligned e.state .sp = true := by
    unfold checkRegSPAligned
    apply beq_iff_eq.mpr
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hadm.spAligned]; rfl
  have hstackIn : ∀ j < 16, stack e (e.state.sp - 16#64 + BitVec.ofNat 64 j) := by
    intro j hj
    unfold stack
    rw [hadm.stackBytes]
    have htoNat : (e.state.sp - 16#64 + BitVec.ofNat 64 j).toNat = e.state.sp.toNat - 16 + j := by
      bv_omega
    rw [htoNat]; omega
  let s0 := e.state
  have hstackSub8 : s0.sp - 16#64 + 8#64 = s0.sp - 8#64 := by bv_omega
  have hpc0 : s0.pc = e.base := by simpa [hEntry] using hadm.pc
  have hf0 : e.prog.fetchMem s0.mem s0.pc = some i0 := by
    rw [hpc0]
    have hf := hfetchAt ⟨0, by omega⟩ s0.mem (hProg ▸ hadm.loaded)
    simpa [dec0] using hf
  have hcw0_a : s0.mem.canWrite (s0.sp - 16#64) 8 = true :=
    canWrite8_of_canWrite1 s0.mem (s0.sp - 16#64) fun j hj =>
      (hadm.stackPerm _ (hstackIn j (by omega))).2
  have hcw0_b : s0.mem.canWrite (s0.sp - 8#64) 8 = true :=
    canWrite8_of_canWrite1 s0.mem (s0.sp - 8#64) fun j hj => by
      have heq : s0.sp - 8#64 + BitVec.ofNat 64 j = s0.sp - 16#64 + BitVec.ofNat 64 (8 + j) := by bv_omega
      rw [heq]
      exact (hadm.stackPerm _ (hstackIn (8 + j) (by omega))).2
  let s1 := e.prog.evalInst i0 s0
  have hs1_eq : s1 = (((s0.setMem ((s0.mem.write64 (s0.sp - 16#64) (s0.readReg64 (argReg 29))).write64 (s0.sp - 8#64) (s0.readReg64 (argReg 30)))).writeReg64 .sp (s0.sp - 16#64)).advancePC) := by
    dsimp only [s1, Arm64.Program.evalInst, execInstWithSvc, i0, execStp]
    have hspA : checkAddrSPAligned s0 (.PreIndex .sp (-16#64)) = true := hspAligned
    have hea : evalAddrMode s0 (.PreIndex .sp (-16#64)) = (s0.sp - 16#64, some (.sp, s0.sp - 16#64)) := by
      simp only [evalAddrMode, State.readReg64, s0]
      have hadd : e.state.sp + (-16#64 : BitVec 64) = e.state.sp - 16#64 := by bv_omega
      rw [hadd]
    simp only [hspA, hea, Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes,
      hstackSub8, hcw0_a, hcw0_b, Arm64.Memory.writeSized, argReg]
    rfl
  have hs1_run : s1.status = .Running := by
    rw [hs1_eq]; simpa [State.advancePC, State.writeReg64, State.writeReg, State.setMem] using hadm.running
  have hs1_pc : s1.pc = e.base + 4#64 := by
    rw [hs1_eq]; simp [State.advancePC, State.writeReg64, State.setMem, hpc0]
  have hs1_sp : s1.sp = s0.sp - 16#64 := by
    rw [hs1_eq]; simp [State.advancePC, State.writeReg64, State.setMem]
  have hs1_mem_eq : s1.mem = (s0.mem.write64 (s0.sp - 16#64) (s0.readReg64 (argReg 29))).write64 (s0.sp - 8#64) (s0.readReg64 (argReg 30)) := by
    rw [hs1_eq]; rfl
  have hs1_mem_outside : ∀ p, ¬stack e p → s1.mem.read8 p = s0.mem.read8 p := by
    intro p hp
    have hne1 : ∀ k < 8, p ≠ s0.sp - 16#64 + BitVec.ofNat 64 k := fun k hk heq => hp (heq ▸ hstackIn k (by omega))
    have hne2 : ∀ k < 8, p ≠ s0.sp - 8#64 + BitVec.ofNat 64 k := fun k hk heq => by
      have ha : s0.sp - 8#64 + BitVec.ofNat 64 k = s0.sp - 16#64 + BitVec.ofNat 64 (8 + k) := by bv_omega
      exact hp (heq ▸ ha ▸ hstackIn (8 + k) (by omega))
    rw [hs1_mem_eq, read8_write64_ne_of_forall _ _ _ _ hne2, read8_write64_ne_of_forall _ _ _ _ hne1]
  have hload1 : e.prog.CodeLoaded s1.mem := by
    refine codeLoaded_of_mem_eq hadm.loaded ?_ ?_ ?_
    · intro i hi
      apply hs1_mem_outside
      have himg : image e (e.prog.base + BitVec.ofNat 64 i) := by
        have hb : e.prog.base = e.base := by rw [hProg]; rfl
        have hlen : e.prog.code.length = bytes0.size := by rw [hProg, ofWords_code_length]; rfl
        unfold image Within; rw [hb]
        have htoNat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
          have hpl := hadm.placed
          rw [hText] at hpl
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by rw [hlen] at hi; omega)]
        rw [htoNat, hText]; rw [hlen] at hi; omega
      exact fun hst => (hadm.stackApart _ hst).1 himg
    · intro p; rw [hs1_mem_eq, perm_write64, perm_write64]
    · intro p hp; rw [hs1_mem_eq]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hp)
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [hs1_pc]
    have hf := hfetchAt ⟨1, by omega⟩ s1.mem (hProg ▸ hload1)
    simpa [dec1] using hf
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
    simpa [dec2] using hf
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
  have hs4_x0 : s4.readReg64 (argReg 0) = addr (a.validator + 48) := by
    have hx0_0 : s0.readReg64 (argReg 0) = BitVec.ofNat 64 a.validator := by
      simpa [argsList] using hadm.argRegs 0 (by simp [argsList])
    have hx0_1 : s1.readReg64 (argReg 0) = BitVec.ofNat 64 a.validator := by
      rw [hs1_eq, readReg64_advancePC]
      simpa [State.setMem, State.readReg64, State.writeReg64, State.writeReg, argReg] using hx0_0
    have hx0_2 : s2.readReg64 (argReg 0) = BitVec.ofNat 64 a.validator := by
      rw [hs2_eq, readReg64_advancePC]
      exact (writeReg64_readReg64_diff s1 29#5 0#5 s1.sp (by decide)).trans hx0_1
    have hx0_3 : s3.readReg64 (argReg 0) = addr (a.validator + 48) := by
      rw [hs3_eq, readReg64_advancePC]
      change (s2.writeReg64 (.gpr 0#5) (s2.readReg64 (.gpr 0#5) + 48#64)).readReg64 (.gpr 0#5) = _
      rw [writeReg64_readReg64_same s2 0#5 (by decide)]
      rw [show s2.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.validator from hx0_2]
      apply BitVec.eq_of_toNat_eq
      have hfit := hEnt.2.1; unfold Fits at hfit
      simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.validator < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 48 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a.validator + 48 < 2 ^ 64)]
    rw [hs4_eq, readReg64_setPC]
    exact (writeReg64_readReg64_diff s3 30#5 0#5 (e.base + 16#64) (by decide)).trans hx0_3
  have hs4_x1 : s4.readReg64 (argReg 1) = addr a.out := by
    have hx1_0 : s0.readReg64 (argReg 1) = BitVec.ofNat 64 a.out := by
      simpa [argsList] using hadm.argRegs 1 (by simp [argsList])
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
  let cArgs : Lantern.Reference.IsCompoundingWithdrawalCredential.Args := ⟨a.validator + 48, a.out⟩
  have hcEnt : Lantern.Reference.IsCompoundingWithdrawalCredential.spec.entry s4.mem.read8 cArgs := by
    change Lantern.Reference.IsCompoundingWithdrawalCredential.entry s4.mem.read8 cArgs
    rcases hEnt with ⟨hv8, hvFit, ho8, hoFit, hApart⟩
    unfold Fits at hvFit hoFit
    unfold Apart at hApart
    dsimp only [Lantern.Reference.IsCompoundingWithdrawalCredential.entry, Fits, Apart, cArgs]
    refine ⟨by omega, by omega, ho8, hoFit, ?_⟩
    rcases hApart with h1 | h2
    · first | (left; omega) | (right; omega)
    · first | (left; omega) | (right; omega)
  let eC : Contract.Env :=
    { state := s4
      prog := Arm64.Program.ofWords calleeBase
        Lantern.Proofs.ARM64.lantern_is_compounding_withdrawal_credential.imageWords
      base := calleeBase
      textBytes := Lantern.Models.ARM64.lantern_is_compounding_withdrawal_credential.bytes0.size
      calleeName := e.calleeName
      mkEvent := Lantern.Proofs.ARM64.lantern_is_compounding_withdrawal_credential.mkEvent
      stackBytes := 0
      entryOffset := 0 }
  have hcLoad : eC.prog.CodeLoaded s4.mem := by
    rw [hs4_mem]
    refine codeLoaded_of_mem_eq hCalleeLoad ?_ ?_ ?_
    · intro i hi
      apply hs1_mem_outside
      have hw : Within calleeBase.toNat
          Lantern.Models.ARM64.lantern_is_compounding_withdrawal_credential.bytes0.size
          (eC.prog.base + BitVec.ofNat 64 i) := by
        have hcl := hCalleeLoad
        rw [Arm64.Program.CodeLoaded] at hcl
        have hlen : eC.prog.code.length =
            Lantern.Models.ARM64.lantern_is_compounding_withdrawal_credential.bytes0.size := by
          dsimp only [eC]; rw [ofWords_code_length]; rfl
        have hlen2 : (Arm64.Program.ofWords calleeBase
            Lantern.Proofs.ARM64.lantern_is_compounding_withdrawal_credential.imageWords).code.length =
            Lantern.Models.ARM64.lantern_is_compounding_withdrawal_credential.bytes0.size := by
          rw [ofWords_code_length]; rfl
        unfold Within
        change calleeBase.toNat ≤ (calleeBase + BitVec.ofNat 64 i).toNat ∧
          (calleeBase + BitVec.ofNat 64 i).toNat < calleeBase.toNat +
            Lantern.Models.ARM64.lantern_is_compounding_withdrawal_credential.bytes0.size
        have hpl2 : calleeBase.toNat + Lantern.Models.ARM64.lantern_is_compounding_withdrawal_credential.bytes0.size ≤ 2 ^ 64 := by
          rw [← hlen2]; exact hcl.2.1
        rw [hlen] at hi
        have htoNat : (calleeBase + BitVec.ofNat 64 i).toNat = calleeBase.toNat + i := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega)]
        rw [htoNat]; omega
      exact hCalleeApartStack _ hw
    · intro p; rw [hs1_mem_eq, perm_write64, perm_write64]
    · intro p hp; rw [hs1_mem_eq]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hp)
  have hcAdm : Lantern.Proofs.ARM64.lantern_is_compounding_withdrawal_credential.machine.admissible eC s4.mem.read8 cArgs := by
    refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_⟩
    have hcl := hCalleeLoad
    rw [Arm64.Program.CodeLoaded] at hcl
    have hlen : (Arm64.Program.ofWords calleeBase
        Lantern.Proofs.ARM64.lantern_is_compounding_withdrawal_credential.imageWords).code.length =
        Lantern.Models.ARM64.lantern_is_compounding_withdrawal_credential.bytes0.size := by
      rw [ofWords_code_length]; rfl
    refine
      { loaded := hcLoad
        placed := by dsimp only [eC]; rw [← hlen]; exact hcl.2.1
        running := hs4_run
        pc := by simpa [eC] using hs4_pc
        memory := fun _ => rfl
        argCount := by simp [Lantern.Reference.IsCompoundingWithdrawalCredential.argsList]
        argRegs := by
          intro i hi
          match i with
          | 0 => simpa [eC, cArgs, Lantern.Reference.IsCompoundingWithdrawalCredential.argsList, addr] using hs4_x0
          | 1 => simpa [eC, cArgs, Lantern.Reference.IsCompoundingWithdrawalCredential.argsList, addr] using hs4_x1
          | _ + 2 => change _ < 2 at hi; omega
        argFit := by
          intro x hx
          dsimp only [cArgs, Lantern.Reference.IsCompoundingWithdrawalCredential.argsList] at hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · have := hEnt.2.1; unfold Fits at this; omega
          · have := hEnt.2.2.2.1; unfold Fits at this; omega
        spAligned := by
          have h16 : s0.sp.toNat % 16 = 0 := hadm.spAligned
          have hsp16' : 16 ≤ s0.sp.toNat := hsp16
          have htoNat : s4.sp.toNat = s0.sp.toNat - 16 := by
            rw [hs4_sp, BitVec.toNat_sub, show (16#64 : BitVec 64).toNat = 16 from rfl]
            have := s0.sp.isLt; omega
          change s4.sp.toNat % 16 = 0
          rw [htoNat]; omega
        stackBytes := rfl
        stackRoom := Nat.zero_le _
        stackApart := fun p hp => by
          unfold stack at hp; dsimp only [eC] at hp; rw [show (0 : Nat) = 0 from rfl] at hp; omega
        dataApart := fun p hp hc => by
          change Within a.out 8 p at hp
          change Within calleeBase.toNat
            Lantern.Models.ARM64.lantern_is_compounding_withdrawal_credential.bytes0.size p at hc
          have hcw := (hadm.writePerm p hp).2
          simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_eq_true, Bool.and_true] at hcw
          have hidx : (p - calleeBase).toNat <
              Lantern.Models.ARM64.lantern_is_compounding_withdrawal_credential.bytes0.size := by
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
          have hprx := (hcl.2.2 (p - calleeBase).toNat (by rw [hlen]; exact hidx)).2.1
          change e.state.mem.perm (calleeBase + BitVec.ofNat 64 (p - calleeBase).toNat) = some Perm.rx at hprx
          rw [hpeq] at hprx; rw [hprx] at hcw; simp [Perm.rx] at hcw
        stackPerm := fun p hp => by
          unfold stack at hp; dsimp only [eC] at hp; omega
        readPerm := fun p hp => by
          change Within (a.validator + 48) 32 p at hp
          have hpv : spec.readable m a p := by
            change Within a.validator 128 p
            unfold Within at hp ⊢; omega
          have hcr := hadm.readPerm p hpv
          rw [hs4_mem, hs1_mem_eq]
          refine canRead_of_perm_mono (m1 := s0.mem) (fun q => by rw [perm_write64, perm_write64])
            (fun q hq => isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hq)) p 1 hcr
        writePerm := fun p hp => by
          change Within a.out 8 p at hp
          have hcw := hadm.writePerm p hp
          rw [hs4_mem, hs1_mem_eq]
          refine ⟨canRead_of_perm_mono (m1 := s0.mem) (fun q => by rw [perm_write64, perm_write64])
              (fun q hq => isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hq)) p 1 hcw.1, ?_⟩
          rw [canWrite_of_perm_eq (m1 := s0.mem) (fun q => by rw [perm_write64, perm_write64]) p 1]
          exact hcw.2 }
  obtain ⟨⟨fc, runC, evsC, hwC, rfl⟩, hForallC⟩ :=
    Lantern.ARM64.lantern_is_compounding_withdrawal_credential.equal eC s4.mem.read8 cArgs hcEnt hcAdm
  obtain ⟨hGC, hRetC⟩ := hForallC fc (project eC fc evsC) ⟨evsC, hwC, rfl⟩
  obtain ⟨hPermC, hLazyC, hLenC, hTargetC, hReadsC, hWritesC⟩ :=
    callee_trace_info hcLoad hs4_pc hwC
  have hfc_run : fc.status = .Running := hwC.alive
  have hfc_pc : fc.pc = e.base + 16#64 := by simpa [Contract.ret, eC, hs4_lr] using hRetC.1
  have hfc_sp : fc.sp = s0.sp - 16#64 := by simpa [eC, hs4_sp] using hRetC.2.1
  have hfc_x0 : (fc.readReg64 (argReg 0)).toNat = Status.OK := by
    simpa [project] using hGC.result.1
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
        have hlen : e.prog.code.length = bytes0.size := by rw [hProg, ofWords_code_length]; rfl
        unfold image Within; rw [hb]
        have htoNat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
          have hpl := hadm.placed
          rw [hText] at hpl
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by rw [hlen] at hi; omega)]
        rw [htoNat, hText]; rw [hlen] at hi; omega
      exact fun hw => hadm.dataApart _ hw himg
    · intro p; rw [hPermC, hs4_mem]
    · intro p hp; exact hLazyC p (by rw [hs4_mem]; exact hp)
  -- Step 4: ldp x29, x30, [sp], #16
  have hf4 : e.prog.fetchMem fc.mem fc.pc = some i4 := by
    rw [hfc_pc]
    have hf := hfetchAt ⟨4, by omega⟩ fc.mem (hProg ▸ hfc_load)
    simpa [dec4] using hf
  have hfc_cr0 : fc.mem.canRead (s0.sp - 16#64) 8 = true := by
    have hcr := canRead8_of_canRead1 s0.mem (s0.sp - 16#64) fun j hj =>
      (hadm.stackPerm _ (hstackIn j (by omega))).1
    have hcr1 := canRead_of_perm_mono (m1 := s0.mem) (m2 := s1.mem)
      (fun q => by rw [hs1_mem_eq, perm_write64, perm_write64])
      (fun q hq => by rw [hs1_mem_eq]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hq))
      (s0.sp - 16#64) 8 hcr
    exact canRead_of_perm_mono (m1 := s4.mem) (m2 := fc.mem) hPermC hLazyC (s0.sp - 16#64) 8 (hs4_mem ▸ hcr1)
  have hfc_cr1 : fc.mem.canRead (s0.sp - 8#64) 8 = true := by
    have hcr := canRead8_of_canRead1 s0.mem (s0.sp - 8#64) fun j hj => by
      have ha : s0.sp - 8#64 + BitVec.ofNat 64 j = s0.sp - 16#64 + BitVec.ofNat 64 (8 + j) := by bv_omega
      rw [ha]; exact (hadm.stackPerm _ (hstackIn (8 + j) (by omega))).1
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
    apply beq_iff_eq.mpr
    apply BitVec.eq_of_toNat_eq
    have hsp16' : 16 ≤ s0.sp.toNat := hsp16
    have h16 : s0.sp.toNat % 16 = 0 := hadm.spAligned
    have htoNat : (s0.sp - 16#64).toNat = s0.sp.toNat - 16 := by
      have := s0.sp.isLt
      rw [BitVec.toNat_sub, show (16#64 : BitVec 64).toNat = 16 from rfl]
      omega
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, htoNat]
    change (s0.sp.toNat - 16) % 16 = 0
    omega
  have hfc_read_x29 : fc.mem.read64 (s0.sp - 16#64) = s0.readReg64 (argReg 29) := by
    have hsame : ∀ k < 8, fc.mem.read8 (s0.sp - 16#64 + BitVec.ofNat 64 k) =
        s1.mem.read8 (s0.sp - 16#64 + BitVec.ofNat 64 k) := by
      intro k hk
      rw [← hs4_mem]
      exact hfc_mem_outside _ fun hw => (hadm.stackApart _ (hstackIn k (by omega))).2.2 hw
    have hread_eq : fc.mem.read64 (s0.sp - 16#64) = s1.mem.read64 (s0.sp - 16#64) := by
      unfold Arm64.Memory.read64; dsimp only
      have h0 : fc.mem.read8 (s0.sp - 16#64 + 0#64) = s1.mem.read8 (s0.sp - 16#64 + 0#64) := hsame 0 (by omega)
      rw [h0, hsame 1 (by omega), hsame 2 (by omega), hsame 3 (by omega),
        hsame 4 (by omega), hsame 5 (by omega), hsame 6 (by omega), hsame 7 (by omega)]
    have hne : ∀ k < 8, ∀ j < 8, s0.sp - 16#64 + BitVec.ofNat 64 k ≠ s0.sp - 8#64 + BitVec.ofNat 64 j := by
      intro k hk j hj heq
      exfalso; bv_omega
    have hs1_r : s1.mem.read64 (s0.sp - 16#64) = (s0.mem.write64 (s0.sp - 16#64) (s0.readReg64 (argReg 29))).read64 (s0.sp - 16#64) := by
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
      exact fun hw => (hadm.stackApart _ (ha ▸ hstackIn (8 + k) (by omega))).2.2 hw
    have hread_eq : fc.mem.read64 (s0.sp - 8#64) = s1.mem.read64 (s0.sp - 8#64) := by
      unfold Arm64.Memory.read64; dsimp only
      rw [hsame 0 (by omega), hsame 1 (by omega), hsame 2 (by omega), hsame 3 (by omega),
        hsame 4 (by omega), hsame 5 (by omega), hsame 6 (by omega), hsame 7 (by omega)]
    rw [hread_eq, hs1_mem_eq, read64_write64]
  let s5 := e.prog.evalInst i4 fc
  have hs5_eq : s5 = (((fc.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64 (.gpr 30#5) (s0.readReg64 (argReg 30))).advancePC := by
    dsimp only [s5, Arm64.Program.evalInst, execInstWithSvc, i4, execLdp]
    have hea : evalAddrMode fc (.PostIndex .sp 16#64) = (s0.sp - 16#64, some (.sp, s0.sp)) := by
      simp [evalAddrMode, State.readReg64, hfc_sp]; bv_omega
    simp only [hfc_sp_aligned, hea, Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes,
      hstackSub8, hfc_cr0, hfc_cr1, Arm64.Memory.readSized, hfc_read_x29, hfc_read_x30, argReg]
    rfl
  have hs5_run : s5.status = .Running := by rw [hs5_eq]; exact hfc_run
  have hs5_pc : s5.pc = e.base + 20#64 := by
    rw [hs5_eq]; simp [State.advancePC, State.writeReg64, hfc_pc]; bv_omega
  have hs5_mem : s5.mem = fc.mem := by rw [hs5_eq]; rfl
  -- Step 5: ret
  have hf5 : e.prog.fetchMem s5.mem s5.pc = some i5 := by
    rw [hs5_pc, hs5_mem]
    have hf := hfetchAt ⟨5, by omega⟩ fc.mem (hProg ▸ hfc_load)
    simpa [dec5] using hf
  let s6 := e.prog.evalInst i5 s5
  have hs6_eq : s6 = s5.setPC (s5.readReg64 (.gpr 30#5)) := rfl
  have hs6_run : s6.status = .Running := by rw [hs6_eq]; exact hs5_run
  have hs6_mem : s6.mem = fc.mem := by rw [hs6_eq]; exact hs5_mem
  have hs6_pc : s6.pc = Contract.ret e := by
    rw [hs6_eq, hs5_eq]
    change (((fc.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64 (.gpr 30#5) (s0.readReg64 (argReg 30))).advancePC.readReg64 (.gpr 30#5) = Contract.ret e
    rw [readReg64_advancePC, writeReg64_readReg64_same _ 30#5 (by decide)]
    rfl
  have hs6_sp : s6.sp = s0.sp := by
    rw [hs6_eq, hs5_eq]
    simp [State.setPC, State.advancePC, State.writeReg64]
  have hs6_x0 : (s6.readReg64 (argReg 0)).toNat = Status.OK := by
    rw [hs6_eq, hs5_eq, readReg64_setPC, readReg64_advancePC]
    change BitVec.toNat ((((fc.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64 (.gpr 30#5) (s0.readReg64 (argReg 30))).readReg64 (.gpr 0#5)) = Status.OK
    rw [writeReg64_readReg64_diff _ 30#5 0#5 _ (by decide),
      writeReg64_readReg64_diff _ 29#5 0#5 _ (by decide)]
    exact hfc_x0
  have hs6_saved : (∀ k, 19 ≤ k → k ≤ 29 → s6.readReg64 (argReg k) = s0.readReg64 (argReg k)) ∧
      s6.readReg64 (argReg 18) = s0.readReg64 (argReg 18) := by
    have h18 : s6.readReg64 (argReg 18) = s0.readReg64 (argReg 18) := by
      rw [hs6_eq, hs5_eq, readReg64_setPC, readReg64_advancePC]
      change (((fc.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64 (.gpr 30#5) (s0.readReg64 (argReg 30))).readReg64 (.gpr 18#5) = s0.readReg64 (argReg 18)
      rw [writeReg64_readReg64_diff _ 30#5 18#5 _ (by decide),
        writeReg64_readReg64_diff _ 29#5 18#5 _ (by decide)]
      have hc18 : fc.readReg64 (argReg 18) = s4.readReg64 (argReg 18) := by simpa [eC] using hRetC.2.2.2
      exact hc18.trans (hs4_saved 18 (by omega) (by omega))
    refine ⟨fun k hk1 hk2 => ?_, h18⟩
    by_cases hk29 : k = 29
    · subst hk29
      rw [hs6_eq, hs5_eq, readReg64_setPC, readReg64_advancePC]
      change (((fc.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64 (.gpr 30#5) (s0.readReg64 (argReg 30))).readReg64 (.gpr 29#5) = s0.readReg64 (argReg 29)
      rw [writeReg64_readReg64_diff _ 30#5 29#5 _ (by decide),
        writeReg64_readReg64_same _ 29#5 (by decide)]
    · have hne29 : BitVec.ofNat 5 k ≠ 29#5 := by
        intro heq; have hn := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)] at hn; omega
      have hne30 : BitVec.ofNat 5 k ≠ 30#5 := by
        intro heq; have hn := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)] at hn; omega
      rw [hs6_eq, hs5_eq, readReg64_setPC, readReg64_advancePC]
      change (((fc.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64 (.gpr 30#5) (s0.readReg64 (argReg 30))).readReg64 (.gpr (BitVec.ofNat 5 k)) = s0.readReg64 (argReg k)
      rw [writeReg64_readReg64_diff _ 30#5 (BitVec.ofNat 5 k) _ hne30,
        writeReg64_readReg64_diff _ 29#5 (BitVec.ofNat 5 k) _ hne29]
      have hck : fc.readReg64 (argReg k) = s4.readReg64 (argReg k) := by simpa [eC] using hRetC.2.2.1 k hk1 hk2
      exact hck.trans (hs4_saved k (by omega) (by omega))
  -- Compose DWalk
  have hw5 : DWalk e.prog e.mkEvent 0 s5 s6 [e.mkEvent i5 s5] :=
    .last hs5_run hf5 (by simp [i5, isReturn]) hs6_run
  have hw4 : DWalk e.prog e.mkEvent 0 fc s6 [e.mkEvent i4 fc, e.mkEvent i5 s5] :=
    dwalk_flat_step hfc_run hf4 (by simp [i4, isReturn]) (by simp [i4, isCall]) hw5
  have hw4_mk : DWalk (Arm64.Program.ofWords e.base (linkedWords e.base calleeBase))
      Lantern.Proofs.ARM64.lantern_is_compounding_withdrawal_credential.mkEvent 0 fc s6
      [Lantern.Proofs.ARM64.lantern_is_compounding_withdrawal_credential.mkEvent i4 fc,
       Lantern.Proofs.ARM64.lantern_is_compounding_withdrawal_credential.mkEvent i5 s5] := by
    have heqmk : e.mkEvent = Lantern.Proofs.ARM64.lantern_is_compounding_withdrawal_credential.mkEvent := hMkEv
    rw [← hProg, ← heqmk]
    exact hw4
  have hwC_lifted : DWalk e.prog e.mkEvent 1 s4 s6 (evsC ++ [e.mkEvent i4 fc, e.mkEvent i5 s5]) := by
    rw [hProg, hMkEv]
    exact dwalk_compose_call (Nat.le_refl 1) hwC hw4_mk
  have hw3 : DWalk e.prog e.mkEvent 0 s3 s6 (e.mkEvent i3 s3 :: (evsC ++ [e.mkEvent i4 fc, e.mkEvent i5 s5])) :=
    .step hs3_run hf3 (by simp [i3, isReturn]) (by rw [depthAfter_call 0 (by simp [i3, isCall])]; exact hwC_lifted)
  have hw2 : DWalk e.prog e.mkEvent 0 s2 s6 (e.mkEvent i2 s2 :: e.mkEvent i3 s3 :: (evsC ++ [e.mkEvent i4 fc, e.mkEvent i5 s5])) :=
    dwalk_flat_step hs2_run hf2 (by simp [i2, isReturn]) (by simp [i2, isCall]) hw3
  have hw1 : DWalk e.prog e.mkEvent 0 s1 s6 (e.mkEvent i1 s1 :: e.mkEvent i2 s2 :: e.mkEvent i3 s3 :: (evsC ++ [e.mkEvent i4 fc, e.mkEvent i5 s5])) :=
    dwalk_flat_step hs1_run hf1 (by simp [i1, isReturn]) (by simp [i1, isCall]) hw2
  have hw0 : DWalk e.prog e.mkEvent 0 s0 s6
      (e.mkEvent i0 s0 :: e.mkEvent i1 s1 :: e.mkEvent i2 s2 :: e.mkEvent i3 s3 :: (evsC ++ [e.mkEvent i4 fc, e.mkEvent i5 s5])) :=
    dwalk_flat_step hadm.running hf0 (by simp [i0, isReturn]) (by simp [i0, isCall]) hw1
  let evs := e.mkEvent i0 s0 :: e.mkEvent i1 s1 :: e.mkEvent i2 s2 :: e.mkEvent i3 s3 ::
    (evsC ++ [e.mkEvent i4 fc, e.mkEvent i5 s5])
  -- Trace properties
  have hs0_s4_addr : s4.mem.read8 (addr (a.validator + 48)) = m (addr (a.validator + 48)) := by
    rw [hs4_mem, ← hadm.memory (addr (a.validator + 48))]
    apply hs1_mem_outside
    have hr : spec.readable m a (addr (a.validator + 48)) := by
      dsimp only [Spec.readable, spec, readable]; unfold Within
      have hfit := hEnt.2.1; unfold Fits at hfit
      have hnat : (addr (a.validator + 48)).toNat = a.validator + 48 := by
        simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.validator + 48 < 2 ^ 64)]
      rw [hnat]; omega
    exact fun hst => (hadm.stackApart _ hst).2.1 hr
  have hHoldsOut : HoldsU64 s6.mem.read8 a.out (if hasCompoundingBool m a then 1 else 0) := by
    have hrC := hGC.result.2
    have hcomp_eq : hasCompoundingBool m a =
        Lantern.Reference.IsCompoundingWithdrawalCredential.isCompoundingBool s4.mem.read8 cArgs := by
      rw [hasCompoundingBool_eq, Lantern.Reference.IsCompoundingWithdrawalCredential.isCompoundingBool_eq]
      simp [cArgs, hs0_s4_addr]
    rw [hcomp_eq, hs6_mem]
    exact hrC
  have hUnchanged : ∀ p, ¬spec.writable m a p → ¬stack e p → s6.mem.read8 p = m p := by
    intro p hnw hnst
    rw [hs6_mem, hfc_mem_outside p hnw, hs4_mem, hs1_mem_outside p hnst, hadm.memory p]
  have hAccR : (evs.flatMap Event.accesses).filter (fun da => da.write == false) =
      [{ write := false, address := addr (a.validator + 48), bytes := 1 },
       { write := false, address := s0.sp - 16#64, bytes := 8 },
       { write := false, address := s0.sp - 8#64, bytes := 8 }] := by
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
    have hfl : (evs.flatMap Event.accesses).filter (fun da => da.write == false) =
        ((evsC.flatMap Event.accesses).filter (fun da => da.write == false)) ++
          [{ write := false, address := s0.sp - 16#64, bytes := 8 },
           { write := false, address := s0.sp - 8#64, bytes := 8 }] := by
      dsimp only [evs]
      simp [List.flatMap_cons, List.flatMap_append, List.filter_append, ha0, ha1, ha2, ha3, ha4, ha5]
    rw [hfl, hReadsC, hs4_x0]
    rfl
  have hAccW : (evs.flatMap Event.accesses).filter (fun da => da.write == true) =
      [{ write := true, address := s0.sp - 16#64, bytes := 8 },
       { write := true, address := s0.sp - 8#64, bytes := 8 },
       { write := true, address := addr a.out, bytes := 8 }] := by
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
    have hfl : (evs.flatMap Event.accesses).filter (fun da => da.write == true) =
        [{ write := true, address := s0.sp - 16#64, bytes := 8 },
         { write := true, address := s0.sp - 8#64, bytes := 8 }] ++
        ((evsC.flatMap Event.accesses).filter (fun da => da.write == true)) := by
      dsimp only [evs]
      simp [List.flatMap_cons, List.flatMap_append, List.filter_append, ha0, ha1, ha2, ha3, ha4, ha5]
    rw [hfl, hWritesC, hs4_x1]
    rfl
  have hReadsMem : ∀ p ∈ dataBytes e false evs, spec.readable m a p ∨ spec.writable m a p := by
    intro p hp
    simp only [dataBytes, hAccR, List.mem_filter, List.mem_flatMap, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not] at hp
    rcases hp with ⟨⟨da, hda, hpa⟩, hnst, _⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hda
    rcases hda with rfl | rfl | rfl
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpa
      rcases hpa with ⟨j, hj, rfl⟩
      have hj0 : j = 0 := by omega
      subst hj0
      left
      change Within a.validator 128 (addr (a.validator + 48) + BitVec.ofNat 64 0)
      unfold Within
      have hfit := hEnt.2.1; unfold Fits at hfit
      simp only [BitVec.add_zero, addr,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.validator + 48 < 2 ^ 64)]
      omega
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpa
      rcases hpa with ⟨j, hj, rfl⟩
      exact absurd (hstackIn j (by omega)) hnst
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpa
      rcases hpa with ⟨j, hj, rfl⟩
      have ha : s0.sp - 8#64 + BitVec.ofNat 64 j = s0.sp - 16#64 + BitVec.ofNat 64 (8 + j) := by bv_omega
      exact absurd (ha ▸ hstackIn (8 + j) (by omega)) hnst
  have hWritesMem : ∀ p ∈ dataBytes e true evs, spec.writable m a p := by
    intro p hp
    simp only [dataBytes, hAccW, List.mem_filter, List.mem_flatMap, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not] at hp
    rcases hp with ⟨⟨da, hda, hpa⟩, hnst, _⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hda
    rcases hda with rfl | rfl | rfl
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpa
      rcases hpa with ⟨j, hj, rfl⟩
      exact absurd (hstackIn j (by omega)) hnst
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpa
      rcases hpa with ⟨j, hj, rfl⟩
      have ha : s0.sp - 8#64 + BitVec.ofNat 64 j = s0.sp - 16#64 + BitVec.ofNat 64 (8 + j) := by bv_omega
      exact absurd (ha ▸ hstackIn (8 + j) (by omega)) hnst
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpa
      rcases hpa with ⟨j, hj, rfl⟩
      change Within a.out 8 (addr a.out + BitVec.ofNat 64 j)
      unfold Within
      have hfit := hEnt.2.2.2.1; unfold Fits at hfit
      have hnatk : (addr a.out + BitVec.ofNat 64 j).toNat = a.out + j := by
        simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : a.out + j < 2 ^ 64)]
      rw [hnatk]; omega
  have hCallsEq : calls e evs = ["lantern_is_compounding_withdrawal_credential"] := by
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
    have hcallsC : evsC.filterMap (fun ev => ev.target.map e.calleeName) = [] := by
      have aux : ∀ l : List Event, (∀ ev ∈ l, ev.target = none) →
          l.filterMap (fun ev => ev.target.map e.calleeName) = [] := by
        intro l hl
        induction l with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.filterMap_cons, hl x (List.mem_cons_self ..), Option.map_none]
          exact ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
      exact aux evsC hTargetC
    unfold calls
    dsimp only [evs]
    simp [List.filterMap_append, ht0, ht1, ht2, ht3, ht4, ht5, hcallsC, hCalleeName]
  have hStackUse : stackUse e evs ≤ 16 := by
    apply stackUse_le_of_all
    intro ev hev
    have hlowC : ∀ ev' ∈ evsC, (s0.sp - ev'.low).toNat ≤ 16 := by
      intro ev' hev'
      have hle0 : (eC.state.sp - ev'.low).toNat ≤ 0 := by
        have hst := hGC.stack
        simp only [project, Contract.stackUse] at hst
        have hmem : (eC.state.sp - ev'.low).toNat ∈
            evsC.map (fun ev => (eC.state.sp - ev.low).toNat) :=
          List.mem_map.mpr ⟨ev', hev', rfl⟩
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
    rcases hev with rfl | rfl | rfl | rfl | hevC | rfl | rfl
    · rw [hMkEv]; dsimp only [mkEvent]; change (s0.sp - s0.sp).toNat ≤ 16; rw [sub_self_toNat]; decide
    · rw [hMkEv]; dsimp only [mkEvent]; change (s0.sp - s1.sp).toNat ≤ 16; rw [hs1_sp, sub_sub_16_toNat]; decide
    · rw [hMkEv]; dsimp only [mkEvent]; change (s0.sp - s2.sp).toNat ≤ 16; rw [hs2_sp, sub_sub_16_toNat]; decide
    · rw [hMkEv]; dsimp only [mkEvent]; change (s0.sp - s3.sp).toNat ≤ 16; rw [hs3_sp, sub_sub_16_toNat]; decide
    · exact hlowC ev hevC
    · rw [hMkEv]; dsimp only [mkEvent]; change (s0.sp - fc.sp).toNat ≤ 16; rw [hfc_sp, sub_sub_16_toNat]; decide
    · rw [hMkEv]; dsimp only [mkEvent]; change (s0.sp - s5.sp).toNat ≤ 16; rw [hs5_sp, sub_self_toNat]; decide
  have hLenEq : evs.length = 12 := by
    dsimp only [evs]; simp [hLenC]
  exact ⟨s6, evs, hw0, ⟨hs6_pc, hs6_sp, hs6_saved.1, hs6_saved.2⟩, hs6_x0, hHoldsOut,
    hUnchanged, hReadsMem, hWritesMem, fun c hc => by rw [hCallsEq] at hc; exact hc,
    hStackUse, by omega, hAccR, hAccW, hCallsEq, hLenEq⟩

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hEnt hAdm
  rcases hAdm with ⟨hFix, hAdmBase⟩
  obtain ⟨f, evs, hw, hRet, hOk, hOut, hUnch, hReads, hWrites, hCalls, hStack, hLen, _, _, _, _⟩ :=
    eval_fn e m a hFix hAdmBase hEnt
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
  intro e1 e2 m1 m2 a f1 f2 r1 r2 he1 he2 hadm1 hadm2 hpub _ hex1 hex2
  change Contract.Env at e1 e2
  rcases hadm1 with ⟨hfix1, hadm1_base⟩
  rcases hadm2 with ⟨hfix2, hadm2_base⟩
  obtain ⟨f1', evs1, hw1, _, _, _, _, _, _, _, _, _, hAccR1, hAccW1, hCalls1, hLen1⟩ :=
    eval_fn e1 m1 a hfix1 hadm1_base he1
  obtain ⟨f2', evs2, hw2, _, _, _, _, _, _, _, _, _, hAccR2, hAccW2, hCalls2, hLen2⟩ :=
    eval_fn e2 m2 a hfix2 hadm2_base he2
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
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · simp only [project, dataBytes, hAccR1, hAccR2, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    have hsp16 : e1.state.sp - 16#64 = e2.state.sp - 16#64 := by rw [hsp]
    have hsp8 : e1.state.sp - 8#64 = e2.state.sp - 8#64 := by rw [hsp]
    rw [hsp16, hsp8]
    exact hfilt _
  · simp only [project, dataBytes, hAccW1, hAccW2, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    have hsp16 : e1.state.sp - 16#64 = e2.state.sp - 16#64 := by rw [hsp]
    have hsp8 : e1.state.sp - 8#64 = e2.state.sp - 8#64 := by rw [hsp]
    rw [hsp16, hsp8]
    exact hfilt _
  · simp [project, hCalls1, hCalls2]
  · simp [project, hLen1, hLen2]

section Witness

private def wBase : BitVec 64 := 0x1000#64
private def wCalleeBase : BitVec 64 := 0x2000#64
private def wSp : BitVec 64 := 0x400000#64
private def wArgs : Args := ⟨0x200000, 0x200100⟩
private def wProg : Arm64.Program := Arm64.Program.ofWords wBase (linkedWords wBase wCalleeBase)
private def wCalleeProg : Arm64.Program :=
  Arm64.Program.ofWords wCalleeBase
    Lantern.Proofs.ARM64.lantern_is_compounding_withdrawal_credential.imageWords

private def wMem : Arm64.Memory :=
  { cells := fun p =>
      if Within wArgs.validator 128 p then some (some Perm.rw, 0#8)
      else if Within wArgs.out 8 p then some (some Perm.rw, 0#8)
      else if Within (wSp.toNat - 16) 16 p then some (some Perm.rw, 0#8)
      else if Within wCalleeBase.toNat
          Lantern.Models.ARM64.lantern_is_compounding_withdrawal_credential.bytes0.size p then
        (mkCodeMem wCalleeBase wCalleeProg).cells p
      else (mkCodeMem wBase wProg).cells p }

private def wState : Arm64.State :=
  let s0 : Arm64.State := default
  let s1 := s0.writeReg64 (argReg 0) (addr wArgs.validator)
  let s2 := s1.writeReg64 (argReg 1) (addr wArgs.out)
  let s3 := s2.writeReg64 (argReg 30) 0x5000#64
  let s4 := s3.writeReg64 .sp wSp
  { s4 with pc := wBase, mem := wMem, status := .Running }

private def wEnv : Contract.Env where
  state := wState
  prog := wProg
  base := wBase
  textBytes := bytes0.size
  calleeName := fun p => if p = wCalleeBase then "lantern_is_compounding_withdrawal_credential" else ""
  mkEvent := mkEvent
  stackBytes := 16
  entryOffset := 0

private theorem wProg_loaded : wProg.CodeLoaded wMem := by
  let linkedArr : Array (BitVec 32) :=
    #[words0[0], words0[1], words0[2], blWord (callImm (wBase + 12#64) wCalleeBase), words0[4], words0[5]]
  have hbaseLoad := mkCodeMem_codeLoaded wBase linkedArr (by decide) (by decide)
  have heqProg : Arm64.Program.ofWords wBase linkedArr.toList = wProg := rfl
  rw [heqProg] at hbaseLoad
  unfold Arm64.Program.CodeLoaded at hbaseLoad ⊢
  refine ⟨hbaseLoad.1, hbaseLoad.2.1, fun i hi => ?_⟩
  have hi24 : i < 24 := by
    have hlen : wProg.code.length = 24 := by rw [wProg, ofWords_code_length]; rfl
    rwa [hlen] at hi
  have haddr : (wProg.base + BitVec.ofNat 64 i).toNat = 0x1000 + i := by
    change (wBase + BitVec.ofNat 64 i).toNat = 0x1000 + i
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      show wBase.toNat = 0x1000 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hc1 : ¬Within wArgs.validator 128 (wProg.base + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc2 : ¬Within wArgs.out 8 (wProg.base + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc3 : ¬Within (wSp.toNat - 16) 16 (wProg.base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wSp.toNat = 0x400000 from rfl]; omega
  have hc4 : ¬Within wCalleeBase.toNat
      Lantern.Models.ARM64.lantern_is_compounding_withdrawal_credential.bytes0.size
      (wProg.base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wCalleeBase.toNat = 0x2000 from rfl]
    change ¬(0x2000 ≤ 0x1000 + i ∧ 0x1000 + i < 0x2000 + 24); omega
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
    Lantern.Models.ARM64.lantern_is_compounding_withdrawal_credential.words0 (by decide) (by decide)
  have heqProg : Arm64.Program.ofWords wCalleeBase
      Lantern.Models.ARM64.lantern_is_compounding_withdrawal_credential.words0.toList = wCalleeProg := rfl
  rw [heqProg] at hbaseLoad
  unfold Arm64.Program.CodeLoaded at hbaseLoad ⊢
  refine ⟨hbaseLoad.1, hbaseLoad.2.1, fun i hi => ?_⟩
  have hi24 : i < 24 := by
    have hlen : wCalleeProg.code.length = 24 := by rw [wCalleeProg, ofWords_code_length]; rfl
    rwa [hlen] at hi
  have haddr : (wCalleeProg.base + BitVec.ofNat 64 i).toNat = 0x2000 + i := by
    change (wCalleeBase + BitVec.ofNat 64 i).toNat = 0x2000 + i
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      show wCalleeBase.toNat = 0x2000 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hc1 : ¬Within wArgs.validator 128 (wCalleeProg.base + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc2 : ¬Within wArgs.out 8 (wCalleeProg.base + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc3 : ¬Within (wSp.toNat - 16) 16 (wCalleeProg.base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wSp.toNat = 0x400000 from rfl]; omega
  have hc4 : Within wCalleeBase.toNat
      Lantern.Models.ARM64.lantern_is_compounding_withdrawal_credential.bytes0.size
      (wCalleeProg.base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wCalleeBase.toNat = 0x2000 from rfl]
    change 0x2000 ≤ 0x2000 + i ∧ 0x2000 + i < 0x2000 + 24; omega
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

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨wEnv, wMem.read8, wArgs, ?_, ?_, ?_⟩
  · show entry wMem.read8 wArgs
    unfold entry Fits Apart wArgs
    decide
  · refine ⟨rfl, rfl, rfl, wCalleeBase, rfl, ?_, by decide, wCalleeProg_loaded, ?_⟩
    · unfold CallReach callImm; decide
    · intro p hw hst
      unfold Within at hw
      unfold stack at hst
      change 0x2000 ≤ p.toNat ∧ p.toNat < 0x2000 + 24 at hw
      change 0x400000 - 16 ≤ p.toNat ∧ p.toNat < 0x400000 at hst
      omega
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
        argFit := by decide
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
      · intro hr; change Within wArgs.validator 128 p at hr
        unfold Within wArgs at hr; dsimp only at hr; omega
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
      have hc1 : ¬Within wArgs.validator 128 p := by unfold Within wArgs; dsimp only; omega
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
      change Within wArgs.validator 128 p at hp
      have hmemRw : wMem.perm p = some Perm.rw ∧ wMem.isLazyFree p = false := by
        simp only [Arm64.Memory.perm, Arm64.Memory.isLazyFree, wMem, hp, ite_true]
        exact ⟨rfl, rfl⟩
      simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
        wEnv, wState, hmemRw.1, hmemRw.2]
      rfl
    · intro p hp
      change Within wArgs.out 8 p at hp
      have hc1 : ¬Within wArgs.validator 128 p := by
        unfold Within wArgs at hp ⊢; dsimp only at hp ⊢; omega
      have hmemRw : wMem.perm p = some Perm.rw ∧ wMem.isLazyFree p = false := by
        simp only [Arm64.Memory.perm, Arm64.Memory.isLazyFree, wMem, hp, hc1, ite_false, ite_true]
        exact ⟨rfl, rfl⟩
      simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
        Arm64.Memory.allNoLazyFree, wEnv, wState, hmemRw.1, hmemRw.2]
      exact ⟨rfl, rfl⟩

end Witness

end Lantern.Proofs.ARM64.lantern_has_compounding_withdrawal_credential

namespace Lantern.ARM64.lantern_has_compounding_withdrawal_credential

abbrev machine : Lantern.Contract.Machine Lantern.Reference.HasCompoundingWithdrawalCredential.Args :=
  Lantern.Proofs.ARM64.lantern_has_compounding_withdrawal_credential.machine

abbrev stepBound :
    Lantern.Reference.Memory → Lantern.Reference.HasCompoundingWithdrawalCredential.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_has_compounding_withdrawal_credential.stepBound

theorem equal :
    Lantern.Reference.HasCompoundingWithdrawalCredential.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_has_compounding_withdrawal_credential.equal

theorem publicTrace :
    Lantern.Reference.HasCompoundingWithdrawalCredential.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_has_compounding_withdrawal_credential.publicTrace

theorem nonVacuity :
    ∃ e m a,
      Lantern.Reference.HasCompoundingWithdrawalCredential.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_has_compounding_withdrawal_credential.nonVacuity

end Lantern.ARM64.lantern_has_compounding_withdrawal_credential
