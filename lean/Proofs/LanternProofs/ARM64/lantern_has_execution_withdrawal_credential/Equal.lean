import LanternReference.HasEth1WithdrawalCredential
import LanternReference.IsCompoundingWithdrawalCredential
import LanternReference.HasCompoundingWithdrawalCredential
import LanternReference.HasExecutionWithdrawalCredential
import LanternModels.ARM64.lantern_has_eth1_withdrawal_credentialImage
import LanternModels.ARM64.lantern_is_compounding_withdrawal_credentialImage
import LanternModels.ARM64.lantern_has_compounding_withdrawal_credentialImage
import LanternModels.ARM64.lantern_has_execution_withdrawal_credentialImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers
import LanternProofs.ARM64.lantern_has_eth1_withdrawal_credential.Equal
import LanternProofs.ARM64.lantern_is_compounding_withdrawal_credential.Equal
import LanternProofs.ARM64.lantern_has_compounding_withdrawal_credential.Equal

/-!
ARM64 (`Armv8.0-A`, AAPCS64) `equal`, `publicTrace`, and `nonVacuity`
proofs for `lantern_has_execution_withdrawal_credential`.

Composes the pre-verified `Lantern.ARM64.lantern_has_eth1_withdrawal_credential`
and `Lantern.ARM64.lantern_has_compounding_withdrawal_credential` contracts across
the two `bl` calls at `+0x10` and `+0x20`.
-/
namespace Lantern.Proofs.ARM64.lantern_has_execution_withdrawal_credential

open Arm64
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_has_execution_withdrawal_credential
open Lantern.Reference
open Lantern.Reference.HasExecutionWithdrawalCredential
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then 18 else 29

def mkEvent (inst : Arm64.Instr) (s : Arm64.State) : Event :=
  { pc := s.pc
    low := s.sp
    accesses := dataAccesses inst s
    target := match inst with
      | .bl offset => some (s.pc + offset)
      | .blr rn => some (s.readReg64 rn)
      | _ => none }

def linkedWords (base c1Base c2Base : BitVec 64) : List (BitVec 32) :=
  [words0[0], words0[1], words0[2], words0[3],
   blWord (callImm (base + 16#64) c1Base),
   words0[5], words0[6], words0[7],
   blWord (callImm (base + 32#64) c2Base),
   words0[9], words0[10], words0[11], words0[12], words0[13], words0[14], words0[15]]

def fixEnv (e : Contract.Env) : Prop :=
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.mkEvent = mkEvent ∧
  ∃ c1Base c2Base c3Base : BitVec 64,
    e.prog = Arm64.Program.ofWords e.base (linkedWords e.base c1Base c2Base) ∧
    CallReach (e.base + 16#64) c1Base ∧
    CallReach (e.base + 32#64) c2Base ∧
    CallReach (c2Base + 12#64) c3Base ∧
    e.calleeName c1Base = "lantern_has_eth1_withdrawal_credential" ∧
    e.calleeName c2Base = "lantern_has_compounding_withdrawal_credential" ∧
    e.calleeName c3Base = "lantern_is_compounding_withdrawal_credential" ∧
    (Arm64.Program.ofWords c1Base
      Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.words0.toList).CodeLoaded e.state.mem ∧
    (Arm64.Program.ofWords c2Base
      (Lantern.Proofs.ARM64.lantern_has_compounding_withdrawal_credential.linkedWords c2Base c3Base)).CodeLoaded e.state.mem ∧
    (Arm64.Program.ofWords c3Base
      Lantern.Proofs.ARM64.lantern_is_compounding_withdrawal_credential.imageWords).CodeLoaded e.state.mem ∧
    (∀ p, Within c1Base.toNat
      Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.bytes0.size p → ¬stack e p) ∧
    (∀ p, Within c2Base.toNat
      Lantern.Models.ARM64.lantern_has_compounding_withdrawal_credential.bytes0.size p → ¬stack e p) ∧
    (∀ p, Within c3Base.toNat
      Lantern.Models.ARM64.lantern_is_compounding_withdrawal_credential.bytes0.size p → ¬stack e p)

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv

private def i0 : Arm64.Instr := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-48#64))
private def i1 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false
private def i2 : Arm64.Instr := .stp .W64 (.gpr 0#5) (.gpr 1#5) (.Offset .sp 16#64)
private def i3 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 1#5) .sp 32#12 false
private def i5 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 9#5) (.Offset .sp 32#64)
private def i6 : Arm64.Instr := .cbz .W64 true (.gpr 9#5) 20#64
private def i7 : Arm64.Instr := .ldp .W64 false (.gpr 0#5) (.gpr 1#5) (.Offset .sp 16#64)
private def i9 : Arm64.Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 48#64)
private def i10 : Arm64.Instr := .ret (.gpr 30#5)
private def i11 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 1#5) (.Offset .sp 24#64)
private def i12 : Arm64.Instr := .str .X64 (.gpr 9#5) (.Offset (.gpr 1#5) 0#64)
private def i13 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def i14 : Arm64.Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 48#64)
private def i15 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec0 : decode words0[0] = some i0 := by decide
private theorem dec1 : decode words0[1] = some i1 := by decide
private theorem dec2 : decode words0[2] = some i2 := by decide
private theorem dec3 : decode words0[3] = some i3 := by decide
private theorem dec5 : decode words0[5] = some i5 := by decide
private theorem dec6 : decode words0[6] = some i6 := by decide
private theorem dec7 : decode words0[7] = some i7 := by decide
private theorem dec9 : decode words0[9] = some i9 := by decide
private theorem dec10 : decode words0[10] = some i10 := by decide
private theorem dec11 : decode words0[11] = some i11 := by decide
private theorem dec12 : decode words0[12] = some i12 := by decide
private theorem dec13 : decode words0[13] = some i13 := by decide
private theorem dec14 : decode words0[14] = some i14 := by decide
private theorem dec15 : decode words0[15] = some i15 := by decide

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

private theorem holdsU64_write64_one (m : Arm64.Memory) (a : Nat) (hfit : Fits a 8) :
    HoldsU64 (m.write64 (addr a) 1#64).read8 a 1 := by
  refine ⟨by decide, ?_⟩
  have hbyte (j : Nat) (hj : j < 8) :
      ((m.write64 (addr a) 1#64).read8 (addr (a + j))).toNat = ((1#64).extractLsb' (8 * j) 8).toNat := by
    have hadd : addr (a + j) = addr a + BitVec.ofNat 64 j := by
      apply BitVec.eq_of_toNat_eq
      unfold Fits at hfit
      simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : a + j < 2 ^ 64)]
    rw [hadd, read8_write64_byte m (addr a) 1#64 j hj]
  simp only [u64At, readLE, byteAt, UInt8.toNat, Nat.add_assoc]
  have h0' : ((m.write64 (addr a) 1#64).read8 (addr a)).toNat = ((1#64).extractLsb' (8 * 0) 8).toNat := by
    simpa using hbyte 0 (by omega)
  rw [h0', hbyte 1 (by omega), hbyte 2 (by omega), hbyte 3 (by omega),
    hbyte 4 (by omega), hbyte 5 (by omega), hbyte 6 (by omega), hbyte 7 (by omega)]
  decide

private theorem sub_sub_64_toNat (sp : BitVec 64) : (sp - (sp - 64#64)).toNat = 64 := by bv_omega
private theorem sub_sub_48_toNat (sp : BitVec 64) : (sp - (sp - 48#64)).toNat = 48 := by bv_omega
private theorem sub_self_toNat (sp : BitVec 64) : (sp - sp).toNat = 0 := by bv_omega

private theorem stackUse_le_of_all (e : Env) (evs : List Event) (bound : Nat)
    (h : ∀ ev ∈ evs, (e.state.sp - ev.low).toNat ≤ bound) :
    stackUse e evs ≤ bound := by
  unfold stackUse
  have haux : ∀ (l : List Nat) (acc : Nat), acc ≤ bound → (∀ x ∈ l, x ≤ bound) → l.foldl max acc ≤ bound := by
    intro l
    induction l with
    | nil => intro acc ha _; exact ha
    | cons x xs ih =>
      intro acc ha hxs
      simp only [List.foldl_cons]
      apply ih
      · exact Nat.max_le.mpr ⟨ha, hxs x (List.mem_cons_self ..)⟩
      · intro y hy; exact hxs y (List.mem_cons_of_mem _ hy)
  apply haux _ 0 (Nat.zero_le _)
  intro x hx
  simp only [List.mem_map] at hx
  rcases hx with ⟨ev, hev, rfl⟩
  exact h ev hev

private theorem filterMap_target_nil {α : Type} (l : List Event) (f : Event → Option α)
    (h : ∀ ev ∈ l, f ev = none) : l.filterMap f = [] := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons, h x (List.mem_cons_self ..)]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem callee1_prefix_steps {c1Base : BitVec 64}
    {s f : Arm64.State} {evs : List Event}
    (hload : (Arm64.Program.ofWords c1Base
      Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.words0.toList).CodeLoaded s.mem)
    (hpc : s.pc = c1Base)
    (hw : DWalk (Arm64.Program.ofWords c1Base
      Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.words0.toList)
      Lantern.Proofs.ARM64.lantern_has_eth1_withdrawal_credential.mkEvent 0 s f evs) :
    ∃ (s1 s2 s3 : Arm64.State) (evs3 : List Event),
      evs =
        [mkEvent (.ldr .W32 .B8 false (.gpr 2#5) (.Offset (.gpr 0#5) 48#64)) s,
         mkEvent (.addSubImm .W32 .SUBS .xzr (.gpr 2#5) 1#12 false) s1,
         mkEvent (.condSelect .W64 .CSINC (.gpr 2#5) .xzr .xzr .NE) s2] ++ evs3 ∧
      s1.sp = s.sp ∧ s2.sp = s.sp ∧ s3.sp = s.sp ∧
      s3.mem = s.mem ∧
      s3.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) ∧
      s3.pc = c1Base + 12#64 ∧
      DWalk (Arm64.Program.ofWords c1Base
        Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.words0.toList)
        Lantern.Proofs.ARM64.lantern_has_eth1_withdrawal_credential.mkEvent 0 s3 f evs3 := by
  let prog := Arm64.Program.ofWords c1Base
    Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.words0.toList
  let cwords := Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.words0
  have hwords : Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.words0.toList = cwords.toList := rfl
  have hf0 : prog.fetchMem s.mem c1Base = Arm64.decode cwords[0] := by
    simpa [prog, hwords] using fetch_word_at c1Base cwords s.mem hload ⟨0, by decide⟩
  have hdec0 : Arm64.decode cwords[0] =
      some (.ldr .W32 .B8 false (.gpr 2#5) (.Offset (.gpr 0#5) 48#64)) := by decide
  rcases hw with ⟨_, hfetch0, hisret0, _⟩ | ⟨_, hfetch0, _, hw1⟩
  · rw [hpc, hf0, hdec0] at hfetch0; cases hfetch0; simp [isReturn] at hisret0
  · rw [hpc, hf0, hdec0] at hfetch0; cases hfetch0
    let ci0 : Arm64.Instr := .ldr .W32 .B8 false (.gpr 2#5) (.Offset (.gpr 0#5) 48#64)
    obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = prog.evalInst ci0 s := ⟨_, rfl⟩
    have hs1_mem : s1.mem = s.mem := by
      rw [hs1_def]; dsimp only [ci0, Arm64.Program.evalInst, execInstWithSvc, execLdr]
      by_cases h1 : (!checkAddrSPAligned s (.Offset (.gpr 0#5) 48#64)) = true
      · simp only [h1, ↓reduceIte]; rfl
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (!s.mem.canRead (evalAddrMode s (.Offset (.gpr 0#5) 48#64)).1 MemWidth.B8.bytes) = true
        · simp only [h2, ↓reduceIte]; rfl
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]; rfl
    have hs1_sp : s1.sp = s.sp := by
      rw [hs1_def]; dsimp only [ci0, Arm64.Program.evalInst, execInstWithSvc, execLdr]
      by_cases h1 : (!checkAddrSPAligned s (.Offset (.gpr 0#5) 48#64)) = true
      · simp only [h1, ↓reduceIte]; rfl
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (!s.mem.canRead (evalAddrMode s (.Offset (.gpr 0#5) 48#64)).1 MemWidth.B8.bytes) = true
        · simp only [h2, ↓reduceIte]; rfl
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]; rfl
    have hs1_x1 : s1.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) := by
      rw [hs1_def]; dsimp only [ci0, Arm64.Program.evalInst, execInstWithSvc, execLdr]
      by_cases h1 : (!checkAddrSPAligned s (.Offset (.gpr 0#5) 48#64)) = true
      · simp only [h1, ↓reduceIte]; rfl
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (!s.mem.canRead (evalAddrMode s (.Offset (.gpr 0#5) 48#64)).1 MemWidth.B8.bytes) = true
        · simp only [h2, ↓reduceIte]; rfl
        · simp only [h2, Bool.false_eq_true, ↓reduceIte, readReg64_advancePC]
          exact writeReg64_readReg64_diff s 2#5 1#5 _ (by decide)
    have hs1_pc : s1.pc = c1Base + 4#64 ∨ s1.status ≠ .Running := by
      rw [hs1_def]; dsimp only [ci0, Arm64.Program.evalInst, execInstWithSvc, execLdr]
      by_cases h1 : (!checkAddrSPAligned s (.Offset (.gpr 0#5) 48#64)) = true
      · right; simp [h1, State.setStatus]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (!s.mem.canRead (evalAddrMode s (.Offset (.gpr 0#5) 48#64)).1 MemWidth.B8.bytes) = true
        · right; simp [h2, State.setStatus]
        · left; simp only [h2, Bool.false_eq_true, ↓reduceIte]; simp [evalAddrMode, State.advancePC, State.writeReg, State.writeReg64, hpc]
    rw [← hs1_def] at hw1
    rcases hw1 with ⟨hrun1, hfetch1, hisret1, _⟩ | ⟨hrun1, hfetch1, _, hw2⟩
    · rcases hs1_pc with hpc1 | hnr1
      · have hf1 : prog.fetchMem s1.mem (c1Base + 4#64) = Arm64.decode cwords[1] := by
          rw [hs1_mem]; simpa [prog, hwords] using fetch_word_at c1Base cwords s.mem hload ⟨1, by decide⟩
        have hdec1 : Arm64.decode cwords[1] =
            some (.addSubImm .W32 .SUBS .xzr (.gpr 2#5) 1#12 false) := by decide
        rw [hpc1, hf1, hdec1] at hfetch1; cases hfetch1; simp [isReturn] at hisret1
      · exact absurd hrun1 hnr1
    · rcases hs1_pc with hpc1 | hnr1
      · have hf1 : prog.fetchMem s1.mem (c1Base + 4#64) = Arm64.decode cwords[1] := by
          rw [hs1_mem]; simpa [prog, hwords] using fetch_word_at c1Base cwords s.mem hload ⟨1, by decide⟩
        have hdec1 : Arm64.decode cwords[1] =
            some (.addSubImm .W32 .SUBS .xzr (.gpr 2#5) 1#12 false) := by decide
        rw [hpc1, hf1, hdec1] at hfetch1; cases hfetch1
        let ci1 : Arm64.Instr := .addSubImm .W32 .SUBS .xzr (.gpr 2#5) 1#12 false
        obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = prog.evalInst ci1 s1 := ⟨_, rfl⟩
        have hs2_mem : s2.mem = s.mem := by
          rw [hs2_def]; dsimp only [ci1, Arm64.Program.evalInst, execInstWithSvc, execAddSubImm]
          generalize (evalAddSub .W32 .SUBS (s1.readReg .W32 (.gpr 2#5)) _).2 = ps
          cases ps <;> simpa [State.advancePC, State.setPState, State.writeReg, State.writeReg64, State.writeReg32] using hs1_mem
        have hs2_sp : s2.sp = s.sp := by
          rw [hs2_def]; dsimp only [ci1, Arm64.Program.evalInst, execInstWithSvc, execAddSubImm]
          generalize (evalAddSub .W32 .SUBS (s1.readReg .W32 (.gpr 2#5)) _).2 = ps
          cases ps <;> simpa [State.advancePC, State.setPState, State.writeReg, State.writeReg64, State.writeReg32] using hs1_sp
        have hs2_x1 : s2.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) := by
          rw [hs2_def]; dsimp only [ci1, Arm64.Program.evalInst, execInstWithSvc, execAddSubImm]
          generalize (evalAddSub .W32 .SUBS (s1.readReg .W32 (.gpr 2#5)) _).2 = ps
          cases ps <;> simpa [State.advancePC, State.setPState, State.writeReg, State.writeReg64, State.writeReg32,
              State.readReg64, Reg.xzr] using hs1_x1
        have hs2_pc : s2.pc = c1Base + 8#64 := by
          rw [hs2_def]; dsimp only [ci1, Arm64.Program.evalInst, execInstWithSvc, execAddSubImm]
          generalize (evalAddSub .W32 .SUBS (s1.readReg .W32 (.gpr 2#5)) _).2 = ps
          cases ps <;> · simp [State.advancePC, State.setPState, State.writeReg, State.writeReg64, hpc1]; bv_omega
        rw [← hs2_def] at hw2
        rcases hw2 with ⟨_, hfetch2, hisret2, _⟩ | ⟨_, hfetch2, _, hw3⟩
        · have hf2 : prog.fetchMem s2.mem (c1Base + 8#64) = Arm64.decode cwords[2] := by
            rw [hs2_mem]; simpa [prog, hwords] using fetch_word_at c1Base cwords s.mem hload ⟨2, by decide⟩
          have hdec2 : Arm64.decode cwords[2] =
              some (.condSelect .W64 .CSINC (.gpr 2#5) .xzr .xzr .NE) := by decide
          rw [hs2_pc, hf2, hdec2] at hfetch2; cases hfetch2; simp [isReturn] at hisret2
        · have hf2 : prog.fetchMem s2.mem (c1Base + 8#64) = Arm64.decode cwords[2] := by
            rw [hs2_mem]; simpa [prog, hwords] using fetch_word_at c1Base cwords s.mem hload ⟨2, by decide⟩
          have hdec2 : Arm64.decode cwords[2] =
              some (.condSelect .W64 .CSINC (.gpr 2#5) .xzr .xzr .NE) := by decide
          rw [hs2_pc, hf2, hdec2] at hfetch2; cases hfetch2
          let ci2 : Arm64.Instr := .condSelect .W64 .CSINC (.gpr 2#5) .xzr .xzr .NE
          obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = prog.evalInst ci2 s2 := ⟨_, rfl⟩
          have hs3_mem : s3.mem = s.mem := by
            rw [hs3_def]; dsimp only [ci2, Arm64.Program.evalInst, execInstWithSvc, execCondSelect]
            cases ConditionHolds .NE s2.pstate <;> exact hs2_mem
          have hs3_sp : s3.sp = s.sp := by
            rw [hs3_def]; dsimp only [ci2, Arm64.Program.evalInst, execInstWithSvc, execCondSelect]
            cases ConditionHolds .NE s2.pstate <;> exact hs2_sp
          have hs3_x1 : s3.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) := by
            rw [hs3_def]; dsimp only [ci2, Arm64.Program.evalInst, execInstWithSvc, execCondSelect]
            cases ConditionHolds .NE s2.pstate
            · simpa [State.advancePC, State.writeReg, State.writeReg64, State.readReg64] using
                (writeReg64_readReg64_diff s2 2#5 1#5 _ (by decide)).trans hs2_x1
            · simpa [State.advancePC, State.writeReg, State.writeReg64, State.readReg64] using
                (writeReg64_readReg64_diff s2 2#5 1#5 _ (by decide)).trans hs2_x1
          have hs3_pc : s3.pc = c1Base + 12#64 := by
            rw [hs3_def]; dsimp only [ci2, Arm64.Program.evalInst, execInstWithSvc, execCondSelect]
            cases ConditionHolds .NE s2.pstate <;>
              · simp [State.advancePC, State.writeReg, State.writeReg64, hs2_pc]; bv_omega
          rw [← hs3_def] at hw3
          exact ⟨s1, s2, s3, _, rfl, hs1_sp, hs2_sp, hs3_sp, hs3_mem, hs3_x1, hs3_pc, hw3⟩
      · exact absurd hrun1 hnr1

private theorem callee1_mid_step3 {c1Base : BitVec 64}
    {s3 f : Arm64.State} {evs3 : List Event}
    (hload : (Arm64.Program.ofWords c1Base
      Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.words0.toList).CodeLoaded s3.mem)
    (hs3_pc : s3.pc = c1Base + 12#64)
    (hw3 : DWalk (Arm64.Program.ofWords c1Base
      Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.words0.toList)
      Lantern.Proofs.ARM64.lantern_has_eth1_withdrawal_credential.mkEvent 0 s3 f evs3) :
    ∃ (s4 : Arm64.State) (evs4 : List Event),
      evs3 = mkEvent (.str .X64 (.gpr 2#5) (.Offset (.gpr 1#5) 0#64)) s3 :: evs4 ∧
      s4.sp = s3.sp ∧ s4.pc = c1Base + 16#64 ∧
      (Arm64.Program.ofWords c1Base
        Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.words0.toList).CodeLoaded s4.mem ∧
      (∀ p, s4.mem.perm p = s3.mem.perm p) ∧
      (∀ p, s3.mem.isLazyFree p = false → s4.mem.isLazyFree p = false) ∧
      DWalk (Arm64.Program.ofWords c1Base
        Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.words0.toList)
        Lantern.Proofs.ARM64.lantern_has_eth1_withdrawal_credential.mkEvent 0 s4 f evs4 := by
  let prog := Arm64.Program.ofWords c1Base
    Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.words0.toList
  let cwords := Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.words0
  have hwords : Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.words0.toList = cwords.toList := rfl
  have hf3 : prog.fetchMem s3.mem (c1Base + 12#64) = Arm64.decode cwords[3] := by
    simpa [prog, hwords] using fetch_word_at c1Base cwords s3.mem hload ⟨3, by decide⟩
  have hdec3 : Arm64.decode cwords[3] =
      some (.str .X64 (.gpr 2#5) (.Offset (.gpr 1#5) 0#64)) := by decide
  rcases hw3 with ⟨_, hfetch3, hisret3, _⟩ | ⟨_, hfetch3, _, hw4⟩
  · rw [hs3_pc, hf3, hdec3] at hfetch3; cases hfetch3; simp [isReturn] at hisret3
  · rw [hs3_pc, hf3, hdec3] at hfetch3; cases hfetch3
    let ci3 : Arm64.Instr := .str .X64 (.gpr 2#5) (.Offset (.gpr 1#5) 0#64)
    obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = prog.evalInst ci3 s3 := ⟨_, rfl⟩
    have hs4_sp : s4.sp = s3.sp := by
      rw [hs4_def]; dsimp only [ci3, Arm64.Program.evalInst, execInstWithSvc, execStr, MemWidth.bytes]
      by_cases hsp : (!checkAddrSPAligned s3 (.Offset (.gpr 1#5) 0#64)) = true
      · simp only [hsp, ↓reduceIte]; rfl
      · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
        by_cases hcw : (!s3.mem.canWrite (evalAddrMode s3 (.Offset (.gpr 1#5) 0#64)).1 8) = true
        · simp only [hcw, ↓reduceIte]; rfl
        · simp only [hcw, Bool.false_eq_true, ↓reduceIte]; rfl
    have hstep4 : (s4.status ≠ .Running) ∨
        (s4.pc = c1Base + 16#64 ∧ prog.CodeLoaded s4.mem ∧
         (∀ p, s4.mem.perm p = s3.mem.perm p) ∧
         (∀ p, s3.mem.isLazyFree p = false → s4.mem.isLazyFree p = false)) := by
      rw [hs4_def]; dsimp only [ci3, Arm64.Program.evalInst, execInstWithSvc, execStr, MemWidth.bytes]
      by_cases hsp : (!checkAddrSPAligned s3 (.Offset (.gpr 1#5) 0#64)) = true
      · left; simp [hsp, State.setStatus]
      · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
        by_cases hcw : (!s3.mem.canWrite (evalAddrMode s3 (.Offset (.gpr 1#5) 0#64)).1 8) = true
        · left; simp [hcw, State.setStatus]
        · simp only [hcw, Bool.false_eq_true, ↓reduceIte]
          right
          refine ⟨by dsimp only [evalAddrMode]; simp [State.advancePC, State.setMem, hs3_pc]; bv_omega, ?_, ?_, ?_⟩
          · have hcanW : s3.mem.canWrite (evalAddrMode s3 (.Offset (.gpr 1#5) 0#64)).1 8 = true := by
              by_cases hcwT : s3.mem.canWrite (evalAddrMode s3 (.Offset (.gpr 1#5) 0#64)).1 8 = true
              · exact hcwT
              · exfalso; apply hcw; simp [hcwT]
            refine codeLoaded_of_mem_eq hload ?_
              (fun p => by simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized]; exact perm_write64 _ _ _ _)
              (fun p hp => by simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized]; exact isLazyFree_write64_false _ _ _ _ hp)
            intro i hi
            have hcl := hload; rw [Arm64.Program.CodeLoaded] at hcl
            have hprx := (hcl.2.2 i hi).2.1
            change s3.mem.perm (c1Base + BitVec.ofNat 64 i) = some Perm.rx at hprx
            have hne : ∀ k < 8, c1Base + BitVec.ofNat 64 i ≠
                (evalAddrMode s3 (.Offset (.gpr 1#5) 0#64)).1 + BitVec.ofNat 64 k := by
              intro k hk heq
              have hcw3 : s3.mem.canWrite (evalAddrMode s3 (.Offset (.gpr 1#5) 0#64)).1 8 = true := hcanW
              simp only [Arm64.Memory.canWrite] at hcw3
              obtain ⟨q, hq1, _, hq3⟩ := allPerm_w_at 8 k hk hcw3
              rw [← heq, hprx] at hq1; cases hq1; simp [Perm.rx] at hq3
            simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized]
            exact read8_write64_ne_of_forall s3.mem _ _ _ hne
          · intro p; simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized]; exact perm_write64 _ _ _ _
          · intro p hp; simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized]; exact isLazyFree_write64_false _ _ _ _ hp
    rw [← hs4_def] at hw4
    rcases hstep4 with hnr4 | ⟨hpc4, hload4, hs4_perm, hs4_lazy⟩
    · rcases hw4 with ⟨hrun4, _, _, _⟩ | ⟨hrun4, _, _, _⟩ <;> exact absurd hrun4 hnr4
    · exact ⟨s4, _, rfl, hs4_sp, hpc4, hload4, hs4_perm, hs4_lazy, hw4⟩

private theorem callee1_trace_info {c1Base : BitVec 64}
    {s f : Arm64.State} {evs : List Event}
    (hload : (Arm64.Program.ofWords c1Base
      Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.words0.toList).CodeLoaded s.mem)
    (hpc : s.pc = c1Base)
    (hw : DWalk (Arm64.Program.ofWords c1Base
      Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.words0.toList)
      Lantern.Proofs.ARM64.lantern_has_eth1_withdrawal_credential.mkEvent 0 s f evs) :
    (∀ p, f.mem.perm p = s.mem.perm p) ∧
    (∀ p, s.mem.isLazyFree p = false → f.mem.isLazyFree p = false) ∧
    evs.length = 6 ∧
    (∀ ev ∈ evs, ev.target = none ∧ ev.low = s.sp) ∧
    (evs.flatMap Event.accesses).filter (fun da => da.write == false) =
      [{ write := false, address := s.readReg64 (argReg 0) + 48#64, bytes := 1 }] ∧
    (evs.flatMap Event.accesses).filter (fun da => da.write == true) =
      [{ write := true, address := s.readReg64 (argReg 1), bytes := 8 }] := by
  let prog := Arm64.Program.ofWords c1Base
    Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.words0.toList
  let cwords := Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.words0
  have hwords : Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.words0.toList = cwords.toList := rfl
  obtain ⟨s1, s2, s3, evs3, hevs3_eq, hs1_sp, hs2_sp, hs3_sp, hs3_mem, hs3_x1, hs3_pc, hw3⟩ :=
    callee1_prefix_steps hload hpc hw
  obtain ⟨s4, evs4, hevs4_eq, hs4_sp', hpc4, hload4, hs4_perm, hs4_lazy, hw4⟩ :=
    callee1_mid_step3 (hs3_mem ▸ hload) hs3_pc hw3
  have hs4_sp : s4.sp = s.sp := hs4_sp'.trans hs3_sp
  have hs4_perm' : ∀ p, s4.mem.perm p = s.mem.perm p := fun p => by rw [hs4_perm p, hs3_mem]
  have hs4_lazy' : ∀ p, s.mem.isLazyFree p = false → s4.mem.isLazyFree p = false := fun p hp =>
    hs4_lazy p (by rw [hs3_mem]; exact hp)
  rcases hw4 with ⟨_, hfetch4, hisret4, _⟩ | ⟨_, hfetch4, _, hw5⟩
  · have hf4 : prog.fetchMem s4.mem (c1Base + 16#64) = Arm64.decode cwords[4] := by
      simpa [prog, hwords] using fetch_word_at c1Base cwords s4.mem hload4 ⟨4, by decide⟩
    have hdec4 : Arm64.decode cwords[4] =
        some (.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0) := by decide
    rw [hpc4, hf4, hdec4] at hfetch4; cases hfetch4; simp [isReturn] at hisret4
  · have hf4 : prog.fetchMem s4.mem (c1Base + 16#64) = Arm64.decode cwords[4] := by
      simpa [prog, hwords] using fetch_word_at c1Base cwords s4.mem hload4 ⟨4, by decide⟩
    have hdec4 : Arm64.decode cwords[4] =
        some (.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0) := by decide
    rw [hpc4, hf4, hdec4] at hfetch4; cases hfetch4
    let ci4 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
    obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = prog.evalInst ci4 s4 := ⟨_, rfl⟩
    have hs5_mem : s5.mem = s4.mem := by
      rw [hs5_def]; simp [ci4, Arm64.Program.evalInst, execInstWithSvc, execMoveWide, State.advancePC,
        State.writeReg, State.writeReg64]
    have hs5_sp : s5.sp = s.sp := by
      rw [hs5_def]; simp only [ci4, Arm64.Program.evalInst, execInstWithSvc, execMoveWide, State.advancePC,
        State.writeReg, State.writeReg64, hs4_sp]
    have hs5_pc : s5.pc = c1Base + 20#64 := by
      rw [hs5_def]; dsimp only [ci4, Arm64.Program.evalInst, execInstWithSvc, execMoveWide]
      simp [State.advancePC, State.writeReg, State.writeReg64, hpc4]; bv_omega
    have hf5 : prog.fetchMem s5.mem (c1Base + 20#64) = Arm64.decode cwords[5] := by
      rw [hs5_mem]; simpa [prog, hwords] using fetch_word_at c1Base cwords s4.mem hload4 ⟨5, by decide⟩
    have hdec5 : Arm64.decode cwords[5] = some (.ret (.gpr 30#5)) := by decide
    rw [← hs5_def] at hw5
    rcases hw5 with ⟨_, hfetch5, _, _⟩ | ⟨_, hfetch5, hinner5, _⟩
    · rw [hs5_pc, hf5, hdec5] at hfetch5; cases hfetch5
      let ci5 : Arm64.Instr := .ret (.gpr 30#5)
      have hf_mem : (prog.evalInst ci5 s5).mem = s5.mem := rfl
      have hevs_all : evs =
          [mkEvent (.ldr .W32 .B8 false (.gpr 2#5) (.Offset (.gpr 0#5) 48#64)) s,
           mkEvent (.addSubImm .W32 .SUBS .xzr (.gpr 2#5) 1#12 false) s1,
           mkEvent (.condSelect .W64 .CSINC (.gpr 2#5) .xzr .xzr .NE) s2,
           mkEvent (.str .X64 (.gpr 2#5) (.Offset (.gpr 1#5) 0#64)) s3,
           mkEvent ci4 s4, mkEvent ci5 s5] := by
        rw [hevs3_eq, hevs4_eq]; rfl
      refine ⟨?_, ?_, by rw [hevs_all]; rfl, ?_, ?_, ?_⟩
      · rw [hf_mem, hs5_mem]; exact hs4_perm'
      · rw [hf_mem, hs5_mem]; exact hs4_lazy'
      · intro ev hev
        rw [hevs_all] at hev
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, hs1_sp⟩
        · exact ⟨rfl, hs2_sp⟩
        · exact ⟨rfl, hs3_sp⟩
        · exact ⟨rfl, hs4_sp⟩
        · exact ⟨rfl, hs5_sp⟩
      · rw [hevs_all]
        simp [mkEvent, dataAccesses, evalAddrMode, argReg]
      · rw [hevs_all]
        simp [mkEvent, dataAccesses, evalAddrMode, argReg, hs3_x1]
    · rw [hs5_pc, hf5, hdec5] at hfetch5; cases hfetch5
      exact absurd ⟨by simp [isReturn], rfl⟩ hinner5

set_option maxHeartbeats 600000 in
private theorem callee3_step0 {base c3Base : BitVec 64} {w : List (BitVec 32)}
    {s fc2 : Arm64.State} {evsAll : List Event}
    (hload3 : (Arm64.Program.ofWords c3Base
      Lantern.Proofs.ARM64.lantern_is_compounding_withdrawal_credential.imageWords).CodeLoaded s.mem)
    (hpc : s.pc = c3Base)
    (hw : DWalk (Arm64.Program.ofWords base w) mkEvent 1 s fc2 evsAll) :
    ∃ s1 evs1,
      evsAll = mkEvent (.ldr .W32 .B8 false (.gpr 2#5) (.Offset (.gpr 0#5) 0#64)) s :: evs1 ∧
      s1.status = .Running ∧
      s1.sp = s.sp ∧
      s1.mem = s.mem ∧
      s1.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) ∧
      s1.readReg64 (.gpr 30#5) = s.readReg64 (.gpr 30#5) ∧
      s1.pc = c3Base + 4#64 ∧
      DWalk (Arm64.Program.ofWords base w) mkEvent 1 s1 fc2 evs1 := by
  let prog := Arm64.Program.ofWords base w
  let cwords := Lantern.Models.ARM64.lantern_is_compounding_withdrawal_credential.words0
  have hwords : Lantern.Proofs.ARM64.lantern_is_compounding_withdrawal_credential.imageWords = cwords.toList := rfl
  have hf0 : prog.fetchMem s.mem c3Base = Arm64.decode cwords[0] := by
    have h0 : c3Base + BitVec.ofNat 64 (4 * (⟨0, by decide⟩ : Fin 6).val) = c3Base := by simp
    rw [← h0, fetchMem_ofWords_eq base c3Base w cwords.toList s.mem]
    exact fetch_word_at c3Base cwords s.mem (hwords ▸ hload3) ⟨0, by decide⟩
  have hdec0 : Arm64.decode cwords[0] =
      some (.ldr .W32 .B8 false (.gpr 2#5) (.Offset (.gpr 0#5) 0#64)) := by decide
  rcases hw with ⟨_, _, _, _⟩ | ⟨_, hfetch0, _, hw1⟩
  rw [hpc, hf0, hdec0] at hfetch0; cases hfetch0
  let ci0 : Arm64.Instr := .ldr .W32 .B8 false (.gpr 2#5) (.Offset (.gpr 0#5) 0#64)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = prog.evalInst ci0 s := ⟨_, rfl⟩
  have hs1_mem : s1.mem = s.mem := by
    rw [hs1_def]; dsimp only [ci0, Arm64.Program.evalInst, execInstWithSvc, execLdr]
    by_cases h1 : (!checkAddrSPAligned s (.Offset (.gpr 0#5) 0#64)) = true
    · simp only [h1, ↓reduceIte]; rfl
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (!s.mem.canRead (evalAddrMode s (.Offset (.gpr 0#5) 0#64)).1 MemWidth.B8.bytes) = true
      · simp only [h2, ↓reduceIte]; rfl
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]; rfl
  have hs1_sp : s1.sp = s.sp := by
    rw [hs1_def]; dsimp only [ci0, Arm64.Program.evalInst, execInstWithSvc, execLdr]
    by_cases h1 : (!checkAddrSPAligned s (.Offset (.gpr 0#5) 0#64)) = true
    · simp only [h1, ↓reduceIte]; rfl
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (!s.mem.canRead (evalAddrMode s (.Offset (.gpr 0#5) 0#64)).1 MemWidth.B8.bytes) = true
      · simp only [h2, ↓reduceIte]; rfl
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]; rfl
  have hs1_x1 : s1.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) := by
    rw [hs1_def]; dsimp only [ci0, Arm64.Program.evalInst, execInstWithSvc, execLdr]
    by_cases h1 : (!checkAddrSPAligned s (.Offset (.gpr 0#5) 0#64)) = true
    · simp only [h1, ↓reduceIte]; rfl
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (!s.mem.canRead (evalAddrMode s (.Offset (.gpr 0#5) 0#64)).1 MemWidth.B8.bytes) = true
      · simp only [h2, ↓reduceIte]; rfl
      · simp only [h2, Bool.false_eq_true, ↓reduceIte, readReg64_advancePC]
        exact writeReg64_readReg64_diff s 2#5 1#5 _ (by decide)
  have hs1_x30 : s1.readReg64 (.gpr 30#5) = s.readReg64 (.gpr 30#5) := by
    rw [hs1_def]; dsimp only [ci0, Arm64.Program.evalInst, execInstWithSvc, execLdr]
    by_cases h1 : (!checkAddrSPAligned s (.Offset (.gpr 0#5) 0#64)) = true
    · simp only [h1, ↓reduceIte]; rfl
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (!s.mem.canRead (evalAddrMode s (.Offset (.gpr 0#5) 0#64)).1 MemWidth.B8.bytes) = true
      · simp only [h2, ↓reduceIte]; rfl
      · simp only [h2, Bool.false_eq_true, ↓reduceIte, readReg64_advancePC]
        exact writeReg64_readReg64_diff s 2#5 30#5 _ (by decide)
  have hs1_pc : s1.pc = c3Base + 4#64 ∨ s1.status ≠ .Running := by
    rw [hs1_def]; dsimp only [ci0, Arm64.Program.evalInst, execInstWithSvc, execLdr]
    by_cases h1 : (!checkAddrSPAligned s (.Offset (.gpr 0#5) 0#64)) = true
    · right; simp [h1, State.setStatus]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (!s.mem.canRead (evalAddrMode s (.Offset (.gpr 0#5) 0#64)).1 MemWidth.B8.bytes) = true
      · right; simp [h2, State.setStatus]
      · left; simp only [h2, Bool.false_eq_true, ↓reduceIte]; simp [evalAddrMode, State.advancePC, State.writeReg, State.writeReg64, hpc]
  rw [← hs1_def, depthAfter_flat 1 (by decide) (by decide)] at hw1
  have hrun1 : s1.status = .Running := by cases hw1 with | step hr _ _ _ => exact hr
  rcases hs1_pc with hpc1 | hnr1
  · exact ⟨s1, _, rfl, hrun1, hs1_sp, hs1_mem, hs1_x1, hs1_x30, hpc1, hw1⟩
  · exact absurd hrun1 hnr1

set_option maxHeartbeats 600000 in
private theorem callee3_step1 {base c3Base : BitVec 64} {w : List (BitVec 32)}
    {s1 fc2 : Arm64.State} {evs1 : List Event}
    (hload3 : (Arm64.Program.ofWords c3Base
      Lantern.Proofs.ARM64.lantern_is_compounding_withdrawal_credential.imageWords).CodeLoaded s1.mem)
    (hpc1 : s1.pc = c3Base + 4#64)
    (hw1 : DWalk (Arm64.Program.ofWords base w) mkEvent 1 s1 fc2 evs1) :
    ∃ s2 evs2,
      evs1 = mkEvent (.addSubImm .W32 .SUBS .xzr (.gpr 2#5) 2#12 false) s1 :: evs2 ∧
      s2.sp = s1.sp ∧
      s2.mem = s1.mem ∧
      s2.readReg64 (.gpr 1#5) = s1.readReg64 (.gpr 1#5) ∧
      s2.readReg64 (.gpr 30#5) = s1.readReg64 (.gpr 30#5) ∧
      s2.pc = c3Base + 8#64 ∧
      DWalk (Arm64.Program.ofWords base w) mkEvent 1 s2 fc2 evs2 := by
  let prog := Arm64.Program.ofWords base w
  let cwords := Lantern.Models.ARM64.lantern_is_compounding_withdrawal_credential.words0
  have hwords : Lantern.Proofs.ARM64.lantern_is_compounding_withdrawal_credential.imageWords = cwords.toList := rfl
  have hf1 : prog.fetchMem s1.mem (c3Base + 4#64) = Arm64.decode cwords[1] := by
    rw [fetchMem_ofWords_eq base c3Base w cwords.toList s1.mem]
    exact fetch_word_at c3Base cwords s1.mem (hwords ▸ hload3) ⟨1, by decide⟩
  have hdec1 : Arm64.decode cwords[1] =
      some (.addSubImm .W32 .SUBS .xzr (.gpr 2#5) 2#12 false) := by decide
  rcases hw1 with ⟨_, _, _, _⟩ | ⟨_, hfetch1, _, hw2⟩
  rw [hpc1, hf1, hdec1] at hfetch1; cases hfetch1
  let ci1 : Arm64.Instr := .addSubImm .W32 .SUBS .xzr (.gpr 2#5) 2#12 false
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = prog.evalInst ci1 s1 := ⟨_, rfl⟩
  have hs2_mem : s2.mem = s1.mem := by
    rw [hs2_def]; dsimp only [ci1, Arm64.Program.evalInst, execInstWithSvc, execAddSubImm]
    generalize (evalAddSub .W32 .SUBS (s1.readReg .W32 (.gpr 2#5)) _).2 = ps
    cases ps <;> simp [State.advancePC, State.setPState, State.writeReg, State.writeReg64]
  have hs2_sp : s2.sp = s1.sp := by
    rw [hs2_def]; dsimp only [ci1, Arm64.Program.evalInst, execInstWithSvc, execAddSubImm]
    generalize (evalAddSub .W32 .SUBS (s1.readReg .W32 (.gpr 2#5)) _).2 = ps
    cases ps <;> simp [State.advancePC, State.setPState, State.writeReg, State.writeReg64]
  have hs2_x1 : s2.readReg64 (.gpr 1#5) = s1.readReg64 (.gpr 1#5) := by
    rw [hs2_def]; dsimp only [ci1, Arm64.Program.evalInst, execInstWithSvc, execAddSubImm]
    generalize (evalAddSub .W32 .SUBS (s1.readReg .W32 (.gpr 2#5)) _).2 = ps
    cases ps <;> simp [State.advancePC, State.setPState, State.writeReg, State.writeReg64,
        State.readReg64]
  have hs2_x30 : s2.readReg64 (.gpr 30#5) = s1.readReg64 (.gpr 30#5) := by
    rw [hs2_def]; dsimp only [ci1, Arm64.Program.evalInst, execInstWithSvc, execAddSubImm]
    generalize (evalAddSub .W32 .SUBS (s1.readReg .W32 (.gpr 2#5)) _).2 = ps
    cases ps <;> simp [State.advancePC, State.setPState, State.writeReg, State.writeReg64,
        State.readReg64]
  have hs2_pc : s2.pc = c3Base + 8#64 := by
    rw [hs2_def]; dsimp only [ci1, Arm64.Program.evalInst, execInstWithSvc, execAddSubImm]
    generalize (evalAddSub .W32 .SUBS (s1.readReg .W32 (.gpr 2#5)) _).2 = ps
    cases ps <;> · simp [State.advancePC, State.setPState, State.writeReg, State.writeReg64, hpc1]; bv_omega
  rw [← hs2_def, depthAfter_flat 1 (by decide) (by decide)] at hw2
  exact ⟨s2, _, rfl, hs2_sp, hs2_mem, hs2_x1, hs2_x30, hs2_pc, hw2⟩

set_option maxHeartbeats 600000 in
private theorem callee3_step2 {base c3Base : BitVec 64} {w : List (BitVec 32)}
    {s2 fc2 : Arm64.State} {evs2 : List Event}
    (hload3 : (Arm64.Program.ofWords c3Base
      Lantern.Proofs.ARM64.lantern_is_compounding_withdrawal_credential.imageWords).CodeLoaded s2.mem)
    (hpc2 : s2.pc = c3Base + 8#64)
    (hw2 : DWalk (Arm64.Program.ofWords base w) mkEvent 1 s2 fc2 evs2) :
    ∃ s3 evs3,
      evs2 = mkEvent (.condSelect .W64 .CSINC (.gpr 3#5) .xzr .xzr .NE) s2 :: evs3 ∧
      s3.sp = s2.sp ∧
      s3.mem = s2.mem ∧
      s3.readReg64 (.gpr 1#5) = s2.readReg64 (.gpr 1#5) ∧
      s3.readReg64 (.gpr 30#5) = s2.readReg64 (.gpr 30#5) ∧
      s3.pc = c3Base + 12#64 ∧
      DWalk (Arm64.Program.ofWords base w) mkEvent 1 s3 fc2 evs3 := by
  let prog := Arm64.Program.ofWords base w
  let cwords := Lantern.Models.ARM64.lantern_is_compounding_withdrawal_credential.words0
  have hwords : Lantern.Proofs.ARM64.lantern_is_compounding_withdrawal_credential.imageWords = cwords.toList := rfl
  have hf2 : prog.fetchMem s2.mem (c3Base + 8#64) = Arm64.decode cwords[2] := by
    rw [fetchMem_ofWords_eq base c3Base w cwords.toList s2.mem]
    exact fetch_word_at c3Base cwords s2.mem (hwords ▸ hload3) ⟨2, by decide⟩
  have hdec2 : Arm64.decode cwords[2] =
      some (.condSelect .W64 .CSINC (.gpr 3#5) .xzr .xzr .NE) := by decide
  rcases hw2 with ⟨_, _, _, _⟩ | ⟨_, hfetch2, _, hw3⟩
  rw [hpc2, hf2, hdec2] at hfetch2; cases hfetch2
  let ci2 : Arm64.Instr := .condSelect .W64 .CSINC (.gpr 3#5) .xzr .xzr .NE
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = prog.evalInst ci2 s2 := ⟨_, rfl⟩
  have hs3_mem : s3.mem = s2.mem := by
    rw [hs3_def]; dsimp only [ci2, Arm64.Program.evalInst, execInstWithSvc, execCondSelect]
    cases ConditionHolds .NE s2.pstate <;> rfl
  have hs3_sp : s3.sp = s2.sp := by
    rw [hs3_def]; dsimp only [ci2, Arm64.Program.evalInst, execInstWithSvc, execCondSelect]
    cases ConditionHolds .NE s2.pstate <;> rfl
  have hs3_x1 : s3.readReg64 (.gpr 1#5) = s2.readReg64 (.gpr 1#5) := by
    rw [hs3_def]; dsimp only [ci2, Arm64.Program.evalInst, execInstWithSvc, execCondSelect]
    cases ConditionHolds .NE s2.pstate <;>
      · simpa [State.advancePC, State.writeReg, State.writeReg64, State.readReg64] using
          writeReg64_readReg64_diff s2 3#5 1#5 _ (by decide)
  have hs3_x30 : s3.readReg64 (.gpr 30#5) = s2.readReg64 (.gpr 30#5) := by
    rw [hs3_def]; dsimp only [ci2, Arm64.Program.evalInst, execInstWithSvc, execCondSelect]
    cases ConditionHolds .NE s2.pstate <;>
      · simpa [State.advancePC, State.writeReg, State.writeReg64, State.readReg64] using
          writeReg64_readReg64_diff s2 3#5 30#5 _ (by decide)
  have hs3_pc : s3.pc = c3Base + 12#64 := by
    rw [hs3_def]; dsimp only [ci2, Arm64.Program.evalInst, execInstWithSvc, execCondSelect]
    cases ConditionHolds .NE s2.pstate <;>
      · simp [State.advancePC, State.writeReg, State.writeReg64, hpc2]; bv_omega
  rw [← hs3_def, depthAfter_flat 1 (by decide) (by decide)] at hw3
  exact ⟨s3, _, rfl, hs3_sp, hs3_mem, hs3_x1, hs3_x30, hs3_pc, hw3⟩

set_option maxHeartbeats 600000 in
private theorem callee3_split_at_ret {base c3Base : BitVec 64} {w : List (BitVec 32)}
    {s fc2 : Arm64.State} {evsAll : List Event}
    (hload3 : (Arm64.Program.ofWords c3Base
      Lantern.Proofs.ARM64.lantern_is_compounding_withdrawal_credential.imageWords).CodeLoaded s.mem)
    (hpc : s.pc = c3Base)
    (hw : DWalk (Arm64.Program.ofWords base w) mkEvent 1 s fc2 evsAll) :
    ∃ fc3 evs3 evsTail,
      evsAll = evs3 ++ evsTail ∧
      fc3.pc = s.readReg64 (argReg 30) ∧
      fc3.sp = s.sp ∧
      (∀ p, fc3.mem.perm p = s.mem.perm p) ∧
      (∀ p, s.mem.isLazyFree p = false → fc3.mem.isLazyFree p = false) ∧
      (∀ p, s.mem.perm p = some Perm.rx → fc3.mem.read8 p = s.mem.read8 p) ∧
      DWalk (Arm64.Program.ofWords base w) mkEvent 0 fc3 fc2 evsTail ∧
      evs3.length = 6 ∧
      (∀ ev ∈ evs3, ev.target = none ∧ ev.low = s.sp) ∧
      (evs3.flatMap Event.accesses).filter (fun da => da.write == false) =
        [{ write := false, address := s.readReg64 (argReg 0), bytes := 1 }] ∧
      (evs3.flatMap Event.accesses).filter (fun da => da.write == true) =
        [{ write := true, address := s.readReg64 (argReg 1), bytes := 8 }] := by
  let prog := Arm64.Program.ofWords base w
  let cwords := Lantern.Models.ARM64.lantern_is_compounding_withdrawal_credential.words0
  have hwords : Lantern.Proofs.ARM64.lantern_is_compounding_withdrawal_credential.imageWords = cwords.toList := rfl
  have hfetch_c3 (mem : Arm64.Memory) (hld : (Arm64.Program.ofWords c3Base cwords.toList).CodeLoaded mem) (k : Fin 6) :
      prog.fetchMem mem (c3Base + BitVec.ofNat 64 (4 * k.val)) = Arm64.decode cwords[k.val] := by
    rw [fetchMem_ofWords_eq base c3Base w cwords.toList mem]
    exact fetch_word_at c3Base cwords mem hld k
  obtain ⟨s1, evs1, hevs1_eq, _, hs1_sp, hs1_mem, hs1_x1, hs1_x30, hs1_pc, hw1⟩ :=
    callee3_step0 hload3 hpc hw
  obtain ⟨s2, evs2, hevs2_eq, hs2_sp', hs2_mem', hs2_x1', hs2_x30', hs2_pc, hw2⟩ :=
    callee3_step1 (hs1_mem ▸ hload3) hs1_pc hw1
  obtain ⟨s3, evs3, hevs3_eq', hs3_sp', hs3_mem', hs3_x1', hs3_x30', hs3_pc, hw3⟩ :=
    callee3_step2 (hs2_mem' ▸ hs1_mem ▸ hload3) hs2_pc hw2
  have hs2_sp : s2.sp = s.sp := hs2_sp'.trans hs1_sp
  have hs3_sp : s3.sp = s.sp := hs3_sp'.trans hs2_sp
  have hs3_mem : s3.mem = s.mem := hs3_mem'.trans (hs2_mem'.trans hs1_mem)
  have hs3_x1 : s3.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) := hs3_x1'.trans (hs2_x1'.trans hs1_x1)
  have hs3_x30 : s3.readReg64 (.gpr 30#5) = s.readReg64 (.gpr 30#5) := hs3_x30'.trans (hs2_x30'.trans hs1_x30)
  have hevs3_eq : evsAll =
      [mkEvent (.ldr .W32 .B8 false (.gpr 2#5) (.Offset (.gpr 0#5) 0#64)) s,
       mkEvent (.addSubImm .W32 .SUBS .xzr (.gpr 2#5) 2#12 false) s1,
       mkEvent (.condSelect .W64 .CSINC (.gpr 3#5) .xzr .xzr .NE) s2] ++ evs3 := by
    rw [hevs1_eq, hevs2_eq, hevs3_eq']; rfl
  rcases hw3 with ⟨_, _, _, _⟩ | ⟨_, hfetch3, _, hw4⟩
  have hf3 : prog.fetchMem s3.mem (c3Base + 12#64) = Arm64.decode cwords[3] := by
    rw [hs3_mem]; exact hfetch_c3 s.mem (hwords ▸ hload3) ⟨3, by decide⟩
  have hdec3 : Arm64.decode cwords[3] =
      some (.str .X64 (.gpr 3#5) (.Offset (.gpr 1#5) 0#64)) := by decide
  rw [hs3_pc, hf3, hdec3] at hfetch3; cases hfetch3
  let ci3 : Arm64.Instr := .str .X64 (.gpr 3#5) (.Offset (.gpr 1#5) 0#64)
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = prog.evalInst ci3 s3 := ⟨_, rfl⟩
  have hs4_sp : s4.sp = s.sp := by
    rw [hs4_def]; dsimp only [ci3, Arm64.Program.evalInst, execInstWithSvc, execStr, MemWidth.bytes]
    by_cases hsp : (!checkAddrSPAligned s3 (.Offset (.gpr 1#5) 0#64)) = true
    · simp only [hsp, ↓reduceIte]; exact hs3_sp
    · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
      by_cases hcw : (!s3.mem.canWrite (evalAddrMode s3 (.Offset (.gpr 1#5) 0#64)).1 8) = true
      · simp only [hcw, ↓reduceIte]; exact hs3_sp
      · simp only [hcw, Bool.false_eq_true, ↓reduceIte]; exact hs3_sp
  have hs4_x30 : s4.readReg64 (.gpr 30#5) = s.readReg64 (.gpr 30#5) := by
    rw [hs4_def]; dsimp only [ci3, Arm64.Program.evalInst, execInstWithSvc, execStr, MemWidth.bytes]
    by_cases hsp : (!checkAddrSPAligned s3 (.Offset (.gpr 1#5) 0#64)) = true
    · simp only [hsp, ↓reduceIte]; exact hs3_x30
    · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
      by_cases hcw : (!s3.mem.canWrite (evalAddrMode s3 (.Offset (.gpr 1#5) 0#64)).1 8) = true
      · simp only [hcw, ↓reduceIte]; exact hs3_x30
      · simp only [hcw, Bool.false_eq_true, ↓reduceIte]; exact hs3_x30
  have hstep4 : (s4.status ≠ .Running) ∨
      (s4.pc = c3Base + 16#64 ∧
       (Arm64.Program.ofWords c3Base cwords.toList).CodeLoaded s4.mem ∧
       (∀ p, s4.mem.perm p = s.mem.perm p) ∧
       (∀ p, s.mem.isLazyFree p = false → s4.mem.isLazyFree p = false) ∧
       (∀ p, s.mem.perm p = some Perm.rx → s4.mem.read8 p = s.mem.read8 p)) := by
    rw [hs4_def]; dsimp only [ci3, Arm64.Program.evalInst, execInstWithSvc, execStr, MemWidth.bytes]
    by_cases hsp : (!checkAddrSPAligned s3 (.Offset (.gpr 1#5) 0#64)) = true
    · left; simp [hsp, State.setStatus]
    · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
      by_cases hcw : (!s3.mem.canWrite (evalAddrMode s3 (.Offset (.gpr 1#5) 0#64)).1 8) = true
      · left; simp [hcw, State.setStatus]
      · simp only [hcw, Bool.false_eq_true, ↓reduceIte]
        right
        have hcanW : s3.mem.canWrite (evalAddrMode s3 (.Offset (.gpr 1#5) 0#64)).1 8 = true := by
          by_cases hcwT : s3.mem.canWrite (evalAddrMode s3 (.Offset (.gpr 1#5) 0#64)).1 8 = true
          · exact hcwT
          · exfalso; apply hcw; simp [hcwT]
        have hrx : ∀ p, s.mem.perm p = some Perm.rx →
            (Arm64.Memory.writeSized s3.mem .X64 (evalAddrMode s3 (.Offset (.gpr 1#5) 0#64)).1
              (s3.readReg64 (.gpr 3#5))).read8 p = s.mem.read8 p := by
          intro p hprx
          have hne : ∀ k < 8, p ≠ (evalAddrMode s3 (.Offset (.gpr 1#5) 0#64)).1 + BitVec.ofNat 64 k := by
            intro k hk heq
            have hcw3 : s3.mem.canWrite (evalAddrMode s3 (.Offset (.gpr 1#5) 0#64)).1 8 = true := hcanW
            simp only [Arm64.Memory.canWrite] at hcw3
            obtain ⟨q, hq1, _, hq3⟩ := allPerm_w_at 8 k hk hcw3
            rw [← heq, hs3_mem, hprx] at hq1
            cases hq1; simp [Perm.rx] at hq3
          simp only [Arm64.Memory.writeSized, hs3_mem]
          exact read8_write64_ne_of_forall s.mem _ _ _ hne
        refine ⟨by dsimp only [evalAddrMode]; simp [State.advancePC, State.setMem, hs3_pc]; bv_omega, ?_, ?_, ?_, ?_⟩
        · refine codeLoaded_of_mem_eq (hwords ▸ hload3) ?_
            (fun p => by simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs3_mem]; exact perm_write64 _ _ _ _)
            (fun p hp => by simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs3_mem]; exact isLazyFree_write64_false _ _ _ _ hp)
          intro i hi
          have hcl := hwords ▸ hload3
          rw [Arm64.Program.CodeLoaded] at hcl
          exact hrx _ (hcl.2.2 i hi).2.1
        · intro p; simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs3_mem]; exact perm_write64 _ _ _ _
        · intro p hp; simp only [State.advancePC, State.setMem, Arm64.Memory.writeSized, hs3_mem]; exact isLazyFree_write64_false _ _ _ _ hp
        · intro p hp; simp only [State.advancePC, State.setMem]; exact hrx p hp
  rw [← hs4_def, depthAfter_flat 1 (by decide) (by decide)] at hw4
  rcases hstep4 with hnr4 | ⟨hpc4, hload4, hs4_perm, hs4_lazy, hs4_rx⟩
  · rcases hw4 with ⟨_, _, _, _⟩ | ⟨hrun4, _, _, _⟩; exact absurd hrun4 hnr4
  · rcases hw4 with ⟨_, _, _, _⟩ | ⟨_, hfetch4, _, hw5⟩
    have hf4 : prog.fetchMem s4.mem (c3Base + 16#64) = Arm64.decode cwords[4] :=
      hfetch_c3 s4.mem hload4 ⟨4, by decide⟩
    have hdec4 : Arm64.decode cwords[4] =
        some (.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0) := by decide
    rw [hpc4, hf4, hdec4] at hfetch4; cases hfetch4
    let ci4 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
    obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = prog.evalInst ci4 s4 := ⟨_, rfl⟩
    have hs5_mem : s5.mem = s4.mem := by
      rw [hs5_def]; simp [ci4, Arm64.Program.evalInst, execInstWithSvc, execMoveWide, State.advancePC,
        State.writeReg, State.writeReg64]
    have hs5_sp : s5.sp = s.sp := by
      rw [hs5_def]; simp only [ci4, Arm64.Program.evalInst, execInstWithSvc, execMoveWide, State.advancePC,
        State.writeReg, State.writeReg64, hs4_sp]
    have hs5_x30 : s5.readReg64 (.gpr 30#5) = s.readReg64 (.gpr 30#5) := by
      rw [hs5_def]; dsimp only [ci4, Arm64.Program.evalInst, execInstWithSvc, execMoveWide]
      change (s4.writeReg64 (.gpr 0#5) _).advancePC.readReg64 (.gpr 30#5) = _
      rw [readReg64_advancePC, writeReg64_readReg64_diff _ 0#5 30#5 _ (by decide)]
      exact hs4_x30
    have hs5_pc : s5.pc = c3Base + 20#64 := by
      rw [hs5_def]; dsimp only [ci4, Arm64.Program.evalInst, execInstWithSvc, execMoveWide]
      simp [State.advancePC, State.writeReg, State.writeReg64, hpc4]
      bv_omega
    have hf5 : prog.fetchMem s5.mem (c3Base + 20#64) = Arm64.decode cwords[5] := by
      rw [hs5_mem]; exact hfetch_c3 s4.mem hload4 ⟨5, by decide⟩
    have hdec5 : Arm64.decode cwords[5] = some (.ret (.gpr 30#5)) := by decide
    rw [← hs5_def, depthAfter_flat 1 (by decide) (by decide)] at hw5
    rcases hw5 with ⟨_, _, _, _⟩ | ⟨_, hfetch5, _, hwTail⟩
    rw [hs5_pc, hf5, hdec5] at hfetch5; cases hfetch5
    let ci5 : Arm64.Instr := .ret (.gpr 30#5)
    obtain ⟨fc3, hfc3_def⟩ : ∃ fc3, fc3 = prog.evalInst ci5 s5 := ⟨_, rfl⟩
    have hfc3_pc : fc3.pc = s.readReg64 (argReg 30) := by
      rw [hfc3_def]; exact hs5_x30
    have hfc3_sp : fc3.sp = s.sp := by
      rw [hfc3_def]; exact hs5_sp
    have hfc3_mem : fc3.mem = s4.mem := by
      rw [hfc3_def]; exact hs5_mem
    let evs3Full : List Event :=
      [mkEvent (.ldr .W32 .B8 false (.gpr 2#5) (.Offset (.gpr 0#5) 0#64)) s,
       mkEvent (.addSubImm .W32 .SUBS .xzr (.gpr 2#5) 2#12 false) s1,
       mkEvent (.condSelect .W64 .CSINC (.gpr 3#5) .xzr .xzr .NE) s2,
       mkEvent ci3 s3, mkEvent ci4 s4, mkEvent ci5 s5]
    have ha3_acc : (mkEvent ci3 s3).accesses = [{ write := true, address := s.readReg64 (argReg 1), bytes := 8 }] := by
      have hea3 : (evalAddrMode s3 (.Offset (.gpr 1#5) 0#64)).1 = s.readReg64 (argReg 1) := by
        rw [evalAddrMode]; exact (congrArg (· + 0#64) hs3_x1).trans (BitVec.add_zero _)
      simp [mkEvent, ci3, dataAccesses, hea3, MemWidth.bytes]
    rw [show depthAfter ci5 1 = 0 from rfl, ← hfc3_def] at hwTail
    refine ⟨fc3, evs3Full, _, ?_, hfc3_pc, hfc3_sp,
      (fun p => hfc3_mem ▸ hs4_perm p),
      (fun p hp => hfc3_mem ▸ hs4_lazy p hp),
      (fun p hp => hfc3_mem ▸ hs4_rx p hp),
      hwTail, rfl, ?_, ?_, ?_⟩
    · rw [hevs3_eq]; rfl
    · intro ev hev
      simp only [evs3Full, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, hs1_sp⟩
      · exact ⟨rfl, hs2_sp⟩
      · exact ⟨rfl, hs3_sp⟩
      · exact ⟨rfl, hs4_sp⟩
      · exact ⟨rfl, hs5_sp⟩
    · simp only [evs3Full, List.flatMap_cons, List.flatMap_nil, List.append_nil, ha3_acc]
      simp [mkEvent, dataAccesses, evalAddrMode, ci4, ci5]; rfl
    · simp only [evs3Full, List.flatMap_cons, List.flatMap_nil, List.append_nil, ha3_acc]
      simp [mkEvent, dataAccesses, evalAddrMode, ci4, ci5]

private def c2W0 : BitVec 32 := Lantern.Models.ARM64.lantern_has_compounding_withdrawal_credential.words0[0]
private def c2W1 : BitVec 32 := Lantern.Models.ARM64.lantern_has_compounding_withdrawal_credential.words0[1]
private def c2W2 : BitVec 32 := Lantern.Models.ARM64.lantern_has_compounding_withdrawal_credential.words0[2]
private def c2W4 : BitVec 32 := Lantern.Models.ARM64.lantern_has_compounding_withdrawal_credential.words0[4]
private def c2W5 : BitVec 32 := Lantern.Models.ARM64.lantern_has_compounding_withdrawal_credential.words0[5]

private theorem hdec_c2W0 : Arm64.decode c2W0 = some (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-16#64))) := by decide
private theorem hdec_c2W1 : Arm64.decode c2W1 = some (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) := by decide
private theorem hdec_c2W2 : Arm64.decode c2W2 = some (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 48#12 false) := by decide
private theorem hdec_c2W4 : Arm64.decode c2W4 = some (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 16#64)) := by decide
private theorem hdec_c2W5 : Arm64.decode c2W5 = some (.ret (.gpr 30#5)) := by decide

private abbrev c2LinkedArr (c2Base c3Base : BitVec 64) : Array (BitVec 32) :=
  #[Lantern.Models.ARM64.lantern_has_compounding_withdrawal_credential.words0[0],
    Lantern.Models.ARM64.lantern_has_compounding_withdrawal_credential.words0[1],
    Lantern.Models.ARM64.lantern_has_compounding_withdrawal_credential.words0[2],
    blWord (callImm (c2Base + 12#64) c3Base),
    Lantern.Models.ARM64.lantern_has_compounding_withdrawal_credential.words0[4],
    Lantern.Models.ARM64.lantern_has_compounding_withdrawal_credential.words0[5]]

set_option maxHeartbeats 600000 in
private theorem callee2_trace_info {c2Base c3Base : BitVec 64}
    {s fc2 : Arm64.State} {evs : List Event}
    (hreach : CallReach (c2Base + 12#64) c3Base)
    (hload2 : (Arm64.Program.ofWords c2Base
      (Lantern.Proofs.ARM64.lantern_has_compounding_withdrawal_credential.linkedWords c2Base c3Base)).CodeLoaded s.mem)
    (hload3 : (Arm64.Program.ofWords c3Base
      Lantern.Proofs.ARM64.lantern_is_compounding_withdrawal_credential.imageWords).CodeLoaded s.mem)
    (hpc : s.pc = c2Base)
    (hw : DWalk (Arm64.Program.ofWords c2Base
      (Lantern.Proofs.ARM64.lantern_has_compounding_withdrawal_credential.linkedWords c2Base c3Base))
      mkEvent 0 s fc2 evs) :
    (∀ p, fc2.mem.perm p = s.mem.perm p) ∧
    (∀ p, s.mem.isLazyFree p = false → fc2.mem.isLazyFree p = false) ∧
    evs.length = 12 ∧
    (∀ ev ∈ evs, ev.low = s.sp ∨ ev.low = s.sp - 16#64) ∧
    (∀ ev ∈ evs, ev.target = none ∨ ev.target = some c3Base) ∧
    (evs.filterMap (fun ev => ev.target)) = [c3Base] ∧
    (evs.flatMap Event.accesses).filter (fun da => da.write == false) =
      [{ write := false, address := s.readReg64 (argReg 0) + 48#64, bytes := 1 },
       { write := false, address := s.sp - 16#64, bytes := 8 },
       { write := false, address := s.sp - 8#64, bytes := 8 }] ∧
    (evs.flatMap Event.accesses).filter (fun da => da.write == true) =
      [{ write := true, address := s.sp - 16#64, bytes := 8 },
       { write := true, address := s.sp - 8#64, bytes := 8 },
       { write := true, address := s.readReg64 (argReg 1), bytes := 8 }] := by
  let prog := Arm64.Program.ofWords c2Base
    (Lantern.Proofs.ARM64.lantern_has_compounding_withdrawal_credential.linkedWords c2Base c3Base)
  have hfetch_c2 (mem : Arm64.Memory) (hld : prog.CodeLoaded mem) (k : Fin 6) :
      prog.fetchMem mem (c2Base + BitVec.ofNat 64 (4 * k.val)) = Arm64.decode (c2LinkedArr c2Base c3Base)[k.val] :=
    fetch_word_at c2Base (c2LinkedArr c2Base c3Base) mem hld k
  let ci0 : Arm64.Instr := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-16#64))
  let ci1 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false
  let ci2 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 48#12 false
  let ci3 : Arm64.Instr := .bl ((callImm (c2Base + 12#64) c3Base).signExtend 64 <<< 2)
  let ci4 : Arm64.Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 16#64)
  let ci5 : Arm64.Instr := .ret (.gpr 30#5)
  have hdec0 : Arm64.decode (c2LinkedArr c2Base c3Base)[0] = some ci0 := hdec_c2W0
  have hdec1 : Arm64.decode (c2LinkedArr c2Base c3Base)[1] = some ci1 := hdec_c2W1
  have hdec2 : Arm64.decode (c2LinkedArr c2Base c3Base)[2] = some ci2 := hdec_c2W2
  have hdec3 : Arm64.decode (c2LinkedArr c2Base c3Base)[3] = some ci3 := decode_blWord _
  have hdec4 : Arm64.decode (c2LinkedArr c2Base c3Base)[4] = some ci4 := hdec_c2W4
  have hdec5 : Arm64.decode (c2LinkedArr c2Base c3Base)[5] = some ci5 := hdec_c2W5
  -- Step 0: stp x29, x30, [sp, #-16]!
  have hf0 : prog.fetchMem s.mem c2Base = some ci0 := by
    have h0 : c2Base + BitVec.ofNat 64 (4 * (⟨0, by decide⟩ : Fin 6).val) = c2Base := by simp
    rw [← h0, hfetch_c2 s.mem hload2 ⟨0, by decide⟩]
    exact hdec0
  rcases hw with ⟨_, hfetch0, hisret0, _⟩ | ⟨_, hfetch0, _, hw1⟩
  · rw [hpc, hf0] at hfetch0; cases hfetch0; simp [ci0, isReturn] at hisret0
  · rw [hpc, hf0] at hfetch0; cases hfetch0
    obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = prog.evalInst ci0 s := ⟨_, rfl⟩
    have hstep1 : s1.status ≠ .Running ∨
        (s1.pc = c2Base + 4#64 ∧ s1.sp = s.sp - 16#64 ∧
         s1.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) ∧
         s1.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) ∧
         prog.CodeLoaded s1.mem ∧
         (Arm64.Program.ofWords c3Base
           Lantern.Proofs.ARM64.lantern_is_compounding_withdrawal_credential.imageWords).CodeLoaded s1.mem ∧
         (∀ p, s1.mem.perm p = s.mem.perm p) ∧
         (∀ p, s.mem.isLazyFree p = false → s1.mem.isLazyFree p = false)) := by
      rw [hs1_def]; dsimp only [ci0, Arm64.Program.evalInst, execInstWithSvc, execStp, MemWidth.bytes]
      have hneg16 : (-16#64 : BitVec 64) = 18446744073709551600#64 := rfl
      rw [hneg16]
      by_cases hsp : (!checkAddrSPAligned s (.PreIndex .sp 18446744073709551600#64)) = true
      · left; simp [hsp, State.setStatus]
      · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
        have hea : (evalAddrMode s (.PreIndex .sp 18446744073709551600#64)) = (s.sp - 16#64, some (.sp, s.sp - 16#64)) := by
          simp only [evalAddrMode, State.readReg64]
          have hadd : s.sp + (18446744073709551600#64 : BitVec 64) = s.sp - 16#64 := by bv_omega
          rw [hadd]
        simp only [hea]
        have hsub8 : s.sp - 16#64 + 8#64 = s.sp - 8#64 := by bv_omega
        rw [hsub8]
        by_cases hcw : (!(s.mem.canWrite (s.sp - 16#64) 8 && s.mem.canWrite (s.sp - 8#64) 8)) = true
        · left; simp [hcw, State.setStatus]
        · simp only [hcw, Bool.false_eq_true, ↓reduceIte]
          have hcw_and : (s.mem.canWrite (s.sp - 16#64) 8 && s.mem.canWrite (s.sp - 8#64) 8) = true := by
            cases hb : (s.mem.canWrite (s.sp - 16#64) 8 && s.mem.canWrite (s.sp - 8#64) 8)
            · exfalso; apply hcw; simp [hb]
            · rfl
          have hcw1T : s.mem.canWrite (s.sp - 16#64) 8 = true := by
            cases hc1 : s.mem.canWrite (s.sp - 16#64) 8
            · rw [hc1] at hcw_and; cases hcw_and
            · rfl
          have hcw2T : s.mem.canWrite (s.sp - 8#64) 8 = true := by
            cases hc2 : s.mem.canWrite (s.sp - 8#64) 8
            · rw [hc2, Bool.and_false] at hcw_and; cases hcw_and
            · rfl
          have hm1_eq : ((s.mem.writeSized .X64 (s.sp - 16#64) (s.readReg64 (.gpr 29#5))).writeSized .X64 (s.sp - 8#64) (s.readReg64 (.gpr 30#5))) =
              (s.mem.write64 (s.sp - 16#64) (s.readReg64 (argReg 29))).write64 (s.sp - 8#64) (s.readReg64 (argReg 30)) := rfl
          have hperm1 : ∀ p, (((s.mem.write64 (s.sp - 16#64) (s.readReg64 (argReg 29))).write64 (s.sp - 8#64) (s.readReg64 (argReg 30))).perm p) = s.mem.perm p := by
            intro p; rw [perm_write64, perm_write64]
          have hlazy1 : ∀ p, s.mem.isLazyFree p = false →
              (((s.mem.write64 (s.sp - 16#64) (s.readReg64 (argReg 29))).write64 (s.sp - 8#64) (s.readReg64 (argReg 30))).isLazyFree p) = false := by
            intro p hp; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hp)
          have hmem_rx : ∀ p, s.mem.perm p = some Perm.rx →
              ((s.mem.write64 (s.sp - 16#64) (s.readReg64 (argReg 29))).write64 (s.sp - 8#64) (s.readReg64 (argReg 30))).read8 p = s.mem.read8 p := by
            intro p hprx
            have hne2 : ∀ k < 8, p ≠ s.sp - 8#64 + BitVec.ofNat 64 k := by
              intro k hk heq
              have hc2 : s.mem.canWrite (s.sp - 8#64) 8 = true := hcw2T
              simp only [Arm64.Memory.canWrite] at hc2
              obtain ⟨q, hq1, _, hq3⟩ := allPerm_w_at 8 k hk hc2
              rw [← heq, hprx] at hq1; cases hq1; simp [Perm.rx] at hq3
            have hne1 : ∀ k < 8, p ≠ s.sp - 16#64 + BitVec.ofNat 64 k := by
              intro k hk heq
              have hc1 : s.mem.canWrite (s.sp - 16#64) 8 = true := hcw1T
              simp only [Arm64.Memory.canWrite] at hc1
              obtain ⟨q, hq1, _, hq3⟩ := allPerm_w_at 8 k hk hc1
              rw [← heq, hprx] at hq1; cases hq1; simp [Perm.rx] at hq3
            rw [read8_write64_ne_of_forall _ _ _ _ hne2, read8_write64_ne_of_forall _ _ _ _ hne1]
          right
          have hld2 := hload2; rw [Arm64.Program.CodeLoaded] at hld2
          have hld3 := hload3; rw [Arm64.Program.CodeLoaded] at hld3
          refine ⟨by simp [State.advancePC, State.writeReg64, State.setMem, hpc],
            by simp [State.advancePC, State.writeReg64, State.setMem],
            by simp [State.advancePC, State.writeReg64, State.setMem, State.readReg64],
            by simp [State.advancePC, State.writeReg64, State.setMem, State.readReg64],
            ?_, ?_, ?_, ?_⟩
          · refine codeLoaded_of_mem_eq hload2 (fun i hi => hmem_rx _ (hld2.2.2 i hi).2.1) ?_ ?_
            · intro p; simpa only [State.advancePC, State.writeReg64, State.writeReg, State.setMem, hm1_eq] using hperm1 p
            · intro p hp; simpa only [State.advancePC, State.writeReg64, State.writeReg, State.setMem, hm1_eq] using hlazy1 p hp
          · refine codeLoaded_of_mem_eq hload3 (fun i hi => hmem_rx _ (hld3.2.2 i hi).2.1) ?_ ?_
            · intro p; simpa only [State.advancePC, State.writeReg64, State.writeReg, State.setMem, hm1_eq] using hperm1 p
            · intro p hp; simpa only [State.advancePC, State.writeReg64, State.writeReg, State.setMem, hm1_eq] using hlazy1 p hp
          · intro p; simpa only [State.advancePC, State.writeReg64, State.writeReg, State.setMem, hm1_eq] using hperm1 p
          · intro p hp; simpa only [State.advancePC, State.writeReg64, State.writeReg, State.setMem, hm1_eq] using hlazy1 p hp
    rw [← hs1_def] at hw1
    rcases hstep1 with hnr1 | ⟨hs1_pc, hs1_sp, hs1_x0, hs1_x1, hs1_load2, hs1_load3, hs1_perm, hs1_lazy⟩
    · rcases hw1 with ⟨hrun1, _, _, _⟩ | ⟨hrun1, _, _, _⟩ <;> exact absurd hrun1 hnr1
    · -- Step 1: mov x29, sp
      rcases hw1 with ⟨_, hfetch1, hisret1, _⟩ | ⟨_, hfetch1, _, hw2⟩
      · have hf1 : prog.fetchMem s1.mem (c2Base + 4#64) = some ci1 := by
          rw [← hdec1]; exact hfetch_c2 s1.mem hs1_load2 ⟨1, by decide⟩
        rw [hs1_pc, hf1] at hfetch1; cases hfetch1; simp [ci1, isReturn] at hisret1
      · have hf1 : prog.fetchMem s1.mem (c2Base + 4#64) = some ci1 := by
          rw [← hdec1]; exact hfetch_c2 s1.mem hs1_load2 ⟨1, by decide⟩
        rw [hs1_pc, hf1] at hfetch1; cases hfetch1
        obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = prog.evalInst ci1 s1 := ⟨_, rfl⟩
        have hs2_pc : s2.pc = c2Base + 8#64 := by
          rw [hs2_def]; dsimp only [ci1, Arm64.Program.evalInst, execInstWithSvc, execAddSubImm]
          simp [State.readReg, State.readReg64, evalAddSub, addWithCarry64_false_res, State.writeReg,
            State.writeReg64, State.advancePC, hs1_pc]; bv_omega
        have hs2_mem : s2.mem = s1.mem := by rw [hs2_def]; rfl
        have hs2_sp : s2.sp = s1.sp := by rw [hs2_def]; rfl
        have hs2_x0 : s2.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) := by
          rw [hs2_def]; dsimp only [ci1, Arm64.Program.evalInst, execInstWithSvc, execAddSubImm]
          simp only [State.readReg, State.readReg64, evalAddSub, addWithCarry64_false_res, State.writeReg, State.advancePC]
          change (s1.writeReg64 (.gpr 29#5) s1.sp).readReg64 (.gpr 0#5) = _
          rw [writeReg64_readReg64_diff _ 29#5 0#5 _ (by decide)]; exact hs1_x0
        have hs2_x1 : s2.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) := by
          rw [hs2_def]; dsimp only [ci1, Arm64.Program.evalInst, execInstWithSvc, execAddSubImm]
          simp only [State.readReg, State.readReg64, evalAddSub, addWithCarry64_false_res, State.writeReg, State.advancePC]
          change (s1.writeReg64 (.gpr 29#5) s1.sp).readReg64 (.gpr 1#5) = _
          rw [writeReg64_readReg64_diff _ 29#5 1#5 _ (by decide)]; exact hs1_x1
        rw [← hs2_def] at hw2
        -- Step 2: add x0, x0, #48
        rcases hw2 with ⟨_, hfetch2, hisret2, _⟩ | ⟨_, hfetch2, _, hw3⟩
        · have hf2 : prog.fetchMem s2.mem (c2Base + 8#64) = some ci2 := by
            rw [hs2_mem, ← hdec2]; exact hfetch_c2 s1.mem hs1_load2 ⟨2, by decide⟩
          rw [hs2_pc, hf2] at hfetch2; cases hfetch2; simp [ci2, isReturn] at hisret2
        · have hf2 : prog.fetchMem s2.mem (c2Base + 8#64) = some ci2 := by
            rw [hs2_mem, ← hdec2]; exact hfetch_c2 s1.mem hs1_load2 ⟨2, by decide⟩
          rw [hs2_pc, hf2] at hfetch2; cases hfetch2
          obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = prog.evalInst ci2 s2 := ⟨_, rfl⟩
          have hs3_pc : s3.pc = c2Base + 12#64 := by
            rw [hs3_def]; dsimp only [ci2, Arm64.Program.evalInst, execInstWithSvc, execAddSubImm]
            simp [evalAddSub, addWithCarry64_false_res, State.advancePC, State.writeReg,
              State.writeReg64, hs2_pc]; bv_omega
          have hs3_mem : s3.mem = s1.mem := by rw [hs3_def]; exact hs2_mem
          have hs3_sp : s3.sp = s1.sp := by rw [hs3_def]; exact hs2_sp
          have hs3_x0 : s3.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) + 48#64 := by
            rw [hs3_def]; dsimp only [ci2, Arm64.Program.evalInst, execInstWithSvc, execAddSubImm]
            simp only [Bool.false_eq_true, ↓reduceIte, evalAddSub, addWithCarry64_false_res,
              show BitVec.zeroExtend 64 (48#12 : BitVec 12) = 48#64 from rfl]
            change ((s2.writeReg64 (.gpr 0#5) (s2.readReg64 (.gpr 0#5) + 48#64)).advancePC).readReg64 (.gpr 0#5) = _
            rw [readReg64_advancePC, writeReg64_readReg64_same _ 0#5 (by decide), hs2_x0]
          have hs3_x1 : s3.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) := by
            rw [hs3_def]; dsimp only [ci2, Arm64.Program.evalInst, execInstWithSvc, execAddSubImm]
            simp only [Bool.false_eq_true, ↓reduceIte, evalAddSub, addWithCarry64_false_res]
            change ((s2.writeReg64 (.gpr 0#5) _).advancePC).readReg64 (.gpr 1#5) = _
            rw [readReg64_advancePC, writeReg64_readReg64_diff _ 0#5 1#5 _ (by decide), hs2_x1]
          rw [← hs3_def] at hw3
          -- Step 3: bl c3Base
          rcases hw3 with ⟨_, hfetch3, hisret3, _⟩ | ⟨_, hfetch3, _, hw4⟩
          · have hf3 : prog.fetchMem s3.mem (c2Base + 12#64) = some ci3 := by
              rw [hs3_mem, ← hdec3]; exact hfetch_c2 s1.mem hs1_load2 ⟨3, by decide⟩
            rw [hs3_pc, hf3] at hfetch3; cases hfetch3; simp [ci3, isReturn] at hisret3
          · have hf3 : prog.fetchMem s3.mem (c2Base + 12#64) = some ci3 := by
              rw [hs3_mem, ← hdec3]; exact hfetch_c2 s1.mem hs1_load2 ⟨3, by decide⟩
            rw [hs3_pc, hf3] at hfetch3; cases hfetch3
            obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = prog.evalInst ci3 s3 := ⟨_, rfl⟩
            have hs4_pc : s4.pc = c3Base := by
              rw [hs4_def]; dsimp only [ci3, Arm64.Program.evalInst, execInstWithSvc]
              simp only [State.setPC, hs3_pc]; rw [hreach]; bv_omega
            have hs4_mem : s4.mem = s1.mem := by rw [hs4_def]; exact hs3_mem
            have hs4_sp : s4.sp = s1.sp := by rw [hs4_def]; exact hs3_sp
            have hs4_x0 : s4.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) + 48#64 := by
              rw [hs4_def]; dsimp only [ci3, Arm64.Program.evalInst, execInstWithSvc]
              rw [readReg64_setPC, writeReg64_readReg64_diff _ 30#5 0#5 _ (by decide)]
              exact hs3_x0
            have hs4_x1 : s4.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) := by
              rw [hs4_def]; dsimp only [ci3, Arm64.Program.evalInst, execInstWithSvc]
              rw [readReg64_setPC, writeReg64_readReg64_diff _ 30#5 1#5 _ (by decide)]
              exact hs3_x1
            have hs4_x30 : s4.readReg64 (.gpr 30#5) = c2Base + 16#64 := by
              rw [hs4_def]; dsimp only [ci3, Arm64.Program.evalInst, execInstWithSvc]
              rw [readReg64_setPC, writeReg64_readReg64_same _ 30#5 (by decide)]
              simp [hs3_pc]; bv_omega
            rw [← hs4_def,
              depthAfter_flat 0 (by decide) (by decide),
              depthAfter_flat 0 (by decide) (by decide),
              depthAfter_flat 0 (by decide) (by decide),
              depthAfter_call 0 (by simp [ci3, isCall])] at hw4
            obtain ⟨fc3, evs3, evsTail, hevsTail_eq, hfc3_pc, hfc3_sp, hfc3_perm, hfc3_lazy,
                hfc3_rx, hwTail, hlen3, hinfo3, hreads3, hwrites3⟩ :=
              callee3_split_at_ret (hs4_mem ▸ hs1_load3) hs4_pc hw4
            have hfc3_pc' : fc3.pc = c2Base + 16#64 := hfc3_pc.trans hs4_x30
            have hfc3_sp' : fc3.sp = s.sp - 16#64 := hfc3_sp.trans (hs4_sp.trans hs1_sp)
            have hfc3_load2 : prog.CodeLoaded fc3.mem := by
              refine codeLoaded_of_mem_eq hs1_load2 (fun i hi => ?_) ?_ ?_
              · have hld2 := hs1_load2; rw [Arm64.Program.CodeLoaded] at hld2
                have hrx1 : s4.mem.perm (prog.base + BitVec.ofNat 64 i) = some Perm.rx := by
                  rw [hs4_mem]; exact (hld2.2.2 i hi).2.1
                exact (hfc3_rx _ hrx1).trans (by rw [hs4_mem])
              · intro p; rw [hfc3_perm, hs4_mem]
              · intro p hp; exact hfc3_lazy p (by rw [hs4_mem]; exact hp)
            -- Step 4: ldp x29, x30, [sp], #16
            rcases hwTail with ⟨_, hfetch4, hisret4, _⟩ | ⟨_, hfetch4, _, hw5⟩
            · have hf4 : prog.fetchMem fc3.mem (c2Base + 16#64) = some ci4 := by
                rw [← hdec4]; exact hfetch_c2 fc3.mem hfc3_load2 ⟨4, by decide⟩
              rw [hfc3_pc', hf4] at hfetch4; cases hfetch4; simp [ci4, isReturn] at hisret4
            · have hf4 : prog.fetchMem fc3.mem (c2Base + 16#64) = some ci4 := by
                rw [← hdec4]; exact hfetch_c2 fc3.mem hfc3_load2 ⟨4, by decide⟩
              rw [hfc3_pc', hf4] at hfetch4; cases hfetch4
              obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = prog.evalInst ci4 fc3 := ⟨_, rfl⟩
              have hstep5 : s5.status ≠ .Running ∨
                  (s5.pc = c2Base + 20#64 ∧ s5.sp = s.sp ∧ s5.mem = fc3.mem) := by
                rw [hs5_def]; dsimp only [ci4, Arm64.Program.evalInst, execInstWithSvc, execLdp, MemWidth.bytes]
                by_cases hsp : (!checkAddrSPAligned fc3 (.PostIndex .sp 16#64)) = true
                · left; simp [hsp, State.setStatus]
                · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
                  have hea : evalAddrMode fc3 (.PostIndex .sp 16#64) = (s.sp - 16#64, some (.sp, s.sp)) := by
                    simp [evalAddrMode, State.readReg64, hfc3_sp']; bv_omega
                  simp only [hea]
                  by_cases hcr1 : fc3.mem.canRead (s.sp - 16#64) 8 = false
                  · left; simp [hcr1, State.setStatus]
                  · simp only [hcr1]
                    by_cases hcr2 : fc3.mem.canRead (s.sp - 16#64 + 8#64) 8 = false
                    · left; simp [hcr2, State.setStatus]
                    · simp only [hcr2]
                      right
                      refine ⟨by simp [State.advancePC, State.writeReg64, State.writeReg, hfc3_pc']; bv_omega,
                        by simp [State.advancePC, State.writeReg64, State.writeReg],
                        rfl⟩
              rw [← hs5_def] at hw5
              rcases hstep5 with hnr5 | ⟨hs5_pc, hs5_sp, hs5_mem⟩
              · rcases hw5 with ⟨hrun5, _, _, _⟩ | ⟨hrun5, _, _, _⟩ <;> exact absurd hrun5 hnr5
              · -- Step 5: ret
                rcases hw5 with ⟨_, hfetch5, _, _⟩ | ⟨_, hfetch5, hinner5, _⟩
                · have hf5 : prog.fetchMem s5.mem (c2Base + 20#64) = some ci5 := by
                    rw [hs5_mem, ← hdec5]; exact hfetch_c2 fc3.mem hfc3_load2 ⟨5, by decide⟩
                  rw [hs5_pc, hf5] at hfetch5; cases hfetch5

                  have hsub8 : s.sp - 16#64 + 8#64 = s.sp - 8#64 := by bv_omega
                  have ha0_acc : (mkEvent ci0 s).accesses =
                      [{ write := true, address := s.sp - 16#64, bytes := 8 },
                       { write := true, address := s.sp - 8#64, bytes := 8 }] := by
                    simp [mkEvent, ci0, dataAccesses, evalAddrMode, State.readReg64, MemWidth.bytes]
                    constructor <;> bv_omega
                  have ha0_low : (mkEvent ci0 s).low = s.sp := rfl
                  have ha0_tgt : (mkEvent ci0 s).target = none := rfl
                  have ha1 : mkEvent ci1 s1 = { pc := s1.pc, low := s1.sp, accesses := [], target := none } := rfl
                  have ha2 : mkEvent ci2 s2 = { pc := s2.pc, low := s2.sp, accesses := [], target := none } := rfl
                  have ha3_acc : (mkEvent ci3 s3).accesses = [] := rfl
                  have ha3_low : (mkEvent ci3 s3).low = s3.sp := rfl
                  have ha3_tgt : (mkEvent ci3 s3).target = some c3Base := by
                    simp only [mkEvent, ci3]
                    have ht : s3.pc + ((callImm (c2Base + 12#64) c3Base).signExtend 64 <<< 2) = c3Base := by
                      rw [hs3_pc, hreach]; bv_omega
                    rw [ht]
                  have ha4_acc : (mkEvent ci4 fc3).accesses =
                      [{ write := false, address := s.sp - 16#64, bytes := 8 },
                       { write := false, address := s.sp - 8#64, bytes := 8 }] := by
                    simp [mkEvent, ci4, dataAccesses, evalAddrMode, State.readReg64, MemWidth.bytes, hfc3_sp', hsub8]
                  have ha4_low : (mkEvent ci4 fc3).low = fc3.sp := rfl
                  have ha4_tgt : (mkEvent ci4 fc3).target = none := rfl
                  have ha5 : mkEvent ci5 s5 = { pc := s5.pc, low := s5.sp, accesses := [], target := none } := rfl
                  have hperm_fc3 : ∀ p, (prog.evalInst ci5 s5).mem.perm p = s.mem.perm p := by
                    intro p
                    change s5.mem.perm p = s.mem.perm p
                    rw [hs5_mem, hfc3_perm, hs4_mem, hs1_perm]
                  have hlazy_fc3 : ∀ p, s.mem.isLazyFree p = false → (prog.evalInst ci5 s5).mem.isLazyFree p = false := by
                    intro p hp
                    change s5.mem.isLazyFree p = false
                    rw [hs5_mem]; exact hfc3_lazy p (hs4_mem ▸ hs1_lazy p hp)
                  have hfm3 : evs3.filterMap (fun ev => ev.target) = [] :=
                    filterMap_target_nil evs3 (fun ev => ev.target) (fun ev hev => (hinfo3 ev hev).1)
                  refine ⟨hperm_fc3, hlazy_fc3, ?_, ?_, ?_, ?_, ?_, ?_⟩
                  · simp [hevsTail_eq, hlen3]
                  · intro ev hev
                    rw [hevsTail_eq] at hev
                    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hev
                    rcases hev with rfl | rfl | rfl | rfl | hev3 | rfl | rfl
                    · left; exact ha0_low
                    · right; rw [ha1, hs1_sp]
                    · right; rw [ha2, hs2_sp, hs1_sp]
                    · right; rw [ha3_low, hs3_sp, hs1_sp]
                    · right; rw [(hinfo3 ev hev3).2, hs4_sp, hs1_sp]
                    · right; rw [ha4_low, hfc3_sp']
                    · left; rw [ha5, hs5_sp]
                  · intro ev hev
                    rw [hevsTail_eq] at hev
                    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hev
                    rcases hev with rfl | rfl | rfl | rfl | hev3 | rfl | rfl
                    · left; exact ha0_tgt
                    · left; rw [ha1]
                    · left; rw [ha2]
                    · right; exact ha3_tgt
                    · left; exact (hinfo3 ev hev3).1
                    · left; exact ha4_tgt
                    · left; rw [ha5]
                  · rw [hevsTail_eq]
                    simp [List.filterMap_append, ha0_tgt, ha1, ha2, ha3_tgt, ha4_tgt, ha5, hfm3]
                  · have hreads3' : (evs3.flatMap Event.accesses).filter (fun da => da.write == false) =
                        [{ write := false, address := s.readReg64 (argReg 0) + 48#64, bytes := 1 }] := by
                      have h0 : s4.readReg64 (argReg 0) = s.readReg64 (argReg 0) + 48#64 := hs4_x0
                      rw [h0] at hreads3; exact hreads3
                    rw [hevsTail_eq]
                    simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_nil,
                      List.filter_cons, List.filter_append, List.filter_nil,
                      ha0_acc, ha1, ha2, ha3_acc, ha4_acc, ha5, hreads3']
                    rfl
                  · have hwrites3' : (evs3.flatMap Event.accesses).filter (fun da => da.write == true) =
                        [{ write := true, address := s.readReg64 (argReg 1), bytes := 8 }] := by
                      have h1 : s4.readReg64 (argReg 1) = s.readReg64 (argReg 1) := hs4_x1
                      rw [h1] at hwrites3; exact hwrites3
                    rw [hevsTail_eq]
                    simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_nil,
                      List.filter_cons, List.filter_append, List.filter_nil,
                      ha0_acc, ha1, ha2, ha3_acc, ha4_acc, ha5, hwrites3']
                    rfl
                · have hf5 : prog.fetchMem s5.mem (c2Base + 20#64) = some ci5 := by
                    rw [hs5_mem, ← hdec5]; exact hfetch_c2 fc3.mem hfc3_load2 ⟨5, by decide⟩
                  rw [hs5_pc, hf5] at hfetch5; cases hfetch5
                  exact absurd ⟨by simp [ci5, isReturn], rfl⟩ hinner5
private def callerLinkedArr (base c1Base c2Base : BitVec 64) : Array (BitVec 32) :=
  #[words0[0], words0[1], words0[2], words0[3],
    blWord (callImm (base + 16#64) c1Base),
    words0[5], words0[6], words0[7],
    blWord (callImm (base + 32#64) c2Base),
    words0[9], words0[10], words0[11], words0[12], words0[13], words0[14], words0[15]]

private theorem bv64_add_add (x a b c : BitVec 64) (h : a + b = c) :
    x + a + b = x + c := by
  rw [BitVec.add_assoc, h]

private theorem bv64_sub48_add48 (x : BitVec 64) : x - 48#64 + 48#64 = x := by bv_omega

private theorem bv64_sub_eq_sub64_add (x : BitVec 64) (a c : Nat) (h : a + c = 64) :
    x - BitVec.ofNat 64 a = x - 64#64 + BitVec.ofNat 64 c := by
  have hc64 : BitVec.ofNat 64 a + BitVec.ofNat 64 c = 64#64 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : c < 2 ^ 64), h]
  rw [← hc64]; bv_omega

private theorem bv64_sub48_toNat (sp : BitVec 64) (h64 : 64 ≤ sp.toNat) :
    (sp - 48#64).toNat = sp.toNat - 48 := by
  have hlt := sp.isLt; bv_omega

private theorem bv64_sub64_add_off_toNat (sp : BitVec 64) (h64 : 64 ≤ sp.toNat) (off : Nat) (hoff : off < 64) :
    (sp - 64#64 + BitVec.ofNat 64 off).toNat = sp.toNat - 64 + off := by
  have hlt := sp.isLt; bv_omega

private theorem bv64_sub_add_j (x : BitVec 64) (a b c j : Nat) (h : b + c = a) :
    x - BitVec.ofNat 64 b + BitVec.ofNat 64 j = x - BitVec.ofNat 64 a + BitVec.ofNat 64 (c + j) := by
  have h1 : BitVec.ofNat 64 (c + j) = BitVec.ofNat 64 c + BitVec.ofNat 64 j := by bv_omega
  have h2 : x - BitVec.ofNat 64 a + BitVec.ofNat 64 c = x - BitVec.ofNat 64 b := by
    subst h; simp [BitVec.ofNat_add]; bv_omega
  rw [h1, ← BitVec.add_assoc, h2]

private theorem bv64_sub48_add (x : BitVec 64) (n m : Nat) (h : n + m = 48) :
    x - 48#64 + BitVec.ofNat 64 n = x - BitVec.ofNat 64 m := by
  have h48 : BitVec.ofNat 64 n + BitVec.ofNat 64 m = 48#64 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : m < 2 ^ 64), h]
  rw [← h48]; bv_omega

private theorem fits_lt_2_64 {a n : Nat} (hn : 0 < n) (hf : Fits a n) : a < 2 ^ 64 := by
  unfold Fits at hf; omega

private theorem sub48_disj_sub16 (sp : BitVec 64) (h64 : 64 ≤ sp.toNat) (off j : Nat)
    (hoff : off + j < 32) :
    ¬Within (sp.toNat - 16) 8 (sp - 48#64 + BitVec.ofNat 64 (off + j)) := by
  have hlt := sp.isLt
  have htn : (sp - 48#64 + BitVec.ofNat 64 (off + j)).toNat = sp.toNat - 48 + (off + j) := by bv_omega
  unfold Within; rw [htn]; omega

private theorem tmpOut_apart_lt (sp v : Nat) (h64 : 64 ≤ sp) (hv_lt : v < sp - 16 + 8)
    (hlt : sp - 16 < v) : sp - 64 ≤ v ∧ v < sp := by omega

private theorem tmpOut_in_stack (sp p : Nat) (h64 : 64 ≤ sp)
    (hp : sp - 16 ≤ p ∧ p < sp - 16 + 8) : sp - 64 ≤ p ∧ p < sp := by omega

private theorem tmpOut_sub48_align (x : BitVec 64) (h64 : 64 ≤ x.toNat) (h16 : x.toNat % 16 = 0) :
    (x - 48#64).toNat % 16 = 0 := by
  have hlt := x.isLt
  have hsub : (x - 48#64).toNat = x.toNat - 48 := by bv_omega
  rw [hsub]; omega

private theorem tmpOut_props (x : BitVec 64) (h64 : 64 ≤ x.toNat) (h16 : x.toNat % 16 = 0) :
    (x - 16#64).toNat = x.toNat - 16 ∧
    addr (x.toNat - 16) = x - 16#64 ∧
    Fits (x.toNat - 16) 8 ∧
    (x.toNat - 16) % 8 = 0 := by
  have hlt := x.isLt
  have hsub : (x - 16#64).toNat = x.toNat - 16 := by bv_omega
  refine ⟨hsub, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [addr, BitVec.toNat_ofNat, hsub, Nat.mod_eq_of_lt (by omega)]
  · unfold Fits; omega
  · omega

private theorem dwalk_eth1_to_exec {P : Arm64.Program}
    {d : Nat} {s t : Arm64.State} {evs : List Event}
    (hw : DWalk P Lantern.Proofs.ARM64.lantern_has_eth1_withdrawal_credential.mkEvent d s t evs)
    (hnocall : ∀ ev ∈ evs, ev.target = none) :
    DWalk P mkEvent d s t evs := by
  induction hw with
  | @last s0 inst hrun hfetch hret hrun' =>
    have hnc : isCall inst = false := by cases inst <;> simp_all [isReturn, isCall]
    have hme : Lantern.Proofs.ARM64.lantern_has_eth1_withdrawal_credential.mkEvent inst s0 = mkEvent inst s0 := by
      cases inst <;> simp [isCall] at hnc <;> rfl
    rw [hme]
    exact .last hrun hfetch hret hrun'
  | @step d s0 _ inst evsRest hrun hfetch hinner _ ih =>
    have htgt : (Lantern.Proofs.ARM64.lantern_has_eth1_withdrawal_credential.mkEvent inst s0).target = none :=
      hnocall _ (List.mem_cons_self ..)
    have hnc : isCall inst = false := by
      cases hc : isCall inst
      · rfl
      · simp [Lantern.Proofs.ARM64.lantern_has_eth1_withdrawal_credential.mkEvent, hc] at htgt
    have hme : Lantern.Proofs.ARM64.lantern_has_eth1_withdrawal_credential.mkEvent inst s0 = mkEvent inst s0 := by
      cases inst <;> simp [isCall] at hnc <;> rfl
    rw [hme]
    exact .step hrun hfetch hinner (ih fun ev hev => hnocall ev (List.mem_cons_of_mem _ hev))

private theorem bv64_sub48_sub16 (sp : BitVec 64) : sp - 48#64 - 16#64 = sp - 64#64 := by bv_omega
private theorem bv64_sub48_sub8 (sp : BitVec 64) : sp - 48#64 - 8#64 = sp - 56#64 := by bv_omega
private theorem callerLinkedArr_size (base c1Base c2Base : BitVec 64) :
    (callerLinkedArr base c1Base c2Base).size = 16 := rfl

private theorem caller_fetchAt {e : Contract.Env} {c1Base c2Base : BitVec 64}
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords e.base c1Base c2Base))
    (k : Fin 16) (mem : Arm64.Memory)
    (hloadM : (Arm64.Program.ofWords e.base (linkedWords e.base c1Base c2Base)).CodeLoaded mem) :
    e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * k.val)) =
      Arm64.decode (callerLinkedArr e.base c1Base c2Base)[k.val]! := by
  have hwords : linkedWords e.base c1Base c2Base = (callerLinkedArr e.base c1Base c2Base).toList := rfl
  have hlt : k.val < (callerLinkedArr e.base c1Base c2Base).size := by
    rw [callerLinkedArr_size]; exact k.isLt
  rw [hProg, getElem!_pos (c := callerLinkedArr e.base c1Base c2Base) k.val hlt]
  exact fetch_word_at e.base (callerLinkedArr e.base c1Base c2Base) mem (hwords ▸ hloadM) ⟨k.val, hlt⟩

set_option maxHeartbeats 600000 in
private theorem caller_prefix (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hFix : fixEnv e)
    (hadm : Admissible (argsList a) 64 (spec.readable m a) (spec.writable m a) e m)
    (hEnt : spec.entry m a) :
    ∃ (s6 s7 fc1 : Arm64.State) (evsPre : List Event),
      s6.status = .Running ∧
      s6.pc = e.base + 24#64 ∧
      s6.sp = e.state.sp - 48#64 ∧
      s6.mem = fc1.mem ∧
      s7 = (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
              s6.setPC (e.base + 44#64)
            else s6.setPC (e.base + 28#64)) ∧
      s6.readReg64 (.gpr 9#5) =
        (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then 1#64 else 0#64) ∧
      (∀ k, 18 ≤ k → k ≤ 28 → s6.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      (∀ p, fc1.mem.perm p = e.state.mem.perm p) ∧
      (∀ p, e.state.mem.isLazyFree p = false → fc1.mem.isLazyFree p = false) ∧
      (∀ p, ¬stack e p → fc1.mem.read8 p = m p) ∧
      e.prog.CodeLoaded fc1.mem ∧
      fc1.mem.read64 (e.state.sp - 48#64) = e.state.readReg64 (argReg 29) ∧
      fc1.mem.read64 (e.state.sp - 40#64) = e.state.readReg64 (argReg 30) ∧
      fc1.mem.read64 (e.state.sp - 32#64) = addr a.validator ∧
      fc1.mem.read64 (e.state.sp - 24#64) = addr a.out ∧
      (e.state.sp - 48#64 &&& 15#64 == 0#64) = true ∧
      (∀ f evsTail, DWalk e.prog e.mkEvent 0 s7 f evsTail →
        DWalk e.prog e.mkEvent 0 e.state f (evsPre ++ evsTail)) ∧
      evsPre.length = 13 ∧
      (evsPre.flatMap Event.accesses).filter (fun da => da.write == false) =
        [{ write := false, address := addr (a.validator + 48), bytes := 1 },
         { write := false, address := e.state.sp - 16#64, bytes := 8 }] ∧
      (evsPre.flatMap Event.accesses).filter (fun da => da.write == true) =
        [{ write := true, address := e.state.sp - 48#64, bytes := 8 },
         { write := true, address := e.state.sp - 40#64, bytes := 8 },
         { write := true, address := e.state.sp - 32#64, bytes := 8 },
         { write := true, address := e.state.sp - 24#64, bytes := 8 },
         { write := true, address := e.state.sp - 16#64, bytes := 8 }] ∧
      evsPre.filterMap (fun ev => ev.target.map e.calleeName) =
        ["lantern_has_eth1_withdrawal_credential"] ∧
      (∀ ev ∈ evsPre, (e.state.sp - ev.low).toNat ≤ 64) := by
  rcases hFix with ⟨hText, hEntry, hMkEv, c1Base, c2Base, c3Base, hProg, hReach1, hReach2, hReach3,
    hC1Name, hC2Name, hC3Name, hC1Load0, hC2Load0, hC3Load0,
    hC1ApartStack, hC2ApartStack, hC3ApartStack⟩
  let hfetchAt := caller_fetchAt hProg
  have hsp64 : 64 ≤ e.state.sp.toNat := by simpa [hadm.stackBytes] using hadm.stackRoom
  have hspAligned : checkRegSPAligned e.state .sp = true := by
    unfold checkRegSPAligned
    apply beq_iff_eq.mpr
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hadm.spAligned]; rfl
  have hstackIn : ∀ j < 64, stack e (e.state.sp - 64#64 + BitVec.ofNat 64 j) := by
    intro j hj
    unfold stack
    rw [hadm.stackBytes]
    have htoNat : (e.state.sp - 64#64 + BitVec.ofNat 64 j).toNat = e.state.sp.toNat - 64 + j := by
      bv_omega
    rw [htoNat]; omega
  let s0 := e.state
  have hpc0 : s0.pc = e.base := by simpa [hEntry] using hadm.pc
  have hx0_0 : s0.readReg64 (argReg 0) = addr a.validator := by
    simpa [argsList] using hadm.argRegs 0 (by simp [argsList])
  have hx1_0 : s0.readReg64 (argReg 1) = addr a.out := by
    simpa [argsList] using hadm.argRegs 1 (by simp [argsList])
  -- Step 0: stp x29, x30, [sp, #-48]!
  have hf0 : e.prog.fetchMem s0.mem s0.pc = some i0 := by
    rw [hpc0]; simpa [callerLinkedArr, dec0] using hfetchAt ⟨0, by omega⟩ s0.mem (hProg ▸ hadm.loaded)
  have hcw0_a : s0.mem.canWrite (s0.sp - 48#64) 8 = true :=
    canWrite8_of_canWrite1 s0.mem (s0.sp - 48#64) fun j hj => by
      have ha : s0.sp - 48#64 + BitVec.ofNat 64 j = s0.sp - 64#64 + BitVec.ofNat 64 (16 + j) := bv64_sub_add_j s0.sp 64 48 16 j rfl
      rw [ha]; exact (hadm.stackPerm _ (hstackIn (16 + j) (by omega))).2
  have hcw0_b : s0.mem.canWrite (s0.sp - 40#64) 8 = true :=
    canWrite8_of_canWrite1 s0.mem (s0.sp - 40#64) fun j hj => by
      have ha : s0.sp - 40#64 + BitVec.ofNat 64 j = s0.sp - 64#64 + BitVec.ofNat 64 (24 + j) := bv64_sub_add_j s0.sp 64 40 24 j rfl
      rw [ha]; exact (hadm.stackPerm _ (hstackIn (24 + j) (by omega))).2
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = e.prog.evalInst i0 s0 := ⟨_, rfl⟩
  have hsub48_8 : s0.sp - 48#64 + 8#64 = s0.sp - 40#64 := by bv_omega
  have hs1_eq : s1 = (((s0.setMem ((s0.mem.write64 (s0.sp - 48#64) (s0.readReg64 (argReg 29))).write64
      (s0.sp - 40#64) (s0.readReg64 (argReg 30)))).writeReg64 .sp (s0.sp - 48#64)).advancePC) := by
    rw [hs1_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i0, execStp]
    have hspA : checkAddrSPAligned s0 (.PreIndex .sp (-48#64)) = true := hspAligned
    have hea : evalAddrMode s0 (.PreIndex .sp (-48#64)) = (s0.sp - 48#64, some (.sp, s0.sp - 48#64)) := by
      simp only [evalAddrMode, State.readReg64, s0]
      have hadd : e.state.sp + (-48#64 : BitVec 64) = e.state.sp - 48#64 := by bv_omega
      rw [hadd]
    simp only [hspA, hea, Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes,
      hsub48_8, hcw0_a, hcw0_b, Arm64.Memory.writeSized, argReg]
    rfl
  have hs1_run : s1.status = .Running := by
    rw [hs1_eq]; simpa [State.advancePC, State.writeReg64, State.writeReg, State.setMem] using hadm.running
  have hs1_pc : s1.pc = e.base + 4#64 := by
    rw [hs1_eq]; simp [State.advancePC, State.writeReg64, State.setMem, hpc0]
  have hs1_sp : s1.sp = s0.sp - 48#64 := by
    rw [hs1_eq]; simp [State.advancePC, State.writeReg64, State.setMem]
  have hs1_mem_eq : s1.mem = (s0.mem.write64 (s0.sp - 48#64) (s0.readReg64 (argReg 29))).write64
      (s0.sp - 40#64) (s0.readReg64 (argReg 30)) := by rw [hs1_eq]; rfl
  have hs1_perm : ∀ p, s1.mem.perm p = s0.mem.perm p := by
    intro p; rw [hs1_mem_eq, perm_write64, perm_write64]
  have hs1_lazy : ∀ p, s0.mem.isLazyFree p = false → s1.mem.isLazyFree p = false := by
    intro p hp; rw [hs1_mem_eq]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hp)
  have hs1_mem_outside : ∀ p, ¬stack e p → s1.mem.read8 p = s0.mem.read8 p := by
    intro p hp
    have hne1 : ∀ k < 8, p ≠ s0.sp - 48#64 + BitVec.ofNat 64 k := by
      intro k hk heq; exact hp (by
        have ha : s0.sp - 48#64 + BitVec.ofNat 64 k = s0.sp - 64#64 + BitVec.ofNat 64 (16 + k) := bv64_sub_add_j s0.sp 64 48 16 k rfl
        rw [heq, ha]; exact hstackIn (16 + k) (by omega))
    have hne2 : ∀ k < 8, p ≠ s0.sp - 40#64 + BitVec.ofNat 64 k := by
      intro k hk heq; exact hp (by
        have ha : s0.sp - 40#64 + BitVec.ofNat 64 k = s0.sp - 64#64 + BitVec.ofNat 64 (24 + k) := bv64_sub_add_j s0.sp 64 40 24 k rfl
        rw [heq, ha]; exact hstackIn (24 + k) (by omega))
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
    rw [hs1_pc]; simpa [callerLinkedArr, dec1] using hfetchAt ⟨1, by omega⟩ s1.mem (hProg ▸ hs1_load)
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  have hs2_eq : s2 = (s1.writeReg64 (.gpr 29#5) s1.sp).advancePC := by
    rw [hs2_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i1, execAddSubImm]
    simp [State.readReg, State.readReg64, evalAddSub, addWithCarry64_false_res, State.writeReg]
  have hs2_run : s2.status = .Running := by rw [hs2_eq]; exact hs1_run
  have hs2_pc : s2.pc = e.base + 8#64 := by
    rw [hs2_eq]; simp [State.advancePC, State.writeReg64, hs1_pc]; bv_omega
  have hs2_sp : s2.sp = s0.sp - 48#64 := by
    rw [hs2_eq]; simp [State.advancePC, State.writeReg64, hs1_sp]
  have hs2_mem : s2.mem = s1.mem := by rw [hs2_eq]; rfl
  -- Step 2: stp x0, x1, [sp, #16]
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    rw [hs2_pc]; simpa [callerLinkedArr, dec2] using hfetchAt ⟨2, by omega⟩ s2.mem (hProg ▸ (hs2_mem ▸ hs1_load))
  have hs2_sp_aligned : checkAddrSPAligned s2 (.Offset .sp 16#64) = true := by
    unfold checkAddrSPAligned AddrMode.baseReg
    change s2.spAligned = true
    unfold Arm64.State.spAligned
    rw [hs2_sp]
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    have h16 : s0.sp.toNat % 16 = 0 := hadm.spAligned
    have hs0_64 : 64 ≤ s0.sp.toNat := hsp64
    have htoNat : (s0.sp - 48#64).toNat = s0.sp.toNat - 48 := by bv_omega
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, htoNat]; change (s0.sp.toNat - 48) % 16 = 0; omega
  have hcw2_a : s2.mem.canWrite (s0.sp - 32#64) 8 = true := by
    rw [hs2_mem, canWrite_of_perm_eq hs1_perm]
    exact canWrite8_of_canWrite1 s0.mem (s0.sp - 32#64) fun j hj => by
      have ha : s0.sp - 32#64 + BitVec.ofNat 64 j = s0.sp - 64#64 + BitVec.ofNat 64 (32 + j) := bv64_sub_add_j s0.sp 64 32 32 j rfl
      rw [ha]; exact (hadm.stackPerm _ (hstackIn (32 + j) (by omega))).2
  have hcw2_b : s2.mem.canWrite (s0.sp - 24#64) 8 = true := by
    rw [hs2_mem, canWrite_of_perm_eq hs1_perm]
    exact canWrite8_of_canWrite1 s0.mem (s0.sp - 24#64) fun j hj => by
      have ha : s0.sp - 24#64 + BitVec.ofNat 64 j = s0.sp - 64#64 + BitVec.ofNat 64 (40 + j) := bv64_sub_add_j s0.sp 64 24 40 j rfl
      rw [ha]; exact (hadm.stackPerm _ (hstackIn (40 + j) (by omega))).2
  have hs2_x0 : s2.readReg64 (argReg 0) = addr a.validator := by
    rw [hs2_eq, readReg64_advancePC]
    change (s1.writeReg64 (.gpr 29#5) s1.sp).readReg64 (.gpr 0#5) = _
    rw [writeReg64_readReg64_diff _ 29#5 0#5 _ (by decide), hs1_eq, readReg64_advancePC]
    simpa [State.setMem, State.writeReg64, State.writeReg, State.readReg64, argReg] using hx0_0
  have hs2_x1 : s2.readReg64 (argReg 1) = addr a.out := by
    rw [hs2_eq, readReg64_advancePC]
    change (s1.writeReg64 (.gpr 29#5) s1.sp).readReg64 (.gpr 1#5) = _
    rw [writeReg64_readReg64_diff _ 29#5 1#5 _ (by decide), hs1_eq, readReg64_advancePC]
    simpa [State.setMem, State.writeReg64, State.writeReg, State.readReg64, argReg] using hx1_0
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
  have hsub32_8 : s0.sp - 48#64 + 16#64 = s0.sp - 32#64 := by bv_omega
  have hsub32_16 : s0.sp - 32#64 + 8#64 = s0.sp - 24#64 := by bv_omega
  have hs3_eq : s3 = (s2.setMem ((s2.mem.write64 (s0.sp - 32#64) (addr a.validator)).write64
      (s0.sp - 24#64) (addr a.out))).advancePC := by
    rw [hs3_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i2, execStp]
    have hea : evalAddrMode s2 (.Offset .sp 16#64) = (s0.sp - 32#64, none) := by
      simp only [evalAddrMode, State.readReg64, hs2_sp, hsub32_8]
    have hx0' : s2.readReg64 (.gpr 0#5) = addr a.validator := hs2_x0
    have hx1' : s2.readReg64 (.gpr 1#5) = addr a.out := hs2_x1
    simp only [hs2_sp_aligned, hea, Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes,
      hsub32_16, hx0', hx1', hcw2_a, hcw2_b, Arm64.Memory.writeSized]
    rfl
  have hs3_run : s3.status = .Running := by rw [hs3_eq]; exact hs2_run
  have hs3_pc : s3.pc = e.base + 12#64 := by
    rw [hs3_eq]; simp [State.advancePC, State.setMem, hs2_pc]; bv_omega
  have hs3_sp : s3.sp = s0.sp - 48#64 := by
    rw [hs3_eq]; simp [State.advancePC, State.setMem, hs2_sp]
  have hs3_mem_eq : s3.mem = (s2.mem.write64 (s0.sp - 32#64) (addr a.validator)).write64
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
        have ha : s0.sp - 32#64 + BitVec.ofNat 64 k = s0.sp - 64#64 + BitVec.ofNat 64 (32 + k) := by bv_omega
        rw [heq, ha]; exact hstackIn (32 + k) (by omega))
    have hne2 : ∀ k < 8, p ≠ s0.sp - 24#64 + BitVec.ofNat 64 k := by
      intro k hk heq; exact hp (by
        have ha : s0.sp - 24#64 + BitVec.ofNat 64 k = s0.sp - 64#64 + BitVec.ofNat 64 (40 + k) := by bv_omega
        rw [heq, ha]; exact hstackIn (40 + k) (by omega))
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
  -- Step 3: add x1, sp, #32
  have hf3 : e.prog.fetchMem s3.mem s3.pc = some i3 := by
    rw [hs3_pc]; simpa [callerLinkedArr, dec3] using hfetchAt ⟨3, by omega⟩ s3.mem (hProg ▸ hs3_load)
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = e.prog.evalInst i3 s3 := ⟨_, rfl⟩
  have hs4_eq : s4 = (s3.writeReg64 (.gpr 1#5) (s0.sp - 16#64)).advancePC := by
    rw [hs4_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i3, execAddSubImm]
    have hadd : s3.sp + 32#64 = s0.sp - 16#64 := by rw [hs3_sp]; bv_omega
    simp [State.readReg, State.readReg64, evalAddSub, addWithCarry64_false_res,
      State.writeReg, State.writeReg64, State.advancePC,
      show BitVec.zeroExtend 64 (32#12 : BitVec 12) = 32#64 from rfl, hadd]
  have hs4_run : s4.status = .Running := by rw [hs4_eq]; exact hs3_run
  have hs4_pc : s4.pc = e.base + 16#64 := by
    rw [hs4_eq]; simp [State.advancePC, State.writeReg64, hs3_pc]; bv_omega
  have hs4_sp : s4.sp = s0.sp - 48#64 := by
    rw [hs4_eq]; simp [State.advancePC, State.writeReg64, hs3_sp]
  have hs4_mem : s4.mem = s3.mem := by rw [hs4_eq]; rfl
  have hs4_load : e.prog.CodeLoaded s4.mem := hs4_mem ▸ hs3_load
  -- Step 4: bl c1Base
  let i4 : Arm64.Instr := .bl ((callImm (e.base + 16#64) c1Base).signExtend 64 <<< 2)
  have hf4 : e.prog.fetchMem s4.mem s4.pc = some i4 := by
    rw [hs4_pc]
    have hf := hfetchAt ⟨4, by omega⟩ s4.mem (hProg ▸ hs4_load)
    simpa [callerLinkedArr, i4, decode_blWord] using hf
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = e.prog.evalInst i4 s4 := ⟨_, rfl⟩
  have hs5_eq : s5 = (s4.writeReg64 (.gpr 30#5) (e.base + 20#64)).setPC c1Base := by
    rw [hs5_def]; dsimp only [i4, Arm64.Program.evalInst, execInstWithSvc]
    have hpc_off : e.base + 16#64 + ((callImm (e.base + 16#64) c1Base).signExtend 64 <<< 2) = c1Base := by
      have hcr := hReach1; rw [CallReach] at hcr; rw [hcr]; bv_omega
    have hpc20 : e.base + 16#64 + 4#64 = e.base + 20#64 := by bv_omega
    simp [State.setPC, State.writeReg64, hs4_pc, hpc_off, hpc20]
  have hs5_run : s5.status = .Running := by rw [hs5_eq]; exact hs4_run
  have hs5_pc : s5.pc = c1Base := by rw [hs5_eq]; rfl
  have hs5_sp : s5.sp = s0.sp - 48#64 := by
    rw [hs5_eq]; simp [State.setPC, State.writeReg64, hs4_sp]
  have hs5_mem : s5.mem = s4.mem := by rw [hs5_eq]; rfl
  have hs5_lr : s5.readReg64 (argReg 30) = e.base + 20#64 := by
    rw [hs5_eq, readReg64_setPC]
    exact writeReg64_readReg64_same s4 30#5 (by decide) _
  have hs5_x0 : s5.readReg64 (argReg 0) = addr a.validator := by
    rw [hs5_eq, readReg64_setPC]
    change (s4.writeReg64 (.gpr 30#5) (e.base + 20#64)).readReg64 (.gpr 0#5) = _
    rw [writeReg64_readReg64_diff _ 30#5 0#5 _ (by decide), hs4_eq, readReg64_advancePC]
    rw [writeReg64_readReg64_diff _ 1#5 0#5 _ (by decide), hs3_eq, readReg64_advancePC]
    exact hs2_x0
  have hs5_x1 : s5.readReg64 (argReg 1) = s0.sp - 16#64 := by
    rw [hs5_eq, readReg64_setPC]
    change (s4.writeReg64 (.gpr 30#5) (e.base + 20#64)).readReg64 (.gpr 1#5) = _
    rw [writeReg64_readReg64_diff _ 30#5 1#5 _ (by decide), hs4_eq, readReg64_advancePC]
    exact writeReg64_readReg64_same s3 1#5 (by decide) _
  have hs5_saved : ∀ k, 18 ≤ k → k ≤ 28 → s5.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hne1 : BitVec.ofNat 5 k ≠ 1#5 := by
      intro heq; have hn := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)] at hn; omega
    have hne30 : BitVec.ofNat 5 k ≠ 30#5 := by
      intro heq; have hn := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)] at hn; omega
    have hne29 : BitVec.ofNat 5 k ≠ 29#5 := by
      intro heq; have hn := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)] at hn; omega
    rw [hs5_eq, readReg64_setPC]
    change (s4.writeReg64 (.gpr 30#5) (e.base + 20#64)).readReg64 (.gpr (BitVec.ofNat 5 k)) = _
    rw [writeReg64_readReg64_diff _ 30#5 (BitVec.ofNat 5 k) _ hne30, hs4_eq, readReg64_advancePC]
    rw [writeReg64_readReg64_diff _ 1#5 (BitVec.ofNat 5 k) _ hne1, hs3_eq, readReg64_advancePC]
    change s2.readReg64 (.gpr (BitVec.ofNat 5 k)) = _
    rw [hs2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 29#5 (BitVec.ofNat 5 k) _ hne29]
    rw [hs1_eq, readReg64_advancePC]
    simp [State.setMem, State.writeReg64, State.readReg64, argReg]
  -- Stack preservation for slots in [s0.sp - 48, s0.sp - 16)
  have hs5_read_x29 : s5.mem.read64 (s0.sp - 48#64) = s0.readReg64 (argReg 29) := by
    have hne2 : ∀ k < 8, ∀ j < 8, s0.sp - 48#64 + BitVec.ofNat 64 k ≠ s0.sp - 24#64 + BitVec.ofNat 64 j := by
      intro k hk j hj heq; exfalso; bv_omega
    have hne1 : ∀ k < 8, ∀ j < 8, s0.sp - 48#64 + BitVec.ofNat 64 k ≠ s0.sp - 32#64 + BitVec.ofNat 64 j := by
      intro k hk j hj heq; exfalso; bv_omega
    have hne0 : ∀ k < 8, ∀ j < 8, s0.sp - 48#64 + BitVec.ofNat 64 k ≠ s0.sp - 40#64 + BitVec.ofNat 64 j := by
      intro k hk j hj heq; exfalso; bv_omega
    have hr : ∀ k < 8, s5.mem.read8 (s0.sp - 48#64 + BitVec.ofNat 64 k) =
        (s0.mem.write64 (s0.sp - 48#64) (s0.readReg64 (argReg 29))).read8 (s0.sp - 48#64 + BitVec.ofNat 64 k) := by
      intro k hk
      rw [hs5_mem, hs4_mem, hs3_mem_eq,
        read8_write64_ne_of_forall _ _ _ _ (hne2 k hk),
        read8_write64_ne_of_forall _ _ _ _ (hne1 k hk),
        hs2_mem, hs1_mem_eq,
        read8_write64_ne_of_forall _ _ _ _ (hne0 k hk)]
    unfold Arm64.Memory.read64; dsimp only
    have h0 : s5.mem.read8 (s0.sp - 48#64 + 0#64) =
        (s0.mem.write64 (s0.sp - 48#64) (s0.readReg64 (argReg 29))).read8 (s0.sp - 48#64 + 0#64) := hr 0 (by omega)
    rw [h0, hr 1 (by omega), hr 2 (by omega), hr 3 (by omega),
      hr 4 (by omega), hr 5 (by omega), hr 6 (by omega), hr 7 (by omega)]
    exact read64_write64 s0.mem (s0.sp - 48#64) (s0.readReg64 (argReg 29))
  have hs5_read_x30 : s5.mem.read64 (s0.sp - 40#64) = s0.readReg64 (argReg 30) := by
    have hne2 : ∀ k < 8, ∀ j < 8, s0.sp - 40#64 + BitVec.ofNat 64 k ≠ s0.sp - 24#64 + BitVec.ofNat 64 j := by
      intro k hk j hj heq; exfalso; bv_omega
    have hne1 : ∀ k < 8, ∀ j < 8, s0.sp - 40#64 + BitVec.ofNat 64 k ≠ s0.sp - 32#64 + BitVec.ofNat 64 j := by
      intro k hk j hj heq; exfalso; bv_omega
    have hr : ∀ k < 8, s5.mem.read8 (s0.sp - 40#64 + BitVec.ofNat 64 k) =
        s1.mem.read8 (s0.sp - 40#64 + BitVec.ofNat 64 k) := by
      intro k hk
      rw [hs5_mem, hs4_mem, hs3_mem_eq,
        read8_write64_ne_of_forall _ _ _ _ (hne2 k hk),
        read8_write64_ne_of_forall _ _ _ _ (hne1 k hk), hs2_mem]
    have hread : s5.mem.read64 (s0.sp - 40#64) = s1.mem.read64 (s0.sp - 40#64) := by
      unfold Arm64.Memory.read64; dsimp only
      have h0 : s5.mem.read8 (s0.sp - 40#64 + 0#64) = s1.mem.read8 (s0.sp - 40#64 + 0#64) := hr 0 (by omega)
      rw [h0, hr 1 (by omega), hr 2 (by omega), hr 3 (by omega),
        hr 4 (by omega), hr 5 (by omega), hr 6 (by omega), hr 7 (by omega)]
    rw [hread, hs1_mem_eq, read64_write64]
  have hs5_read_val : s5.mem.read64 (s0.sp - 32#64) = addr a.validator := by
    have hne : ∀ k < 8, ∀ j < 8, s0.sp - 32#64 + BitVec.ofNat 64 k ≠ s0.sp - 24#64 + BitVec.ofNat 64 j := by
      intro k hk j hj heq; exfalso; bv_omega
    have hr : ∀ k < 8, s5.mem.read8 (s0.sp - 32#64 + BitVec.ofNat 64 k) =
        (s2.mem.write64 (s0.sp - 32#64) (addr a.validator)).read8 (s0.sp - 32#64 + BitVec.ofNat 64 k) := by
      intro k hk
      rw [hs5_mem, hs4_mem, hs3_mem_eq, read8_write64_ne_of_forall _ _ _ _ (hne k hk)]
    unfold Arm64.Memory.read64; dsimp only
    have h0 : s5.mem.read8 (s0.sp - 32#64 + 0#64) =
        (s2.mem.write64 (s0.sp - 32#64) (addr a.validator)).read8 (s0.sp - 32#64 + 0#64) := hr 0 (by omega)
    rw [h0, hr 1 (by omega), hr 2 (by omega), hr 3 (by omega),
      hr 4 (by omega), hr 5 (by omega), hr 6 (by omega), hr 7 (by omega)]
    exact read64_write64 s2.mem (s0.sp - 32#64) (addr a.validator)
  have hs5_read_out : s5.mem.read64 (s0.sp - 24#64) = addr a.out := by
    rw [hs5_mem, hs4_mem, hs3_mem_eq, read64_write64]
  -- Callee 1 setup: eth1
  let tmpOut : Nat := s0.sp.toNat - 16
  obtain ⟨htmpOut_sub, htmpOut_addr, htmpOut_fit, htmpOut_mod8⟩ :=
    tmpOut_props s0.sp hsp64 hadm.spAligned
  have htmpOut_nat : tmpOut = s0.sp.toNat - 16 := rfl
  have htmpOut_apart : Apart tmpOut 8 a.validator 128 := by
    unfold Apart
    apply Classical.byContradiction
    intro hnot
    obtain ⟨hlo, hhi⟩ : tmpOut + 8 > a.validator ∧ a.validator + 128 > tmpOut := by
      rw [not_or] at hnot
      exact ⟨Nat.lt_of_not_le hnot.1, Nat.lt_of_not_le hnot.2⟩
    have hlt : tmpOut < a.validator + 128 ∧ a.validator < tmpOut + 8 := ⟨hhi, hlo⟩
    by_cases hcmp : tmpOut < a.validator
    · have hnat : (addr a.validator).toNat = a.validator := by
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (fits_lt_2_64 (by decide) hEnt.2.1)]
      have hst : stack e (addr a.validator) := by
        unfold stack; rw [hadm.stackBytes, hnat]
        exact tmpOut_apart_lt s0.sp.toNat a.validator hsp64 hlt.2 hcmp
      exact (hadm.stackApart _ hst).2.1 (by
        change Within a.validator 128 (addr a.validator)
        unfold Within; rw [hnat]; exact ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (k := 128) (by decide)⟩)
    · have hst : stack e (addr tmpOut) := by
        unfold stack; rw [hadm.stackBytes, htmpOut_addr]
        change s0.sp.toNat - 64 ≤ (s0.sp - 16#64).toNat ∧ (s0.sp - 16#64).toNat < s0.sp.toNat
        rw [htmpOut_sub]
        exact ⟨Nat.sub_le_sub_left (by decide) _, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hsp64) (by decide)⟩
      exact (hadm.stackApart _ hst).2.1 (by
        change Within a.validator 128 (addr tmpOut)
        unfold Within
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (fits_lt_2_64 (by decide) htmpOut_fit)]
        exact ⟨Nat.le_of_not_lt hcmp, hlt.1⟩)
  let c1Args : HasEth1WithdrawalCredential.Args := ⟨a.validator, tmpOut⟩
  have hc1Ent : HasEth1WithdrawalCredential.spec.entry s5.mem.read8 c1Args :=
    ⟨hEnt.1, hEnt.2.1, htmpOut_mod8, htmpOut_fit, htmpOut_apart⟩
  let eC1 : Contract.Env :=
    { state := s5
      prog := Arm64.Program.ofWords c1Base
        Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.words0.toList
      base := c1Base
      textBytes := 24
      calleeName := e.calleeName
      mkEvent := Lantern.Proofs.ARM64.lantern_has_eth1_withdrawal_credential.mkEvent
      stackBytes := 0
      entryOffset := 0 }
  have hc1Load : eC1.prog.CodeLoaded s5.mem := by
    rw [hs5_mem, hs4_mem]
    refine codeLoaded_of_mem_eq hC1Load0 ?_ hs3_perm hs3_lazy
    intro i hi
    apply hs3_mem_outside
    have hw : Within c1Base.toNat
        Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.bytes0.size
        (eC1.prog.base + BitVec.ofNat 64 i) := by
      have hcl := hC1Load0; rw [Arm64.Program.CodeLoaded] at hcl
      have hlen : eC1.prog.code.length =
          Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.bytes0.size := by
        dsimp only [eC1]; rw [ofWords_code_length]; rfl
      unfold Within
      have hpl2 : c1Base.toNat +
          Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.bytes0.size ≤ 2 ^ 64 := by
        rw [← hlen]; exact hcl.2.1
      rw [hlen] at hi
      have htoNat : (c1Base + BitVec.ofNat 64 i).toNat = c1Base.toNat + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega)]
      change c1Base.toNat ≤ (c1Base + BitVec.ofNat 64 i).toNat ∧
        (c1Base + BitVec.ofNat 64 i).toNat < c1Base.toNat +
          Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.bytes0.size
      rw [htoNat]; omega
    exact hC1ApartStack _ hw
  have hc1Adm : Lantern.Proofs.ARM64.lantern_has_eth1_withdrawal_credential.machine.admissible eC1 s5.mem.read8 c1Args := by
    refine ⟨⟨⟨none, .mainnet, some .capella, 0⟩, by decide, rfl, rfl, rfl, rfl⟩, ?_⟩
    have hcl := hC1Load0; rw [Arm64.Program.CodeLoaded] at hcl
    have hlen : (Arm64.Program.ofWords c1Base
        Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.words0.toList).code.length = 24 := by
      rw [ofWords_code_length]; rfl
    refine
      { loaded := hc1Load
        placed := by dsimp only [eC1]; rw [← hlen]; exact hcl.2.1
        running := hs5_run
        pc := by simpa [eC1] using hs5_pc
        memory := fun _ => rfl
        argCount := by simp [HasEth1WithdrawalCredential.argsList]
        argRegs := by
          intro i hi
          match i with
          | 0 => simpa [eC1, c1Args, HasEth1WithdrawalCredential.argsList] using hs5_x0
          | 1 => change s5.readReg64 (argReg 1) = addr tmpOut; rw [htmpOut_addr]; exact hs5_x1
          | n + 2 => exfalso; exact Nat.not_lt_of_ge (Nat.le_add_left 2 n) (by simpa [HasEth1WithdrawalCredential.argsList] using hi)
        argFit := by
          intro x hx
          dsimp only [c1Args, HasEth1WithdrawalCredential.argsList] at hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact fits_lt_2_64 (by decide) hEnt.2.1
          · exact fits_lt_2_64 (by decide) htmpOut_fit
        spAligned := by
          change s5.sp.toNat % 16 = 0; rw [hs5_sp]
          exact tmpOut_sub48_align s0.sp hsp64 hadm.spAligned
        stackBytes := rfl
        stackRoom := Nat.zero_le _
        stackApart := fun p hp => by
          unfold stack at hp; dsimp only [eC1] at hp
          rw [Nat.sub_zero] at hp; exact False.elim (Nat.not_lt_of_ge hp.1 hp.2)
        dataApart := fun p hp hc => by
          change Within tmpOut 8 p at hp
          have hst : stack e p := by
            unfold stack; rw [hadm.stackBytes]; exact tmpOut_in_stack s0.sp.toNat p.toNat hsp64 hp
          exact hC1ApartStack p (by simpa [image, eC1,
            show Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.bytes0.size = 24 from rfl] using hc) hst
        stackPerm := fun p hp => by
          unfold stack at hp; dsimp only [eC1] at hp
          rw [Nat.sub_zero] at hp; exact absurd hp.2 (Nat.not_lt_of_ge hp.1)
        readPerm := fun p hp => by
          change Within a.validator 128 p at hp
          have hcr := hadm.readPerm p hp
          rw [hs5_mem, hs4_mem]
          exact canRead_of_perm_mono (m1 := s0.mem) hs3_perm hs3_lazy p 1 hcr
        writePerm := fun p hp => by
          change Within tmpOut 8 p at hp
          have hst : stack e p := by
            unfold stack; rw [hadm.stackBytes]; exact tmpOut_in_stack s0.sp.toNat p.toNat hsp64 hp
          have hsp := hadm.stackPerm p hst
          rw [hs5_mem, hs4_mem]
          refine ⟨canRead_of_perm_mono (m1 := s0.mem) hs3_perm hs3_lazy p 1 hsp.1, ?_⟩
          rw [canWrite_of_perm_eq hs3_perm p 1]; exact hsp.2 }
  obtain ⟨⟨fc1, runC1, evsC1, hwC1, rfl⟩, hForallC1⟩ :=
    Lantern.ARM64.lantern_has_eth1_withdrawal_credential.equal eC1 s5.mem.read8 c1Args hc1Ent hc1Adm
  obtain ⟨hGC1, hRetC1⟩ := hForallC1 fc1 (project eC1 fc1 evsC1) ⟨evsC1, hwC1, rfl⟩
  obtain ⟨hPermC1, hLazyC1, hLenC1, hInfoC1, hReadsC1, hWritesC1⟩ :=
    callee1_trace_info hc1Load hs5_pc hwC1
  have hfc1_run : fc1.status = .Running := hwC1.alive
  have hfc1_pc : fc1.pc = e.base + 20#64 := by simpa [Contract.ret, eC1, hs5_lr] using hRetC1.1
  have hfc1_sp : fc1.sp = s0.sp - 48#64 := by simpa [eC1, hs5_sp] using hRetC1.2.1
  have hfc1_mem_outside : ∀ p, ¬Within tmpOut 8 p → fc1.mem.read8 p = s5.mem.read8 p := by
    intro p hp
    exact hGC1.unchanged p hp (fun h => h) (fun hst => by
      change stack eC1 p at hst; unfold stack at hst; dsimp only [eC1] at hst; omega)
  have hfc1_mem_noStack : ∀ p, ¬stack e p → fc1.mem.read8 p = m p := by
    intro p hp
    have hnw : ¬Within tmpOut 8 p := by
      intro hw; apply hp; unfold stack; rw [hadm.stackBytes]
      unfold Within at hw; rw [htmpOut_nat] at hw
      exact tmpOut_in_stack s0.sp.toNat p.toNat hsp64 hw
    rw [hfc1_mem_outside p hnw, hs5_mem, hs4_mem, hs3_mem_outside p hp, hadm.memory p]
  have hfc1_saved : ∀ k, 18 ≤ k → k ≤ 28 → fc1.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk1 hk2
    by_cases hk18 : k = 18
    · subst hk18
      have hc18 : fc1.readReg64 (argReg 18) = s5.readReg64 (argReg 18) := by simpa [eC1] using hRetC1.2.2.2
      exact hc18.trans (hs5_saved 18 (by omega) (by omega))
    · have hck : fc1.readReg64 (argReg k) = s5.readReg64 (argReg k) := by
        simpa [eC1] using hRetC1.2.2.1 k (by omega) (Nat.le_succ_of_le hk2)
      exact hck.trans (hs5_saved k hk1 hk2)
  have hfc1_perm : ∀ p, fc1.mem.perm p = s0.mem.perm p := fun p => (hPermC1 p).trans (hs5_mem ▸ hs4_mem ▸ hs3_perm p)
  have hfc1_lazy : ∀ p, s0.mem.isLazyFree p = false → fc1.mem.isLazyFree p = false :=
    fun p hp => hLazyC1 p (hs5_mem ▸ hs4_mem ▸ hs3_lazy p hp)
  have hfc1_load : e.prog.CodeLoaded fc1.mem := by
    refine codeLoaded_of_mem_eq hadm.loaded (fun i hi => ?_) hfc1_perm hfc1_lazy
    rw [hadm.memory (e.prog.base + BitVec.ofNat 64 i)]
    apply hfc1_mem_noStack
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
  have hfc1_read_low (off : Nat) (_hoff1 : off < 48) (_hoff2 : off + 8 ≤ 48)
      (hdisj : ∀ j < 8, ¬Within tmpOut 8 (s0.sp - 48#64 + BitVec.ofNat 64 (off + j))) :
      fc1.mem.read64 (s0.sp - 48#64 + BitVec.ofNat 64 off) =
        s5.mem.read64 (s0.sp - 48#64 + BitVec.ofNat 64 off) := by
    have hsame : ∀ j < 8, fc1.mem.read8 ((s0.sp - 48#64 + BitVec.ofNat 64 off) + BitVec.ofNat 64 j) =
        s5.mem.read8 ((s0.sp - 48#64 + BitVec.ofNat 64 off) + BitVec.ofNat 64 j) := by
      intro j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hfc1_mem_outside _ (hdisj j hj)
    unfold Arm64.Memory.read64; dsimp only
    have h0 : fc1.mem.read8 (s0.sp - 48#64 + BitVec.ofNat 64 off + 0#64) =
        s5.mem.read8 (s0.sp - 48#64 + BitVec.ofNat 64 off + 0#64) := hsame 0 (by omega)
    rw [h0, hsame 1 (by omega), hsame 2 (by omega), hsame 3 (by omega),
      hsame 4 (by omega), hsame 5 (by omega), hsame 6 (by omega), hsame 7 (by omega)]
  have hfc1_read_x29 : fc1.mem.read64 (s0.sp - 48#64) = s0.readReg64 (argReg 29) := by
    have h1 := hfc1_read_low 0 (by omega) (by omega) fun j hj =>
      sub48_disj_sub16 s0.sp hsp64 0 j (by omega)
    have ha : s0.sp - 48#64 + BitVec.ofNat 64 0 = s0.sp - 48#64 := BitVec.add_zero _
    rw [ha] at h1; exact h1.trans hs5_read_x29
  have hfc1_read_x30 : fc1.mem.read64 (s0.sp - 40#64) = s0.readReg64 (argReg 30) := by
    have ha : s0.sp - 48#64 + BitVec.ofNat 64 8 = s0.sp - 40#64 := by bv_omega
    have h1 := hfc1_read_low 8 (by omega) (by omega) fun j hj =>
      sub48_disj_sub16 s0.sp hsp64 8 j (by omega)
    rw [ha] at h1; exact h1.trans hs5_read_x30
  have hfc1_read_val : fc1.mem.read64 (s0.sp - 32#64) = addr a.validator := by
    have ha : s0.sp - 48#64 + BitVec.ofNat 64 16 = s0.sp - 32#64 := by bv_omega
    have h1 := hfc1_read_low 16 (by omega) (by omega) fun j hj =>
      sub48_disj_sub16 s0.sp hsp64 16 j (by omega)
    rw [ha] at h1; exact h1.trans hs5_read_val
  have hfc1_read_out : fc1.mem.read64 (s0.sp - 24#64) = addr a.out := by
    have ha : s0.sp - 48#64 + BitVec.ofNat 64 24 = s0.sp - 24#64 := bv64_sub48_add s0.sp 24 24 rfl
    have h1 := hfc1_read_low 24 (by omega) (by omega) fun j hj =>
      sub48_disj_sub16 s0.sp hsp64 24 j (by omega)
    rw [ha] at h1; exact h1.trans hs5_read_out
  have hs5_read_val48 : s5.mem.read8 (addr (a.validator + 48)) = m (addr (a.validator + 48)) := by
    rw [hs5_mem, hs4_mem, hs3_mem_outside _ (fun hst => (hadm.stackApart _ hst).2.1 (by
      change Within a.validator 128 (addr (a.validator + 48))
      unfold Within; have hv := hEnt.2.1; unfold Fits at hv
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)), hadm.memory]
  have heth1_eq : HasEth1WithdrawalCredential.hasEth1Bool s5.mem.read8 c1Args =
      HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ := by
    rw [HasEth1WithdrawalCredential.hasEth1Bool_eq, HasEth1WithdrawalCredential.hasEth1Bool_eq]
    simp [c1Args, hs5_read_val48]
  -- Step 5: ldr x9, [sp, #32]
  have hf5 : e.prog.fetchMem fc1.mem fc1.pc = some i5 := by
    rw [hfc1_pc]; simpa [callerLinkedArr, dec5] using hfetchAt ⟨5, by omega⟩ fc1.mem (hProg ▸ hfc1_load)
  have hsp48_aligned : (s0.sp - 48#64 &&& 15#64 == 0#64) = true := by
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact tmpOut_sub48_align s0.sp hsp64 hadm.spAligned
  have hfc1_sp_aligned : checkAddrSPAligned fc1 (.Offset .sp 32#64) = true := by
    unfold checkAddrSPAligned AddrMode.baseReg
    change fc1.spAligned = true
    unfold Arm64.State.spAligned; rw [hfc1_sp]; exact hsp48_aligned
  have hfc1_cr16 : fc1.mem.canRead (s0.sp - 16#64) 8 = true := by
    refine canRead_of_perm_mono hfc1_perm hfc1_lazy (s0.sp - 16#64) 8 ?_
    exact canRead8_of_canRead1 s0.mem (s0.sp - 16#64) fun j hj => by
      rw [bv64_sub_add_j s0.sp 64 16 48 j rfl]
      exact (hadm.stackPerm _ (hstackIn (48 + j) (by omega))).1
  let ethVal : BitVec 64 := if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then 1#64 else 0#64
  have hfc1_read_tmp : fc1.mem.read64 (s0.sp - 16#64) = ethVal := by
    have hres := hGC1.result.2
    rw [heth1_eq] at hres
    rw [← htmpOut_addr]
    have hb : (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ = true then 1 else 0) < 2 ^ 64 := by
      split <;> decide
    have hr := read64_of_holdsU64 fc1.mem tmpOut _ htmpOut_fit hb hres
    rw [hr]
    cases hb' : HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ <;> simp [ethVal, hb']
  obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = e.prog.evalInst i5 fc1 := ⟨_, rfl⟩
  have hsub48_32 : s0.sp - 48#64 + 32#64 = s0.sp - 16#64 := by bv_omega
  have hs6_eq : s6 = (fc1.writeReg64 (.gpr 9#5) ethVal).advancePC := by
    rw [hs6_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i5, execLdr]
    have hea : evalAddrMode fc1 (.Offset .sp 32#64) = (s0.sp - 16#64, none) := by
      simp [evalAddrMode, State.readReg64, hfc1_sp, hsub48_32]
    simp [hfc1_sp_aligned, hea, MemWidth.bytes, hfc1_cr16, Arm64.Memory.readSized, hfc1_read_tmp,
      State.writeReg, State.writeReg64]
  have hs6_run : s6.status = .Running := by rw [hs6_eq]; exact hfc1_run
  have hs6_pc : s6.pc = e.base + 24#64 := by
    rw [hs6_eq]; simp [State.advancePC, State.writeReg64, hfc1_pc]; bv_omega
  have hs6_sp : s6.sp = s0.sp - 48#64 := by
    rw [hs6_eq]; simp [State.advancePC, State.writeReg64, hfc1_sp]
  have hs6_mem : s6.mem = fc1.mem := by rw [hs6_eq]; rfl
  have hs6_x9 : s6.readReg64 (.gpr 9#5) = ethVal := by
    rw [hs6_eq, readReg64_advancePC]
    exact writeReg64_readReg64_same fc1 9#5 (by decide) _
  -- Step 6: cbnz x9, +20
  have hf6 : e.prog.fetchMem s6.mem s6.pc = some i6 := by
    rw [hs6_pc, hs6_mem]; simpa [callerLinkedArr, dec6] using hfetchAt ⟨6, by omega⟩ fc1.mem (hProg ▸ hfc1_load)
  obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = e.prog.evalInst i6 s6 := ⟨_, rfl⟩
  have hs7_eq : s7 = (if ethVal != 0#64 then s6.setPC (e.base + 44#64) else s6.setPC (e.base + 28#64)) := by
    rw [hs7_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i6]
    simp only [State.readReg, hs6_x9]
    cases hb : HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩
    · simp [ethVal, hb, State.advancePC, State.setPC, hs6_pc, bv64_add_add e.base 24#64 4#64 28#64 rfl]
    · simp [ethVal, hb, State.setPC, hs6_pc, bv64_add_add e.base 24#64 20#64 44#64 rfl]
  have hStackFilter : ∀ (off : Nat), off < 64 → ∀ (n : Nat), off + n ≤ 64 →
      ((List.range n).map (fun j => (s0.sp - 64#64 + BitVec.ofNat 64 off) + BitVec.ofNat 64 j)).filter
        (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
    intro off _ n hn
    rw [List.filter_eq_nil_iff]
    intro p hp
    simp only [List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hst := hstackIn (off + j) (by omega)
    have hd : decide (stack e (s0.sp - 64#64 + BitVec.ofNat 64 (off + j))) = true := decide_eq_true hst
    simp [hd]
  have ha0 : e.mkEvent i0 s0 = ⟨s0.pc, s0.sp,
      [{ write := true, address := s0.sp - 48#64, bytes := 8 },
       { write := true, address := s0.sp - 40#64, bytes := 8 }], none⟩ := by
    rw [hMkEv]; simp [mkEvent, i0, dataAccesses, evalAddrMode, State.readReg64, MemWidth.bytes]
    constructor <;> bv_omega
  have ha1 : e.mkEvent i1 s1 = { pc := s1.pc, low := s1.sp, accesses := [], target := none } := by rw [hMkEv]; rfl
  have ha2 : e.mkEvent i2 s2 = ⟨s2.pc, s2.sp,
      [{ write := true, address := s0.sp - 32#64, bytes := 8 },
       { write := true, address := s0.sp - 24#64, bytes := 8 }], none⟩ := by
    rw [hMkEv]; simp [mkEvent, i2, dataAccesses, evalAddrMode, State.readReg64, hs2_sp, hsub32_8, hsub32_16, MemWidth.bytes]
  have ha3 : e.mkEvent i3 s3 = { pc := s3.pc, low := s3.sp, accesses := [], target := none } := by rw [hMkEv]; rfl
  have ha4 : e.mkEvent i4 s4 = { pc := s4.pc, low := s4.sp, accesses := [], target := some c1Base } := by
    rw [hMkEv]; simp only [mkEvent, i4, dataAccesses]
    have ht : s4.pc + ((callImm (e.base + 16#64) c1Base).signExtend 64 <<< 2) = c1Base := by
      rw [hs4_pc, hReach1]; bv_omega
    rw [ht]
  have ha5 : e.mkEvent i5 fc1 = ⟨fc1.pc, fc1.sp,
      [{ write := false, address := s0.sp - 16#64, bytes := 8 }], none⟩ := by
    rw [hMkEv]; simp [mkEvent, i5, dataAccesses, evalAddrMode, State.readReg64, hfc1_sp, hsub48_32, MemWidth.bytes]
  have ha6 : e.mkEvent i6 s6 = { pc := s6.pc, low := s6.sp, accesses := [], target := none } := by rw [hMkEv]; rfl
  have hadd48 : addr a.validator + 48#64 = addr (a.validator + 48) := by
    apply BitVec.eq_of_toNat_eq
    have := hEnt.2.1; unfold Fits at this
    simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.validator < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.validator + 48 < 2 ^ 64)]
  have hc1_fm : evsC1.filterMap (fun ev => ev.target.map e.calleeName) = [] :=
    filterMap_target_nil evsC1 (fun ev => ev.target.map e.calleeName) fun ev hev => by
      simp [(hInfoC1 ev hev).1]
  have hs6_saved : ∀ k, 18 ≤ k → k ≤ 28 → s6.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hne9 : BitVec.ofNat 5 k ≠ 9#5 := by
      intro heq; have hn := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)] at hn; omega
    rw [hs6_eq, readReg64_advancePC]
    exact (writeReg64_readReg64_diff fc1 9#5 (BitVec.ofNat 5 k) ethVal hne9).trans (hfc1_saved k hk1 hk2)
  have hs7_ite : s7 = (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
      s6.setPC (e.base + 44#64) else s6.setPC (e.base + 28#64)) := by
    rw [hs7_eq]
    cases hb : HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ <;> simp [ethVal, hb]
  let evs04 : List Event := [e.mkEvent i0 s0, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3, e.mkEvent i4 s4]
  let evs56 : List Event := [e.mkEvent i5 fc1, e.mkEvent i6 s6]
  let evsPre : List Event := evs04 ++ evsC1 ++ evs56
  have hw_lift : ∀ f evsTail, DWalk e.prog e.mkEvent 0 s7 f evsTail →
      DWalk e.prog e.mkEvent 0 s0 f (evsPre ++ evsTail) := by
    intro f evsTail hwTail
    have hw6 : DWalk e.prog e.mkEvent 0 s6 f (e.mkEvent i6 s6 :: evsTail) :=
      dwalk_flat_step hs6_run hf6 (by simp [i6, isReturn]) (by simp [i6, isCall]) (hs7_def ▸ hwTail)
    have hw5 : DWalk e.prog e.mkEvent 0 fc1 f (evs56 ++ evsTail) :=
      dwalk_flat_step hfc1_run hf5 (by simp [i5, isReturn]) (by simp [i5, isCall]) (hs6_def ▸ hw6)
    have hwC1_mk : DWalk (Arm64.Program.ofWords c1Base
        Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.words0.toList)
        mkEvent 0 s5 fc1 evsC1 :=
      dwalk_eth1_to_exec hwC1 (fun ev hev => (hInfoC1 ev hev).1)
    have hwC1_lifted : DWalk e.prog e.mkEvent 1 s5 f (evsC1 ++ (evs56 ++ evsTail)) := by
      rw [hProg, hMkEv]
      exact dwalk_compose_call (Nat.le_refl 1) hwC1_mk (by rw [← hProg, ← hMkEv]; exact hw5)
    have hw4 : DWalk e.prog e.mkEvent 0 s4 f (e.mkEvent i4 s4 :: (evsC1 ++ (evs56 ++ evsTail))) :=
      .step hs4_run hf4 (by simp [i4, isReturn]) (by rw [depthAfter_call 0 (by simp [i4, isCall])]; exact hs5_def ▸ hwC1_lifted)
    have hw3 : DWalk e.prog e.mkEvent 0 s3 f (e.mkEvent i3 s3 :: e.mkEvent i4 s4 :: (evsC1 ++ (evs56 ++ evsTail))) :=
      dwalk_flat_step hs3_run hf3 (by simp [i3, isReturn]) (by simp [i3, isCall]) (hs4_def ▸ hw4)
    have hw2 : DWalk e.prog e.mkEvent 0 s2 f (e.mkEvent i2 s2 :: e.mkEvent i3 s3 :: e.mkEvent i4 s4 :: (evsC1 ++ (evs56 ++ evsTail))) :=
      dwalk_flat_step hs2_run hf2 (by simp [i2, isReturn]) (by simp [i2, isCall]) (hs3_def ▸ hw3)
    have hw1 : DWalk e.prog e.mkEvent 0 s1 f (e.mkEvent i1 s1 :: e.mkEvent i2 s2 :: e.mkEvent i3 s3 :: e.mkEvent i4 s4 :: (evsC1 ++ (evs56 ++ evsTail))) :=
      dwalk_flat_step hs1_run hf1 (by simp [i1, isReturn]) (by simp [i1, isCall]) (hs2_def ▸ hw2)
    have hw0 : DWalk e.prog e.mkEvent 0 s0 f (e.mkEvent i0 s0 :: e.mkEvent i1 s1 :: e.mkEvent i2 s2 :: e.mkEvent i3 s3 :: e.mkEvent i4 s4 :: (evsC1 ++ (evs56 ++ evsTail))) :=
      dwalk_flat_step hadm.running hf0 (by simp [i0, isReturn]) (by simp [i0, isCall]) (hs1_def ▸ hw1)
    simpa [evsPre, evs04, evs56, List.cons_append, List.append_assoc] using hw0
  have hPre_len : evsPre.length = 13 := by
    simp [evsPre, evs04, evs56, hLenC1]
  have hPre_reads : (evsPre.flatMap Event.accesses).filter (fun da => da.write == false) =
      [{ write := false, address := addr (a.validator + 48), bytes := 1 },
       { write := false, address := s0.sp - 16#64, bytes := 8 }] := by
    have hfl : (evsPre.flatMap Event.accesses).filter (fun da => da.write == false) =
        ((evsC1.flatMap Event.accesses).filter (fun da => da.write == false)) ++
        [{ write := false, address := s0.sp - 16#64, bytes := 8 }] := by
      dsimp only [evsPre, evs04, evs56]
      simp [List.flatMap_cons, List.flatMap_append, List.filter_append,
        ha0, ha1, ha2, ha3, ha4, ha5, ha6]
    rw [hfl, hReadsC1, hs5_x0, hadd48]; rfl
  have hPre_writes : (evsPre.flatMap Event.accesses).filter (fun da => da.write == true) =
      [{ write := true, address := s0.sp - 48#64, bytes := 8 },
       { write := true, address := s0.sp - 40#64, bytes := 8 },
       { write := true, address := s0.sp - 32#64, bytes := 8 },
       { write := true, address := s0.sp - 24#64, bytes := 8 },
       { write := true, address := s0.sp - 16#64, bytes := 8 }] := by
    have hfl : (evsPre.flatMap Event.accesses).filter (fun da => da.write == true) =
        [{ write := true, address := s0.sp - 48#64, bytes := 8 },
         { write := true, address := s0.sp - 40#64, bytes := 8 },
         { write := true, address := s0.sp - 32#64, bytes := 8 },
         { write := true, address := s0.sp - 24#64, bytes := 8 }] ++
        ((evsC1.flatMap Event.accesses).filter (fun da => da.write == true)) := by
      dsimp only [evsPre, evs04, evs56]
      simp [List.flatMap_cons, List.flatMap_append, List.filter_append,
        ha0, ha1, ha2, ha3, ha4, ha5, ha6]
    rw [hfl, hWritesC1, hs5_x1]; rfl
  have hPre_calls : evsPre.filterMap (fun ev => ev.target.map e.calleeName) =
      ["lantern_has_eth1_withdrawal_credential"] := by
    dsimp only [evsPre, evs04, evs56]
    simp [List.filterMap_append, ha0, ha1, ha2, ha3, ha4, ha5, ha6, hc1_fm, hC1Name]
  have hPre_low : ∀ ev ∈ evsPre, (s0.sp - ev.low).toNat ≤ 64 := by
    intro ev hev
    simp only [evsPre, evs04, evs56, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with ((rfl | rfl | rfl | rfl | rfl) | hev1) | (rfl | rfl)
    · rw [ha0, sub_self_toNat]; omega
    · rw [ha1, hs1_sp, sub_sub_48_toNat]; omega
    · rw [ha2, hs2_sp, sub_sub_48_toNat]; omega
    · rw [ha3, hs3_sp, sub_sub_48_toNat]; omega
    · rw [ha4, hs4_sp, sub_sub_48_toNat]; omega
    · rw [(hInfoC1 ev hev1).2, hs5_sp, sub_sub_48_toNat]; omega
    · rw [ha5, hfc1_sp, sub_sub_48_toNat]; omega
    · rw [ha6, hs6_sp, sub_sub_48_toNat]; omega
  exact ⟨s6, s7, fc1, evsPre, hs6_run, hs6_pc, hs6_sp, hs6_mem, hs7_ite, hs6_x9, hs6_saved,
    hfc1_perm, hfc1_lazy, hfc1_mem_noStack, hfc1_load, hfc1_read_x29, hfc1_read_x30,
    hfc1_read_val, hfc1_read_out, hsp48_aligned, hw_lift, hPre_len, hPre_reads, hPre_writes,
    hPre_calls, hPre_low⟩

set_option maxHeartbeats 600000 in
private theorem eval_branch1 (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hFix : fixEnv e)
    (hadm : Admissible (argsList a) 64 (spec.readable m a) (spec.writable m a) e m)
    (hEnt : spec.entry m a)
    (heth1 : HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ = true) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      Returned e f ∧
      (f.readReg64 (argReg 0)).toNat = Status.OK ∧
      HoldsU64 f.mem.read8 a.out (if hasExecutionBool m a then 1 else 0) ∧
      (∀ p, ¬spec.writable m a p → ¬stack e p → f.mem.read8 p = m p) ∧
      (∀ p ∈ dataBytes e false evs, spec.readable m a p ∨ spec.writable m a p) ∧
      (∀ p ∈ dataBytes e true evs, spec.writable m a p) ∧
      (∀ c ∈ calls e evs, c ∈ spec.callees) ∧
      stackUse e evs ≤ 64 ∧
      evs.length ≤ stepBound m a ∧
      dataBytes e false evs =
        (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
          [addr (a.validator + 48)]
        else
          [addr (a.validator + 48), addr (a.validator + 48)]).filter
          (fun p => !decide (stack e p) && !decide (image e p)) ∧
      dataBytes e true evs =
        ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j)).filter
          (fun p => !decide (stack e p) && !decide (image e p)) ∧
      calls e evs =
        (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
          ["lantern_has_eth1_withdrawal_credential"]
        else
          ["lantern_has_eth1_withdrawal_credential",
           "lantern_has_compounding_withdrawal_credential",
           "lantern_is_compounding_withdrawal_credential"]) ∧
      evs.length = stepBound m a := by
  rcases hFix with ⟨hText, hEntry, hMkEv, c1Base, c2Base, c3Base, hProg, hReach1, hReach2, hReach3,
    hC1Name, hC2Name, hC3Name, hC1Load0, hC2Load0, hC3Load0,
    hC1ApartStack, hC2ApartStack, hC3ApartStack⟩
  let hfetchAt := caller_fetchAt hProg
  have hsp64 : 64 ≤ e.state.sp.toNat := by simpa [hadm.stackBytes] using hadm.stackRoom
  have hstackIn : ∀ j < 64, stack e (e.state.sp - 64#64 + BitVec.ofNat 64 j) := by
    intro j hj; unfold stack; rw [hadm.stackBytes]
    have htoNat : (e.state.sp - 64#64 + BitVec.ofNat 64 j).toNat = e.state.sp.toNat - 64 + j :=
      bv64_sub64_add_off_toNat e.state.sp hsp64 j hj
    rw [htoNat]; omega
  let s0 := e.state
  obtain ⟨s6, s7, fc1, evsPre, hs6_run, _, hs6_sp, hs6_mem, hs7_ite, hs6_x9, hs6_saved,
      hfc1_perm, hfc1_lazy, hfc1_mem_noStack, hfc1_load, hfc1_read_x29, hfc1_read_x30,
      _, hfc1_read_out, hsp48_aligned, hw_lift, hPre_len, hPre_reads, hPre_writes,
      hPre_calls, hPre_low⟩ :=
    caller_prefix e m a ⟨hText, hEntry, hMkEv, c1Base, c2Base, c3Base, hProg, hReach1, hReach2, hReach3,
      hC1Name, hC2Name, hC3Name, hC1Load0, hC2Load0, hC3Load0, hC1ApartStack, hC2ApartStack, hC3ApartStack⟩ hadm hEnt
  have hStackFilter : ∀ (off : Nat), off < 64 → ∀ (n : Nat), off + n ≤ 64 →
      ((List.range n).map (fun j => (s0.sp - 64#64 + BitVec.ofNat 64 off) + BitVec.ofNat 64 j)).filter
        (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
    intro off _ n hn
    rw [List.filter_eq_nil_iff]
    intro p hp
    simp only [List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hst := hstackIn (off + j) (by omega)
    have hd : decide (stack e (s0.sp - 64#64 + BitVec.ofNat 64 (off + j))) = true := decide_eq_true hst
    simp [hd]
  have hexec_true : hasExecutionBool m a = true := by
    rw [hasExecutionBool_eq_or, heth1]; rfl
  have hs7_branch : s7 = s6.setPC (e.base + 44#64) := by
    rw [hs7_ite, heth1]; rfl
  have hs7_run : s7.status = .Running := by rw [hs7_branch]; exact hs6_run
  have hs7_pc : s7.pc = e.base + 44#64 := by rw [hs7_branch]; rfl
  have hs7_sp : s7.sp = s0.sp - 48#64 := by rw [hs7_branch]; exact hs6_sp
  have hs7_mem : s7.mem = fc1.mem := by rw [hs7_branch]; exact hs6_mem
  have hs7_x9 : s7.readReg64 (.gpr 9#5) = 1#64 := by
    rw [hs7_branch, readReg64_setPC, hs6_x9, heth1]; rfl
  -- Step 7: i11 (ldr x1, [sp, #24]) at 44 (word 11)
  have hf7 : e.prog.fetchMem s7.mem s7.pc = some i11 := by
    rw [hs7_pc, hs7_mem]; simpa [callerLinkedArr, dec11] using hfetchAt ⟨11, by omega⟩ fc1.mem (hProg ▸ hfc1_load)
  have hfc1_cr24 : fc1.mem.canRead (s0.sp - 24#64) 8 = true := by
    refine canRead_of_perm_mono hfc1_perm hfc1_lazy (s0.sp - 24#64) 8 ?_
    exact canRead8_of_canRead1 s0.mem (s0.sp - 24#64) fun j hj => by
      have ha : s0.sp - 24#64 + BitVec.ofNat 64 j = s0.sp - 64#64 + BitVec.ofNat 64 (40 + j) := bv64_sub_add_j s0.sp 64 24 40 j rfl
      rw [ha]; exact (hadm.stackPerm _ (hstackIn (40 + j) (by omega))).1
  obtain ⟨s8, hs8_def⟩ : ∃ s8, s8 = e.prog.evalInst i11 s7 := ⟨_, rfl⟩
  have hsub48_24 : s0.sp - 48#64 + 24#64 = s0.sp - 24#64 := bv64_sub48_add s0.sp 24 24 rfl
  have hs8_eq : s8 = (s7.writeReg64 (.gpr 1#5) (addr a.out)).advancePC := by
    rw [hs8_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i11, execLdr]
    have hspA : checkAddrSPAligned s7 (.Offset .sp 24#64) = true := by
      unfold checkAddrSPAligned AddrMode.baseReg; change s7.spAligned = true
      unfold Arm64.State.spAligned; rw [hs7_sp]; exact hsp48_aligned
    have hea : evalAddrMode s7 (.Offset .sp 24#64) = (s0.sp - 24#64, none) := by
      simp [evalAddrMode, State.readReg64, hs7_sp, hsub48_24]
    have hro : fc1.mem.read64 (s0.sp - 24#64) = addr a.out := hfc1_read_out
    simp [hspA, hea, hs7_mem, MemWidth.bytes, hfc1_cr24, Arm64.Memory.readSized, hro,
      State.writeReg, State.writeReg64]
  have hs8_run : s8.status = .Running := by rw [hs8_eq]; exact hs7_run
  have hs8_pc : s8.pc = e.base + 48#64 := by
    rw [hs8_eq]; simp only [State.advancePC, State.writeReg64, hs7_pc]; exact bv64_add_add e.base 44#64 4#64 48#64 rfl
  have hs8_sp : s8.sp = s0.sp - 48#64 := by
    rw [hs8_eq]; simp [State.advancePC, State.writeReg64, hs7_sp]
  have hs8_mem : s8.mem = fc1.mem := by rw [hs8_eq]; exact hs7_mem
  have hs8_x1 : s8.readReg64 (.gpr 1#5) = addr a.out := by
    rw [hs8_eq, readReg64_advancePC]; exact writeReg64_readReg64_same s7 1#5 (by decide) _
  have hs8_x9 : s8.readReg64 (.gpr 9#5) = 1#64 := by
    rw [hs8_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 1#5 9#5 _ (by decide)]
    exact hs7_x9
  -- Step 8: i12 (str x9, [x1]) at 48 (word 12)
  have hf8 : e.prog.fetchMem s8.mem s8.pc = some i12 := by
    rw [hs8_pc, hs8_mem]; simpa [callerLinkedArr, dec12] using hfetchAt ⟨12, by omega⟩ fc1.mem (hProg ▸ hfc1_load)
  have hs8_cw_out : fc1.mem.canWrite (addr a.out) 8 = true := by
    rw [canWrite_of_perm_eq hfc1_perm]
    exact canWrite8_of_canWrite1 s0.mem (addr a.out) fun j hj => by
      have hw : spec.writable m a (addr a.out + BitVec.ofNat 64 j) := by
        change Within a.out 8 (addr a.out + BitVec.ofNat 64 j)
        unfold Within; have := hEnt.2.2.2.1; unfold Fits at this
        simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : a.out + j < 2 ^ 64)]; omega
      exact (hadm.writePerm _ hw).2
  obtain ⟨s9, hs9_def⟩ : ∃ s9, s9 = e.prog.evalInst i12 s8 := ⟨_, rfl⟩
  have hs9_eq : s9 = (s8.setMem (fc1.mem.write64 (addr a.out) 1#64)).advancePC := by
    rw [hs9_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i12, execStr]
    have hspA : checkAddrSPAligned s8 (.Offset (.gpr 1#5) 0#64) = true := rfl
    have hea : evalAddrMode s8 (.Offset (.gpr 1#5) 0#64) = (addr a.out, none) := by
      rw [evalAddrMode]; exact Prod.ext (by change s8.readReg64 (.gpr 1#5) + 0#64 = addr a.out; rw [hs8_x1, BitVec.add_zero]) rfl
    simp [hspA, hea, hs8_mem, MemWidth.bytes, hs8_cw_out, hs8_x9, Arm64.Memory.writeSized]
  have hs9_run : s9.status = .Running := by rw [hs9_eq]; exact hs8_run
  have hs9_pc : s9.pc = e.base + 52#64 := by
    rw [hs9_eq]; simp only [State.advancePC, State.setMem, hs8_pc]
    exact bv64_add_add e.base 48#64 4#64 52#64 rfl
  have hs9_sp : s9.sp = s0.sp - 48#64 := by
    rw [hs9_eq]; simp [State.advancePC, State.setMem, hs8_sp]
  have hs9_mem_eq : s9.mem = fc1.mem.write64 (addr a.out) 1#64 := by rw [hs9_eq]; rfl
  have hs9_perm : ∀ p, s9.mem.perm p = s0.mem.perm p := fun p => by
    rw [hs9_mem_eq, perm_write64, hfc1_perm]
  have hs9_lazy : ∀ p, s0.mem.isLazyFree p = false → s9.mem.isLazyFree p = false := fun p hp => by
    rw [hs9_mem_eq]; exact isLazyFree_write64_false _ _ _ _ (hfc1_lazy p hp)
  have hs9_mem_outside : ∀ p, ¬spec.writable m a p → s9.mem.read8 p = fc1.mem.read8 p := by
    intro p hnw
    rw [hs9_mem_eq]
    apply read8_write64_ne_of_forall
    intro k hk heq
    apply hnw
    change Within a.out 8 p
    unfold Within; have := hEnt.2.2.2.1; unfold Fits at this
    rw [heq]
    simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.out + k < 2 ^ 64)]; omega
  have hs9_load : e.prog.CodeLoaded s9.mem := by
    refine codeLoaded_of_mem_eq hadm.loaded (fun i hi => ?_) hs9_perm hs9_lazy
    have himg : image e (e.prog.base + BitVec.ofNat 64 i) := by
      have hb : e.prog.base = e.base := by rw [hProg]; rfl
      have hlen : e.prog.code.length = bytes0.size := by rw [hProg, ofWords_code_length]; rfl
      unfold image Within; rw [hb]
      have htoNat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
        have hpl := hadm.placed; rw [hText] at hpl
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt (by rw [hlen] at hi; omega)]
      rw [htoNat, hText]; rw [hlen] at hi; omega
    have hnw : ¬spec.writable m a (e.prog.base + BitVec.ofNat 64 i) := fun hw => hadm.dataApart _ hw himg
    have hnst : ¬stack e (e.prog.base + BitVec.ofNat 64 i) := fun hst => (hadm.stackApart _ hst).1 himg
    rw [hs9_mem_outside _ hnw, hfc1_mem_noStack _ hnst, hadm.memory]
  -- Step 9: i13 (mov w0, #0) at 52 (word 13)
  have hf9 : e.prog.fetchMem s9.mem s9.pc = some i13 := by
    rw [hs9_pc]; simpa [callerLinkedArr, dec13] using hfetchAt ⟨13, by omega⟩ s9.mem (hProg ▸ hs9_load)
  obtain ⟨s10, hs10_def⟩ : ∃ s10, s10 = e.prog.evalInst i13 s9 := ⟨_, rfl⟩
  have hs10_eq : s10 = (s9.writeReg64 (.gpr 0#5) 0#64).advancePC := by
    rw [hs10_def]; simp [i13, Arm64.Program.evalInst, execInstWithSvc, execMoveWide, State.writeReg]
  have hs10_run : s10.status = .Running := by rw [hs10_eq]; exact hs9_run
  have hs10_pc : s10.pc = e.base + 56#64 := by
    rw [hs10_eq]; simp only [State.advancePC, State.writeReg64, hs9_pc]; exact bv64_add_add e.base 52#64 4#64 56#64 rfl
  have hs10_sp : s10.sp = s0.sp - 48#64 := by
    rw [hs10_eq]; simp [State.advancePC, State.writeReg64, hs9_sp]
  have hs10_mem : s10.mem = s9.mem := by rw [hs10_eq]; rfl
  have hs10_x0 : s10.readReg64 (argReg 0) = 0#64 := by
    rw [hs10_eq, readReg64_advancePC]; exact writeReg64_readReg64_same s9 0#5 (by decide) _
  have hs10_saved : ∀ k, 18 ≤ k → k ≤ 28 → s10.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hne0 : BitVec.ofNat 5 k ≠ 0#5 := by
      intro heq; have hn := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)] at hn; omega
    have hne1 : BitVec.ofNat 5 k ≠ 1#5 := by
      intro heq; have hn := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)] at hn; omega
    have hne9 : BitVec.ofNat 5 k ≠ 9#5 := by
      intro heq; have hn := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)] at hn; omega
    rw [hs10_eq, readReg64_advancePC]
    change (s9.writeReg64 (.gpr 0#5) 0#64).readReg64 (.gpr (BitVec.ofNat 5 k)) = _
    rw [writeReg64_readReg64_diff _ 0#5 (BitVec.ofNat 5 k) _ hne0, hs9_eq, readReg64_advancePC]
    change s8.readReg64 (.gpr (BitVec.ofNat 5 k)) = _
    rw [hs8_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 1#5 (BitVec.ofNat 5 k) _ hne1]
    rw [hs7_branch, readReg64_setPC]
    exact hs6_saved k hk1 hk2
  -- Step 10: i14 (ldp x29, x30, [sp], #48) at 56 (word 14)
  have hf10 : e.prog.fetchMem s10.mem s10.pc = some i14 := by
    rw [hs10_pc, hs10_mem]; simpa [callerLinkedArr, dec14] using hfetchAt ⟨14, by omega⟩ s9.mem (hProg ▸ hs9_load)
  have hs10_cr_a : s10.mem.canRead (s0.sp - 48#64) 8 = true := by
    rw [hs10_mem]; refine canRead_of_perm_mono hs9_perm hs9_lazy (s0.sp - 48#64) 8 ?_
    exact canRead8_of_canRead1 s0.mem (s0.sp - 48#64) fun j hj => by
      have ha : s0.sp - 48#64 + BitVec.ofNat 64 j = s0.sp - 64#64 + BitVec.ofNat 64 (16 + j) := bv64_sub_add_j s0.sp 64 48 16 j rfl
      rw [ha]; exact (hadm.stackPerm _ (hstackIn (16 + j) (by omega))).1
  have hs10_cr_b : s10.mem.canRead (s0.sp - 40#64) 8 = true := by
    rw [hs10_mem]; refine canRead_of_perm_mono hs9_perm hs9_lazy (s0.sp - 40#64) 8 ?_
    exact canRead8_of_canRead1 s0.mem (s0.sp - 40#64) fun j hj => by
      have ha : s0.sp - 40#64 + BitVec.ofNat 64 j = s0.sp - 64#64 + BitVec.ofNat 64 (24 + j) := bv64_sub_add_j s0.sp 64 40 24 j rfl
      rw [ha]; exact (hadm.stackPerm _ (hstackIn (24 + j) (by omega))).1
  have hs10_read_x29 : s10.mem.read64 (s0.sp - 48#64) = s0.readReg64 (argReg 29) := by
    have hsame : ∀ k < 8, s10.mem.read8 (s0.sp - 48#64 + BitVec.ofNat 64 k) =
        fc1.mem.read8 (s0.sp - 48#64 + BitVec.ofNat 64 k) := by
      intro k hk; rw [hs10_mem]; apply hs9_mem_outside
      exact fun hw => (hadm.stackApart _ (by
        have ha : s0.sp - 48#64 + BitVec.ofNat 64 k = s0.sp - 64#64 + BitVec.ofNat 64 (16 + k) := bv64_sub_add_j s0.sp 64 48 16 k rfl
        rw [ha]; exact hstackIn (16 + k) (by omega))).2.2 hw
    have hreq : s10.mem.read64 (s0.sp - 48#64) = fc1.mem.read64 (s0.sp - 48#64) := by
      unfold Arm64.Memory.read64; dsimp only
      have h0 : s10.mem.read8 (s0.sp - 48#64 + 0#64) = fc1.mem.read8 (s0.sp - 48#64 + 0#64) := hsame 0 (by omega)
      rw [h0, hsame 1 (by omega), hsame 2 (by omega), hsame 3 (by omega),
        hsame 4 (by omega), hsame 5 (by omega), hsame 6 (by omega), hsame 7 (by omega)]
    exact hreq.trans hfc1_read_x29
  have hs10_read_x30 : s10.mem.read64 (s0.sp - 40#64) = s0.readReg64 (argReg 30) := by
    have hsame : ∀ k < 8, s10.mem.read8 (s0.sp - 40#64 + BitVec.ofNat 64 k) =
        fc1.mem.read8 (s0.sp - 40#64 + BitVec.ofNat 64 k) := by
      intro k hk; rw [hs10_mem]; apply hs9_mem_outside
      exact fun hw => (hadm.stackApart _ (by
        have ha : s0.sp - 40#64 + BitVec.ofNat 64 k = s0.sp - 64#64 + BitVec.ofNat 64 (24 + k) := bv64_sub_add_j s0.sp 64 40 24 k rfl
        rw [ha]; exact hstackIn (24 + k) (by omega))).2.2 hw
    have hreq : s10.mem.read64 (s0.sp - 40#64) = fc1.mem.read64 (s0.sp - 40#64) := by
      unfold Arm64.Memory.read64; dsimp only
      have h0 : s10.mem.read8 (s0.sp - 40#64 + 0#64) = fc1.mem.read8 (s0.sp - 40#64 + 0#64) := hsame 0 (by omega)
      rw [h0, hsame 1 (by omega), hsame 2 (by omega), hsame 3 (by omega),
        hsame 4 (by omega), hsame 5 (by omega), hsame 6 (by omega), hsame 7 (by omega)]
    exact hreq.trans hfc1_read_x30
  have hsub48_8 : s0.sp - 48#64 + 8#64 = s0.sp - 40#64 := by bv_omega
  obtain ⟨s11, hs11_def⟩ : ∃ s11, s11 = e.prog.evalInst i14 s10 := ⟨_, rfl⟩
  have hs11_eq : s11 = (((s10.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64
      (.gpr 30#5) (s0.readReg64 (argReg 30))).advancePC := by
    rw [hs11_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i14, execLdp]
    have hspA : checkAddrSPAligned s10 (.PostIndex .sp 48#64) = true := by
      unfold checkAddrSPAligned AddrMode.baseReg; change s10.spAligned = true
      unfold Arm64.State.spAligned; rw [hs10_sp]; exact hsp48_aligned
    have hea : evalAddrMode s10 (.PostIndex .sp 48#64) = (s0.sp - 48#64, some (.sp, s0.sp)) := by
      simp [evalAddrMode, State.readReg64, hs10_sp, bv64_sub48_add48]
    simp only [hspA, hea, Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes,
      hsub48_8, hs10_cr_a, hs10_cr_b, Arm64.Memory.readSized, hs10_read_x29, hs10_read_x30, argReg]
    rfl
  have hs11_run : s11.status = .Running := by rw [hs11_eq]; exact hs10_run
  have hs11_pc : s11.pc = e.base + 60#64 := by
    rw [hs11_eq]; simp only [State.advancePC, State.writeReg64, hs10_pc]; exact bv64_add_add e.base 56#64 4#64 60#64 rfl
  have hs11_sp : s11.sp = s0.sp := by
    rw [hs11_eq]; simp [State.advancePC, State.writeReg64]
  have hs11_mem : s11.mem = s9.mem := by rw [hs11_eq]; exact hs10_mem
  -- Step 11: i15 (ret) at 60 (word 15)
  have hf11 : e.prog.fetchMem s11.mem s11.pc = some i15 := by
    rw [hs11_pc, hs11_mem]; simpa [callerLinkedArr, dec15] using hfetchAt ⟨15, by omega⟩ s9.mem (hProg ▸ hs9_load)
  obtain ⟨f, hf_def⟩ : ∃ f, f = e.prog.evalInst i15 s11 := ⟨_, rfl⟩
  have hf_eq : f = s11.setPC (s11.readReg64 (.gpr 30#5)) := hf_def
  have hf_run : f.status = .Running := by rw [hf_eq]; exact hs11_run
  have hf_mem : f.mem = s9.mem := by rw [hf_eq]; exact hs11_mem
  have hf_pc : f.pc = Contract.ret e := by
    rw [hf_eq, hs11_eq]
    change (((s10.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64
      (.gpr 30#5) (s0.readReg64 (argReg 30))).advancePC.readReg64 (.gpr 30#5) = Contract.ret e
    rw [readReg64_advancePC, writeReg64_readReg64_same _ 30#5 (by decide)]; rfl
  have hf_sp : f.sp = s0.sp := by
    rw [hf_eq, hs11_eq]; simp [State.setPC, State.advancePC, State.writeReg64]
  have hf_x0 : (f.readReg64 (argReg 0)).toNat = Status.OK := by
    rw [hf_eq, hs11_eq, readReg64_setPC, readReg64_advancePC]
    change BitVec.toNat ((((s10.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64
      (.gpr 30#5) (s0.readReg64 (argReg 30))).readReg64 (.gpr 0#5)) = Status.OK
    rw [writeReg64_readReg64_diff _ 30#5 0#5 _ (by decide),
      writeReg64_readReg64_diff _ 29#5 0#5 _ (by decide)]
    change BitVec.toNat (s10.readReg64 (argReg 0)) = Status.OK; rw [hs10_x0]; rfl
  have hf_saved : (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = s0.readReg64 (argReg k)) ∧
      f.readReg64 (argReg 18) = s0.readReg64 (argReg 18) := by
    have h18 : f.readReg64 (argReg 18) = s0.readReg64 (argReg 18) := by
      rw [hf_eq, hs11_eq, readReg64_setPC, readReg64_advancePC]
      change (((s10.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64
        (.gpr 30#5) (s0.readReg64 (argReg 30))).readReg64 (.gpr 18#5) = s0.readReg64 (argReg 18)
      rw [writeReg64_readReg64_diff _ 30#5 18#5 _ (by decide),
        writeReg64_readReg64_diff _ 29#5 18#5 _ (by decide)]
      exact hs10_saved 18 (by omega) (by omega)
    refine ⟨fun k hk1 hk2 => ?_, h18⟩
    by_cases hk29 : k = 29
    · subst hk29
      rw [hf_eq, hs11_eq, readReg64_setPC, readReg64_advancePC]
      change (((s10.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64
        (.gpr 30#5) (s0.readReg64 (argReg 30))).readReg64 (.gpr 29#5) = s0.readReg64 (argReg 29)
      rw [writeReg64_readReg64_diff _ 30#5 29#5 _ (by decide),
        writeReg64_readReg64_same _ 29#5 (by decide)]
    · have hne29 : BitVec.ofNat 5 k ≠ 29#5 := by
        intro heq; have hn := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)] at hn; omega
      have hne30 : BitVec.ofNat 5 k ≠ 30#5 := by
        intro heq; have hn := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)] at hn; omega
      rw [hf_eq, hs11_eq, readReg64_setPC, readReg64_advancePC]
      change (((s10.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64
        (.gpr 30#5) (s0.readReg64 (argReg 30))).readReg64 (.gpr (BitVec.ofNat 5 k)) = s0.readReg64 (argReg k)
      rw [writeReg64_readReg64_diff _ 30#5 (BitVec.ofNat 5 k) _ hne30,
        writeReg64_readReg64_diff _ 29#5 (BitVec.ofNat 5 k) _ hne29]
      exact hs10_saved k (by omega) (by omega)
  let evsTail : List Event :=
    [e.mkEvent i11 s7, e.mkEvent i12 s8, e.mkEvent i13 s9, e.mkEvent i14 s10, e.mkEvent i15 s11]
  have hw11 : DWalk e.prog e.mkEvent 0 s11 f [e.mkEvent i15 s11] :=
    hf_def ▸ .last hs11_run hf11 (by simp [i15, isReturn]) (hf_def ▸ hf_run)
  have hw10 : DWalk e.prog e.mkEvent 0 s10 f [e.mkEvent i14 s10, e.mkEvent i15 s11] :=
    dwalk_flat_step hs10_run hf10 (by simp [i14, isReturn]) (by simp [i14, isCall]) (hs11_def ▸ hw11)
  have hw9 : DWalk e.prog e.mkEvent 0 s9 f [e.mkEvent i13 s9, e.mkEvent i14 s10, e.mkEvent i15 s11] :=
    dwalk_flat_step hs9_run hf9 (by simp [i13, isReturn]) (by simp [i13, isCall]) (hs10_def ▸ hw10)
  have hw8 : DWalk e.prog e.mkEvent 0 s8 f [e.mkEvent i12 s8, e.mkEvent i13 s9, e.mkEvent i14 s10, e.mkEvent i15 s11] :=
    dwalk_flat_step hs8_run hf8 (by simp [i12, isReturn]) (by simp [i12, isCall]) (hs9_def ▸ hw9)
  have hw7 : DWalk e.prog e.mkEvent 0 s7 f evsTail :=
    dwalk_flat_step hs7_run hf7 (by simp [i11, isReturn]) (by simp [i11, isCall]) (hs8_def ▸ hw8)
  have hw0 := hw_lift f evsTail hw7
  let evs := evsPre ++ evsTail
  have hHoldsOut : HoldsU64 f.mem.read8 a.out (if hasExecutionBool m a then 1 else 0) := by
    rw [hexec_true]; simp only [↓reduceIte, hf_mem, hs9_mem_eq]
    exact holdsU64_write64_one fc1.mem a.out hEnt.2.2.2.1
  have hUnchanged : ∀ p, ¬spec.writable m a p → ¬stack e p → f.mem.read8 p = m p := by
    intro p hnw hnst; rw [hf_mem, hs9_mem_outside p hnw, hfc1_mem_noStack p hnst]
  have ha7 : e.mkEvent i11 s7 = ⟨s7.pc, s7.sp,
      [{ write := false, address := s0.sp - 24#64, bytes := 8 }], none⟩ := by
    rw [hMkEv]; simp [mkEvent, i11, dataAccesses, evalAddrMode, State.readReg64, hs7_sp, hsub48_24, MemWidth.bytes]
  have ha8 : e.mkEvent i12 s8 = ⟨s8.pc, s8.sp,
      [{ write := true, address := addr a.out, bytes := 8 }], none⟩ := by
    have hea : (evalAddrMode s8 (.Offset (.gpr 1#5) 0#64)).1 = addr a.out := by
      rw [evalAddrMode]; exact (congrArg (· + 0#64) hs8_x1).trans (BitVec.add_zero _)
    rw [hMkEv]; simp [mkEvent, i12, dataAccesses, hea, MemWidth.bytes]
  have ha9 : e.mkEvent i13 s9 = { pc := s9.pc, low := s9.sp, accesses := [], target := none } := by rw [hMkEv]; rfl
  have ha10 : e.mkEvent i14 s10 = ⟨s10.pc, s10.sp,
      [{ write := false, address := s0.sp - 48#64, bytes := 8 },
       { write := false, address := s0.sp - 40#64, bytes := 8 }], none⟩ := by
    rw [hMkEv]; simp [mkEvent, i14, dataAccesses, evalAddrMode, State.readReg64, hs10_sp, hsub48_8, MemWidth.bytes]
  have ha11 : e.mkEvent i15 s11 = { pc := s11.pc, low := s11.sp, accesses := [], target := none } := by rw [hMkEv]; rfl
  have hAccR : (evs.flatMap Event.accesses).filter (fun da => da.write == false) =
      [{ write := false, address := addr (a.validator + 48), bytes := 1 },
       { write := false, address := s0.sp - 16#64, bytes := 8 },
       { write := false, address := s0.sp - 24#64, bytes := 8 },
       { write := false, address := s0.sp - 48#64, bytes := 8 },
       { write := false, address := s0.sp - 40#64, bytes := 8 }] := by
    dsimp only [evs]
    rw [List.flatMap_append, List.filter_append, hPre_reads]
    dsimp only [evsTail, s0]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ha7, ha8, ha9, ha10, ha11]
    rfl
  have hAccW : (evs.flatMap Event.accesses).filter (fun da => da.write == true) =
      [{ write := true, address := s0.sp - 48#64, bytes := 8 },
       { write := true, address := s0.sp - 40#64, bytes := 8 },
       { write := true, address := s0.sp - 32#64, bytes := 8 },
       { write := true, address := s0.sp - 24#64, bytes := 8 },
       { write := true, address := s0.sp - 16#64, bytes := 8 },
       { write := true, address := addr a.out, bytes := 8 }] := by
    dsimp only [evs]
    rw [List.flatMap_append, List.filter_append, hPre_writes]
    dsimp only [evsTail, s0]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ha7, ha8, ha9, ha10, ha11]
    rfl
  have hDataR : dataBytes e false evs =
      (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
        [addr (a.validator + 48)]
      else
        [addr (a.validator + 48), addr (a.validator + 48)]).filter
        (fun p => !decide (stack e p) && !decide (image e p)) := by
    unfold dataBytes; rw [hAccR, heth1]; simp only [↓reduceIte]
    have hs16 : s0.sp - 16#64 = s0.sp - 64#64 + BitVec.ofNat 64 48 := bv64_sub_eq_sub64_add s0.sp 16 48 rfl
    have hs24 : s0.sp - 24#64 = s0.sp - 64#64 + BitVec.ofNat 64 40 := bv64_sub_eq_sub64_add s0.sp 24 40 rfl
    have hs48 : s0.sp - 48#64 = s0.sp - 64#64 + BitVec.ofNat 64 16 := bv64_sub_eq_sub64_add s0.sp 48 16 rfl
    have hs40 : s0.sp - 40#64 = s0.sp - 64#64 + BitVec.ofNat 64 24 := bv64_sub_eq_sub64_add s0.sp 40 24 rfl
    have hf16 := hStackFilter 48 (by omega) 8 (by omega)
    have hf24 := hStackFilter 40 (by omega) 8 (by omega)
    have hf48 := hStackFilter 16 (by omega) 8 (by omega)
    have hf40 := hStackFilter 24 (by omega) 8 (by omega)
    rw [← hs16] at hf16; rw [← hs24] at hf24; rw [← hs48] at hf48; rw [← hs40] at hf40
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, DataAccess.addresses, List.filter_append,
      hf16, hf24, hf48, hf40]
    simp
  have hDataW : dataBytes e true evs =
      ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j)).filter
        (fun p => !decide (stack e p) && !decide (image e p)) := by
    unfold dataBytes; rw [hAccW]
    have hs48 : s0.sp - 48#64 = s0.sp - 64#64 + BitVec.ofNat 64 16 := bv64_sub_eq_sub64_add s0.sp 48 16 rfl
    have hs40 : s0.sp - 40#64 = s0.sp - 64#64 + BitVec.ofNat 64 24 := bv64_sub_eq_sub64_add s0.sp 40 24 rfl
    have hs32 : s0.sp - 32#64 = s0.sp - 64#64 + BitVec.ofNat 64 32 := bv64_sub_eq_sub64_add s0.sp 32 32 rfl
    have hs24 : s0.sp - 24#64 = s0.sp - 64#64 + BitVec.ofNat 64 40 := bv64_sub_eq_sub64_add s0.sp 24 40 rfl
    have hs16 : s0.sp - 16#64 = s0.sp - 64#64 + BitVec.ofNat 64 48 := bv64_sub_eq_sub64_add s0.sp 16 48 rfl
    have hf48 := hStackFilter 16 (by omega) 8 (by omega)
    have hf40 := hStackFilter 24 (by omega) 8 (by omega)
    have hf32 := hStackFilter 32 (by omega) 8 (by omega)
    have hf24 := hStackFilter 40 (by omega) 8 (by omega)
    have hf16 := hStackFilter 48 (by omega) 8 (by omega)
    rw [← hs48] at hf48; rw [← hs40] at hf40; rw [← hs32] at hf32; rw [← hs24] at hf24; rw [← hs16] at hf16
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, DataAccess.addresses, List.filter_append,
      hf48, hf40, hf32, hf24, hf16, List.nil_append, List.append_nil]
  have hReadsMem : ∀ p ∈ dataBytes e false evs, spec.readable m a p ∨ spec.writable m a p := by
    intro p hp
    rw [hDataR, heth1] at hp
    simp only [↓reduceIte, List.mem_filter, List.mem_singleton] at hp
    rcases hp with ⟨rfl, _⟩
    left
    change Within a.validator 128 (addr (a.validator + 48))
    unfold Within; have := hEnt.2.1; unfold Fits at this
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hWritesMem : ∀ p ∈ dataBytes e true evs, spec.writable m a p := by
    intro p hp
    rw [hDataW] at hp
    simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
    change Within a.out 8 (addr a.out + BitVec.ofNat 64 j)
    unfold Within; have := hEnt.2.2.2.1; unfold Fits at this
    simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.out + j < 2 ^ 64)]; omega
  have hCallsEq : calls e evs =
      (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
        ["lantern_has_eth1_withdrawal_credential"]
      else
        ["lantern_has_eth1_withdrawal_credential",
         "lantern_has_compounding_withdrawal_credential",
         "lantern_is_compounding_withdrawal_credential"]) := by
    unfold calls; dsimp only [evs]
    rw [List.filterMap_append, hPre_calls]
    dsimp only [evsTail]
    simp [ha7, ha8, ha9, ha10, ha11, heth1]
  have hStackUse : stackUse e evs ≤ 64 := by
    apply stackUse_le_of_all
    intro ev hev
    simp only [evs, List.mem_append] at hev
    rcases hev with hevPre | hevT
    · exact hPre_low ev hevPre
    · dsimp only [evsTail] at hevT
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hevT
      rcases hevT with rfl | rfl | rfl | rfl | rfl
      · rw [ha7, hs7_sp]; dsimp only [s0]; rw [sub_sub_48_toNat]; omega
      · rw [ha8, hs8_sp]; dsimp only [s0]; rw [sub_sub_48_toNat]; omega
      · rw [ha9, hs9_sp]; dsimp only [s0]; rw [sub_sub_48_toNat]; omega
      · rw [ha10, hs10_sp]; dsimp only [s0]; rw [sub_sub_48_toNat]; omega
      · rw [ha11, hs11_sp]; dsimp only [s0]; rw [sub_self_toNat]; omega
  have hLenEq : evs.length = stepBound m a := by
    dsimp only [evs, evsTail, stepBound]; simp [hPre_len, heth1]
  exact ⟨f, evs, hw0, ⟨hf_pc, hf_sp, hf_saved.1, hf_saved.2⟩, hf_x0, hHoldsOut,
    hUnchanged, hReadsMem, hWritesMem, fun c hc => by
      rw [hCallsEq, heth1] at hc; simp at hc; subst hc; simp [spec],
    hStackUse, Nat.le_of_eq hLenEq, hDataR, hDataW, hCallsEq, hLenEq⟩

set_option maxHeartbeats 600000 in
private theorem eval_branch2 (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hFix : fixEnv e)
    (hadm : Admissible (argsList a) 64 (spec.readable m a) (spec.writable m a) e m)
    (hEnt : spec.entry m a)
    (heth1_false : HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ = false) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      Returned e f ∧
      (f.readReg64 (argReg 0)).toNat = Status.OK ∧
      HoldsU64 f.mem.read8 a.out (if hasExecutionBool m a then 1 else 0) ∧
      (∀ p, ¬spec.writable m a p → ¬stack e p → f.mem.read8 p = m p) ∧
      (∀ p ∈ dataBytes e false evs, spec.readable m a p ∨ spec.writable m a p) ∧
      (∀ p ∈ dataBytes e true evs, spec.writable m a p) ∧
      (∀ c ∈ calls e evs, c ∈ spec.callees) ∧
      stackUse e evs ≤ 64 ∧
      evs.length ≤ stepBound m a ∧
      dataBytes e false evs =
        (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
          [addr (a.validator + 48)]
        else
          [addr (a.validator + 48), addr (a.validator + 48)]).filter
          (fun p => !decide (stack e p) && !decide (image e p)) ∧
      dataBytes e true evs =
        ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j)).filter
          (fun p => !decide (stack e p) && !decide (image e p)) ∧
      calls e evs =
        (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
          ["lantern_has_eth1_withdrawal_credential"]
        else
          ["lantern_has_eth1_withdrawal_credential",
           "lantern_has_compounding_withdrawal_credential",
           "lantern_is_compounding_withdrawal_credential"]) ∧
      evs.length = stepBound m a := by
  rcases hFix with ⟨hText, hEntry, hMkEv, c1Base, c2Base, c3Base, hProg, hReach1, hReach2, hReach3,
    hC1Name, hC2Name, hC3Name, hC1Load0, hC2Load0, hC3Load0,
    hC1ApartStack, hC2ApartStack, hC3ApartStack⟩
  let hfetchAt := caller_fetchAt hProg
  have hsp64 : 64 ≤ e.state.sp.toNat := by simpa [hadm.stackBytes] using hadm.stackRoom
  have hstackIn : ∀ j < 64, stack e (e.state.sp - 64#64 + BitVec.ofNat 64 j) := by
    intro j hj; unfold stack; rw [hadm.stackBytes]
    have htoNat : (e.state.sp - 64#64 + BitVec.ofNat 64 j).toNat = e.state.sp.toNat - 64 + j :=
      bv64_sub64_add_off_toNat e.state.sp hsp64 j hj
    rw [htoNat]; omega
  let s0 := e.state
  obtain ⟨s6, s7, fc1, evsPre, hs6_run, _, hs6_sp, hs6_mem, hs7_ite, _, hs6_saved,
      hfc1_perm, hfc1_lazy, hfc1_mem_noStack, hfc1_load, hfc1_read_x29, hfc1_read_x30,
      hfc1_read_val, hfc1_read_out, hsp48_aligned, hw_lift, hPre_len, hPre_reads, hPre_writes,
      hPre_calls, hPre_low⟩ :=
    caller_prefix e m a ⟨hText, hEntry, hMkEv, c1Base, c2Base, c3Base, hProg, hReach1, hReach2, hReach3,
      hC1Name, hC2Name, hC3Name, hC1Load0, hC2Load0, hC3Load0, hC1ApartStack, hC2ApartStack, hC3ApartStack⟩ hadm hEnt
  have hStackFilter : ∀ (off : Nat), off < 64 → ∀ (n : Nat), off + n ≤ 64 →
      ((List.range n).map (fun j => (s0.sp - 64#64 + BitVec.ofNat 64 off) + BitVec.ofNat 64 j)).filter
        (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
    intro off _ n hn
    rw [List.filter_eq_nil_iff]
    intro p hp
    simp only [List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hst := hstackIn (off + j) (by omega)
    have hd : decide (stack e (s0.sp - 64#64 + BitVec.ofNat 64 (off + j))) = true := decide_eq_true hst
    simp [hd]
  have hadd48 : addr a.validator + 48#64 = addr (a.validator + 48) := by
    apply BitVec.eq_of_toNat_eq
    have := hEnt.2.1; unfold Fits at this
    simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.validator < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.validator + 48 < 2 ^ 64)]
  have hsub32_8 : s0.sp - 48#64 + 16#64 = s0.sp - 32#64 := by bv_omega
  have hsub32_16 : s0.sp - 32#64 + 8#64 = s0.sp - 24#64 := by bv_omega
  have hsub48_8 : s0.sp - 48#64 + 8#64 = s0.sp - 40#64 := by bv_omega
  have hs7_branch : s7 = s6.setPC (e.base + 28#64) := by
    rw [hs7_ite, heth1_false]; rfl
  have hs7_run : s7.status = .Running := by rw [hs7_branch]; exact hs6_run
  have hs7_pc : s7.pc = e.base + 28#64 := by rw [hs7_branch]; rfl
  have hs7_sp : s7.sp = s0.sp - 48#64 := by rw [hs7_branch]; exact hs6_sp
  have hs7_mem : s7.mem = fc1.mem := by rw [hs7_branch]; exact hs6_mem
  -- Step 7: i7 (ldp x0, x1, [sp, #16]) at 28 (word 7)
  have hf7 : e.prog.fetchMem s7.mem s7.pc = some i7 := by
    rw [hs7_pc, hs7_mem]; simpa [callerLinkedArr, dec7] using hfetchAt ⟨7, by omega⟩ fc1.mem (hProg ▸ hfc1_load)
  have hfc1_cr32 : fc1.mem.canRead (s0.sp - 32#64) 8 = true := by
    refine canRead_of_perm_mono hfc1_perm hfc1_lazy (s0.sp - 32#64) 8 ?_
    exact canRead8_of_canRead1 s0.mem (s0.sp - 32#64) fun j hj => by
      have ha : s0.sp - 32#64 + BitVec.ofNat 64 j = s0.sp - 64#64 + BitVec.ofNat 64 (32 + j) := bv64_sub_add_j s0.sp 64 32 32 j rfl
      rw [ha]; exact (hadm.stackPerm _ (hstackIn (32 + j) (by omega))).1
  have hfc1_cr24 : fc1.mem.canRead (s0.sp - 24#64) 8 = true := by
    refine canRead_of_perm_mono hfc1_perm hfc1_lazy (s0.sp - 24#64) 8 ?_
    exact canRead8_of_canRead1 s0.mem (s0.sp - 24#64) fun j hj => by
      have ha : s0.sp - 24#64 + BitVec.ofNat 64 j = s0.sp - 64#64 + BitVec.ofNat 64 (40 + j) := bv64_sub_add_j s0.sp 64 24 40 j rfl
      rw [ha]; exact (hadm.stackPerm _ (hstackIn (40 + j) (by omega))).1
  obtain ⟨s8, hs8_def⟩ : ∃ s8, s8 = e.prog.evalInst i7 s7 := ⟨_, rfl⟩
  have hs8_eq : s8 = ((s7.writeReg64 (.gpr 0#5) (addr a.validator)).writeReg64 (.gpr 1#5) (addr a.out)).advancePC := by
    rw [hs8_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i7, execLdp]
    have hspA : checkAddrSPAligned s7 (.Offset .sp 16#64) = true := by
      unfold checkAddrSPAligned AddrMode.baseReg; change s7.spAligned = true
      unfold Arm64.State.spAligned; rw [hs7_sp]; exact hsp48_aligned
    have hea : evalAddrMode s7 (.Offset .sp 16#64) = (s0.sp - 32#64, none) := by
      simp [evalAddrMode, State.readReg64, hs7_sp, hsub32_8]
    have hrv : fc1.mem.read64 (s0.sp - 32#64) = addr a.validator := hfc1_read_val
    have hro : fc1.mem.read64 (s0.sp - 24#64) = addr a.out := hfc1_read_out
    simp only [hspA, hea, hs7_mem, Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes,
      hsub32_16, hfc1_cr32, hfc1_cr24, Arm64.Memory.readSized, hrv, hro]
    rfl
  have hs8_run : s8.status = .Running := by rw [hs8_eq]; exact hs7_run
  have hs8_pc : s8.pc = e.base + 32#64 := by
    rw [hs8_eq]; simp only [State.advancePC, State.writeReg64, hs7_pc]; exact bv64_add_add e.base 28#64 4#64 32#64 rfl
  have hs8_sp : s8.sp = s0.sp - 48#64 := by
    rw [hs8_eq]; simp [State.advancePC, State.writeReg64, hs7_sp]
  have hs8_mem : s8.mem = fc1.mem := by rw [hs8_eq]; exact hs7_mem
  -- Step 8: bl c2Base at 32 (word 8)
  let i8 : Arm64.Instr := .bl ((callImm (e.base + 32#64) c2Base).signExtend 64 <<< 2)
  have hf8 : e.prog.fetchMem s8.mem s8.pc = some i8 := by
    rw [hs8_pc, hs8_mem]
    have hf := hfetchAt ⟨8, by omega⟩ fc1.mem (hProg ▸ hfc1_load)
    simpa [callerLinkedArr, i8, decode_blWord] using hf
  obtain ⟨s9, hs9_def⟩ : ∃ s9, s9 = e.prog.evalInst i8 s8 := ⟨_, rfl⟩
  have hs9_eq : s9 = (s8.writeReg64 (.gpr 30#5) (e.base + 36#64)).setPC c2Base := by
    rw [hs9_def]; dsimp only [i8, Arm64.Program.evalInst, execInstWithSvc]
    have hpc_off : (e.base + 32#64) + ((callImm (e.base + 32#64) c2Base).signExtend 64 <<< 2) = c2Base := by
      rw [hReach2]; bv_omega
    simp [State.setPC, hs8_pc, hpc_off, bv64_add_add e.base 32#64 4#64 36#64 rfl]
  have hs9_run : s9.status = .Running := by rw [hs9_eq]; exact hs8_run
  have hs9_pc : s9.pc = c2Base := by rw [hs9_eq]; rfl
  have hs9_sp : s9.sp = s0.sp - 48#64 := by
    rw [hs9_eq]; simp [State.setPC, State.writeReg64, hs8_sp]
  have hs9_mem : s9.mem = fc1.mem := by rw [hs9_eq]; exact hs8_mem
  have hs9_lr : s9.readReg64 (argReg 30) = e.base + 36#64 := by
    rw [hs9_eq, readReg64_setPC]
    exact writeReg64_readReg64_same s8 30#5 (by decide) _
  have hs9_x0 : s9.readReg64 (argReg 0) = addr a.validator := by
    rw [hs9_eq, readReg64_setPC]
    change (s8.writeReg64 (.gpr 30#5) (e.base + 36#64)).readReg64 (.gpr 0#5) = _
    rw [writeReg64_readReg64_diff _ 30#5 0#5 _ (by decide), hs8_eq, readReg64_advancePC]
    change (s7.writeReg64 (.gpr 0#5) (addr a.validator) |>.writeReg64 (.gpr 1#5) (addr a.out)).readReg64 (.gpr 0#5) = _
    rw [writeReg64_readReg64_diff _ 1#5 0#5 _ (by decide), writeReg64_readReg64_same _ 0#5 (by decide)]
  have hs9_x1 : s9.readReg64 (argReg 1) = addr a.out := by
    rw [hs9_eq, readReg64_setPC]
    change (s8.writeReg64 (.gpr 30#5) (e.base + 36#64)).readReg64 (.gpr 1#5) = _
    rw [writeReg64_readReg64_diff _ 30#5 1#5 _ (by decide), hs8_eq, readReg64_advancePC]
    change (s7.writeReg64 (.gpr 0#5) (addr a.validator) |>.writeReg64 (.gpr 1#5) (addr a.out)).readReg64 (.gpr 1#5) = _
    rw [writeReg64_readReg64_same _ 1#5 (by decide)]
  have hs9_saved : ∀ k, 18 ≤ k → k ≤ 28 → s9.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hne0 : BitVec.ofNat 5 k ≠ 0#5 := by
      intro heq; have hn := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)] at hn; omega
    have hne1 : BitVec.ofNat 5 k ≠ 1#5 := by
      intro heq; have hn := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)] at hn; omega
    have hne30 : BitVec.ofNat 5 k ≠ 30#5 := by
      intro heq; have hn := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)] at hn; omega
    rw [hs9_eq, readReg64_setPC]
    change (s8.writeReg64 (.gpr 30#5) (e.base + 36#64)).readReg64 (.gpr (BitVec.ofNat 5 k)) = _
    rw [writeReg64_readReg64_diff _ 30#5 (BitVec.ofNat 5 k) _ hne30, hs8_eq, readReg64_advancePC]
    change (s7.writeReg64 (.gpr 0#5) (addr a.validator) |>.writeReg64 (.gpr 1#5) (addr a.out)).readReg64
      (.gpr (BitVec.ofNat 5 k)) = _
    rw [writeReg64_readReg64_diff _ 1#5 (BitVec.ofNat 5 k) _ hne1,
      writeReg64_readReg64_diff _ 0#5 (BitVec.ofNat 5 k) _ hne0]
    rw [hs7_branch, readReg64_setPC]
    exact hs6_saved k hk1 hk2
  -- Callee 2: lantern_has_compounding_withdrawal_credential at c2Base
  let c2Args : HasCompoundingWithdrawalCredential.Args := ⟨a.validator, a.out⟩
  let eC2 : Contract.Env :=
    { state := s9
      prog := Arm64.Program.ofWords c2Base
        (Lantern.Proofs.ARM64.lantern_has_compounding_withdrawal_credential.linkedWords c2Base c3Base)
      base := c2Base
      textBytes := Lantern.Models.ARM64.lantern_has_compounding_withdrawal_credential.bytes0.size
      entryOffset := 0
      mkEvent := mkEvent
      stackBytes := 16
      calleeName := fun p => if p = c3Base then "lantern_is_compounding_withdrawal_credential" else "" }
  have hc2Ent : HasCompoundingWithdrawalCredential.spec.entry s9.mem.read8 c2Args := hEnt
  have hc2Stack_sub : ∀ p, stack eC2 p → stack e p := by
    intro p hp
    unfold stack at hp ⊢
    dsimp only [eC2] at hp; rw [hs9_sp] at hp; rw [hadm.stackBytes]
    have htoNat : (s0.sp - 48#64).toNat = s0.sp.toNat - 48 := bv64_sub48_toNat s0.sp hsp64
    rw [htoNat] at hp; change s0.sp.toNat - 64 ≤ p.toNat ∧ p.toNat < s0.sp.toNat; omega
  have hc2Load2 : (Arm64.Program.ofWords c2Base
      (Lantern.Proofs.ARM64.lantern_has_compounding_withdrawal_credential.linkedWords c2Base c3Base)).CodeLoaded s9.mem := by
    rw [hs9_mem]
    refine codeLoaded_of_mem_eq hC2Load0 (fun i hi => ?_) (fun p => hfc1_perm p) (fun p hp => hfc1_lazy p hp)
    have hcl := hC2Load0; rw [Arm64.Program.CodeLoaded] at hcl
    have hlen : (Arm64.Program.ofWords c2Base
        (Lantern.Proofs.ARM64.lantern_has_compounding_withdrawal_credential.linkedWords c2Base c3Base)).code.length =
        Lantern.Models.ARM64.lantern_has_compounding_withdrawal_credential.bytes0.size := by
      rw [ofWords_code_length]; rfl
    have hpl2 : c2Base.toNat + Lantern.Models.ARM64.lantern_has_compounding_withdrawal_credential.bytes0.size ≤ 2 ^ 64 := by
      rw [← hlen]; exact hcl.2.1
    rw [hlen] at hi
    have hst : ¬stack e (c2Base + BitVec.ofNat 64 i) := by
      intro hst; apply hC2ApartStack _ _ hst
      unfold Within; rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      omega
    exact (hfc1_mem_noStack _ hst).trans (hadm.memory _).symm
  have hc2Load3 : (Arm64.Program.ofWords c3Base
      Lantern.Proofs.ARM64.lantern_is_compounding_withdrawal_credential.imageWords).CodeLoaded s9.mem := by
    rw [hs9_mem]
    refine codeLoaded_of_mem_eq hC3Load0 (fun i hi => ?_) (fun p => hfc1_perm p) (fun p hp => hfc1_lazy p hp)
    have hcl := hC3Load0; rw [Arm64.Program.CodeLoaded] at hcl
    have hlen : (Arm64.Program.ofWords c3Base
        Lantern.Proofs.ARM64.lantern_is_compounding_withdrawal_credential.imageWords).code.length =
        Lantern.Models.ARM64.lantern_is_compounding_withdrawal_credential.bytes0.size := by
      rw [ofWords_code_length]; rfl
    have hpl2 : c3Base.toNat + Lantern.Models.ARM64.lantern_is_compounding_withdrawal_credential.bytes0.size ≤ 2 ^ 64 := by
      rw [← hlen]; exact hcl.2.1
    rw [hlen] at hi
    have hst : ¬stack e (c3Base + BitVec.ofNat 64 i) := by
      intro hst; apply hC3ApartStack _ _ hst
      unfold Within; rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      omega
    exact (hfc1_mem_noStack _ hst).trans (hadm.memory _).symm
  have hc2Adm : Lantern.Proofs.ARM64.lantern_has_compounding_withdrawal_credential.machine.admissible
      eC2 s9.mem.read8 c2Args := by
    refine ⟨⟨rfl, rfl, rfl, c3Base, rfl, hReach3, by simp [eC2], hc2Load3, ?_⟩, ?_⟩
    · intro p hp hst; exact hC3ApartStack p hp (hc2Stack_sub p hst)
    · have hcl := hC2Load0; rw [Arm64.Program.CodeLoaded] at hcl
      have hlen : (Arm64.Program.ofWords c2Base
          (Lantern.Proofs.ARM64.lantern_has_compounding_withdrawal_credential.linkedWords c2Base c3Base)).code.length =
          Lantern.Models.ARM64.lantern_has_compounding_withdrawal_credential.bytes0.size := by
        rw [ofWords_code_length]; rfl
      refine
        { loaded := hc2Load2
          placed := by dsimp only [eC2]; rw [← hlen]; exact hcl.2.1
          running := hs9_run
          pc := by simpa [eC2] using hs9_pc
          memory := fun _ => rfl
          argCount := by simp [HasCompoundingWithdrawalCredential.argsList]
          argRegs := by
            intro i hi
            match i with
            | 0 => simpa [eC2, c2Args, HasCompoundingWithdrawalCredential.argsList] using hs9_x0
            | 1 => simpa [eC2, c2Args, HasCompoundingWithdrawalCredential.argsList] using hs9_x1
            | _ + 2 => change _ < 2 at hi; omega
          argFit := by
            intro x hx
            dsimp only [c2Args, HasCompoundingWithdrawalCredential.argsList] at hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · have := hEnt.2.1; unfold Fits at this; omega
            · have := hEnt.2.2.2.1; unfold Fits at this; omega
          spAligned := by
            have h16 : s0.sp.toNat % 16 = 0 := hadm.spAligned
            have htoNat : s9.sp.toNat = s0.sp.toNat - 48 := by rw [hs9_sp]; exact bv64_sub48_toNat s0.sp hsp64
            change s9.sp.toNat % 16 = 0; rw [htoNat]; omega
          stackBytes := rfl
          stackRoom := by
            change 16 ≤ s9.sp.toNat
            rw [hs9_sp]; dsimp only [s0]; rw [bv64_sub48_toNat e.state.sp hsp64]; omega
          stackApart := fun p hp => by
            refine ⟨?_, (hadm.stackApart _ (hc2Stack_sub p hp)).2.1, (hadm.stackApart _ (hc2Stack_sub p hp)).2.2⟩
            intro himg
            exact hC2ApartStack p (by simpa [image, eC2] using himg) (hc2Stack_sub p hp)
          dataApart := fun p hp hc => by
            exact (hadm.stackApart _ (hc2Stack_sub p (by
              change Within a.out 8 p at hp
              exfalso
              have hcw := (hadm.writePerm p hp).2
              simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_eq_true, Bool.and_true] at hcw
              have hc' : Within c2Base.toNat
                  Lantern.Models.ARM64.lantern_has_compounding_withdrawal_credential.bytes0.size p := by
                simpa [image, eC2] using hc
              unfold Within at hc'
              have hidx : (p - c2Base).toNat <
                  Lantern.Models.ARM64.lantern_has_compounding_withdrawal_credential.bytes0.size := by
                have := p.isLt; have := c2Base.isLt
                rw [BitVec.toNat_sub]; omega
              have hpeq : c2Base + BitVec.ofNat 64 (p - c2Base).toNat = p := by
                apply BitVec.eq_of_toNat_eq
                have := p.isLt; have := c2Base.isLt
                simp [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
              have hprx := (hcl.2.2 (p - c2Base).toNat (by rw [hlen]; exact hidx)).2.1
              change e.state.mem.perm (c2Base + BitVec.ofNat 64 (p - c2Base).toNat) = some Perm.rx at hprx
              rw [hpeq] at hprx; rw [hprx] at hcw; simp [Perm.rx] at hcw))).2.2 hp
          stackPerm := fun p hp => by
            have hsp := hadm.stackPerm p (hc2Stack_sub p hp)
            rw [hs9_mem]
            refine ⟨canRead_of_perm_mono (m1 := s0.mem) hfc1_perm hfc1_lazy p 1 hsp.1, ?_⟩
            rw [canWrite_of_perm_eq hfc1_perm p 1]; exact hsp.2
          readPerm := fun p hp => by
            have hrp := hadm.readPerm p hp
            rw [hs9_mem]
            exact canRead_of_perm_mono (m1 := s0.mem) hfc1_perm hfc1_lazy p 1 hrp
          writePerm := fun p hp => by
            have hwp := hadm.writePerm p hp
            rw [hs9_mem]
            refine ⟨canRead_of_perm_mono (m1 := s0.mem) hfc1_perm hfc1_lazy p 1 hwp.1, ?_⟩
            rw [canWrite_of_perm_eq hfc1_perm p 1]; exact hwp.2 }
  obtain ⟨⟨fc2, runC2, evsC2, hwC2, rfl⟩, hForallC2⟩ :=
    Lantern.ARM64.lantern_has_compounding_withdrawal_credential.equal eC2 s9.mem.read8 c2Args hc2Ent hc2Adm
  obtain ⟨hGC2, hRetC2⟩ := hForallC2 fc2 (project eC2 fc2 evsC2) ⟨evsC2, hwC2, rfl⟩
  have hwC2_mk : DWalk (Arm64.Program.ofWords c2Base
      (Lantern.Proofs.ARM64.lantern_has_compounding_withdrawal_credential.linkedWords c2Base c3Base))
      mkEvent 0 s9 fc2 evsC2 := hwC2
  obtain ⟨hPermC2, hLazyC2, hLenC2, hLowC2, hTgtC2, hFmC2, hReadsC2, hWritesC2⟩ :=
    callee2_trace_info hReach3 hc2Load2 hc2Load3 hs9_pc hwC2_mk
  have hfc2_run : fc2.status = .Running := hwC2.alive
  have hfc2_pc : fc2.pc = e.base + 36#64 := by simpa [Contract.ret, eC2, hs9_lr] using hRetC2.1
  have hfc2_sp : fc2.sp = s0.sp - 48#64 := by simpa [eC2, hs9_sp] using hRetC2.2.1
  have hfc2_x0 : (fc2.readReg64 (argReg 0)).toNat = Status.OK := by
    simpa [project] using hGC2.result.1
  have hfc2_saved : ∀ k, 18 ≤ k → k ≤ 28 → fc2.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk1 hk2
    by_cases hk18 : k = 18
    · subst hk18
      have hc18 : fc2.readReg64 (argReg 18) = s9.readReg64 (argReg 18) := by simpa [eC2] using hRetC2.2.2.2
      exact hc18.trans (hs9_saved 18 (by omega) (by omega))
    · have hck : fc2.readReg64 (argReg k) = s9.readReg64 (argReg k) := by
        simpa [eC2] using hRetC2.2.2.1 k (by omega) (Nat.le_succ_of_le hk2)
      exact hck.trans (hs9_saved k hk1 hk2)
  have hfc2_mem_outside : ∀ p, ¬spec.writable m a p → ¬stack e p → fc2.mem.read8 p = m p := by
    intro p hnw hnst
    have hfc2_u := hGC2.unchanged p hnw (fun h => h) (fun hst => hnst (hc2Stack_sub p hst))
    change (project eC2 fc2 evsC2).after p = m p
    rw [hfc2_u, hs9_mem, hfc1_mem_noStack p hnst]
  have hfc2_perm : ∀ p, fc2.mem.perm p = s0.mem.perm p := fun p => (hPermC2 p).trans (hs9_mem ▸ hfc1_perm p)
  have hfc2_lazy : ∀ p, s0.mem.isLazyFree p = false → fc2.mem.isLazyFree p = false :=
    fun p hp => hLazyC2 p (hs9_mem ▸ hfc1_lazy p hp)
  have hfc2_load : e.prog.CodeLoaded fc2.mem := by
    refine codeLoaded_of_mem_eq hadm.loaded (fun i hi => ?_) hfc2_perm hfc2_lazy
    rw [hadm.memory (e.prog.base + BitVec.ofNat 64 i)]
    apply hfc2_mem_outside
    · have himg : image e (e.prog.base + BitVec.ofNat 64 i) := by
        have hb : e.prog.base = e.base := by rw [hProg]; rfl
        have hlen : e.prog.code.length = bytes0.size := by rw [hProg, ofWords_code_length]; rfl
        unfold image Within; rw [hb]
        have htoNat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
          have hpl := hadm.placed; rw [hText] at hpl
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by rw [hlen] at hi; omega)]
        rw [htoNat, hText]; rw [hlen] at hi; omega
      exact fun hw => hadm.dataApart _ hw himg
    · have himg : image e (e.prog.base + BitVec.ofNat 64 i) := by
        have hb : e.prog.base = e.base := by rw [hProg]; rfl
        have hlen : e.prog.code.length = bytes0.size := by rw [hProg, ofWords_code_length]; rfl
        unfold image Within; rw [hb]
        have htoNat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
          have hpl := hadm.placed; rw [hText] at hpl
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by rw [hlen] at hi; omega)]
        rw [htoNat, hText]; rw [hlen] at hi; omega
      exact fun hst => (hadm.stackApart _ hst).1 himg
  -- Step 9: i9 (ldp x29, x30, [sp], #48) at 36 (word 9)
  have hf9 : e.prog.fetchMem fc2.mem fc2.pc = some i9 := by
    rw [hfc2_pc]; simpa [callerLinkedArr, dec9] using hfetchAt ⟨9, by omega⟩ fc2.mem (hProg ▸ hfc2_load)
  have hfc2_cr48 : fc2.mem.canRead (s0.sp - 48#64) 8 = true := by
    refine canRead_of_perm_mono hfc2_perm hfc2_lazy (s0.sp - 48#64) 8 ?_
    exact canRead8_of_canRead1 s0.mem (s0.sp - 48#64) fun j hj => by
      have ha : s0.sp - 48#64 + BitVec.ofNat 64 j = s0.sp - 64#64 + BitVec.ofNat 64 (16 + j) := bv64_sub_add_j s0.sp 64 48 16 j rfl
      rw [ha]; exact (hadm.stackPerm _ (hstackIn (16 + j) (by omega))).1
  have hfc2_cr40 : fc2.mem.canRead (s0.sp - 40#64) 8 = true := by
    refine canRead_of_perm_mono hfc2_perm hfc2_lazy (s0.sp - 40#64) 8 ?_
    exact canRead8_of_canRead1 s0.mem (s0.sp - 40#64) fun j hj => by
      have ha : s0.sp - 40#64 + BitVec.ofNat 64 j = s0.sp - 64#64 + BitVec.ofNat 64 (24 + j) := bv64_sub_add_j s0.sp 64 40 24 j rfl
      rw [ha]; exact (hadm.stackPerm _ (hstackIn (24 + j) (by omega))).1
  have hfc2_not_stack2 : ∀ off, 16 ≤ off → off < 64 → ¬stack eC2 (s0.sp - 64#64 + BitVec.ofNat 64 off) := by
    intro off hge hlt hst
    unfold stack at hst; dsimp only [eC2] at hst; rw [hs9_sp] at hst
    have h1 : (s0.sp - 64#64 + BitVec.ofNat 64 off).toNat = s0.sp.toNat - 64 + off := bv64_sub64_add_off_toNat s0.sp hsp64 off (by omega)
    have h2 : (s0.sp - 48#64).toNat = s0.sp.toNat - 48 := bv64_sub48_toNat s0.sp hsp64
    rw [h1, h2] at hst; omega
  have hfc2_read_x29 : fc2.mem.read64 (s0.sp - 48#64) = s0.readReg64 (argReg 29) := by
    have hsame : ∀ k < 8, fc2.mem.read8 (s0.sp - 48#64 + BitVec.ofNat 64 k) =
        fc1.mem.read8 (s0.sp - 48#64 + BitVec.ofNat 64 k) := by
      intro k hk
      have ha : s0.sp - 48#64 + BitVec.ofNat 64 k = s0.sp - 64#64 + BitVec.ofNat 64 (16 + k) := bv64_sub_add_j s0.sp 64 48 16 k rfl
      have hst : stack e (s0.sp - 64#64 + BitVec.ofNat 64 (16 + k)) := hstackIn (16 + k) (by omega)
      have hnw : ¬spec.writable m a (s0.sp - 48#64 + BitVec.ofNat 64 k) := fun hw =>
        (hadm.stackApart _ hst).2.2 (ha ▸ hw)
      have hnst2 : ¬stack eC2 (s0.sp - 48#64 + BitVec.ofNat 64 k) :=
        ha ▸ hfc2_not_stack2 (16 + k) (by omega) (by omega)
      rw [← hs9_mem]; exact hGC2.unchanged _ hnw (fun h => h) hnst2
    have hreq : fc2.mem.read64 (s0.sp - 48#64) = fc1.mem.read64 (s0.sp - 48#64) := by
      unfold Arm64.Memory.read64; dsimp only
      have h0 : fc2.mem.read8 (s0.sp - 48#64 + 0#64) = fc1.mem.read8 (s0.sp - 48#64 + 0#64) := hsame 0 (by omega)
      rw [h0, hsame 1 (by omega), hsame 2 (by omega), hsame 3 (by omega),
        hsame 4 (by omega), hsame 5 (by omega), hsame 6 (by omega), hsame 7 (by omega)]
    exact hreq.trans hfc1_read_x29
  have hfc2_read_x30 : fc2.mem.read64 (s0.sp - 40#64) = s0.readReg64 (argReg 30) := by
    have hsame : ∀ k < 8, fc2.mem.read8 (s0.sp - 40#64 + BitVec.ofNat 64 k) =
        fc1.mem.read8 (s0.sp - 40#64 + BitVec.ofNat 64 k) := by
      intro k hk
      have ha : s0.sp - 40#64 + BitVec.ofNat 64 k = s0.sp - 64#64 + BitVec.ofNat 64 (24 + k) := bv64_sub_add_j s0.sp 64 40 24 k rfl
      have hst : stack e (s0.sp - 64#64 + BitVec.ofNat 64 (24 + k)) := hstackIn (24 + k) (by omega)
      have hnw : ¬spec.writable m a (s0.sp - 40#64 + BitVec.ofNat 64 k) := fun hw =>
        (hadm.stackApart _ hst).2.2 (ha ▸ hw)
      have hnst2 : ¬stack eC2 (s0.sp - 40#64 + BitVec.ofNat 64 k) :=
        ha ▸ hfc2_not_stack2 (24 + k) (by omega) (by omega)
      rw [← hs9_mem]; exact hGC2.unchanged _ hnw (fun h => h) hnst2
    have hreq : fc2.mem.read64 (s0.sp - 40#64) = fc1.mem.read64 (s0.sp - 40#64) := by
      unfold Arm64.Memory.read64; dsimp only
      have h0 : fc2.mem.read8 (s0.sp - 40#64 + 0#64) = fc1.mem.read8 (s0.sp - 40#64 + 0#64) := hsame 0 (by omega)
      rw [h0, hsame 1 (by omega), hsame 2 (by omega), hsame 3 (by omega),
        hsame 4 (by omega), hsame 5 (by omega), hsame 6 (by omega), hsame 7 (by omega)]
    exact hreq.trans hfc1_read_x30
  obtain ⟨s10, hs10_def⟩ : ∃ s10, s10 = e.prog.evalInst i9 fc2 := ⟨_, rfl⟩
  have hs10_eq : s10 = (((fc2.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64
      (.gpr 30#5) (s0.readReg64 (argReg 30))).advancePC := by
    rw [hs10_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i9, execLdp]
    have hspA : checkAddrSPAligned fc2 (.PostIndex .sp 48#64) = true := by
      unfold checkAddrSPAligned AddrMode.baseReg; change fc2.spAligned = true
      unfold Arm64.State.spAligned; rw [hfc2_sp]; exact hsp48_aligned
    have hea : evalAddrMode fc2 (.PostIndex .sp 48#64) = (s0.sp - 48#64, some (.sp, s0.sp)) := by
      simp [evalAddrMode, State.readReg64, hfc2_sp, bv64_sub48_add48]
    simp only [hspA, hea, Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes,
      hsub48_8, hfc2_cr48, hfc2_cr40, Arm64.Memory.readSized, hfc2_read_x29, hfc2_read_x30, argReg]
    rfl
  have hs10_run : s10.status = .Running := by rw [hs10_eq]; exact hfc2_run
  have hs10_pc : s10.pc = e.base + 40#64 := by
    rw [hs10_eq]; simp only [State.advancePC, State.writeReg64, hfc2_pc]; exact bv64_add_add e.base 36#64 4#64 40#64 rfl
  have hs10_sp : s10.sp = s0.sp := by
    rw [hs10_eq]; simp [State.advancePC, State.writeReg64]
  have hs10_mem : s10.mem = fc2.mem := by rw [hs10_eq]; rfl
  -- Step 10: i10 (ret) at 40 (word 10)
  have hf10 : e.prog.fetchMem s10.mem s10.pc = some i10 := by
    rw [hs10_pc, hs10_mem]; simpa [callerLinkedArr, dec10] using hfetchAt ⟨10, by omega⟩ fc2.mem (hProg ▸ hfc2_load)
  obtain ⟨f, hf_def⟩ : ∃ f, f = e.prog.evalInst i10 s10 := ⟨_, rfl⟩
  have hf_eq : f = s10.setPC (s10.readReg64 (.gpr 30#5)) := hf_def
  have hf_run : f.status = .Running := by rw [hf_eq]; exact hs10_run
  have hf_mem : f.mem = fc2.mem := by rw [hf_eq]; exact hs10_mem
  have hf_pc : f.pc = Contract.ret e := by
    rw [hf_eq, hs10_eq]
    change (((fc2.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64
      (.gpr 30#5) (s0.readReg64 (argReg 30))).advancePC.readReg64 (.gpr 30#5) = Contract.ret e
    rw [readReg64_advancePC, writeReg64_readReg64_same _ 30#5 (by decide)]; rfl
  have hf_sp : f.sp = s0.sp := by
    rw [hf_eq, hs10_eq]; simp [State.setPC, State.advancePC, State.writeReg64]
  have hf_x0 : (f.readReg64 (argReg 0)).toNat = Status.OK := by
    rw [hf_eq, hs10_eq, readReg64_setPC, readReg64_advancePC]
    change BitVec.toNat ((((fc2.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64
      (.gpr 30#5) (s0.readReg64 (argReg 30))).readReg64 (.gpr 0#5)) = Status.OK
    rw [writeReg64_readReg64_diff _ 30#5 0#5 _ (by decide),
      writeReg64_readReg64_diff _ 29#5 0#5 _ (by decide)]
    exact hfc2_x0
  have hf_saved : (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = s0.readReg64 (argReg k)) ∧
      f.readReg64 (argReg 18) = s0.readReg64 (argReg 18) := by
    have h18 : f.readReg64 (argReg 18) = s0.readReg64 (argReg 18) := by
      rw [hf_eq, hs10_eq, readReg64_setPC, readReg64_advancePC]
      change (((fc2.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64
        (.gpr 30#5) (s0.readReg64 (argReg 30))).readReg64 (.gpr 18#5) = s0.readReg64 (argReg 18)
      rw [writeReg64_readReg64_diff _ 30#5 18#5 _ (by decide),
        writeReg64_readReg64_diff _ 29#5 18#5 _ (by decide)]
      exact hfc2_saved 18 (by omega) (by omega)
    refine ⟨fun k hk1 hk2 => ?_, h18⟩
    by_cases hk29 : k = 29
    · subst hk29
      rw [hf_eq, hs10_eq, readReg64_setPC, readReg64_advancePC]
      change (((fc2.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64
        (.gpr 30#5) (s0.readReg64 (argReg 30))).readReg64 (.gpr 29#5) = s0.readReg64 (argReg 29)
      rw [writeReg64_readReg64_diff _ 30#5 29#5 _ (by decide),
        writeReg64_readReg64_same _ 29#5 (by decide)]
    · have hne29 : BitVec.ofNat 5 k ≠ 29#5 := by
        intro heq; have hn := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)] at hn; omega
      have hne30 : BitVec.ofNat 5 k ≠ 30#5 := by
        intro heq; have hn := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)] at hn; omega
      rw [hf_eq, hs10_eq, readReg64_setPC, readReg64_advancePC]
      change (((fc2.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64
        (.gpr 30#5) (s0.readReg64 (argReg 30))).readReg64 (.gpr (BitVec.ofNat 5 k)) = s0.readReg64 (argReg k)
      rw [writeReg64_readReg64_diff _ 30#5 (BitVec.ofNat 5 k) _ hne30,
        writeReg64_readReg64_diff _ 29#5 (BitVec.ofNat 5 k) _ hne29]
      exact hfc2_saved k (by omega) (by omega)
  let evsEnd : List Event := [e.mkEvent i9 fc2, e.mkEvent i10 s10]
  have hw10 : DWalk e.prog e.mkEvent 0 s10 f [e.mkEvent i10 s10] :=
    hf_def ▸ .last hs10_run hf10 (by simp [i10, isReturn]) (hf_def ▸ hf_run)
  have hw9 : DWalk e.prog e.mkEvent 0 fc2 f evsEnd :=
    dwalk_flat_step hfc2_run hf9 (by simp [i9, isReturn]) (by simp [i9, isCall]) (hs10_def ▸ hw10)
  have hwC2_lifted : DWalk e.prog e.mkEvent 1 s9 f (evsC2 ++ evsEnd) := by
    rw [hProg, hMkEv]
    exact dwalk_compose_call (Nat.le_refl 1) hwC2_mk (by rw [← hProg, ← hMkEv]; exact hw9)
  have hw8 : DWalk e.prog e.mkEvent 0 s8 f (e.mkEvent i8 s8 :: (evsC2 ++ evsEnd)) :=
    .step hs8_run hf8 (by simp [i8, isReturn]) (by rw [depthAfter_call 0 (by simp [i8, isCall])]; exact hs9_def ▸ hwC2_lifted)
  have hw7 : DWalk e.prog e.mkEvent 0 s7 f (e.mkEvent i7 s7 :: e.mkEvent i8 s8 :: (evsC2 ++ evsEnd)) :=
    dwalk_flat_step hs7_run hf7 (by simp [i7, isReturn]) (by simp [i7, isCall]) (hs8_def ▸ hw8)
  have hw0 := hw_lift f (e.mkEvent i7 s7 :: e.mkEvent i8 s8 :: (evsC2 ++ evsEnd)) hw7
  let evs := evsPre ++ (e.mkEvent i7 s7 :: e.mkEvent i8 s8 :: (evsC2 ++ evsEnd))
  have hs9_read_val48 : s9.mem.read8 (addr (a.validator + 48)) = m (addr (a.validator + 48)) := by
    rw [hs9_mem]
    exact hfc1_mem_noStack _ (fun hst => (hadm.stackApart _ hst).2.1 (by
      change Within a.validator 128 (addr (a.validator + 48))
      unfold Within; have hv := hEnt.2.1; unfold Fits at hv
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
  have hcomp_eq : HasCompoundingWithdrawalCredential.hasCompoundingBool s9.mem.read8 c2Args =
      hasExecutionBool m a := by
    rw [hasExecutionBool_eq_or, heth1_false, Bool.false_or,
      HasCompoundingWithdrawalCredential.hasCompoundingBool_eq,
      HasCompoundingWithdrawalCredential.hasCompoundingBool_eq]
    simp [c2Args, hs9_read_val48]
  have hHoldsOut : HoldsU64 f.mem.read8 a.out (if hasExecutionBool m a then 1 else 0) := by
    rw [← hcomp_eq, hf_mem]; exact hGC2.result.2
  have hUnchanged : ∀ p, ¬spec.writable m a p → ¬stack e p → f.mem.read8 p = m p := by
    intro p hnw hnst; rw [hf_mem]; exact hfc2_mem_outside p hnw hnst
  have ha7 : e.mkEvent i7 s7 = ⟨s7.pc, s7.sp,
      [{ write := false, address := s0.sp - 32#64, bytes := 8 },
       { write := false, address := s0.sp - 24#64, bytes := 8 }], none⟩ := by
    rw [hMkEv]; simp [mkEvent, i7, dataAccesses, evalAddrMode, State.readReg64, hs7_sp, hsub32_8, hsub32_16, MemWidth.bytes]
  have ha8 : e.mkEvent i8 s8 = { pc := s8.pc, low := s8.sp, accesses := [], target := some c2Base } := by
    rw [hMkEv]; simp only [mkEvent, i8, dataAccesses]
    have ht : s8.pc + ((callImm (e.base + 32#64) c2Base).signExtend 64 <<< 2) = c2Base := by
      rw [hs8_pc, hReach2]; bv_omega
    rw [ht]
  have ha9 : e.mkEvent i9 fc2 = ⟨fc2.pc, fc2.sp,
      [{ write := false, address := s0.sp - 48#64, bytes := 8 },
       { write := false, address := s0.sp - 40#64, bytes := 8 }], none⟩ := by
    rw [hMkEv]; simp [mkEvent, i9, dataAccesses, evalAddrMode, State.readReg64, hfc2_sp, hsub48_8, MemWidth.bytes]
  have ha10 : e.mkEvent i10 s10 = { pc := s10.pc, low := s10.sp, accesses := [], target := none } := by rw [hMkEv]; rfl
  have hs48_16 : s9.sp - 16#64 = s0.sp - 64#64 := by rw [hs9_sp]; exact bv64_sub48_sub16 s0.sp
  have hs48_8 : s9.sp - 8#64 = s0.sp - 56#64 := by rw [hs9_sp]; exact bv64_sub48_sub8 s0.sp
  have hAccR : (evs.flatMap Event.accesses).filter (fun da => da.write == false) =
      [{ write := false, address := addr (a.validator + 48), bytes := 1 },
       { write := false, address := s0.sp - 16#64, bytes := 8 },
       { write := false, address := s0.sp - 32#64, bytes := 8 },
       { write := false, address := s0.sp - 24#64, bytes := 8 },
       { write := false, address := addr (a.validator + 48), bytes := 1 },
       { write := false, address := s0.sp - 64#64, bytes := 8 },
       { write := false, address := s0.sp - 56#64, bytes := 8 },
       { write := false, address := s0.sp - 48#64, bytes := 8 },
       { write := false, address := s0.sp - 40#64, bytes := 8 }] := by
    dsimp only [evs]
    rw [List.flatMap_append, List.filter_append, hPre_reads]
    dsimp only [evsEnd, s0]
    simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_nil,
      List.filter_cons, List.filter_append, List.filter_nil, ha7, ha8, ha9, ha10]
    rw [hReadsC2, hs9_x0, hadd48, hs48_16, hs48_8]; rfl
  have hAccW : (evs.flatMap Event.accesses).filter (fun da => da.write == true) =
      [{ write := true, address := s0.sp - 48#64, bytes := 8 },
       { write := true, address := s0.sp - 40#64, bytes := 8 },
       { write := true, address := s0.sp - 32#64, bytes := 8 },
       { write := true, address := s0.sp - 24#64, bytes := 8 },
       { write := true, address := s0.sp - 16#64, bytes := 8 },
       { write := true, address := s0.sp - 64#64, bytes := 8 },
       { write := true, address := s0.sp - 56#64, bytes := 8 },
       { write := true, address := addr a.out, bytes := 8 }] := by
    dsimp only [evs]
    rw [List.flatMap_append, List.filter_append, hPre_writes]
    dsimp only [evsEnd, s0]
    simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_nil,
      List.filter_cons, List.filter_append, List.filter_nil, ha7, ha8, ha9, ha10]
    rw [hWritesC2, hs9_x1, hs48_16, hs48_8]; rfl
  have hDataR : dataBytes e false evs =
      (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
        [addr (a.validator + 48)]
      else
        [addr (a.validator + 48), addr (a.validator + 48)]).filter
        (fun p => !decide (stack e p) && !decide (image e p)) := by
    unfold dataBytes; rw [hAccR, heth1_false]
    have hs16 : s0.sp - 16#64 = s0.sp - 64#64 + BitVec.ofNat 64 48 := bv64_sub_eq_sub64_add s0.sp 16 48 rfl
    have hs24 : s0.sp - 24#64 = s0.sp - 64#64 + BitVec.ofNat 64 40 := bv64_sub_eq_sub64_add s0.sp 24 40 rfl
    have hs32 : s0.sp - 32#64 = s0.sp - 64#64 + BitVec.ofNat 64 32 := bv64_sub_eq_sub64_add s0.sp 32 32 rfl
    have hs40 : s0.sp - 40#64 = s0.sp - 64#64 + BitVec.ofNat 64 24 := bv64_sub_eq_sub64_add s0.sp 40 24 rfl
    have hs48 : s0.sp - 48#64 = s0.sp - 64#64 + BitVec.ofNat 64 16 := bv64_sub_eq_sub64_add s0.sp 48 16 rfl
    have hs56 : s0.sp - 56#64 = s0.sp - 64#64 + BitVec.ofNat 64 8 := bv64_sub_eq_sub64_add s0.sp 56 8 rfl
    have hs64 : s0.sp - 64#64 = s0.sp - 64#64 + BitVec.ofNat 64 0 := bv64_sub_eq_sub64_add s0.sp 64 0 rfl
    have hf16 := hStackFilter 48 (by omega) 8 (by omega)
    have hf24 := hStackFilter 40 (by omega) 8 (by omega)
    have hf32 := hStackFilter 32 (by omega) 8 (by omega)
    have hf40 := hStackFilter 24 (by omega) 8 (by omega)
    have hf48 := hStackFilter 16 (by omega) 8 (by omega)
    have hf56 := hStackFilter 8 (by omega) 8 (by omega)
    have hf64 := hStackFilter 0 (by omega) 8 (by omega)
    rw [← hs16] at hf16; rw [← hs24] at hf24; rw [← hs32] at hf32
    rw [← hs40] at hf40; rw [← hs48] at hf48; rw [← hs56] at hf56; rw [← hs64] at hf64
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, DataAccess.addresses, List.filter_append,
      hf16, hf24, hf32, hf40, hf48, hf56, hf64, List.append_nil]
    simp [← List.filter_append]
  have hDataW : dataBytes e true evs =
      ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j)).filter
        (fun p => !decide (stack e p) && !decide (image e p)) := by
    unfold dataBytes; rw [hAccW]
    have hs16 : s0.sp - 16#64 = s0.sp - 64#64 + BitVec.ofNat 64 48 := bv64_sub_eq_sub64_add s0.sp 16 48 rfl
    have hs24 : s0.sp - 24#64 = s0.sp - 64#64 + BitVec.ofNat 64 40 := bv64_sub_eq_sub64_add s0.sp 24 40 rfl
    have hs32 : s0.sp - 32#64 = s0.sp - 64#64 + BitVec.ofNat 64 32 := bv64_sub_eq_sub64_add s0.sp 32 32 rfl
    have hs40 : s0.sp - 40#64 = s0.sp - 64#64 + BitVec.ofNat 64 24 := bv64_sub_eq_sub64_add s0.sp 40 24 rfl
    have hs48 : s0.sp - 48#64 = s0.sp - 64#64 + BitVec.ofNat 64 16 := bv64_sub_eq_sub64_add s0.sp 48 16 rfl
    have hs56 : s0.sp - 56#64 = s0.sp - 64#64 + BitVec.ofNat 64 8 := bv64_sub_eq_sub64_add s0.sp 56 8 rfl
    have hs64 : s0.sp - 64#64 = s0.sp - 64#64 + BitVec.ofNat 64 0 := bv64_sub_eq_sub64_add s0.sp 64 0 rfl
    have hf16 := hStackFilter 48 (by omega) 8 (by omega)
    have hf24 := hStackFilter 40 (by omega) 8 (by omega)
    have hf32 := hStackFilter 32 (by omega) 8 (by omega)
    have hf40 := hStackFilter 24 (by omega) 8 (by omega)
    have hf48 := hStackFilter 16 (by omega) 8 (by omega)
    have hf56 := hStackFilter 8 (by omega) 8 (by omega)
    have hf64 := hStackFilter 0 (by omega) 8 (by omega)
    rw [← hs16] at hf16; rw [← hs24] at hf24; rw [← hs32] at hf32
    rw [← hs40] at hf40; rw [← hs48] at hf48; rw [← hs56] at hf56; rw [← hs64] at hf64
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, DataAccess.addresses, List.filter_append,
      hf16, hf24, hf32, hf40, hf48, hf56, hf64, List.nil_append, List.append_nil]
  have hReadsMem : ∀ p ∈ dataBytes e false evs, spec.readable m a p ∨ spec.writable m a p := by
    intro p hp
    rw [hDataR, heth1_false] at hp
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨rfl | rfl, _⟩ <;> ·
      left
      change Within a.validator 128 (addr (a.validator + 48))
      unfold Within; have := hEnt.2.1; unfold Fits at this
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hWritesMem : ∀ p ∈ dataBytes e true evs, spec.writable m a p := by
    intro p hp
    rw [hDataW] at hp
    simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
    change Within a.out 8 (addr a.out + BitVec.ofNat 64 j)
    unfold Within; have := hEnt.2.2.2.1; unfold Fits at this
    simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.out + j < 2 ^ 64)]; omega
  have hCallsEq : calls e evs =
      (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
        ["lantern_has_eth1_withdrawal_credential"]
      else
        ["lantern_has_eth1_withdrawal_credential",
         "lantern_has_compounding_withdrawal_credential",
         "lantern_is_compounding_withdrawal_credential"]) := by
    have hc2_fm : evsC2.filterMap (fun ev => ev.target.map e.calleeName) =
        ["lantern_is_compounding_withdrawal_credential"] := by
      have aux : ∀ l : List Event, (∀ ev ∈ l, ev.target = none ∨ ev.target = some c3Base) →
          l.filterMap (fun ev => ev.target.map e.calleeName) =
          (l.filterMap fun ev => ev.target).map e.calleeName := by
        intro l hl
        induction l with
        | nil => rfl
        | cons x xs ih =>
          rcases hl x (List.mem_cons_self ..) with hx | hx <;>
            simp [hx, ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))]
      rw [aux evsC2 hTgtC2, hFmC2]
      simp [hC3Name]
    unfold calls; dsimp only [evs]
    rw [List.filterMap_append, hPre_calls]
    dsimp only [evsEnd]
    simp [List.filterMap_append, ha7, ha8, ha9, ha10, hc2_fm, hC2Name, heth1_false]
  have hStackUse : stackUse e evs ≤ 64 := by
    apply stackUse_le_of_all
    intro ev hev
    simp only [evs, List.mem_append] at hev
    rcases hev with hevPre | hevRest
    · exact hPre_low ev hevPre
    · simp only [evsEnd, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hevRest
      rcases hevRest with rfl | rfl | hev2 | rfl | rfl
      · rw [ha7, hs7_sp]; dsimp only [s0]; rw [sub_sub_48_toNat]; omega
      · rw [ha8, hs8_sp]; dsimp only [s0]; rw [sub_sub_48_toNat]; omega
      · rcases hLowC2 ev hev2 with hlow | hlow
        · rw [hlow, hs9_sp]; dsimp only [s0]; rw [sub_sub_48_toNat]; omega
        · rw [hlow, hs9_sp]; dsimp only [s0]
          rw [bv64_sub48_sub16 e.state.sp, sub_sub_64_toNat]; omega
      · rw [ha9, hfc2_sp]; dsimp only [s0]; rw [sub_sub_48_toNat]; omega
      · rw [ha10, hs10_sp]; dsimp only [s0]; rw [sub_self_toNat]; omega
  have hLenEq : evs.length = stepBound m a := by
    dsimp only [evs, evsEnd, stepBound]; simp [hPre_len, hLenC2, heth1_false]
  exact ⟨f, evs, hw0, ⟨hf_pc, hf_sp, hf_saved.1, hf_saved.2⟩, hf_x0, hHoldsOut,
    hUnchanged, hReadsMem, hWritesMem, fun c hc => by
      rw [hCallsEq, heth1_false] at hc
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> simp [spec],
    hStackUse, Nat.le_of_eq hLenEq, hDataR, hDataW, hCallsEq, hLenEq⟩

private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hFix : fixEnv e)
    (hadm : Admissible (argsList a) 64 (spec.readable m a) (spec.writable m a) e m)
    (hEnt : spec.entry m a) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      Returned e f ∧
      (f.readReg64 (argReg 0)).toNat = Status.OK ∧
      HoldsU64 f.mem.read8 a.out (if hasExecutionBool m a then 1 else 0) ∧
      (∀ p, ¬spec.writable m a p → ¬stack e p → f.mem.read8 p = m p) ∧
      (∀ p ∈ dataBytes e false evs, spec.readable m a p ∨ spec.writable m a p) ∧
      (∀ p ∈ dataBytes e true evs, spec.writable m a p) ∧
      (∀ c ∈ calls e evs, c ∈ spec.callees) ∧
      stackUse e evs ≤ 64 ∧
      evs.length ≤ stepBound m a ∧
      dataBytes e false evs =
        (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
          [addr (a.validator + 48)]
        else
          [addr (a.validator + 48), addr (a.validator + 48)]).filter
          (fun p => !decide (stack e p) && !decide (image e p)) ∧
      dataBytes e true evs =
        ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j)).filter
          (fun p => !decide (stack e p) && !decide (image e p)) ∧
      calls e evs =
        (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
          ["lantern_has_eth1_withdrawal_credential"]
        else
          ["lantern_has_eth1_withdrawal_credential",
           "lantern_has_compounding_withdrawal_credential",
           "lantern_is_compounding_withdrawal_credential"]) ∧
      evs.length = stepBound m a := by
  by_cases heth1 : HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ = true
  · exact eval_branch1 e m a hFix hadm hEnt heth1
  · have heth1_false : HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ = false := by
      cases hb : HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩
      · rfl
      · exact absurd hb heth1
    exact eval_branch2 e m a hFix hadm hEnt heth1_false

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
  intro e1 e2 m1 m2 a f1 f2 r1 r2 he1 he2 hadm1 hadm2 hpub hmemPub hex1 hex2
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
  have hm48 : m1 (addr (a.validator + 48)) = m2 (addr (a.validator + 48)) := by
    apply hmemPub
    · change Within a.validator 128 (addr (a.validator + 48))
      unfold Within; have := he1.2.1; unfold Fits at this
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
private def wC2Base : BitVec 64 := 0x3000#64
private def wC3Base : BitVec 64 := 0x4000#64
private def wSp : BitVec 64 := 0x400000#64
private def wArgs : Args := ⟨0x200000, 0x200100⟩

private def wProg : Arm64.Program := Arm64.Program.ofWords wBase (linkedWords wBase wC1Base wC2Base)
private def wC1Prog : Arm64.Program :=
  Arm64.Program.ofWords wC1Base Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.words0.toList
private def wC2Prog : Arm64.Program :=
  Arm64.Program.ofWords wC2Base
    (Lantern.Proofs.ARM64.lantern_has_compounding_withdrawal_credential.linkedWords wC2Base wC3Base)
private def wC3Prog : Arm64.Program :=
  Arm64.Program.ofWords wC3Base
    Lantern.Proofs.ARM64.lantern_is_compounding_withdrawal_credential.imageWords

private def wMem : Arm64.Memory :=
  { cells := fun p =>
      if Within wArgs.validator 128 p then some (some Perm.rw, 0#8)
      else if Within wArgs.out 8 p then some (some Perm.rw, 0#8)
      else if Within (wSp.toNat - 64) 64 p then some (some Perm.rw, 0#8)
      else if Within wC1Base.toNat
          Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.bytes0.size p then
        (mkCodeMem wC1Base wC1Prog).cells p
      else if Within wC2Base.toNat
          Lantern.Models.ARM64.lantern_has_compounding_withdrawal_credential.bytes0.size p then
        (mkCodeMem wC2Base wC2Prog).cells p
      else if Within wC3Base.toNat
          Lantern.Models.ARM64.lantern_is_compounding_withdrawal_credential.bytes0.size p then
        (mkCodeMem wC3Base wC3Prog).cells p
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
  calleeName := fun p =>
    if p = wC1Base then "lantern_has_eth1_withdrawal_credential"
    else if p = wC2Base then "lantern_has_compounding_withdrawal_credential"
    else if p = wC3Base then "lantern_is_compounding_withdrawal_credential"
    else ""
  mkEvent := mkEvent
  stackBytes := 64
  entryOffset := 0

private theorem wProg_loaded : wProg.CodeLoaded wMem := by
  have hbaseLoad := mkCodeMem_codeLoaded wBase (callerLinkedArr wBase wC1Base wC2Base) (by decide) (by decide)
  have heqProg : Arm64.Program.ofWords wBase (callerLinkedArr wBase wC1Base wC2Base).toList = wProg := rfl
  rw [heqProg] at hbaseLoad
  unfold Arm64.Program.CodeLoaded at hbaseLoad ⊢
  refine ⟨hbaseLoad.1, hbaseLoad.2.1, fun i hi => ?_⟩
  have hi64 : i < 64 := by
    have hlen : wProg.code.length = 64 := by rw [wProg, ofWords_code_length]; rfl
    rwa [hlen] at hi
  have haddr : (wProg.base + BitVec.ofNat 64 i).toNat = 0x1000 + i := by
    change (wBase + BitVec.ofNat 64 i).toNat = 0x1000 + i
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      show wBase.toNat = 0x1000 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hc1 : ¬Within wArgs.validator 128 (wProg.base + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc2 : ¬Within wArgs.out 8 (wProg.base + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc3 : ¬Within (wSp.toNat - 64) 64 (wProg.base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wSp.toNat = 0x400000 from rfl]; omega
  have hc4 : ¬Within wC1Base.toNat
      Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.bytes0.size
      (wProg.base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC1Base.toNat = 0x2000 from rfl]; omega
  have hc5 : ¬Within wC2Base.toNat
      Lantern.Models.ARM64.lantern_has_compounding_withdrawal_credential.bytes0.size
      (wProg.base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC2Base.toNat = 0x3000 from rfl]; omega
  have hc6 : ¬Within wC3Base.toNat
      Lantern.Models.ARM64.lantern_is_compounding_withdrawal_credential.bytes0.size
      (wProg.base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC3Base.toNat = 0x4000 from rfl]; omega
  have hpt := hbaseLoad.2.2 i hi
  have hcell : wMem.cells (wProg.base + BitVec.ofNat 64 i) =
      (mkCodeMem wBase wProg).cells (wProg.base + BitVec.ofNat 64 i) := by
    simp [wMem, hc1, hc2, hc3, hc4, hc5, hc6]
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
  have hc2 : ¬Within wArgs.out 8 (wC1Prog.base + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc3 : ¬Within (wSp.toNat - 64) 64 (wC1Prog.base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wSp.toNat = 0x400000 from rfl]; omega
  have hc4 : Within wC1Base.toNat
      Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.bytes0.size
      (wC1Prog.base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC1Base.toNat = 0x2000 from rfl]
    change 0x2000 ≤ 0x2000 + i ∧ 0x2000 + i < 0x2000 + 24; omega
  have hpt := hbaseLoad.2.2 i hi
  have hcell : wMem.cells (wC1Prog.base + BitVec.ofNat 64 i) =
      (mkCodeMem wC1Base wC1Prog).cells (wC1Prog.base + BitVec.ofNat 64 i) := by
    simp [wMem, hc1, hc2, hc3, hc4]
  change wMem.read8 (wC1Prog.base + BitVec.ofNat 64 i) = wC1Prog.code[i] ∧
    wMem.perm (wC1Prog.base + BitVec.ofNat 64 i) = some Perm.rx ∧
    wMem.isLazyFree (wC1Prog.base + BitVec.ofNat 64 i) = false
  exact ⟨by rw [Arm64.Memory.read8, hcell]; exact hpt.1,
    by rw [Arm64.Memory.perm, hcell]; exact hpt.2.1,
    by rw [Arm64.Memory.isLazyFree, hcell]; exact hpt.2.2⟩

private theorem wC2Prog_loaded : wC2Prog.CodeLoaded wMem := by
  have hbaseLoad := mkCodeMem_codeLoaded wC2Base (c2LinkedArr wC2Base wC3Base) (by decide) (by decide)
  have heqProg : Arm64.Program.ofWords wC2Base (c2LinkedArr wC2Base wC3Base).toList = wC2Prog := rfl
  rw [heqProg] at hbaseLoad
  unfold Arm64.Program.CodeLoaded at hbaseLoad ⊢
  refine ⟨hbaseLoad.1, hbaseLoad.2.1, fun i hi => ?_⟩
  have hi24 : i < 24 := by
    have hlen : wC2Prog.code.length = 24 := by rw [wC2Prog, ofWords_code_length]; rfl
    rwa [hlen] at hi
  have haddr : (wC2Prog.base + BitVec.ofNat 64 i).toNat = 0x3000 + i := by
    change (wC2Base + BitVec.ofNat 64 i).toNat = 0x3000 + i
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      show wC2Base.toNat = 0x3000 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hc1 : ¬Within wArgs.validator 128 (wC2Prog.base + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc2 : ¬Within wArgs.out 8 (wC2Prog.base + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc3 : ¬Within (wSp.toNat - 64) 64 (wC2Prog.base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wSp.toNat = 0x400000 from rfl]; omega
  have hc4 : ¬Within wC1Base.toNat
      Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.bytes0.size
      (wC2Prog.base + BitVec.ofNat 64 i) := by
    unfold Within
    rw [haddr, show wC1Base.toNat = 0x2000 from rfl,
      show Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.bytes0.size = 24 from rfl]
    omega
  have hc5 : Within wC2Base.toNat
      Lantern.Models.ARM64.lantern_has_compounding_withdrawal_credential.bytes0.size
      (wC2Prog.base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC2Base.toNat = 0x3000 from rfl]
    change 0x3000 ≤ 0x3000 + i ∧ 0x3000 + i < 0x3000 + 24; omega
  have hpt := hbaseLoad.2.2 i hi
  have hcell : wMem.cells (wC2Prog.base + BitVec.ofNat 64 i) =
      (mkCodeMem wC2Base wC2Prog).cells (wC2Prog.base + BitVec.ofNat 64 i) := by
    simp [wMem, hc1, hc2, hc3, hc4, hc5]
  change wMem.read8 (wC2Prog.base + BitVec.ofNat 64 i) = wC2Prog.code[i] ∧
    wMem.perm (wC2Prog.base + BitVec.ofNat 64 i) = some Perm.rx ∧
    wMem.isLazyFree (wC2Prog.base + BitVec.ofNat 64 i) = false
  exact ⟨by rw [Arm64.Memory.read8, hcell]; exact hpt.1,
    by rw [Arm64.Memory.perm, hcell]; exact hpt.2.1,
    by rw [Arm64.Memory.isLazyFree, hcell]; exact hpt.2.2⟩

private theorem wC3Prog_loaded : wC3Prog.CodeLoaded wMem := by
  have hbaseLoad := mkCodeMem_codeLoaded wC3Base
    Lantern.Models.ARM64.lantern_is_compounding_withdrawal_credential.words0 (by decide) (by decide)
  have heqProg : Arm64.Program.ofWords wC3Base
      Lantern.Models.ARM64.lantern_is_compounding_withdrawal_credential.words0.toList = wC3Prog := rfl
  rw [heqProg] at hbaseLoad
  unfold Arm64.Program.CodeLoaded at hbaseLoad ⊢
  refine ⟨hbaseLoad.1, hbaseLoad.2.1, fun i hi => ?_⟩
  have hi24 : i < 24 := by
    have hlen : wC3Prog.code.length = 24 := by rw [wC3Prog, ofWords_code_length]; rfl
    rwa [hlen] at hi
  have haddr : (wC3Prog.base + BitVec.ofNat 64 i).toNat = 0x4000 + i := by
    change (wC3Base + BitVec.ofNat 64 i).toNat = 0x4000 + i
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      show wC3Base.toNat = 0x4000 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hc1 : ¬Within wArgs.validator 128 (wC3Prog.base + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc2 : ¬Within wArgs.out 8 (wC3Prog.base + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc3 : ¬Within (wSp.toNat - 64) 64 (wC3Prog.base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wSp.toNat = 0x400000 from rfl]; omega
  have hc4 : ¬Within wC1Base.toNat
      Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.bytes0.size
      (wC3Prog.base + BitVec.ofNat 64 i) := by
    unfold Within
    rw [haddr, show wC1Base.toNat = 0x2000 from rfl,
      show Lantern.Models.ARM64.lantern_has_eth1_withdrawal_credential.bytes0.size = 24 from rfl]
    omega
  have hc5 : ¬Within wC2Base.toNat
      Lantern.Models.ARM64.lantern_has_compounding_withdrawal_credential.bytes0.size
      (wC3Prog.base + BitVec.ofNat 64 i) := by
    unfold Within
    rw [haddr, show wC2Base.toNat = 0x3000 from rfl,
      show Lantern.Models.ARM64.lantern_has_compounding_withdrawal_credential.bytes0.size = 24 from rfl]
    omega
  have hc6 : Within wC3Base.toNat
      Lantern.Models.ARM64.lantern_is_compounding_withdrawal_credential.bytes0.size
      (wC3Prog.base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC3Base.toNat = 0x4000 from rfl]
    change 0x4000 ≤ 0x4000 + i ∧ 0x4000 + i < 0x4000 + 24; omega
  have hpt := hbaseLoad.2.2 i hi
  have hcell : wMem.cells (wC3Prog.base + BitVec.ofNat 64 i) =
      (mkCodeMem wC3Base wC3Prog).cells (wC3Prog.base + BitVec.ofNat 64 i) := by
    simp [wMem, hc1, hc2, hc3, hc4, hc5, hc6]
  change wMem.read8 (wC3Prog.base + BitVec.ofNat 64 i) = wC3Prog.code[i] ∧
    wMem.perm (wC3Prog.base + BitVec.ofNat 64 i) = some Perm.rx ∧
    wMem.isLazyFree (wC3Prog.base + BitVec.ofNat 64 i) = false
  exact ⟨by rw [Arm64.Memory.read8, hcell]; exact hpt.1,
    by rw [Arm64.Memory.perm, hcell]; exact hpt.2.1,
    by rw [Arm64.Memory.isLazyFree, hcell]; exact hpt.2.2⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨wEnv, wMem.read8, wArgs, ?_, ?_, ?_⟩
  · show entry wMem.read8 wArgs
    unfold entry Fits Apart wArgs
    decide
  · refine ⟨rfl, rfl, rfl, wC1Base, wC2Base, wC3Base, rfl, ?_, ?_, ?_, by decide, by decide, by decide,
        wC1Prog_loaded, wC2Prog_loaded, wC3Prog_loaded, ?_, ?_, ?_⟩
    · unfold CallReach callImm; decide
    · unfold CallReach callImm; decide
    · unfold CallReach callImm; decide
    · intro p hw hst
      unfold Within at hw; unfold stack at hst
      change 0x2000 ≤ p.toNat ∧ p.toNat < 0x2000 + 24 at hw
      change 0x400000 - 64 ≤ p.toNat ∧ p.toNat < 0x400000 at hst; omega
    · intro p hw hst
      unfold Within at hw; unfold stack at hst
      change 0x3000 ≤ p.toNat ∧ p.toNat < 0x3000 + 24 at hw
      change 0x400000 - 64 ≤ p.toNat ∧ p.toNat < 0x400000 at hst; omega
    · intro p hw hst
      unfold Within at hw; unfold stack at hst
      change 0x4000 ≤ p.toNat ∧ p.toNat < 0x4000 + 24 at hw
      change 0x400000 - 64 ≤ p.toNat ∧ p.toNat < 0x400000 at hst; omega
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
      change wSp.toNat - 64 ≤ p.toNat ∧ p.toNat < wSp.toNat at hp
      rw [show wSp.toNat = 0x400000 from rfl] at hp
      refine ⟨?_, ?_, ?_⟩
      · intro hc; unfold image Within at hc
        change wBase.toNat ≤ p.toNat ∧ p.toNat < wBase.toNat + 64 at hc
        rw [show wBase.toNat = 0x1000 from rfl] at hc; omega
      · intro hr; change Within wArgs.validator 128 p at hr
        unfold Within wArgs at hr; dsimp only at hr; omega
      · intro hw; change Within wArgs.out 8 p at hw
        unfold Within wArgs at hw; dsimp only at hw; omega
    · intro p hw hc
      change Within wArgs.out 8 p at hw
      unfold Within wArgs at hw; dsimp only at hw
      unfold image Within at hc
      change wBase.toNat ≤ p.toNat ∧ p.toNat < wBase.toNat + 64 at hc
      rw [show wBase.toNat = 0x1000 from rfl] at hc; omega
    · intro p hp
      unfold stack at hp
      change wSp.toNat - 64 ≤ p.toNat ∧ p.toNat < wSp.toNat at hp
      rw [show wSp.toNat = 0x400000 from rfl] at hp
      have hc1 : ¬Within wArgs.validator 128 p := by unfold Within wArgs; dsimp only; omega
      have hc2 : ¬Within wArgs.out 8 p := by unfold Within wArgs; dsimp only; omega
      have hc3 : Within (wSp.toNat - 64) 64 p := by
        unfold Within; rw [show wSp.toNat = 0x400000 from rfl]; omega
      dsimp only [wEnv, wState]
      have hmemRw : wMem.perm p = some Perm.rw ∧ wMem.isLazyFree p = false := by
        have hcell : wMem.cells p = some (some Perm.rw, 0#8) := by
          simp [wMem, hc1, hc2, hc3]
        exact ⟨by simp [Arm64.Memory.perm, hcell]; rfl,
          by simp [Arm64.Memory.isLazyFree, hcell]; rfl⟩
      simp [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
        Arm64.Memory.allNoLazyFree, hmemRw.1, hmemRw.2]; decide
    · intro p hp
      change Within wArgs.validator 128 p at hp
      unfold Within wArgs at hp; dsimp only at hp
      dsimp only [wEnv, wState]
      have hcell : wMem.cells p = some (some Perm.rw, 0#8) := by
        have hc1 : Within wArgs.validator 128 p := by unfold Within wArgs; dsimp only; exact hp
        simp [wMem, hc1]
      have hmemRw : wMem.perm p = some Perm.rw ∧ wMem.isLazyFree p = false :=
        ⟨by simp [Arm64.Memory.perm, hcell]; rfl,
          by simp [Arm64.Memory.isLazyFree, hcell]; rfl⟩
      simp [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
        hmemRw.1, hmemRw.2]; decide
    · intro p hp
      change Within wArgs.out 8 p at hp
      unfold Within wArgs at hp; dsimp only at hp
      dsimp only [wEnv, wState]
      have hc1 : ¬Within wArgs.validator 128 p := by unfold Within wArgs; dsimp only; omega
      have hc2 : Within wArgs.out 8 p := by unfold Within wArgs; dsimp only; exact hp
      have hcell : wMem.cells p = some (some Perm.rw, 0#8) := by simp [wMem, hc1, hc2]
      have hmemRw : wMem.perm p = some Perm.rw ∧ wMem.isLazyFree p = false :=
        ⟨by simp [Arm64.Memory.perm, hcell]; rfl,
          by simp [Arm64.Memory.isLazyFree, hcell]; rfl⟩
      simp [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
        Arm64.Memory.allNoLazyFree, hmemRw.1, hmemRw.2]; decide

end Witness

end Lantern.Proofs.ARM64.lantern_has_execution_withdrawal_credential

namespace Lantern.ARM64.lantern_has_execution_withdrawal_credential

abbrev machine : Lantern.Contract.Machine Lantern.Reference.HasExecutionWithdrawalCredential.Args :=
  Lantern.Proofs.ARM64.lantern_has_execution_withdrawal_credential.machine

abbrev stepBound :
    Lantern.Reference.Memory → Lantern.Reference.HasExecutionWithdrawalCredential.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_has_execution_withdrawal_credential.stepBound

abbrev equal :
    Lantern.Reference.HasExecutionWithdrawalCredential.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_has_execution_withdrawal_credential.equal

abbrev publicTrace :
    Lantern.Reference.HasExecutionWithdrawalCredential.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_has_execution_withdrawal_credential.publicTrace

abbrev nonVacuity :
    ∃ e m a,
      Lantern.Reference.HasExecutionWithdrawalCredential.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_has_execution_withdrawal_credential.nonVacuity

end Lantern.ARM64.lantern_has_execution_withdrawal_credential
