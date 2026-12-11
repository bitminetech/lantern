import LanternReference.IsCompoundingWithdrawalCredential
import LanternReference.HasCompoundingWithdrawalCredential
import LanternReference.GetMaxEffectiveBalance
import LanternModels.ARM64.lantern_is_compounding_withdrawal_credentialImage
import LanternModels.ARM64.lantern_has_compounding_withdrawal_credentialImage
import LanternModels.ARM64.lantern_get_max_effective_balanceImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers
import LanternProofs.ARM64.lantern_is_compounding_withdrawal_credential.Equal
import LanternProofs.ARM64.lantern_has_compounding_withdrawal_credential.Equal

/-!
ARM64 (`Armv8.0-A`, AAPCS64) `equal`, `publicTrace`, and `nonVacuity`
proofs for `lantern_get_max_effective_balance`.

Composes the pre-verified `Lantern.ARM64.lantern_has_compounding_withdrawal_credential`
contract across the `bl` call at `+0x10`.
-/
namespace Lantern.Proofs.ARM64.lantern_get_max_effective_balance

open Arm64
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_get_max_effective_balance
open Lantern.Reference
open Lantern.Reference.GetMaxEffectiveBalance
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

def stepBound : Lantern.Reference.Memory → Args → Nat := fun _ _ => 31

def mkEvent (inst : Arm64.Instr) (s : Arm64.State) : Event :=
  { pc := s.pc
    low := s.sp
    accesses := dataAccesses inst s
    target := match inst with
      | .bl offset => some (s.pc + offset)
      | .blr rn => some (s.readReg64 rn)
      | _ => none }

def linkedWords (base c2Base : BitVec 64) : List (BitVec 32) :=
  [words0[0], words0[1], words0[2], words0[3],
   blWord (callImm (base + 16#64) c2Base),
   words0[5], words0[6], words0[7], words0[8], words0[9], words0[10], words0[11],
   words0[12], words0[13], words0[14], words0[15], words0[16], words0[17], words0[18]]

def fixEnv (e : Contract.Env) : Prop :=
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.mkEvent = mkEvent ∧
  ∃ c2Base c3Base : BitVec 64,
    e.prog = Arm64.Program.ofWords e.base (linkedWords e.base c2Base) ∧
    CallReach (e.base + 16#64) c2Base ∧
    CallReach (c2Base + 12#64) c3Base ∧
    e.calleeName c2Base = "lantern_has_compounding_withdrawal_credential" ∧
    e.calleeName c3Base = "lantern_is_compounding_withdrawal_credential" ∧
    (Arm64.Program.ofWords c2Base
      (Lantern.Proofs.ARM64.lantern_has_compounding_withdrawal_credential.linkedWords c2Base c3Base)).CodeLoaded e.state.mem ∧
    (Arm64.Program.ofWords c3Base
      Lantern.Proofs.ARM64.lantern_is_compounding_withdrawal_credential.imageWords).CodeLoaded e.state.mem ∧
    (∀ p, Within c2Base.toNat
      Lantern.Models.ARM64.lantern_has_compounding_withdrawal_credential.bytes0.size p → ¬stack e p) ∧
    (∀ p, Within c3Base.toNat
      Lantern.Models.ARM64.lantern_is_compounding_withdrawal_credential.bytes0.size p → ¬stack e p)

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv

private def i0 : Arm64.Instr := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-32#64))
private def i1 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false
private def i2 : Arm64.Instr := .str .X64 (.gpr 1#5) (.Offset .sp 16#64)
private def i3 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 1#5) .sp 24#12 false
private def i5 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 2#5) (.Offset .sp 24#64)
private def i6 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 3#5) 0#16 0
private def i7 : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 3#5) 0xd650#16 16
private def i8 : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 3#5) 0x1dc#16 32
private def i9 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 4#5) 0x4000#16 0
private def i10 : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 4#5) 0x7359#16 16
private def i11 : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 4#5) 0x7#16 32
private def i12 : Arm64.Instr := .addSubImm .W64 .SUBS .xzr (.gpr 2#5) 0#12 false
private def i13 : Arm64.Instr := .condSelect .W64 .CSEL (.gpr 3#5) (.gpr 3#5) (.gpr 4#5) .NE
private def i14 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 1#5) (.Offset .sp 16#64)
private def i15 : Arm64.Instr := .str .X64 (.gpr 3#5) (.Offset (.gpr 1#5) 0#64)
private def i16 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def i17 : Arm64.Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 32#64)
private def i18 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec0 : decode words0[0] = some i0 := by decide
private theorem dec1 : decode words0[1] = some i1 := by decide
private theorem dec2 : decode words0[2] = some i2 := by decide
private theorem dec3 : decode words0[3] = some i3 := by decide
private theorem dec5 : decode words0[5] = some i5 := by decide
private theorem dec6 : decode words0[6] = some i6 := by decide
private theorem dec7 : decode words0[7] = some i7 := by decide
private theorem dec8 : decode words0[8] = some i8 := by decide
private theorem dec9 : decode words0[9] = some i9 := by decide
private theorem dec10 : decode words0[10] = some i10 := by decide
private theorem dec11 : decode words0[11] = some i11 := by decide
private theorem dec12 : decode words0[12] = some i12 := by decide
private theorem dec13 : decode words0[13] = some i13 := by decide
private theorem dec14 : decode words0[14] = some i14 := by decide
private theorem dec15 : decode words0[15] = some i15 := by decide
private theorem dec16 : decode words0[16] = some i16 := by decide
private theorem dec17 : decode words0[17] = some i17 := by decide
private theorem dec18 : decode words0[18] = some i18 := by decide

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

private theorem allPerm_w_at_aux {m : Arm64.Memory} {base : BitVec 64} :
    ∀ (n k : Nat), k < n →
      m.allPerm (fun p => (match p with | some q => q.w | none => false) &&
        !match p with | some q => q.x | none => false) base n = true →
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
    obtain ⟨q, hq1, hq2, hq3⟩ := allPerm_w_at_aux n k (by omega) h.2
    refine ⟨q, ?_, hq2, hq3⟩
    have ha : base + BitVec.ofNat 64 (k + 1) = base + 1#64 + BitVec.ofNat 64 k := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rwa [ha]

private theorem canWrite_perm_at {m : Arm64.Memory} {base : BitVec 64} {n k : Nat}
    (hk : k < n) (hw : m.canWrite base n = true) :
    ∃ q, m.perm (base + BitVec.ofNat 64 k) = some q ∧ q.w = true ∧ q.x = false :=
  allPerm_w_at_aux n k hk hw

private theorem canRead_of_perm_mono {m1 m2 : Arm64.Memory}
    (hperm : ∀ p, m2.perm p = m1.perm p)
    (hlazy : ∀ p, m1.isLazyFree p = false → m2.isLazyFree p = false)
    (a : BitVec 64) (n : Nat) :
    m1.canRead a n = true → m2.canRead a n = true := by
  have hall : ∀ (f : Option Perm → Bool) (base : BitVec 64) (k : Nat),
      m2.allPerm f base k = m1.allPerm f base k := by
    intro f base k
    induction k generalizing base with
    | zero => rfl
    | succ k ih => simp [Arm64.Memory.allPerm, hperm, ih]
  have hallL : ∀ (base : BitVec 64) (k : Nat),
      m1.allNoLazyFree base k = true → m2.allNoLazyFree base k = true := by
    intro base k h1
    induction k generalizing base with
    | zero => rfl
    | succ k ih =>
      simp only [Arm64.Memory.allNoLazyFree, Bool.and_eq_true, Bool.not_eq_true'] at h1 ⊢
      exact ⟨hlazy base h1.1, ih (base + 1#64) h1.2⟩
  intro h1
  simp only [Arm64.Memory.canRead, Bool.and_eq_true] at h1 ⊢
  exact ⟨(hall _ _ _).trans h1.1, hallL a n h1.2⟩

private theorem canWrite_of_perm_eq {m1 m2 : Arm64.Memory}
    (hperm : ∀ p, m2.perm p = m1.perm p) (a : BitVec 64) (n : Nat) :
    m2.canWrite a n = m1.canWrite a n := by
  have hall : ∀ (f : Option Perm → Bool) (base : BitVec 64) (k : Nat),
      m2.allPerm f base k = m1.allPerm f base k := by
    intro f base k
    induction k generalizing base with
    | zero => rfl
    | succ k ih => simp [Arm64.Memory.allPerm, hperm, ih]
  simp [Arm64.Memory.canWrite, hall]

private theorem codeLoaded_of_mem_eq {prog : Arm64.Program} {m1 m2 : Arm64.Memory}
    (hload : prog.CodeLoaded m1)
    (hbytes : ∀ i < prog.code.length, m2.read8 (prog.base + BitVec.ofNat 64 i) = m1.read8 (prog.base + BitVec.ofNat 64 i))
    (hperm : ∀ p, m2.perm p = m1.perm p)
    (hlazy : ∀ p, m1.isLazyFree p = false → m2.isLazyFree p = false) :
    prog.CodeLoaded m2 := by
  rw [Arm64.Program.CodeLoaded] at hload ⊢
  refine ⟨hload.1, hload.2.1, fun i hi => ?_⟩
  have hpt := hload.2.2 i hi
  exact ⟨(hbytes i hi).trans hpt.1, (hperm _).trans hpt.2.1, hlazy _ hpt.2.2⟩

private theorem read8_write64_ne_of_forall (m : Arm64.Memory) (a v p : BitVec 64)
    (hne : ∀ k < 8, p ≠ a + BitVec.ofNat 64 k) :
    (m.write64 a v).read8 p = m.read8 p := by
  simp only [Arm64.Memory.write64]
  rw [read8_write8_ne _ _ (hne 7 (by omega)), read8_write8_ne _ _ (hne 6 (by omega)),
    read8_write8_ne _ _ (hne 5 (by omega)), read8_write8_ne _ _ (hne 4 (by omega)),
    read8_write8_ne _ _ (hne 3 (by omega)), read8_write8_ne _ _ (hne 2 (by omega)),
    read8_write8_ne _ _ (hne 1 (by omega)), read8_write8_ne _ _ (hne 0 (by omega))]

private theorem pack_extractLsb8 (v : BitVec 64) :
    (((((((v.extractLsb' 56 8).append (v.extractLsb' 48 8)).append (v.extractLsb' 40 8)).append
      (v.extractLsb' 32 8)).append (v.extractLsb' 24 8)).append (v.extractLsb' 16 8)).append
      (v.extractLsb' 8 8)).append (v.extractLsb' 0 8) = v := by
  change (((((((v.extractLsb' 56 8 ++ v.extractLsb' 48 8) ++ v.extractLsb' 40 8) ++
      v.extractLsb' 32 8) ++ v.extractLsb' 24 8) ++ v.extractLsb' 16 8) ++
      v.extractLsb' 8 8) ++ v.extractLsb' 0 8) = v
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

private theorem holdsU64_write64_val (m : Arm64.Memory) (a : Nat) (v : Nat)
    (hfit : Fits a 8) (hv : v < 2 ^ 64) :
    HoldsU64 (m.write64 (addr a) (BitVec.ofNat 64 v)).read8 a v := by
  refine ⟨hv, ?_⟩
  have hbyte (j : Nat) (hj : j < 8) :
      ((m.write64 (addr a) (BitVec.ofNat 64 v)).read8 (addr (a + j))).toNat =
        (((BitVec.ofNat 64 v).extractLsb' (8 * j) 8)).toNat := by
    rw [read8_write64_byte m a hfit (BitVec.ofNat 64 v) j hj]
  have hb (k : Nat) (hk : k < 8) :
      ((BitVec.ofNat 64 v).extractLsb' (8 * k) 8).toNat = (v / 2 ^ (8 * k)) % 256 := by
    rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv,
      Nat.shiftRight_eq_div_pow, show (2 ^ 8 : Nat) = 256 from rfl]
  simp only [u64At, readLE, byteAt, UInt8.toNat, Nat.add_assoc]
  have h0' : ((m.write64 (addr a) (BitVec.ofNat 64 v)).read8 (addr a)).toNat =
      (((BitVec.ofNat 64 v).extractLsb' (8 * 0) 8)).toNat := by
    simpa using hbyte 0 (by omega)
  rw [h0', hbyte 1 (by omega), hbyte 2 (by omega), hbyte 3 (by omega),
    hbyte 4 (by omega), hbyte 5 (by omega), hbyte 6 (by omega), hbyte 7 (by omega),
    hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
    hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)]
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one,
    show (2 ^ (8 * 1) : Nat) = 256 from rfl,
    show (2 ^ (8 * 2) : Nat) = 65536 from rfl,
    show (2 ^ (8 * 3) : Nat) = 16777216 from rfl,
    show (2 ^ (8 * 4) : Nat) = 4294967296 from rfl,
    show (2 ^ (8 * 5) : Nat) = 1099511627776 from rfl,
    show (2 ^ (8 * 6) : Nat) = 281474976710656 from rfl,
    show (2 ^ (8 * 7) : Nat) = 72057594037927936 from rfl]
  omega

private theorem sub_sub_48_toNat (sp : BitVec 64) : (sp - (sp - 48#64)).toNat = 48 := by bv_omega
private theorem sub_sub_32_toNat (sp : BitVec 64) : (sp - (sp - 32#64)).toNat = 32 := by bv_omega
private theorem sub_self_toNat (sp : BitVec 64) : (sp - sp).toNat = 0 := by bv_omega
private theorem bv_sub32_add32 (sp : BitVec 64) : sp - 32#64 + 32#64 = sp := by bv_omega
private theorem bv_sub32_8 (sp : BitVec 64) : sp - 32#64 + 8#64 = sp - 24#64 := by bv_omega
private theorem bv_sub32_16 (sp : BitVec 64) : sp - 32#64 + 16#64 = sp - 16#64 := by bv_omega
private theorem bv_sub32_24 (sp : BitVec 64) : sp - 32#64 + 24#64 = sp - 8#64 := by bv_omega
private theorem bv_sub32_sub16 (sp : BitVec 64) : sp - 32#64 - 16#64 = sp - 48#64 := by bv_omega
private theorem bv_sub32_sub8 (sp : BitVec 64) : sp - 32#64 - 8#64 = sp - 40#64 := by bv_omega
private theorem bv_add_neg32 (sp : BitVec 64) : sp + (-32#64 : BitVec 64) = sp - 32#64 := by bv_omega
private theorem bv_add_neg32_8 (sp : BitVec 64) : sp + (-32#64 : BitVec 64) + 8#64 = sp - 24#64 := by bv_omega
private theorem call_target_of_reach (pc tgt : BitVec 64) (h : CallReach pc tgt) :
    pc + (callImm pc tgt).signExtend 64 <<< 2 = tgt := by
  rw [h]; bv_omega

private theorem filterMap_target_nil {α : Type} (l : List Event) (f : Event → Option α)
    (h : ∀ ev ∈ l, f ev = none) : l.filterMap f = [] := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-! ### Callee Trace Extraction (`callee3` & `callee2`) -/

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
  have hs1_run : s1.status = .Running := by
    cases hw1 with
    | step h _ _ _ => exact h
  rcases hs1_pc with hpc1 | hnr1
  · exact ⟨s1, _, rfl, hs1_run, hs1_sp, hs1_mem, hs1_x1, hs1_x30, hpc1, hw1⟩
  · exact absurd hs1_run hnr1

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
        have hcwT : s3.mem.canWrite (evalAddrMode s3 (.Offset (.gpr 1#5) 0#64)).1 8 = true := by
          cases hb : s3.mem.canWrite (evalAddrMode s3 (.Offset (.gpr 1#5) 0#64)).1 8
          · exfalso; simp [hb] at hcw
          · rfl
        have hperm4 : ∀ p, (s3.mem.write64 (evalAddrMode s3 (.Offset (.gpr 1#5) 0#64)).1
            (s3.readReg64 (.gpr 3#5))).perm p = s.mem.perm p := by
          intro p; rw [perm_write64, hs3_mem]
        have hlazy4 : ∀ p, s.mem.isLazyFree p = false →
            (s3.mem.write64 (evalAddrMode s3 (.Offset (.gpr 1#5) 0#64)).1
              (s3.readReg64 (.gpr 3#5))).isLazyFree p = false := by
          intro p hp; exact isLazyFree_write64_false _ _ _ _ (hs3_mem ▸ hp)
        have hrx4 : ∀ p, s.mem.perm p = some Perm.rx →
            (s3.mem.write64 (evalAddrMode s3 (.Offset (.gpr 1#5) 0#64)).1
              (s3.readReg64 (.gpr 3#5))).read8 p = s.mem.read8 p := by
          intro p hprx
          have hne : ∀ k < 8, p ≠ (evalAddrMode s3 (.Offset (.gpr 1#5) 0#64)).1 + BitVec.ofNat 64 k := by
            intro k hk heq
            obtain ⟨q, hq1, _, hq3⟩ := canWrite_perm_at hk hcwT
            rw [← heq, hs3_mem, hprx] at hq1
            cases hq1; simp [Perm.rx] at hq3
          exact (read8_write64_ne_of_forall s3.mem _ _ p hne).trans (by rw [hs3_mem])
        have hld3 : (Arm64.Program.ofWords c3Base cwords.toList).CodeLoaded s3.mem :=
          hs3_mem ▸ (hwords ▸ hload3)
        have hload4 : (Arm64.Program.ofWords c3Base cwords.toList).CodeLoaded
            (s3.mem.write64 (evalAddrMode s3 (.Offset (.gpr 1#5) 0#64)).1 (s3.readReg64 (.gpr 3#5))) := by
          have hld3' := hld3; rw [Arm64.Program.CodeLoaded] at hld3'
          refine codeLoaded_of_mem_eq hld3 (fun i hi => ?_) (fun p => by rw [perm_write64])
            (fun p hp => isLazyFree_write64_false _ _ _ _ hp)
          have hgoal := hrx4 ((Arm64.Program.ofWords c3Base cwords.toList).base + BitVec.ofNat 64 i)
            (by rw [← hs3_mem]; exact (hld3'.2.2 i hi).2.1)
          exact hgoal.trans (congrFun (congrArg Arm64.Memory.read8 hs3_mem.symm) _)
        refine ⟨by simp [evalAddrMode, State.advancePC, State.setMem, hs3_pc]; bv_omega, ?_, ?_, ?_, ?_⟩
        · simpa only [evalAddrMode, State.advancePC, State.setMem, Arm64.Memory.writeSized] using hload4
        · intro p; simpa only [evalAddrMode, State.advancePC, State.setMem, Arm64.Memory.writeSized] using hperm4 p
        · intro p hp; simpa only [evalAddrMode, State.advancePC, State.setMem, Arm64.Memory.writeSized] using hlazy4 p hp
        · intro p hp; simpa only [evalAddrMode, State.advancePC, State.setMem, Arm64.Memory.writeSized] using hrx4 p hp
  rw [← hs4_def, depthAfter_flat 1 (by decide) (by decide)] at hw4
  have hrun4 : s4.status = .Running := by
    cases hw4 with
    | step h _ _ _ => exact h
  rcases hstep4 with hnr4 | ⟨hpc4, hload4, hs4_perm, hs4_lazy, hs4_rx⟩
  · exact absurd hrun4 hnr4
  · rcases hw4 with ⟨_, _, _, _⟩ | ⟨_, hfetch4, _, hw5⟩
    have hf4 : prog.fetchMem s4.mem (c3Base + 16#64) = Arm64.decode cwords[4] := by
      exact hfetch_c3 s4.mem hload4 ⟨4, by decide⟩
    have hdec4 : Arm64.decode cwords[4] = some (.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0) := by decide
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
              obtain ⟨q, hq1, _, hq3⟩ := canWrite_perm_at hk hcw2T
              rw [← heq, hprx] at hq1; cases hq1; simp [Perm.rx] at hq3
            have hne1 : ∀ k < 8, p ≠ s.sp - 16#64 + BitVec.ofNat 64 k := by
              intro k hk heq
              obtain ⟨q, hq1, _, hq3⟩ := canWrite_perm_at hk hcw1T
              rw [← heq, hprx] at hq1; cases hq1; simp [Perm.rx] at hq3
            rw [read8_write64_ne_of_forall _ _ _ _ hne2, read8_write64_ne_of_forall _ _ _ _ hne1]
          have hm1_eq : ((s.mem.writeSized .X64 (s.sp - 16#64) (s.readReg64 (.gpr 29#5))).writeSized .X64 (s.sp - 8#64) (s.readReg64 (.gpr 30#5))) =
              (s.mem.write64 (s.sp - 16#64) (s.readReg64 (argReg 29))).write64 (s.sp - 8#64) (s.readReg64 (argReg 30)) := rfl
          have hload2' := hload2; rw [Arm64.Program.CodeLoaded] at hload2'
          have hload3' := hload3; rw [Arm64.Program.CodeLoaded] at hload3'
          have hload2_1 : prog.CodeLoaded (((s.mem.write64 (s.sp - 16#64) (s.readReg64 (argReg 29))).write64 (s.sp - 8#64) (s.readReg64 (argReg 30)))) :=
            codeLoaded_of_mem_eq hload2 (fun i hi => hmem_rx _ (hload2'.2.2 i hi).2.1) hperm1 hlazy1
          have hload3_1 : (Arm64.Program.ofWords c3Base
              Lantern.Proofs.ARM64.lantern_is_compounding_withdrawal_credential.imageWords).CodeLoaded
              (((s.mem.write64 (s.sp - 16#64) (s.readReg64 (argReg 29))).write64 (s.sp - 8#64) (s.readReg64 (argReg 30)))) :=
            codeLoaded_of_mem_eq hload3 (fun i hi => hmem_rx _ (hload3'.2.2 i hi).2.1) hperm1 hlazy1
          right
          refine ⟨by simp [State.advancePC, State.writeReg64, State.setMem, hpc],
            by simp [State.advancePC, State.writeReg64, State.setMem],
            by simp [State.advancePC, State.writeReg64, State.setMem, State.readReg64],
            by simp [State.advancePC, State.writeReg64, State.setMem, State.readReg64],
            by rw [hm1_eq]; exact hload2_1, by rw [hm1_eq]; exact hload3_1,
            by rw [hm1_eq]; exact hperm1, by rw [hm1_eq]; exact hlazy1⟩
    rw [← hs1_def, depthAfter_flat 0 (by decide) (by decide)] at hw1
    have hrun1 : s1.status = .Running := by
      cases hw1 with
      | last h _ _ _ => exact h
      | step h _ _ _ => exact h
    rcases hstep1 with hnr1 | ⟨hpc1, hs1_sp, hs1_x0, hs1_x1, hs1_load2, hs1_load3, hs1_perm, hs1_lazy⟩
    · exact absurd hrun1 hnr1
    · rcases hw1 with ⟨_, hfetch1, hisret1, _⟩ | ⟨_, hfetch1, _, hw2⟩
      · have hf1 : prog.fetchMem s1.mem (c2Base + 4#64) = some ci1 := by
          rw [← hdec1]; exact hfetch_c2 s1.mem hs1_load2 ⟨1, by decide⟩
        rw [hpc1, hf1] at hfetch1; cases hfetch1; simp [ci1, isReturn] at hisret1
      · have hf1 : prog.fetchMem s1.mem (c2Base + 4#64) = some ci1 := by
          rw [← hdec1]; exact hfetch_c2 s1.mem hs1_load2 ⟨1, by decide⟩
        rw [hpc1, hf1] at hfetch1; cases hfetch1
        obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = prog.evalInst ci1 s1 := ⟨_, rfl⟩
        have hs2_mem : s2.mem = s1.mem := by
          rw [hs2_def]; dsimp only [ci1, Arm64.Program.evalInst, execInstWithSvc, execAddSubImm]
          generalize (evalAddSub .W64 .ADD (s1.readReg .W64 .sp) _).2 = ps
          cases ps <;> rfl
        have hs2_sp : s2.sp = s1.sp := by
          rw [hs2_def]; dsimp only [ci1, Arm64.Program.evalInst, execInstWithSvc, execAddSubImm]
          generalize (evalAddSub .W64 .ADD (s1.readReg .W64 .sp) _).2 = ps
          cases ps <;> rfl
        have hs2_x0 : s2.readReg64 (.gpr 0#5) = s1.readReg64 (.gpr 0#5) := by
          rw [hs2_def]; dsimp only [ci1, Arm64.Program.evalInst, execInstWithSvc, execAddSubImm, State.writeReg]
          rw [readReg64_advancePC]
          have hset : ∀ (st : Arm64.State) ps r, (st.setPState ps).readReg64 r = st.readReg64 r := fun _ _ _ => rfl
          generalize (evalAddSub .W64 .ADD (s1.readReg .W64 .sp) _).2 = ps
          cases ps
          · exact writeReg64_readReg64_diff _ 29#5 0#5 _ (by decide)
          · rw [hset]; exact writeReg64_readReg64_diff _ 29#5 0#5 _ (by decide)
        have hs2_x1 : s2.readReg64 (.gpr 1#5) = s1.readReg64 (.gpr 1#5) := by
          rw [hs2_def]; dsimp only [ci1, Arm64.Program.evalInst, execInstWithSvc, execAddSubImm, State.writeReg]
          rw [readReg64_advancePC]
          have hset : ∀ (st : Arm64.State) ps r, (st.setPState ps).readReg64 r = st.readReg64 r := fun _ _ _ => rfl
          generalize (evalAddSub .W64 .ADD (s1.readReg .W64 .sp) _).2 = ps
          cases ps
          · exact writeReg64_readReg64_diff _ 29#5 1#5 _ (by decide)
          · rw [hset]; exact writeReg64_readReg64_diff _ 29#5 1#5 _ (by decide)
        have hs2_pc : s2.pc = c2Base + 8#64 := by
          rw [hs2_def]; dsimp only [ci1, Arm64.Program.evalInst, execInstWithSvc, execAddSubImm]
          generalize (evalAddSub .W64 .ADD (s1.readReg .W64 .sp) _).2 = ps
          cases ps <;> · simp [State.advancePC, State.setPState, State.writeReg, State.writeReg64, hpc1]; bv_omega
        rw [← hs2_def, depthAfter_flat 0 (by decide) (by decide)] at hw2
        rcases hw2 with ⟨_, hfetch2, hisret2, _⟩ | ⟨_, hfetch2, _, hw3⟩
        · have hf2 : prog.fetchMem s2.mem (c2Base + 8#64) = some ci2 := by
            rw [hs2_mem, ← hdec2]; exact hfetch_c2 s1.mem hs1_load2 ⟨2, by decide⟩
          rw [hs2_pc, hf2] at hfetch2; cases hfetch2; simp [ci2, isReturn] at hisret2
        · have hf2 : prog.fetchMem s2.mem (c2Base + 8#64) = some ci2 := by
            rw [hs2_mem, ← hdec2]; exact hfetch_c2 s1.mem hs1_load2 ⟨2, by decide⟩
          rw [hs2_pc, hf2] at hfetch2; cases hfetch2
          obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = prog.evalInst ci2 s2 := ⟨_, rfl⟩
          have hs3_mem : s3.mem = s2.mem := by
            rw [hs3_def]; dsimp only [ci2, Arm64.Program.evalInst, execInstWithSvc, execAddSubImm]
            generalize (evalAddSub .W64 .ADD (s2.readReg .W64 (.gpr 0#5)) _).2 = ps
            cases ps <;> rfl
          have hs3_sp : s3.sp = s2.sp := by
            rw [hs3_def]; dsimp only [ci2, Arm64.Program.evalInst, execInstWithSvc, execAddSubImm]
            generalize (evalAddSub .W64 .ADD (s2.readReg .W64 (.gpr 0#5)) _).2 = ps
            cases ps <;> rfl
          have hs3_x0 : s3.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) + 48#64 := by
            rw [hs3_def]; dsimp only [ci2, Arm64.Program.evalInst, execInstWithSvc, execAddSubImm, State.writeReg]
            rw [readReg64_advancePC]
            have hadd : (evalAddSub .W64 .ADD (s2.readReg .W64 (.gpr 0#5))
                (if false = true then (48#12 : BitVec 12).zeroExtend 64 <<< 12
                 else (48#12 : BitVec 12).zeroExtend 64)).1 = s.readReg64 (.gpr 0#5) + 48#64 := by
              have hr : s2.readReg .W64 (.gpr 0#5) = s2.readReg64 (.gpr 0#5) := rfl
              rw [hr, hs2_x0, hs1_x0]
              simp [evalAddSub, addWithCarry64_false_res,
                show BitVec.zeroExtend 64 (48#12 : BitVec 12) = 48#64 from rfl]
            have hset : ∀ (st : Arm64.State) ps r, (st.setPState ps).readReg64 r = st.readReg64 r := fun _ _ _ => rfl
            generalize (evalAddSub .W64 .ADD (s2.readReg .W64 (.gpr 0#5)) _).2 = ps
            cases ps
            · rw [writeReg64_readReg64_same _ 0#5 (by decide)]; exact hadd
            · rw [hset, writeReg64_readReg64_same _ 0#5 (by decide)]; exact hadd
          have hs3_x1 : s3.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) := by
            rw [hs3_def]; dsimp only [ci2, Arm64.Program.evalInst, execInstWithSvc, execAddSubImm, State.writeReg]
            rw [readReg64_advancePC]
            have hset : ∀ (st : Arm64.State) ps r, (st.setPState ps).readReg64 r = st.readReg64 r := fun _ _ _ => rfl
            generalize (evalAddSub .W64 .ADD (s2.readReg .W64 (.gpr 0#5)) _).2 = ps
            cases ps
            · rw [writeReg64_readReg64_diff _ 0#5 1#5 _ (by decide), hs2_x1, hs1_x1]
            · rw [hset, writeReg64_readReg64_diff _ 0#5 1#5 _ (by decide), hs2_x1, hs1_x1]
          have hs3_pc : s3.pc = c2Base + 12#64 := by
            rw [hs3_def]; dsimp only [ci2, Arm64.Program.evalInst, execInstWithSvc, execAddSubImm]
            generalize (evalAddSub .W64 .ADD (s2.readReg .W64 (.gpr 0#5)) _).2 = ps
            cases ps <;> · simp [State.advancePC, State.setPState, State.writeReg, State.writeReg64, hs2_pc]; bv_omega
          rw [← hs3_def, depthAfter_flat 0 (by decide) (by decide)] at hw3
          rcases hw3 with ⟨_, hfetch3, hisret3, _⟩ | ⟨_, hfetch3, _, hw4⟩
          · have hf3 : prog.fetchMem s3.mem (c2Base + 12#64) = some ci3 := by
              rw [hs3_mem, hs2_mem, ← hdec3]; exact hfetch_c2 s1.mem hs1_load2 ⟨3, by decide⟩
            rw [hs3_pc, hf3] at hfetch3; cases hfetch3; simp [ci3, isReturn] at hisret3
          · have hf3 : prog.fetchMem s3.mem (c2Base + 12#64) = some ci3 := by
              rw [hs3_mem, hs2_mem, ← hdec3]; exact hfetch_c2 s1.mem hs1_load2 ⟨3, by decide⟩
            rw [hs3_pc, hf3] at hfetch3; cases hfetch3
            obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = prog.evalInst ci3 s3 := ⟨_, rfl⟩
            have hs4_mem : s4.mem = s3.mem := by rw [hs4_def]; rfl
            have hs4_sp : s4.sp = s3.sp := by rw [hs4_def]; rfl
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
            have hs4_pc : s4.pc = c3Base := by
              rw [hs4_def]; dsimp only [ci3, Arm64.Program.evalInst, execInstWithSvc]
              change s3.pc + ((callImm (c2Base + 12#64) c3Base).signExtend 64 <<< 2) = c3Base
              rw [hs3_pc, hreach]; bv_omega
            rw [← hs4_def, depthAfter_call 0 (by simp [ci3, isCall])] at hw4
            obtain ⟨fc3, evs3, evsTail, hevsTail_eq, hfc3_pc, hfc3_sp, hfc3_perm, hfc3_lazy,
              hfc3_rx, hwTail, hlen3, hinfo3, hreads3, hwrites3⟩ :=
              callee3_split_at_ret (hs4_mem ▸ hs3_mem ▸ hs2_mem ▸ hs1_load3) hs4_pc hw4
            have hfc3_pc' : fc3.pc = c2Base + 16#64 := hfc3_pc.trans hs4_x30
            have hfc3_sp' : fc3.sp = s.sp - 16#64 := hfc3_sp.trans (hs4_sp.trans (hs3_sp.trans (hs2_sp.trans hs1_sp)))
            have hfc3_load2 : prog.CodeLoaded fc3.mem := by
              refine codeLoaded_of_mem_eq hs1_load2 (fun i hi => ?_) ?_ ?_
              · have hld2 := hs1_load2; rw [Arm64.Program.CodeLoaded] at hld2
                have hrx1 : s4.mem.perm (prog.base + BitVec.ofNat 64 i) = some Perm.rx := by
                  rw [hs4_mem, hs3_mem, hs2_mem]; exact (hld2.2.2 i hi).2.1
                exact (hfc3_rx _ hrx1).trans (by rw [hs4_mem, hs3_mem, hs2_mem])
              · intro p; rw [hfc3_perm, hs4_mem, hs3_mem, hs2_mem]
              · intro p hp; exact hfc3_lazy p (by rw [hs4_mem, hs3_mem, hs2_mem]; exact hp)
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
                  have hcr_cases : (fc3.mem.canRead (s.sp - 16#64) 8 && fc3.mem.canRead (s.sp - 16#64 + 8#64) 8) = false ∨
                      (fc3.mem.canRead (s.sp - 16#64) 8 = true ∧ fc3.mem.canRead (s.sp - 16#64 + 8#64) 8 = true) := by
                    cases fc3.mem.canRead (s.sp - 16#64) 8 <;> cases fc3.mem.canRead (s.sp - 16#64 + 8#64) 8 <;> simp
                  rcases hcr_cases with hcrF | ⟨hcr1, hcr2⟩
                  · left; simp [hcrF, State.setStatus]
                  · simp only [hcr1, hcr2, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    right
                    generalize fc3.mem.readSized MemWidth.X64 false (s.sp - 16#64) = v1
                    generalize fc3.mem.readSized MemWidth.X64 false (s.sp - 16#64 + 8#64) = v2
                    refine ⟨?_, ?_, rfl⟩
                    · simp only [State.advancePC, State.writeReg, State.writeReg64, hfc3_pc']
                      bv_omega
                    · simp (config := {decide := true}) only [State.advancePC, State.writeReg, State.writeReg64,
                        ↓reduceIte]
              rw [← hs5_def] at hw5
              rcases hstep5 with hnr5 | ⟨hs5_pc, hs5_sp, hs5_mem⟩
              · rcases hw5 with ⟨hrun5, _, _, _⟩ | ⟨hrun5, _, _, _⟩ <;> exact absurd hrun5 hnr5
              · rcases hw5 with ⟨_, hfetch5, _, _⟩ | ⟨_, hfetch5, hinner5, _⟩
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
                    simp only [mkEvent, ci4, dataAccesses, evalAddrMode, State.readReg64, MemWidth.bytes, hfc3_sp', hsub8, Bool.false_eq_true, ↓reduceIte]
                  have ha4_low : (mkEvent ci4 fc3).low = fc3.sp := rfl
                  have ha4_tgt : (mkEvent ci4 fc3).target = none := rfl
                  have ha5 : mkEvent ci5 s5 = { pc := s5.pc, low := s5.sp, accesses := [], target := none } := rfl

                  have hperm_fc3 : ∀ p, (prog.evalInst ci5 s5).mem.perm p = s.mem.perm p := by
                    intro p
                    change s5.mem.perm p = s.mem.perm p
                    rw [hs5_mem, hfc3_perm, hs4_mem, hs3_mem, hs2_mem, hs1_perm]
                  have hlazy_fc3 : ∀ p, s.mem.isLazyFree p = false → (prog.evalInst ci5 s5).mem.isLazyFree p = false := by
                    intro p hp
                    change s5.mem.isLazyFree p = false
                    rw [hs5_mem]; exact hfc3_lazy p (hs4_mem ▸ hs3_mem ▸ hs2_mem ▸ hs1_lazy p hp)
                  have hfm3 : evs3.filterMap (fun ev => ev.target) = [] :=
                    filterMap_target_nil evs3 (fun ev => ev.target) (fun ev hev => (hinfo3 ev hev).1)
                  refine ⟨hperm_fc3, hlazy_fc3, ?_, ?_, ?_, ?_, ?_, ?_⟩
                  · rw [hevsTail_eq]
                    simp only [List.length_cons, List.length_append, List.length_nil, hlen3]
                  · intro ev hev
                    rw [hevsTail_eq] at hev
                    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hev
                    rcases hev with rfl | rfl | rfl | rfl | hev3 | rfl | rfl
                    · left; exact ha0_low
                    · right; rw [ha1, hs1_sp]
                    · right; rw [ha2, hs2_sp, hs1_sp]
                    · right; rw [ha3_low, hs3_sp, hs2_sp, hs1_sp]
                    · right; rw [(hinfo3 ev hev3).2, hs4_sp, hs3_sp, hs2_sp, hs1_sp]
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
                    have ha1_tgt : (mkEvent ci1 s1).target = none := rfl
                    have ha2_tgt : (mkEvent ci2 s2).target = none := rfl
                    have ha5_tgt : (mkEvent ci5 s5).target = none := rfl
                    simp only [List.filterMap_cons, List.filterMap_append, List.filterMap_nil,
                      ha0_tgt, ha1_tgt, ha2_tgt, ha3_tgt, ha4_tgt, ha5_tgt, hfm3]
                    rfl
                  · have hreads3' : (evs3.flatMap Event.accesses).filter (fun da => da.write == false) =
                        [{ write := false, address := s.readReg64 (argReg 0) + 48#64, bytes := 1 }] := by
                      have h0 : s4.readReg64 (argReg 0) = s.readReg64 (argReg 0) + 48#64 := hs4_x0
                      rw [h0] at hreads3; exact hreads3
                    have ha1_acc : (mkEvent ci1 s1).accesses = [] := rfl
                    have ha2_acc : (mkEvent ci2 s2).accesses = [] := rfl
                    have ha5_acc : (mkEvent ci5 s5).accesses = [] := rfl
                    rw [hevsTail_eq]
                    simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_nil, List.nil_append,
                      List.filter_cons, List.filter_append, List.filter_nil,
                      ha0_acc, ha1_acc, ha2_acc, ha3_acc, ha4_acc, ha5_acc, hreads3']
                    rfl
                  · have hwrites3' : (evs3.flatMap Event.accesses).filter (fun da => da.write == true) =
                        [{ write := true, address := s.readReg64 (argReg 1), bytes := 8 }] := by
                      have h1 : s4.readReg64 (argReg 1) = s.readReg64 (argReg 1) := hs4_x1
                      rw [h1] at hwrites3; exact hwrites3
                    have ha1_acc : (mkEvent ci1 s1).accesses = [] := rfl
                    have ha2_acc : (mkEvent ci2 s2).accesses = [] := rfl
                    have ha5_acc : (mkEvent ci5 s5).accesses = [] := rfl
                    rw [hevsTail_eq]
                    simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_nil, List.nil_append,
                      List.filter_cons, List.filter_append, List.filter_nil,
                      ha0_acc, ha1_acc, ha2_acc, ha3_acc, ha4_acc, ha5_acc, hwrites3']
                    rfl
                · have hf5 : prog.fetchMem s5.mem (c2Base + 20#64) = some ci5 := by
                    rw [hs5_mem, ← hdec5]; exact hfetch_c2 fc3.mem hfc3_load2 ⟨5, by decide⟩
                  rw [hs5_pc, hf5] at hfetch5; cases hfetch5
                  exact absurd ⟨by simp [ci5, isReturn], rfl⟩ hinner5

private def callerLinkedArr (base c2Base : BitVec 64) : Array (BitVec 32) :=
  #[words0[0], words0[1], words0[2], words0[3],
    blWord (callImm (base + 16#64) c2Base),
    words0[5], words0[6], words0[7], words0[8], words0[9], words0[10], words0[11],
    words0[12], words0[13], words0[14], words0[15], words0[16], words0[17], words0[18]]

private theorem callerLinkedArr_size (base c2Base : BitVec 64) :
    (callerLinkedArr base c2Base).size = 19 := rfl

private theorem caller_fetchAt {e : Contract.Env} {c2Base : BitVec 64}
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords e.base c2Base))
    (k : Fin 19) (mem : Arm64.Memory)
    (hload : (Arm64.Program.ofWords e.base (callerLinkedArr e.base c2Base).toList).CodeLoaded mem) :
    e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * k.val)) =
      Arm64.decode ((callerLinkedArr e.base c2Base)[k.val]'((callerLinkedArr_size e.base c2Base).symm ▸ k.isLt)) := by
  rw [hProg]
  exact fetch_word_at e.base (callerLinkedArr e.base c2Base) mem hload ⟨k.val, (callerLinkedArr_size e.base c2Base).symm ▸ k.isLt⟩

private theorem bv64_sub_eq_sub48_add (x : BitVec 64) (a c : Nat) (h : a + c = 48) :
    x - BitVec.ofNat 64 a = x - 48#64 + BitVec.ofNat 64 c := by
  have hc48 : BitVec.ofNat 64 a + BitVec.ofNat 64 c = 48#64 := by
    rw [← BitVec.ofNat_add, h]
  rw [← hc48, ← BitVec.sub_sub, BitVec.sub_add_cancel]

private theorem bv64_sub32_toNat (sp : BitVec 64) (h48 : 48 ≤ sp.toNat) :
    (sp - 32#64).toNat = sp.toNat - 32 := by
  have hlt := sp.isLt
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]
  simp

private theorem bv64_sub48_add_off_toNat (sp : BitVec 64) (h48 : 48 ≤ sp.toNat) (off : Nat) (hoff : off < 48) :
    (sp - 48#64 + BitVec.ofNat 64 off).toNat = sp.toNat - 48 + off := by
  have hlt := sp.isLt
  rw [BitVec.toNat_add, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega)),
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Nat.mod_eq_of_lt (by omega : 48 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]
  omega

private theorem bv64_sub_add_j (x : BitVec 64) (a b c j : Nat) (h : b + c = a) :
    x - BitVec.ofNat 64 b + BitVec.ofNat 64 j = x - BitVec.ofNat 64 a + BitVec.ofNat 64 (c + j) := by
  have h1 : BitVec.ofNat 64 (c + j) = BitVec.ofNat 64 c + BitVec.ofNat 64 j := BitVec.ofNat_add c j
  have h2 : BitVec.ofNat 64 b + BitVec.ofNat 64 c = BitVec.ofNat 64 a := by
    rw [← BitVec.ofNat_add, h]
  rw [h1, ← BitVec.add_assoc, ← h2, ← BitVec.sub_sub, BitVec.sub_add_cancel]

private theorem bv64_sub32_sub16 (sp : BitVec 64) : sp - 32#64 - 16#64 = sp - 48#64 := by
  rw [BitVec.sub_sub]; rfl

private theorem sub32_disj_sub16 (sp : BitVec 64) (h48 : 48 ≤ sp.toNat) (off j : Nat)
    (hoff : off < 24) (hj : j < 16) :
    sp - 32#64 + BitVec.ofNat 64 off ≠ sp - 48#64 + BitVec.ofNat 64 j := by
  intro heq
  have h1 : (sp - 32#64 + BitVec.ofNat 64 off).toNat = sp.toNat - 32 + off := by
    have hlt := sp.isLt
    rw [BitVec.toNat_add, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega)),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [Nat.mod_eq_of_lt (by omega : 32 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]
    omega
  have h2 : (sp - 48#64 + BitVec.ofNat 64 j).toNat = sp.toNat - 48 + j := by
    have hlt := sp.isLt
    rw [BitVec.toNat_add, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega)),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [Nat.mod_eq_of_lt (by omega : 48 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
    omega
  have hn := congrArg BitVec.toNat heq
  rw [h1, h2] at hn; omega

private theorem val_comp_bv :
    ((((0#16 : BitVec 16).zeroExtend 64 <<< 0 &&& ~~~(0xffff#64 <<< 16)) ||| ((0xd650#16 : BitVec 16).zeroExtend 64 <<< 16)) &&&
      ~~~(0xffff#64 <<< 32)) ||| ((0x1dc#16 : BitVec 16).zeroExtend 64 <<< 32) = 2048000000000#64 := by rfl

private theorem val_noncomp_bv :
    ((((0x4000#16 : BitVec 16).zeroExtend 64 <<< 0 &&& ~~~(0xffff#64 <<< 16)) ||| ((0x7359#16 : BitVec 16).zeroExtend 64 <<< 16)) &&&
      ~~~(0xffff#64 <<< 32)) ||| ((0x7#16 : BitVec 16).zeroExtend 64 <<< 32) = 32000000000#64 := by rfl

private theorem subs_1_0_ne_true :
    ConditionHolds .NE (evalAddSub .W64 .SUBS 1#64 0#64 none).2.get! = true := by
  simp [ConditionHolds, evalAddSub, AddWithCarry64]

private theorem subs_0_0_ne_false :
    ConditionHolds .NE (evalAddSub .W64 .SUBS 0#64 0#64 none).2.get! = false := by
  simp [ConditionHolds, evalAddSub, AddWithCarry64]

private theorem read8_write64_bv (m : Arm64.Memory) (base v : BitVec 64)
    (hfit : base.toNat + 8 ≤ 2 ^ 64) (j : Nat) (hj : j < 8) :
    (m.write64 base v).read8 (base + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8 := by
  have h1 : addr base.toNat = base := BitVec.eq_of_toNat_eq (by simp [addr])
  have h2 : addr (base.toNat + j) = base + BitVec.ofNat 64 j := by
    apply BitVec.eq_of_toNat_eq
    have hlt := base.isLt
    simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + j < 2 ^ 64)]
  have h := read8_write64_byte m base.toNat hfit v j hj
  rwa [h1, h2] at h

set_option maxHeartbeats 800000 in
private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hFix : fixEnv e)
    (hadm : Admissible (argsList a) 48 (spec.readable m a) (spec.writable m a) e m)
    (hEnt : spec.entry m a) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      Returned e f ∧
      (f.readReg64 (argReg 0)).toNat = Status.OK ∧
      HoldsU64 f.mem.read8 a.out (maxEffectiveBalance a.preset m a.validator) ∧
      (∀ p, ¬spec.writable m a p → ¬stack e p → f.mem.read8 p = m p) ∧
      (∀ p ∈ dataBytes e false evs, spec.readable m a p ∨ spec.writable m a p) ∧
      (∀ p ∈ dataBytes e true evs, spec.writable m a p) ∧
      (∀ c ∈ calls e evs, c ∈ spec.callees) ∧
      stackUse e evs ≤ 48 ∧
      evs.length ≤ stepBound m a ∧
      dataBytes e false evs =
        [addr (a.validator + 48)].filter (fun p => !decide (stack e p) && !decide (image e p)) ∧
      dataBytes e true evs =
        ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j)).filter
          (fun p => !decide (stack e p) && !decide (image e p)) ∧
      calls e evs =
        ["lantern_has_compounding_withdrawal_credential",
         "lantern_is_compounding_withdrawal_credential"] ∧
      evs.length = stepBound m a := by
  rcases hFix with ⟨hText, hEntry, hMkEv, c2Base, c3Base, hProg, hReach2, hReach3,
    hC2Name, hC3Name, hC2Load0, hC3Load0, hC2ApartStack, hC3ApartStack⟩
  let hfetchAt := caller_fetchAt hProg
  have hsp48 : 48 ≤ e.state.sp.toNat := by simpa [hadm.stackBytes] using hadm.stackRoom
  have hspAligned : checkRegSPAligned e.state .sp = true := by
    unfold checkRegSPAligned
    apply beq_iff_eq.mpr
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hadm.spAligned]; rfl
  have hstackIn : ∀ j < 48, stack e (e.state.sp - 48#64 + BitVec.ofNat 64 j) := by
    intro j hj; unfold stack; rw [hadm.stackBytes]
    have htoNat : (e.state.sp - 48#64 + BitVec.ofNat 64 j).toNat = e.state.sp.toNat - 48 + j :=
      bv64_sub48_add_off_toNat e.state.sp hsp48 j hj
    rw [htoNat]; omega
  have hStackFilter : ∀ (off : Nat), off < 48 → ∀ (n : Nat), off + n ≤ 48 →
      ((List.range n).map (fun j => (e.state.sp - 48#64 + BitVec.ofNat 64 off) + BitVec.ofNat 64 j)).filter
        (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
    intro off _ n hn
    rw [List.filter_eq_nil_iff]
    intro p hp
    simp only [List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hst := hstackIn (off + j) (by omega)
    have hd : decide (stack e (e.state.sp - 48#64 + BitVec.ofNat 64 (off + j))) = true := decide_eq_true hst
    simp [hd]
  let s0 := e.state
  have hpc0 : s0.pc = e.base := by simpa [hEntry] using hadm.pc
  have hx0_0 : s0.readReg64 (argReg 0) = addr a.validator := by
    simpa [argsList] using hadm.argRegs 0 (by simp [argsList])
  have hx1_0 : s0.readReg64 (argReg 1) = addr a.out := by
    simpa [argsList] using hadm.argRegs 1 (by simp [argsList])
  -- Step 0: stp x29, x30, [sp, #-32]!
  have hf0 : e.prog.fetchMem s0.mem s0.pc = some i0 := by
    rw [hpc0]; simpa [callerLinkedArr, dec0] using hfetchAt ⟨0, by omega⟩ s0.mem (hProg ▸ hadm.loaded)
  have hcw0_a : s0.mem.canWrite (s0.sp - 32#64) 8 = true :=
    canWrite8_of_canWrite1 s0.mem (s0.sp - 32#64) fun j hj => by
      have ha : s0.sp - 32#64 + BitVec.ofNat 64 j = s0.sp - 48#64 + BitVec.ofNat 64 (16 + j) := bv64_sub_add_j s0.sp 48 32 16 j rfl
      rw [ha]; exact (hadm.stackPerm _ (hstackIn (16 + j) (by omega))).2
  have hcw0_b : s0.mem.canWrite (s0.sp - 24#64) 8 = true :=
    canWrite8_of_canWrite1 s0.mem (s0.sp - 24#64) fun j hj => by
      have ha : s0.sp - 24#64 + BitVec.ofNat 64 j = s0.sp - 48#64 + BitVec.ofNat 64 (24 + j) := bv64_sub_add_j s0.sp 48 24 24 j rfl
      rw [ha]; exact (hadm.stackPerm _ (hstackIn (24 + j) (by omega))).2
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = e.prog.evalInst i0 s0 := ⟨_, rfl⟩
  have hsub32_8 : s0.sp - 32#64 + 8#64 = s0.sp - 24#64 := by bv_omega
  have hs1_eq : s1 = (((s0.setMem ((s0.mem.write64 (s0.sp - 32#64) (s0.readReg64 (argReg 29))).write64
      (s0.sp - 24#64) (s0.readReg64 (argReg 30)))).writeReg64 .sp (s0.sp - 32#64)).advancePC) := by
    rw [hs1_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i0, execStp]
    have hspA : checkAddrSPAligned s0 (.PreIndex .sp (-32#64)) = true := hspAligned
    have hea : evalAddrMode s0 (.PreIndex .sp (-32#64)) = (s0.sp - 32#64, some (.sp, s0.sp - 32#64)) := by
      simp only [evalAddrMode, State.readReg64, s0]
      have hadd : e.state.sp + (-32#64 : BitVec 64) = e.state.sp - 32#64 := by bv_omega
      rw [hadd]
    simp only [hspA, hea, Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes,
      hsub32_8, hcw0_a, hcw0_b, Arm64.Memory.writeSized, argReg]
    rfl
  have hs1_run : s1.status = .Running := by rw [hs1_eq]; exact hadm.running
  have hs1_pc : s1.pc = e.base + 4#64 := by
    rw [hs1_eq]; simp [State.advancePC, State.writeReg64, State.setMem, hpc0]
  have hs1_sp : s1.sp = s0.sp - 32#64 := by
    rw [hs1_eq]; simp [State.advancePC, State.writeReg64, State.setMem]
  have hs1_mem_eq : s1.mem = (s0.mem.write64 (s0.sp - 32#64) (s0.readReg64 (argReg 29))).write64
      (s0.sp - 24#64) (s0.readReg64 (argReg 30)) := by rw [hs1_eq]; rfl
  have hs1_perm : ∀ p, s1.mem.perm p = s0.mem.perm p := by
    intro p; rw [hs1_mem_eq, perm_write64, perm_write64]
  have hs1_lazy : ∀ p, s0.mem.isLazyFree p = false → s1.mem.isLazyFree p = false := by
    intro p hp; rw [hs1_mem_eq]
    exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hp)
  have hs1_mem_outside : ∀ p, ¬stack e p → s1.mem.read8 p = s0.mem.read8 p := by
    intro p hp
    have hne1 : ∀ k < 8, p ≠ s0.sp - 32#64 + BitVec.ofNat 64 k := by
      intro k hk heq; apply hp
      have ha : s0.sp - 32#64 + BitVec.ofNat 64 k = s0.sp - 48#64 + BitVec.ofNat 64 (16 + k) := bv64_sub_add_j s0.sp 48 32 16 k rfl
      rw [heq, ha]; exact hstackIn (16 + k) (by omega)
    have hne2 : ∀ k < 8, p ≠ s0.sp - 24#64 + BitVec.ofNat 64 k := by
      intro k hk heq; apply hp
      have ha : s0.sp - 24#64 + BitVec.ofNat 64 k = s0.sp - 48#64 + BitVec.ofNat 64 (24 + k) := bv64_sub_add_j s0.sp 48 24 24 k rfl
      rw [heq, ha]; exact hstackIn (24 + k) (by omega)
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
  have hs1_x0 : s1.readReg64 (argReg 0) = addr a.validator := by
    rw [hs1_eq, readReg64_advancePC]
    simpa [State.setMem, State.writeReg64, State.writeReg, State.readReg64, argReg] using hx0_0
  have hs1_x1 : s1.readReg64 (argReg 1) = addr a.out := by
    rw [hs1_eq, readReg64_advancePC]
    simpa [State.setMem, State.writeReg64, State.writeReg, State.readReg64, argReg] using hx1_0
  have hs1_saved : ∀ k, 18 ≤ k → k ≤ 28 → s1.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k _ _
    rw [hs1_eq, readReg64_advancePC]; rfl
  have hsp48' : 48 ≤ s0.sp.toNat := hsp48
  have hspLt' : s0.sp.toNat < 2 ^ 64 := s0.sp.isLt
  have hs0_sub32_toNat : (s0.sp - 32#64).toNat = s0.sp.toNat - 32 := bv64_sub32_toNat s0.sp hsp48'
  have hs0_sub24_toNat : (s0.sp - 24#64).toNat = s0.sp.toNat - 24 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; simp
  have hs0_sub32_fit : (s0.sp - 32#64).toNat + 8 ≤ 2 ^ 64 := by rw [hs0_sub32_toNat]; omega
  have hs0_sub24_fit : (s0.sp - 24#64).toNat + 8 ≤ 2 ^ 64 := by rw [hs0_sub24_toNat]; omega
  have hs1_read_x29 : s1.mem.read64 (s0.sp - 32#64) = s0.readReg64 (argReg 29) := by
    rw [hs1_mem_eq]
    have hdisj : ∀ j < 8, ∀ k < 8, s0.sp - 32#64 + BitVec.ofNat 64 j ≠ s0.sp - 24#64 + BitVec.ofNat 64 k := by
      intro j hj k hk heq
      have hn := congrArg BitVec.toNat heq
      have h1 : (s0.sp - 32#64 + BitVec.ofNat 64 j).toNat = s0.sp.toNat - 32 + j := by
        rw [BitVec.toNat_add, hs0_sub32_toNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      have h2 : (s0.sp - 24#64 + BitVec.ofNat 64 k).toNat = s0.sp.toNat - 24 + k := by
        rw [BitVec.toNat_add, hs0_sub24_toNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2] at hn; omega
    have hsame : ((s0.mem.write64 (s0.sp - 32#64) (s0.readReg64 (argReg 29))).write64
        (s0.sp - 24#64) (s0.readReg64 (argReg 30))).read64 (s0.sp - 32#64) =
        (s0.mem.write64 (s0.sp - 32#64) (s0.readReg64 (argReg 29))).read64 (s0.sp - 32#64) := by
      unfold Arm64.Memory.read64; dsimp only
      rw [read8_write64_ne_of_forall _ _ _ _ (fun k hk => hdisj 7 (by omega) k hk),
        read8_write64_ne_of_forall _ _ _ _ (fun k hk => hdisj 6 (by omega) k hk),
        read8_write64_ne_of_forall _ _ _ _ (fun k hk => hdisj 5 (by omega) k hk),
        read8_write64_ne_of_forall _ _ _ _ (fun k hk => hdisj 4 (by omega) k hk),
        read8_write64_ne_of_forall _ _ _ _ (fun k hk => hdisj 3 (by omega) k hk),
        read8_write64_ne_of_forall _ _ _ _ (fun k hk => hdisj 2 (by omega) k hk),
        read8_write64_ne_of_forall _ _ _ _ (fun k hk => hdisj 1 (by omega) k hk),
        read8_write64_ne_of_forall _ _ _ (s0.sp - 32#64 + 0#64) (fun k hk => hdisj 0 (by omega) k hk)]
    rw [hsame]
    unfold Arm64.Memory.read64; dsimp only
    rw [read8_write64_bv _ _ _ hs0_sub32_fit 7 (by omega),
      read8_write64_bv _ _ _ hs0_sub32_fit 6 (by omega),
      read8_write64_bv _ _ _ hs0_sub32_fit 5 (by omega),
      read8_write64_bv _ _ _ hs0_sub32_fit 4 (by omega),
      read8_write64_bv _ _ _ hs0_sub32_fit 3 (by omega),
      read8_write64_bv _ _ _ hs0_sub32_fit 2 (by omega),
      read8_write64_bv _ _ _ hs0_sub32_fit 1 (by omega),
      show (s0.mem.write64 (s0.sp - 32#64) (s0.readReg64 (argReg 29))).read8 (s0.sp - 32#64 + 0#64) =
        (s0.readReg64 (argReg 29)).extractLsb' (8 * 0) 8 from read8_write64_bv _ _ _ hs0_sub32_fit 0 (by omega)]
    exact pack_extractLsb8 _
  have hs1_read_x30 : s1.mem.read64 (s0.sp - 24#64) = s0.readReg64 (argReg 30) := by
    rw [hs1_mem_eq]
    unfold Arm64.Memory.read64; dsimp only
    rw [read8_write64_bv _ _ _ hs0_sub24_fit 7 (by omega),
      read8_write64_bv _ _ _ hs0_sub24_fit 6 (by omega),
      read8_write64_bv _ _ _ hs0_sub24_fit 5 (by omega),
      read8_write64_bv _ _ _ hs0_sub24_fit 4 (by omega),
      read8_write64_bv _ _ _ hs0_sub24_fit 3 (by omega),
      read8_write64_bv _ _ _ hs0_sub24_fit 2 (by omega),
      read8_write64_bv _ _ _ hs0_sub24_fit 1 (by omega),
      show ((s0.mem.write64 (s0.sp - 32#64) (s0.readReg64 (argReg 29))).write64
          (s0.sp - 24#64) (s0.readReg64 (argReg 30))).read8 (s0.sp - 24#64 + 0#64) =
        (s0.readReg64 (argReg 30)).extractLsb' (8 * 0) 8 from read8_write64_bv _ _ _ hs0_sub24_fit 0 (by omega)]
    exact pack_extractLsb8 _
  -- Step 1: mov x29, sp (add x29, sp, #0)
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [hs1_pc]; simpa [callerLinkedArr, dec1] using hfetchAt ⟨1, by omega⟩ s1.mem (hProg ▸ hs1_load)
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  have hs2_eq : s2 = (s1.writeReg64 (.gpr 29#5) s1.sp).advancePC := by
    rw [hs2_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i1, execAddSubImm]
    simp [State.readReg, State.readReg64, evalAddSub, addWithCarry64_false_res,
      State.writeReg, State.writeReg64, BitVec.add_zero]
  have hs2_run : s2.status = .Running := by rw [hs2_eq]; exact hs1_run
  have hs2_pc : s2.pc = e.base + 8#64 := by
    rw [hs2_eq]; simp only [State.advancePC, State.writeReg64, hs1_pc]
    rw [BitVec.add_assoc, show 4#64 + 4#64 = 8#64 from rfl]
  have hs2_sp : s2.sp = s0.sp - 32#64 := by rw [hs2_eq]; exact hs1_sp
  have hs2_mem : s2.mem = s1.mem := by rw [hs2_eq]; rfl
  have hs2_x0 : s2.readReg64 (argReg 0) = addr a.validator := by
    rw [hs2_eq, readReg64_advancePC]
    exact (writeReg64_readReg64_diff _ 29#5 0#5 _ (by decide)).trans hs1_x0
  have hs2_x1 : s2.readReg64 (argReg 1) = addr a.out := by
    rw [hs2_eq, readReg64_advancePC]
    exact (writeReg64_readReg64_diff _ 29#5 1#5 _ (by decide)).trans hs1_x1
  have hs2_saved : ∀ k, 18 ≤ k → k ≤ 28 → s2.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hne : BitVec.ofNat 5 k ≠ 29#5 := by
      intro heq; have hn := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)] at hn; omega
    rw [hs2_eq, readReg64_advancePC]
    exact (writeReg64_readReg64_diff _ 29#5 (BitVec.ofNat 5 k) _ hne).trans (hs1_saved k hk1 hk2)
  -- Step 2: str x1, [sp, #16] -> sp - 16
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    rw [hs2_pc, hs2_mem]; simpa [callerLinkedArr, dec2] using hfetchAt ⟨2, by omega⟩ s1.mem (hProg ▸ hs1_load)
  have hsp32_aligned : (s0.sp - 32#64 &&& 15#64 == 0#64) = true := by
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, bv64_sub32_toNat s0.sp hsp48]
    have h16 : e.state.sp.toNat % 16 = 0 := hadm.spAligned
    dsimp only [s0]
    omega
  have hs2_sp_aligned : checkAddrSPAligned s2 (.Offset .sp 16#64) = true := by
    unfold checkAddrSPAligned AddrMode.baseReg; change s2.spAligned = true
    unfold Arm64.State.spAligned; rw [hs2_sp]; exact hsp32_aligned
  have hcw2 : s2.mem.canWrite (s0.sp - 16#64) 8 = true := by
    rw [hs2_mem]
    refine (canWrite_of_perm_eq hs1_perm (s0.sp - 16#64) 8).trans ?_
    exact canWrite8_of_canWrite1 s0.mem (s0.sp - 16#64) fun j hj => by
      have ha : s0.sp - 16#64 + BitVec.ofNat 64 j = s0.sp - 48#64 + BitVec.ofNat 64 (32 + j) := bv64_sub_add_j s0.sp 48 16 32 j rfl
      rw [ha]; exact (hadm.stackPerm _ (hstackIn (32 + j) (by omega))).2
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
  have hsub32_16 : s0.sp - 32#64 + 16#64 = s0.sp - 16#64 := by bv_omega
  have hs3_eq : s3 = (s2.setMem (s2.mem.write64 (s0.sp - 16#64) (addr a.out))).advancePC := by
    rw [hs3_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i2, execStr]
    have hea : evalAddrMode s2 (.Offset .sp 16#64) = (s0.sp - 16#64, none) := by
      simp [evalAddrMode, State.readReg64, hs2_sp, hsub32_16]
    have hx1' : s2.readReg64 (.gpr 1#5) = addr a.out := hs2_x1
    simp only [hs2_sp_aligned, hea, Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes,
      hx1', hcw2, Arm64.Memory.writeSized]
  have hs3_run : s3.status = .Running := by rw [hs3_eq]; exact hs2_run
  have hs3_pc : s3.pc = e.base + 12#64 := by
    rw [hs3_eq]; dsimp only [State.advancePC, State.setMem]; rw [hs2_pc, BitVec.add_assoc]; rfl
  have hs3_sp : s3.sp = s0.sp - 32#64 := by rw [hs3_eq]; exact hs2_sp
  have hs3_mem_eq : s3.mem = s2.mem.write64 (s0.sp - 16#64) (addr a.out) := by rw [hs3_eq]; rfl
  have hs3_perm : ∀ p, s3.mem.perm p = s0.mem.perm p := by
    intro p; rw [hs3_mem_eq, perm_write64, hs2_mem, hs1_perm]
  have hs3_lazy : ∀ p, s0.mem.isLazyFree p = false → s3.mem.isLazyFree p = false := by
    intro p hp; rw [hs3_mem_eq]
    exact isLazyFree_write64_false _ _ _ _ (hs2_mem ▸ hs1_lazy p hp)
  have hs3_mem_outside : ∀ p, ¬stack e p → s3.mem.read8 p = s0.mem.read8 p := by
    intro p hp
    have hne : ∀ k < 8, p ≠ s0.sp - 16#64 + BitVec.ofNat 64 k := by
      intro k hk heq; apply hp
      have ha : s0.sp - 16#64 + BitVec.ofNat 64 k = s0.sp - 48#64 + BitVec.ofNat 64 (32 + k) := bv64_sub_add_j s0.sp 48 16 32 k rfl
      rw [heq, ha]; exact hstackIn (32 + k) (by omega)
    rw [hs3_mem_eq, read8_write64_ne_of_forall _ _ _ _ hne, hs2_mem, hs1_mem_outside p hp]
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
  have hs3_read_x29 : s3.mem.read64 (s0.sp - 32#64) = s0.readReg64 (argReg 29) := by
    have hdisj : ∀ k < 8, ∀ j < 8, s0.sp - 32#64 + BitVec.ofNat 64 k ≠ s0.sp - 16#64 + BitVec.ofNat 64 j := by
      intro k hk j hj heq
      have hn := congrArg BitVec.toNat heq
      have h1 : (s0.sp - 32#64 + BitVec.ofNat 64 k).toNat = s0.sp.toNat - 32 + k := by
        have hlt := s0.sp.isLt; bv_omega
      have h2 : (s0.sp - 16#64 + BitVec.ofNat 64 j).toNat = s0.sp.toNat - 16 + j := by
        have hlt := s0.sp.isLt; bv_omega
      rw [h1, h2] at hn; omega
    rw [hs3_mem_eq]; unfold Arm64.Memory.read64; dsimp only
    rw [read8_write64_ne_of_forall _ _ _ _ (hdisj 7 (by omega)),
      read8_write64_ne_of_forall _ _ _ _ (hdisj 6 (by omega)),
      read8_write64_ne_of_forall _ _ _ _ (hdisj 5 (by omega)),
      read8_write64_ne_of_forall _ _ _ _ (hdisj 4 (by omega)),
      read8_write64_ne_of_forall _ _ _ _ (hdisj 3 (by omega)),
      read8_write64_ne_of_forall _ _ _ _ (hdisj 2 (by omega)),
      read8_write64_ne_of_forall _ _ _ _ (hdisj 1 (by omega)),
      read8_write64_ne_of_forall _ _ _ _ (by simpa using hdisj 0 (by omega))]
    exact hs2_mem ▸ hs1_read_x29
  have hs3_read_x30 : s3.mem.read64 (s0.sp - 24#64) = s0.readReg64 (argReg 30) := by
    have hdisj : ∀ k < 8, ∀ j < 8, s0.sp - 24#64 + BitVec.ofNat 64 k ≠ s0.sp - 16#64 + BitVec.ofNat 64 j := by
      intro k hk j hj heq
      have hn := congrArg BitVec.toNat heq
      have h1 : (s0.sp - 24#64 + BitVec.ofNat 64 k).toNat = s0.sp.toNat - 24 + k := by
        have hlt := s0.sp.isLt; bv_omega
      have h2 : (s0.sp - 16#64 + BitVec.ofNat 64 j).toNat = s0.sp.toNat - 16 + j := by
        have hlt := s0.sp.isLt; bv_omega
      rw [h1, h2] at hn; omega
    rw [hs3_mem_eq]; unfold Arm64.Memory.read64; dsimp only
    rw [read8_write64_ne_of_forall _ _ _ _ (hdisj 7 (by omega)),
      read8_write64_ne_of_forall _ _ _ _ (hdisj 6 (by omega)),
      read8_write64_ne_of_forall _ _ _ _ (hdisj 5 (by omega)),
      read8_write64_ne_of_forall _ _ _ _ (hdisj 4 (by omega)),
      read8_write64_ne_of_forall _ _ _ _ (hdisj 3 (by omega)),
      read8_write64_ne_of_forall _ _ _ _ (hdisj 2 (by omega)),
      read8_write64_ne_of_forall _ _ _ _ (hdisj 1 (by omega)),
      read8_write64_ne_of_forall _ _ _ _ (by simpa using hdisj 0 (by omega))]
    exact hs2_mem ▸ hs1_read_x30
  have hs0_sub16_toNat : (s0.sp - 16#64).toNat = s0.sp.toNat - 16 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; simp
  have hs0_sub16_fit : (s0.sp - 16#64).toNat + 8 ≤ 2 ^ 64 := by rw [hs0_sub16_toNat]; omega
  have hs3_read_out : s3.mem.read64 (s0.sp - 16#64) = addr a.out := by
    rw [hs3_mem_eq]; unfold Arm64.Memory.read64; dsimp only
    rw [read8_write64_bv _ _ _ hs0_sub16_fit 7 (by omega),
      read8_write64_bv _ _ _ hs0_sub16_fit 6 (by omega),
      read8_write64_bv _ _ _ hs0_sub16_fit 5 (by omega),
      read8_write64_bv _ _ _ hs0_sub16_fit 4 (by omega),
      read8_write64_bv _ _ _ hs0_sub16_fit 3 (by omega),
      read8_write64_bv _ _ _ hs0_sub16_fit 2 (by omega),
      read8_write64_bv _ _ _ hs0_sub16_fit 1 (by omega),
      show (s2.mem.write64 (s0.sp - 16#64) (addr a.out)).read8 (s0.sp - 16#64 + 0#64) =
        (addr a.out).extractLsb' (8 * 0) 8 from read8_write64_bv _ _ _ hs0_sub16_fit 0 (by omega)]
    exact pack_extractLsb8 _
  have hs3_x0 : s3.readReg64 (argReg 0) = addr a.validator := by
    rw [hs3_eq]; exact hs2_x0
  have hs3_saved : ∀ k, 18 ≤ k → k ≤ 28 → s3.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk1 hk2; rw [hs3_eq]; exact hs2_saved k hk1 hk2
  -- Step 3: add x1, sp, #24 -> sp - 8
  have hf3 : e.prog.fetchMem s3.mem s3.pc = some i3 := by
    rw [hs3_pc]; simpa [callerLinkedArr, dec3] using hfetchAt ⟨3, by omega⟩ s3.mem (hProg ▸ hs3_load)
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = e.prog.evalInst i3 s3 := ⟨_, rfl⟩
  have hsub32_24 : s0.sp - 32#64 + 24#64 = s0.sp - 8#64 := by bv_omega
  have hs4_eq : s4 = (s3.writeReg64 (.gpr 1#5) (s0.sp - 8#64)).advancePC := by
    rw [hs4_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i3, execAddSubImm]
    have hadd : s3.sp + 24#64 = s0.sp - 8#64 := by rw [hs3_sp]; bv_omega
    simp [State.readReg, State.readReg64, evalAddSub, addWithCarry64_false_res,
      State.writeReg, State.writeReg64, State.advancePC,
      show BitVec.zeroExtend 64 (24#12 : BitVec 12) = 24#64 from rfl, hadd]
  have hs4_run : s4.status = .Running := by rw [hs4_eq]; exact hs3_run
  have hs4_pc : s4.pc = e.base + 16#64 := by
    rw [hs4_eq]; dsimp only [State.advancePC, State.writeReg64]; rw [hs3_pc, BitVec.add_assoc]; rfl
  have hs4_sp : s4.sp = s0.sp - 32#64 := by rw [hs4_eq]; exact hs3_sp
  have hs4_mem : s4.mem = s3.mem := by rw [hs4_eq]; rfl
  have hs4_x0 : s4.readReg64 (argReg 0) = addr a.validator := by
    rw [hs4_eq, readReg64_advancePC]
    exact (writeReg64_readReg64_diff _ 1#5 0#5 _ (by decide)).trans hs3_x0
  have hs4_x1 : s4.readReg64 (argReg 1) = s0.sp - 8#64 := by
    rw [hs4_eq, readReg64_advancePC]
    change (s3.writeReg64 (.gpr 1#5) (s0.sp - 8#64)).readReg64 (.gpr 1#5) = s0.sp - 8#64
    exact writeReg64_readReg64_same _ 1#5 (by decide) _
  have hs4_saved : ∀ k, 18 ≤ k → k ≤ 28 → s4.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hne : BitVec.ofNat 5 k ≠ 1#5 := by
      intro heq; have hn := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)] at hn; omega
    rw [hs4_eq, readReg64_advancePC]
    exact (writeReg64_readReg64_diff _ 1#5 (BitVec.ofNat 5 k) _ hne).trans (hs3_saved k hk1 hk2)
  -- Step 4: bl lantern_has_compounding_withdrawal_credential
  let i4 : Arm64.Instr := .bl ((callImm (e.base + 16#64) c2Base).signExtend 64 <<< 2)
  have hdec4 : decode ((callerLinkedArr e.base c2Base)[4]'((callerLinkedArr_size e.base c2Base).symm ▸ (by decide : 4 < 19))) = some i4 :=
    decode_blWord _
  have hf4 : e.prog.fetchMem s4.mem s4.pc = some i4 := by
    rw [hs4_pc, hs4_mem, ← hdec4]
    exact hfetchAt ⟨4, by decide⟩ s3.mem (hProg ▸ hs3_load)
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = e.prog.evalInst i4 s4 := ⟨_, rfl⟩
  have hs5_eq : s5 = (s4.setPC c2Base).writeReg64 (.gpr 30#5) (e.base + 20#64) := by
    rw [hs5_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i4]
    have ht : s4.pc + ((callImm (e.base + 16#64) c2Base).signExtend 64 <<< 2) = c2Base := by
      rw [hs4_pc]; exact call_target_of_reach _ _ hReach2
    have hret : s4.pc + 4#64 = e.base + 20#64 := by rw [hs4_pc]; bv_omega
    rw [ht, hret]; rfl
  have hs5_run : s5.status = .Running := by rw [hs5_eq]; exact hs4_run
  have hs5_pc : s5.pc = c2Base := by rw [hs5_eq]; rfl
  have hs5_sp : s5.sp = s0.sp - 32#64 := by rw [hs5_eq]; exact hs4_sp
  have hs5_mem : s5.mem = s3.mem := by rw [hs5_eq]; exact hs4_mem
  have hs5_x0 : s5.readReg64 (argReg 0) = addr a.validator := by
    rw [hs5_eq]
    change ((s4.setPC c2Base).writeReg64 (.gpr 30#5) (e.base + 20#64)).readReg64 (.gpr 0#5) = _
    rw [writeReg64_readReg64_diff _ 30#5 0#5 _ (by decide), readReg64_setPC]
    exact hs4_x0
  have hs5_x1 : s5.readReg64 (argReg 1) = s0.sp - 8#64 := by
    rw [hs5_eq]
    change ((s4.setPC c2Base).writeReg64 (.gpr 30#5) (e.base + 20#64)).readReg64 (.gpr 1#5) = _
    rw [writeReg64_readReg64_diff _ 30#5 1#5 _ (by decide), readReg64_setPC]
    exact hs4_x1
  have hs5_lr : s5.readReg64 (argReg 30) = e.base + 20#64 := by
    rw [hs5_eq]
    change ((s4.setPC c2Base).writeReg64 (.gpr 30#5) (e.base + 20#64)).readReg64 (.gpr 30#5) = _
    exact writeReg64_readReg64_same _ 30#5 (by decide) _
  have hs5_saved : ∀ k, 18 ≤ k → k ≤ 28 → s5.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hne : BitVec.ofNat 5 k ≠ 30#5 := by
      intro heq; have hn := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)] at hn; omega
    rw [hs5_eq]
    change ((s4.setPC c2Base).writeReg64 (.gpr 30#5) (e.base + 20#64)).readReg64 (.gpr (BitVec.ofNat 5 k)) = _
    rw [writeReg64_readReg64_diff _ 30#5 (BitVec.ofNat 5 k) _ hne, readReg64_setPC]
    exact hs4_saved k hk1 hk2
  -- Call lantern_has_compounding_withdrawal_credential at c2Base
  have hs0_sub8_toNat : (s0.sp - 8#64).toNat = s0.sp.toNat - 8 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; simp
  let tmpOut := (s0.sp - 8#64).toNat
  have htmpOut_fit : Fits tmpOut 8 := by
    unfold Fits; change (s0.sp - 8#64).toNat + 8 ≤ 2 ^ 64
    rw [hs0_sub8_toNat]; omega
  have htmpOut_addr : addr tmpOut = s0.sp - 8#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [addr, tmpOut, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]
  let c2Args : HasCompoundingWithdrawalCredential.Args := ⟨a.validator, tmpOut⟩
  let eC2 : Contract.Env :=
    { state := s5
      prog := Arm64.Program.ofWords c2Base
        (Lantern.Proofs.ARM64.lantern_has_compounding_withdrawal_credential.linkedWords c2Base c3Base)
      base := c2Base
      textBytes := Lantern.Models.ARM64.lantern_has_compounding_withdrawal_credential.bytes0.size
      entryOffset := 0
      mkEvent := mkEvent
      stackBytes := 16
      calleeName := fun p => if p = c3Base then "lantern_is_compounding_withdrawal_credential" else "" }
  have hc2Ent : HasCompoundingWithdrawalCredential.spec.entry s5.mem.read8 c2Args := by
    refine ⟨hEnt.1, hEnt.2.1, ?_, htmpOut_fit, ?_⟩
    · have hal : s0.sp.toNat % 16 = 0 := hadm.spAligned
      change (s0.sp - 8#64).toNat % 8 = 0
      rw [hs0_sub8_toNat]; omega
    · apply Classical.byContradiction
      intro hna
      have hov : ∃ p, Within tmpOut 8 p ∧ Within a.validator 128 p := by
        unfold Apart at hna
        have hlt : ¬(tmpOut + 8 ≤ a.validator) ∧ ¬(a.validator + 128 ≤ tmpOut) :=
          ⟨fun h => hna (Or.inl h), fun h => hna (Or.inr h)⟩
        have hOutLt : tmpOut < 2 ^ 64 := BitVec.isLt _
        have : ∃ n, tmpOut ≤ n ∧ n < tmpOut + 8 ∧ a.validator ≤ n ∧ n < a.validator + 128 := by
          refine ⟨max tmpOut a.validator, Nat.le_max_left _ _, ?_, Nat.le_max_right _ _, ?_⟩ <;> omega
        rcases this with ⟨n, hn1, hn2, hn3, hn4⟩
        refine ⟨addr n, ?_, ?_⟩ <;>
        · unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
            have := hEnt.2.1; unfold Fits at this; omega)]; omega
      rcases hov with ⟨p, hpOut, hpVal⟩
      have hst : stack e p := by
        unfold stack; rw [hadm.stackBytes]
        unfold Within at hpOut
        change (s0.sp - 8#64).toNat ≤ p.toNat ∧ p.toNat < (s0.sp - 8#64).toNat + 8 at hpOut
        rw [hs0_sub8_toNat] at hpOut
        change s0.sp.toNat - 48 ≤ p.toNat ∧ p.toNat < s0.sp.toNat; omega
      exact (hadm.stackApart p hst).2.1 hpVal
  have hc2Stack_sub : ∀ p, stack eC2 p → stack e p := by
    intro p hp
    unfold stack at hp ⊢
    dsimp only [eC2] at hp; rw [hs5_sp] at hp; rw [hadm.stackBytes]
    have htoNat : (s0.sp - 32#64).toNat = s0.sp.toNat - 32 := bv64_sub32_toNat s0.sp hsp48
    rw [htoNat] at hp; change s0.sp.toNat - 48 ≤ p.toNat ∧ p.toNat < s0.sp.toNat; omega
  have hc2Load2 : (Arm64.Program.ofWords c2Base
      (Lantern.Proofs.ARM64.lantern_has_compounding_withdrawal_credential.linkedWords c2Base c3Base)).CodeLoaded s5.mem := by
    rw [hs5_mem]
    refine codeLoaded_of_mem_eq hC2Load0 (fun i hi => ?_) hs3_perm hs3_lazy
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
    exact hs3_mem_outside (c2Base + BitVec.ofNat 64 i) hst
  have hc2Load3 : (Arm64.Program.ofWords c3Base
      Lantern.Proofs.ARM64.lantern_is_compounding_withdrawal_credential.imageWords).CodeLoaded s5.mem := by
    rw [hs5_mem]
    refine codeLoaded_of_mem_eq hC3Load0 (fun i hi => ?_) hs3_perm hs3_lazy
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
    exact hs3_mem_outside (c3Base + BitVec.ofNat 64 i) hst
  have hc2Adm : Lantern.Proofs.ARM64.lantern_has_compounding_withdrawal_credential.machine.admissible
      eC2 s5.mem.read8 c2Args := by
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
          running := hs5_run
          pc := by simpa [eC2] using hs5_pc
          memory := fun _ => rfl
          argCount := by simp [HasCompoundingWithdrawalCredential.argsList]
          argRegs := by
            intro i hi
            match i with
            | 0 => simpa [eC2, c2Args, HasCompoundingWithdrawalCredential.argsList] using hs5_x0
            | 1 => simpa [eC2, c2Args, HasCompoundingWithdrawalCredential.argsList, htmpOut_addr] using hs5_x1
            | _ + 2 => change _ < 2 at hi; omega
          argFit := by
            intro x hx
            dsimp only [c2Args, HasCompoundingWithdrawalCredential.argsList] at hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · have := hEnt.2.1; unfold Fits at this; omega
            · unfold Fits at htmpOut_fit; omega
          spAligned := by
            have h16 : s0.sp.toNat % 16 = 0 := hadm.spAligned
            have htoNat : s5.sp.toNat = s0.sp.toNat - 32 := by rw [hs5_sp]; exact bv64_sub32_toNat s0.sp hsp48
            change s5.sp.toNat % 16 = 0; rw [htoNat]; omega
          stackBytes := rfl
          stackRoom := by
            change 16 ≤ s5.sp.toNat
            rw [hs5_sp]; dsimp only [s0]; rw [bv64_sub32_toNat e.state.sp hsp48]; omega
          stackApart := fun p hp => by
            refine ⟨?_, (hadm.stackApart _ (hc2Stack_sub p hp)).2.1, ?_⟩
            · intro himg
              exact hC2ApartStack p (by simpa [image, eC2] using himg) (hc2Stack_sub p hp)
            · intro hw
              unfold stack at hp; dsimp only [eC2] at hp; rw [hs5_sp] at hp
              change Within tmpOut 8 p at hw; unfold Within at hw
              have h1 : (s0.sp - 32#64).toNat = s0.sp.toNat - 32 := bv64_sub32_toNat s0.sp hsp48
              have h2 : tmpOut = s0.sp.toNat - 8 := by
                exact hs0_sub8_toNat
              rw [h1] at hp; rw [h2] at hw; omega
          dataApart := fun p hp hc => by
            change Within tmpOut 8 p at hp
            have hst : stack e p := by
              unfold stack; rw [hadm.stackBytes]
              unfold Within at hp
              have h2 : tmpOut = s0.sp.toNat - 8 := by
                exact hs0_sub8_toNat
              rw [h2] at hp
              change s0.sp.toNat - 48 ≤ p.toNat ∧ p.toNat < s0.sp.toNat; omega
            exact hC2ApartStack p (by simpa [image, eC2] using hc) hst
          stackPerm := fun p hp => by
            have hsp := hadm.stackPerm p (hc2Stack_sub p hp)
            rw [hs5_mem]
            refine ⟨canRead_of_perm_mono (m1 := s0.mem) hs3_perm hs3_lazy p 1 hsp.1, ?_⟩
            rw [canWrite_of_perm_eq hs3_perm p 1]; exact hsp.2
          readPerm := fun p hp => by
            have hrp := hadm.readPerm p hp
            rw [hs5_mem]
            exact canRead_of_perm_mono (m1 := s0.mem) hs3_perm hs3_lazy p 1 hrp
          writePerm := fun p hp => by
            change Within tmpOut 8 p at hp
            have hst : stack e p := by
              unfold stack; rw [hadm.stackBytes]
              unfold Within at hp
              have h2 : tmpOut = s0.sp.toNat - 8 := by
                exact hs0_sub8_toNat
              rw [h2] at hp
              change s0.sp.toNat - 48 ≤ p.toNat ∧ p.toNat < s0.sp.toNat; omega
            have hsp := hadm.stackPerm p hst
            rw [hs5_mem]
            refine ⟨canRead_of_perm_mono (m1 := s0.mem) hs3_perm hs3_lazy p 1 hsp.1, ?_⟩
            rw [canWrite_of_perm_eq hs3_perm p 1]; exact hsp.2 }
  obtain ⟨⟨fc2, runC2, evsC2, hwC2, rfl⟩, hForallC2⟩ :=
    Lantern.ARM64.lantern_has_compounding_withdrawal_credential.equal eC2 s5.mem.read8 c2Args hc2Ent hc2Adm
  obtain ⟨hGC2, hRetC2⟩ := hForallC2 fc2 (project eC2 fc2 evsC2) ⟨evsC2, hwC2, rfl⟩
  have hwC2_mk : DWalk (Arm64.Program.ofWords c2Base
      (Lantern.Proofs.ARM64.lantern_has_compounding_withdrawal_credential.linkedWords c2Base c3Base))
      mkEvent 0 s5 fc2 evsC2 := hwC2
  obtain ⟨hPermC2, hLazyC2, hLenC2, hLowC2, hTgtC2, hFmC2, hReadsC2, hWritesC2⟩ :=
    callee2_trace_info hReach3 hc2Load2 hc2Load3 hs5_pc hwC2_mk
  have hfc2_run : fc2.status = .Running := hwC2.alive
  have hfc2_pc : fc2.pc = e.base + 20#64 := by simpa [Contract.ret, eC2, hs5_lr] using hRetC2.1
  have hfc2_sp : fc2.sp = s0.sp - 32#64 := by simpa [eC2, hs5_sp] using hRetC2.2.1
  have hfc2_saved : ∀ k, 18 ≤ k → k ≤ 28 → fc2.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk1 hk2
    by_cases hk18 : k = 18
    · subst hk18
      have hc18 : fc2.readReg64 (argReg 18) = s5.readReg64 (argReg 18) := by simpa [eC2] using hRetC2.2.2.2
      exact hc18.trans (hs5_saved 18 (by omega) (by omega))
    · have hck : fc2.readReg64 (argReg k) = s5.readReg64 (argReg k) := by
        simpa [eC2] using hRetC2.2.2.1 k (by omega) (Nat.le_succ_of_le hk2)
      exact hck.trans (hs5_saved k hk1 hk2)
  have hfc2_mem_outside : ∀ p, ¬Within tmpOut 8 p → ¬stack eC2 p → fc2.mem.read8 p = s5.mem.read8 p := by
    intro p hnw hnst
    exact hGC2.unchanged p hnw (fun h => h) hnst
  have hfc2_mem_noStack : ∀ p, ¬stack e p → fc2.mem.read8 p = m p := by
    intro p hnst
    have hnw : ¬Within tmpOut 8 p := by
      intro hw; apply hnst
      unfold stack; rw [hadm.stackBytes]
      unfold Within at hw
      have h2 : tmpOut = s0.sp.toNat - 8 := by
        exact hs0_sub8_toNat
      rw [h2] at hw
      change s0.sp.toNat - 48 ≤ p.toNat ∧ p.toNat < s0.sp.toNat; omega
    have h1 := hfc2_mem_outside p hnw (fun h => hnst (hc2Stack_sub p h))
    rw [hs5_mem] at h1
    exact h1.trans ((hs3_mem_outside p hnst).trans (hadm.memory p))
  have hfc2_perm : ∀ p, fc2.mem.perm p = s0.mem.perm p := fun p => by
    rw [hPermC2, hs5_mem, hs3_perm]
  have hfc2_lazy : ∀ p, s0.mem.isLazyFree p = false → fc2.mem.isLazyFree p = false := fun p hp => by
    exact hLazyC2 p (by rw [hs5_mem]; exact hs3_lazy p hp)
  have hfc2_load : e.prog.CodeLoaded fc2.mem := by
    refine codeLoaded_of_mem_eq hadm.loaded (fun i hi => ?_) hfc2_perm hfc2_lazy
    have hst : ¬stack e (e.prog.base + BitVec.ofNat 64 i) := by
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
    exact (hfc2_mem_noStack _ hst).trans (hadm.memory _).symm
  have hfc2_not_stack2 : ∀ off < 24, ∀ j < 8,
      ¬stack eC2 (s0.sp - 48#64 + BitVec.ofNat 64 (16 + off + j)) := by
    intro off _ j hj hst
    unfold stack at hst; dsimp only [eC2] at hst; rw [hs5_sp] at hst
    have htoNat : (s0.sp - 32#64).toNat = s0.sp.toNat - 32 := bv64_sub32_toNat s0.sp hsp48
    have ha : (s0.sp - 48#64 + BitVec.ofNat 64 (16 + off + j)).toNat = s0.sp.toNat - 48 + (16 + off + j) :=
      bv64_sub48_add_off_toNat s0.sp hsp48 (16 + off + j) (by omega)
    rw [htoNat] at hst; rw [ha] at hst; omega
  have hfc2_read_low : ∀ off, off ≤ 16 →
      (∀ j < 8, ¬Within tmpOut 8 (s0.sp - 32#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j)) →
      fc2.mem.read64 (s0.sp - 32#64 + BitVec.ofNat 64 off) = s3.mem.read64 (s0.sp - 32#64 + BitVec.ofNat 64 off) := by
    intro off hoff hdisj
    have hsame : ∀ j < 8, fc2.mem.read8 (s0.sp - 32#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) =
        s3.mem.read8 (s0.sp - 32#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
      intro j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have hnst2 : ¬stack eC2 (s0.sp - 32#64 + BitVec.ofNat 64 (off + j)) := by
        intro hst
        unfold stack at hst; dsimp only [eC2] at hst; rw [hs5_sp] at hst
        have h1 : (s0.sp - 32#64).toNat = s0.sp.toNat - 32 := bv64_sub32_toNat s0.sp hsp48
        have h2 : (s0.sp - 32#64 + BitVec.ofNat 64 (off + j)).toNat = s0.sp.toNat - 32 + (off + j) := by
          rw [BitVec.toNat_add, hs0_sub32_toNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
        rw [h1] at hst; rw [h2] at hst; omega
      have hnw : ¬Within tmpOut 8 (s0.sp - 32#64 + BitVec.ofNat 64 (off + j)) := by
        have h' := hdisj j hj
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h'
        exact h'
      rw [← hs5_mem]
      exact hfc2_mem_outside _ hnw hnst2
    unfold Arm64.Memory.read64; dsimp only
    have h0 : fc2.mem.read8 (s0.sp - 32#64 + BitVec.ofNat 64 off + 0#64) =
        s3.mem.read8 (s0.sp - 32#64 + BitVec.ofNat 64 off + 0#64) := hsame 0 (by omega)
    rw [h0, hsame 1 (by omega), hsame 2 (by omega), hsame 3 (by omega),
      hsame 4 (by omega), hsame 5 (by omega), hsame 6 (by omega), hsame 7 (by omega)]
  have htmp_disj (off : Nat) (hoff : off ≤ 16) :
      ∀ j < 8, ¬Within tmpOut 8 (s0.sp - 32#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    intro j hj hw
    unfold Within at hw
    have h1 : (s0.sp - 32#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j).toNat = s0.sp.toNat - 32 + off + j := by
      rw [BitVec.toNat_add, BitVec.toNat_add, hs0_sub32_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have h2 : tmpOut = s0.sp.toNat - 8 := by
      exact hs0_sub8_toNat
    rw [h1, h2] at hw; omega
  have hfc2_read_x29 : fc2.mem.read64 (s0.sp - 32#64) = s0.readReg64 (argReg 29) := by
    have h1 := hfc2_read_low 0 (by omega) (htmp_disj 0 (by omega))
    have ha : s0.sp - 32#64 + BitVec.ofNat 64 0 = s0.sp - 32#64 := BitVec.add_zero _
    rw [ha] at h1; exact h1.trans hs3_read_x29
  have hfc2_read_x30 : fc2.mem.read64 (s0.sp - 24#64) = s0.readReg64 (argReg 30) := by
    have ha : s0.sp - 32#64 + BitVec.ofNat 64 8 = s0.sp - 24#64 := by bv_omega
    have h1 := hfc2_read_low 8 (by omega) (htmp_disj 8 (by omega))
    rw [ha] at h1; exact h1.trans hs3_read_x30
  have hfc2_read_out : fc2.mem.read64 (s0.sp - 16#64) = addr a.out := by
    have ha : s0.sp - 32#64 + BitVec.ofNat 64 16 = s0.sp - 16#64 := by bv_omega
    have h1 := hfc2_read_low 16 (by omega) (htmp_disj 16 (by omega))
    rw [ha] at h1; exact h1.trans hs3_read_out
  have hs5_read_val48 : s5.mem.read8 (addr (a.validator + 48)) = m (addr (a.validator + 48)) := by
    rw [hs5_mem, hs3_mem_outside _ (fun hst => (hadm.stackApart _ hst).2.1 (by
      change Within a.validator 128 (addr (a.validator + 48))
      unfold Within; have hv := hEnt.2.1; unfold Fits at hv
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)), hadm.memory]
  have hcomp_eq : HasCompoundingWithdrawalCredential.hasCompoundingBool s5.mem.read8 c2Args =
      HasCompoundingWithdrawalCredential.hasCompoundingBool m ⟨a.validator, a.out⟩ := by
    rw [HasCompoundingWithdrawalCredential.hasCompoundingBool_eq,
      HasCompoundingWithdrawalCredential.hasCompoundingBool_eq]
    simp [c2Args, hs5_read_val48]
  -- Step 5: ldr x2, [sp, #24]
  have hf5 : e.prog.fetchMem fc2.mem fc2.pc = some i5 := by
    rw [hfc2_pc]; simpa [callerLinkedArr, dec5] using hfetchAt ⟨5, by omega⟩ fc2.mem (hProg ▸ hfc2_load)
  have hfc2_sp_aligned : checkAddrSPAligned fc2 (.Offset .sp 24#64) = true := by
    unfold checkAddrSPAligned AddrMode.baseReg; change fc2.spAligned = true
    unfold Arm64.State.spAligned; rw [hfc2_sp]; exact hsp32_aligned
  have hfc2_cr8 : fc2.mem.canRead (s0.sp - 8#64) 8 = true := by
    refine canRead_of_perm_mono hfc2_perm hfc2_lazy (s0.sp - 8#64) 8 ?_
    exact canRead8_of_canRead1 s0.mem (s0.sp - 8#64) fun j hj => by
      rw [bv64_sub_add_j s0.sp 48 8 40 j rfl]
      exact (hadm.stackPerm _ (hstackIn (40 + j) (by omega))).1
  let compVal : BitVec 64 :=
    if HasCompoundingWithdrawalCredential.hasCompoundingBool m ⟨a.validator, a.out⟩ then 1#64 else 0#64
  have hfc2_read_tmp : fc2.mem.read64 (s0.sp - 8#64) = compVal := by
    have hres := hGC2.result.2
    rw [hcomp_eq] at hres
    rw [← htmpOut_addr]
    have hb : (if HasCompoundingWithdrawalCredential.hasCompoundingBool m ⟨a.validator, a.out⟩ = true then 1 else 0) < 2 ^ 64 := by
      split <;> decide
    have hr := read64_of_holdsU64 fc2.mem tmpOut _ htmpOut_fit hb hres
    rw [hr]
    cases hb' : HasCompoundingWithdrawalCredential.hasCompoundingBool m ⟨a.validator, a.out⟩ <;> simp [compVal, hb']
  obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = e.prog.evalInst i5 fc2 := ⟨_, rfl⟩
  have hs6_eq : s6 = (fc2.writeReg64 (.gpr 2#5) compVal).advancePC := by
    rw [hs6_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i5, execLdr]
    have hea : evalAddrMode fc2 (.Offset .sp 24#64) = (s0.sp - 8#64, none) := by
      simp [evalAddrMode, State.readReg64, hfc2_sp, hsub32_24]
    simp [hfc2_sp_aligned, hea, MemWidth.bytes, hfc2_cr8, Arm64.Memory.readSized, hfc2_read_tmp,
      State.writeReg, State.writeReg64]
  have hs6_run : s6.status = .Running := by rw [hs6_eq]; exact hfc2_run
  have hs6_pc : s6.pc = e.base + 24#64 := by
    rw [hs6_eq]; dsimp only [State.advancePC, State.writeReg64]; rw [hfc2_pc, BitVec.add_assoc]; rfl
  have hs6_sp : s6.sp = s0.sp - 32#64 := by rw [hs6_eq]; exact hfc2_sp
  have hs6_mem : s6.mem = fc2.mem := by rw [hs6_eq]; rfl
  have hs6_x2 : s6.readReg64 (.gpr 2#5) = compVal := by
    rw [hs6_eq, readReg64_advancePC]; exact writeReg64_readReg64_same _ 2#5 (by decide) _
  have hs6_saved : ∀ k, 18 ≤ k → k ≤ 28 → s6.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hne : BitVec.ofNat 5 k ≠ 2#5 := by
      intro heq; have hn := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)] at hn; omega
    rw [hs6_eq, readReg64_advancePC]
    exact (writeReg64_readReg64_diff _ 2#5 (BitVec.ofNat 5 k) _ hne).trans (hfc2_saved k hk1 hk2)
  -- Step 6: mov x3, #0
  have hf6 : e.prog.fetchMem s6.mem s6.pc = some i6 := by
    rw [hs6_pc, hs6_mem]; simpa [callerLinkedArr, dec6] using hfetchAt ⟨6, by omega⟩ fc2.mem (hProg ▸ hfc2_load)
  obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = e.prog.evalInst i6 s6 := ⟨_, rfl⟩
  have hs7_eq : s7 = (s6.writeReg64 (.gpr 3#5) ((0#16 : BitVec 16).zeroExtend 64 <<< 0)).advancePC := by
    rw [hs7_def]; simp [Arm64.Program.evalInst, execInstWithSvc, i6, execMoveWide, State.writeReg]
  -- Step 7: movk x3, #0xd650, lsl #16
  have hs7_pc : s7.pc = e.base + 28#64 := by
    rw [hs7_eq]; dsimp only [State.advancePC, State.writeReg64]; rw [hs6_pc, BitVec.add_assoc]; rfl
  have hs7_sp : s7.sp = s0.sp - 32#64 := by rw [hs7_eq]; exact hs6_sp
  have hs7_mem : s7.mem = fc2.mem := by rw [hs7_eq]; exact hs6_mem
  have hf7 : e.prog.fetchMem s7.mem s7.pc = some i7 := by
    rw [hs7_pc, hs7_mem]; simpa [callerLinkedArr, dec7] using hfetchAt ⟨7, by omega⟩ fc2.mem (hProg ▸ hfc2_load)
  obtain ⟨s8, hs8_def⟩ : ∃ s8, s8 = e.prog.evalInst i7 s7 := ⟨_, rfl⟩
  have hs8_eq : s8 = (s7.writeReg64 (.gpr 3#5)
      ((s7.readReg64 (.gpr 3#5) &&& ~~~(0xffff#64 <<< 16)) ||| ((0xd650#16 : BitVec 16).zeroExtend 64 <<< 16))).advancePC := by
    rw [hs8_def]; simp [Arm64.Program.evalInst, execInstWithSvc, i7, execMoveWide, State.writeReg, State.readReg]
  -- Step 8: movk x3, #0x1dc, lsl #32
  have hs8_pc : s8.pc = e.base + 32#64 := by
    rw [hs8_eq]; dsimp only [State.advancePC, State.writeReg64]; rw [hs7_pc, BitVec.add_assoc]; rfl
  have hs8_sp : s8.sp = s0.sp - 32#64 := by rw [hs8_eq]; exact hs7_sp
  have hs8_mem : s8.mem = fc2.mem := by rw [hs8_eq]; exact hs7_mem
  have hf8 : e.prog.fetchMem s8.mem s8.pc = some i8 := by
    rw [hs8_pc, hs8_mem]; simpa [callerLinkedArr, dec8] using hfetchAt ⟨8, by omega⟩ fc2.mem (hProg ▸ hfc2_load)
  obtain ⟨s9, hs9_def⟩ : ∃ s9, s9 = e.prog.evalInst i8 s8 := ⟨_, rfl⟩
  have hs9_eq : s9 = (s8.writeReg64 (.gpr 3#5)
      ((s8.readReg64 (.gpr 3#5) &&& ~~~(0xffff#64 <<< 32)) ||| ((0x1dc#16 : BitVec 16).zeroExtend 64 <<< 32))).advancePC := by
    rw [hs9_def]; simp [Arm64.Program.evalInst, execInstWithSvc, i8, execMoveWide, State.writeReg, State.readReg]
  have hs9_x3 : s9.readReg64 (.gpr 3#5) = 2048000000000#64 := by
    rw [hs9_eq, readReg64_advancePC, writeReg64_readReg64_same _ 3#5 (by decide)]
    rw [hs8_eq, readReg64_advancePC, writeReg64_readReg64_same _ 3#5 (by decide)]
    rw [hs7_eq, readReg64_advancePC, writeReg64_readReg64_same _ 3#5 (by decide)]
    exact val_comp_bv
  have hs9_x2 : s9.readReg64 (.gpr 2#5) = compVal := by
    rw [hs9_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 3#5 2#5 _ (by decide)]
    rw [hs8_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 3#5 2#5 _ (by decide)]
    rw [hs7_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 3#5 2#5 _ (by decide)]
    exact hs6_x2
  -- Step 9: mov x4, #0x4000
  have hs9_pc : s9.pc = e.base + 36#64 := by
    rw [hs9_eq]; dsimp only [State.advancePC, State.writeReg64]; rw [hs8_pc, BitVec.add_assoc]; rfl
  have hs9_sp : s9.sp = s0.sp - 32#64 := by rw [hs9_eq]; exact hs8_sp
  have hs9_mem : s9.mem = fc2.mem := by rw [hs9_eq]; exact hs8_mem
  have hf9 : e.prog.fetchMem s9.mem s9.pc = some i9 := by
    rw [hs9_pc, hs9_mem]; simpa [callerLinkedArr, dec9] using hfetchAt ⟨9, by omega⟩ fc2.mem (hProg ▸ hfc2_load)
  obtain ⟨s10, hs10_def⟩ : ∃ s10, s10 = e.prog.evalInst i9 s9 := ⟨_, rfl⟩
  have hs10_eq : s10 = (s9.writeReg64 (.gpr 4#5) ((0x4000#16 : BitVec 16).zeroExtend 64 <<< 0)).advancePC := by
    rw [hs10_def]; simp [Arm64.Program.evalInst, execInstWithSvc, i9, execMoveWide, State.writeReg]
  -- Step 10: movk x4, #0x7359, lsl #16
  have hs10_pc : s10.pc = e.base + 40#64 := by
    rw [hs10_eq]; dsimp only [State.advancePC, State.writeReg64]; rw [hs9_pc, BitVec.add_assoc]; rfl
  have hs10_sp : s10.sp = s0.sp - 32#64 := by rw [hs10_eq]; exact hs9_sp
  have hs10_mem : s10.mem = fc2.mem := by rw [hs10_eq]; exact hs9_mem
  have hf10 : e.prog.fetchMem s10.mem s10.pc = some i10 := by
    rw [hs10_pc, hs10_mem]; simpa [callerLinkedArr, dec10] using hfetchAt ⟨10, by omega⟩ fc2.mem (hProg ▸ hfc2_load)
  obtain ⟨s11, hs11_def⟩ : ∃ s11, s11 = e.prog.evalInst i10 s10 := ⟨_, rfl⟩
  have hs11_eq : s11 = (s10.writeReg64 (.gpr 4#5)
      ((s10.readReg64 (.gpr 4#5) &&& ~~~(0xffff#64 <<< 16)) ||| ((0x7359#16 : BitVec 16).zeroExtend 64 <<< 16))).advancePC := by
    rw [hs11_def]; simp [Arm64.Program.evalInst, execInstWithSvc, i10, execMoveWide, State.writeReg, State.readReg]
  -- Step 11: movk x4, #0x7, lsl #32
  have hs11_pc : s11.pc = e.base + 44#64 := by
    rw [hs11_eq]; dsimp only [State.advancePC, State.writeReg64]; rw [hs10_pc, BitVec.add_assoc]; rfl
  have hs11_sp : s11.sp = s0.sp - 32#64 := by rw [hs11_eq]; exact hs10_sp
  have hs11_mem : s11.mem = fc2.mem := by rw [hs11_eq]; exact hs10_mem
  have hf11 : e.prog.fetchMem s11.mem s11.pc = some i11 := by
    rw [hs11_pc, hs11_mem]; simpa [callerLinkedArr, dec11] using hfetchAt ⟨11, by omega⟩ fc2.mem (hProg ▸ hfc2_load)
  obtain ⟨s12, hs12_def⟩ : ∃ s12, s12 = e.prog.evalInst i11 s11 := ⟨_, rfl⟩
  have hs12_eq : s12 = (s11.writeReg64 (.gpr 4#5)
      ((s11.readReg64 (.gpr 4#5) &&& ~~~(0xffff#64 <<< 32)) ||| ((0x7#16 : BitVec 16).zeroExtend 64 <<< 32))).advancePC := by
    rw [hs12_def]; simp [Arm64.Program.evalInst, execInstWithSvc, i11, execMoveWide, State.writeReg, State.readReg]
  have hs12_x4 : s12.readReg64 (.gpr 4#5) = 32000000000#64 := by
    rw [hs12_eq, readReg64_advancePC, writeReg64_readReg64_same _ 4#5 (by decide)]
    rw [hs11_eq, readReg64_advancePC, writeReg64_readReg64_same _ 4#5 (by decide)]
    rw [hs10_eq, readReg64_advancePC, writeReg64_readReg64_same _ 4#5 (by decide)]
    exact val_noncomp_bv
  have hs12_x3 : s12.readReg64 (.gpr 3#5) = 2048000000000#64 := by
    rw [hs12_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 4#5 3#5 _ (by decide)]
    rw [hs11_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 4#5 3#5 _ (by decide)]
    rw [hs10_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 4#5 3#5 _ (by decide)]
    exact hs9_x3
  have hs12_x2 : s12.readReg64 (.gpr 2#5) = compVal := by
    rw [hs12_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 4#5 2#5 _ (by decide)]
    rw [hs11_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 4#5 2#5 _ (by decide)]
    rw [hs10_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 4#5 2#5 _ (by decide)]
    exact hs9_x2
  have hs12_pc : s12.pc = e.base + 48#64 := by
    rw [hs12_eq]; dsimp only [State.advancePC, State.writeReg64]; rw [hs11_pc, BitVec.add_assoc]; rfl
  have hs12_sp : s12.sp = s0.sp - 32#64 := by rw [hs12_eq]; exact hs11_sp
  have hs12_mem : s12.mem = fc2.mem := by rw [hs12_eq]; exact hs11_mem
  have hs12_run : s12.status = .Running := by
    rw [hs12_eq, hs11_eq, hs10_eq, hs9_eq, hs8_eq, hs7_eq]; exact hs6_run
  have hs12_saved : ∀ k, 18 ≤ k → k ≤ 28 → s12.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hne4 : BitVec.ofNat 5 k ≠ 4#5 := by
      intro heq; have hn := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)] at hn; omega
    have hne3 : BitVec.ofNat 5 k ≠ 3#5 := by
      intro heq; have hn := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)] at hn; omega
    dsimp only [argReg]
    rw [hs12_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 4#5 _ _ hne4]
    rw [hs11_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 4#5 _ _ hne4]
    rw [hs10_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 4#5 _ _ hne4]
    rw [hs9_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 3#5 _ _ hne3]
    rw [hs8_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 3#5 _ _ hne3]
    rw [hs7_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 3#5 _ _ hne3]
    exact hs6_saved k hk1 hk2
  -- Step 12: cmp x2, #0
  have hf12 : e.prog.fetchMem s12.mem s12.pc = some i12 := by
    rw [hs12_pc, hs12_mem]; simpa [callerLinkedArr, dec12] using hfetchAt ⟨12, by omega⟩ fc2.mem (hProg ▸ hfc2_load)
  obtain ⟨s13, hs13_def⟩ : ∃ s13, s13 = e.prog.evalInst i12 s12 := ⟨_, rfl⟩
  have hs13_eq : s13 = ((s12.writeReg64 .xzr (evalAddSub .W64 .SUBS compVal 0#64 none).1).setPState
      (evalAddSub .W64 .SUBS compVal 0#64 none).2.get!).advancePC := by
    rw [hs13_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i12, execAddSubImm]
    simp only [State.readReg, hs12_x2, show BitVec.zeroExtend 64 (0#12 : BitVec 12) = 0#64 from rfl,
      State.writeReg]
    cases hcomp : HasCompoundingWithdrawalCredential.hasCompoundingBool m ⟨a.validator, a.out⟩ <;>
      simp [compVal, hcomp, evalAddSub, AddWithCarry64]
  have hs13_run : s13.status = .Running := by rw [hs13_eq]; exact hs12_run
  have hs13_pc : s13.pc = e.base + 52#64 := by
    rw [hs13_eq]; dsimp only [State.advancePC, State.setPState, State.writeReg64]; rw [hs12_pc, BitVec.add_assoc]; rfl
  have hs13_sp : s13.sp = s0.sp - 32#64 := by
    rw [hs13_eq]; simp [State.advancePC, State.setPState, State.writeReg64, hs12_sp]
  have hs13_mem : s13.mem = fc2.mem := by rw [hs13_eq]; exact hs12_mem
  have hs13_x3 : s13.readReg64 (.gpr 3#5) = 2048000000000#64 := by
    rw [hs13_eq]; exact hs12_x3
  have hs13_x4 : s13.readReg64 (.gpr 4#5) = 32000000000#64 := by
    rw [hs13_eq]; exact hs12_x4
  have hs13_cond : ConditionHolds .NE s13.pstate =
      HasCompoundingWithdrawalCredential.hasCompoundingBool m ⟨a.validator, a.out⟩ := by
    rw [hs13_eq]; dsimp only [State.advancePC, State.setPState]
    cases hb : HasCompoundingWithdrawalCredential.hasCompoundingBool m ⟨a.validator, a.out⟩
    · simpa [compVal, hb] using subs_0_0_ne_false
    · simpa [compVal, hb] using subs_1_0_ne_true
  have hs13_saved : ∀ k, 18 ≤ k → k ≤ 28 → s13.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk1 hk2
    rw [hs13_eq]; exact hs12_saved k hk1 hk2
  -- Step 13: csel x3, x3, x4, ne
  have hf13 : e.prog.fetchMem s13.mem s13.pc = some i13 := by
    rw [hs13_pc, hs13_mem]; simpa [callerLinkedArr, dec13] using hfetchAt ⟨13, by omega⟩ fc2.mem (hProg ▸ hfc2_load)
  obtain ⟨s14, hs14_def⟩ : ∃ s14, s14 = e.prog.evalInst i13 s13 := ⟨_, rfl⟩
  let outValNat : Nat := maxEffectiveBalance a.preset m a.validator
  have houtVal_eq : BitVec.ofNat 64 outValNat =
      if HasCompoundingWithdrawalCredential.hasCompoundingBool m ⟨a.validator, a.out⟩
      then 2048000000000#64 else 32000000000#64 := by
    dsimp only [outValNat]; rw [maxEffectiveBalance_eq a.preset m a.validator a.out]
    split <;> rfl
  have hs14_eq : s14 = (s13.writeReg64 (.gpr 3#5) (BitVec.ofNat 64 outValNat)).advancePC := by
    rw [hs14_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i13, execCondSelect]
    simp only [hs13_cond, State.readReg, hs13_x3, hs13_x4, State.writeReg, houtVal_eq]
  have hs14_run : s14.status = .Running := by rw [hs14_eq]; exact hs13_run
  have hs14_pc : s14.pc = e.base + 56#64 := by
    rw [hs14_eq]; dsimp only [State.advancePC, State.writeReg64]; rw [hs13_pc, BitVec.add_assoc]; rfl
  have hs14_sp : s14.sp = s0.sp - 32#64 := by rw [hs14_eq]; exact hs13_sp
  have hs14_mem : s14.mem = fc2.mem := by rw [hs14_eq]; exact hs13_mem
  have hs14_x3 : s14.readReg64 (.gpr 3#5) = BitVec.ofNat 64 outValNat := by
    rw [hs14_eq, readReg64_advancePC]; exact writeReg64_readReg64_same _ 3#5 (by decide) _
  have hs14_saved : ∀ k, 18 ≤ k → k ≤ 28 → s14.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hne : BitVec.ofNat 5 k ≠ 3#5 := by
      intro heq; have hn := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)] at hn; omega
    rw [hs14_eq, readReg64_advancePC]
    exact (writeReg64_readReg64_diff _ 3#5 (BitVec.ofNat 5 k) _ hne).trans (hs13_saved k hk1 hk2)
  -- Step 14: ldr x1, [sp, #16]
  have hf14 : e.prog.fetchMem s14.mem s14.pc = some i14 := by
    rw [hs14_pc, hs14_mem]; simpa [callerLinkedArr, dec14] using hfetchAt ⟨14, by omega⟩ fc2.mem (hProg ▸ hfc2_load)
  have hfc2_cr16 : fc2.mem.canRead (s0.sp - 16#64) 8 = true := by
    refine canRead_of_perm_mono hfc2_perm hfc2_lazy (s0.sp - 16#64) 8 ?_
    exact canRead8_of_canRead1 s0.mem (s0.sp - 16#64) fun j hj => by
      rw [bv64_sub_add_j s0.sp 48 16 32 j rfl]
      exact (hadm.stackPerm _ (hstackIn (32 + j) (by omega))).1
  obtain ⟨s15, hs15_def⟩ : ∃ s15, s15 = e.prog.evalInst i14 s14 := ⟨_, rfl⟩
  have hs15_eq : s15 = (s14.writeReg64 (.gpr 1#5) (addr a.out)).advancePC := by
    rw [hs15_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i14, execLdr]
    have hspA : checkAddrSPAligned s14 (.Offset .sp 16#64) = true := by
      unfold checkAddrSPAligned AddrMode.baseReg; change s14.spAligned = true
      unfold Arm64.State.spAligned; rw [hs14_sp]; exact hsp32_aligned
    have hea : evalAddrMode s14 (.Offset .sp 16#64) = (s0.sp - 16#64, none) := by
      simp [evalAddrMode, State.readReg64, hs14_sp, hsub32_16]
    simp [hspA, hea, hs14_mem, MemWidth.bytes, hfc2_cr16, Arm64.Memory.readSized, hfc2_read_out,
      State.writeReg, State.writeReg64]
  have hs15_run : s15.status = .Running := by rw [hs15_eq]; exact hs14_run
  have hs15_pc : s15.pc = e.base + 60#64 := by
    rw [hs15_eq]; dsimp only [State.advancePC, State.writeReg64]; rw [hs14_pc, BitVec.add_assoc]; rfl
  have hs15_sp : s15.sp = s0.sp - 32#64 := by rw [hs15_eq]; exact hs14_sp
  have hs15_mem : s15.mem = fc2.mem := by rw [hs15_eq]; exact hs14_mem
  have hs15_x1 : s15.readReg64 (.gpr 1#5) = addr a.out := by
    rw [hs15_eq, readReg64_advancePC]; exact writeReg64_readReg64_same _ 1#5 (by decide) _
  have hs15_x3 : s15.readReg64 (.gpr 3#5) = BitVec.ofNat 64 outValNat := by
    rw [hs15_eq, readReg64_advancePC]
    exact (writeReg64_readReg64_diff _ 1#5 3#5 _ (by decide)).trans hs14_x3
  have hs15_saved : ∀ k, 18 ≤ k → k ≤ 28 → s15.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hne : BitVec.ofNat 5 k ≠ 1#5 := by
      intro heq; have hn := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)] at hn; omega
    rw [hs15_eq, readReg64_advancePC]
    exact (writeReg64_readReg64_diff _ 1#5 (BitVec.ofNat 5 k) _ hne).trans (hs14_saved k hk1 hk2)
  -- Step 15: str x3, [x1]
  have hf15 : e.prog.fetchMem s15.mem s15.pc = some i15 := by
    rw [hs15_pc, hs15_mem]; simpa [callerLinkedArr, dec15] using hfetchAt ⟨15, by omega⟩ fc2.mem (hProg ▸ hfc2_load)
  have hfc2_cw_out : fc2.mem.canWrite (addr a.out) 8 = true := by
    rw [canWrite_of_perm_eq hfc2_perm]
    exact canWrite8_of_canWrite1 s0.mem (addr a.out) fun j hj => by
      have hfit := hEnt.2.2.2.1
      have ha : addr a.out + BitVec.ofNat 64 j = addr (a.out + j) := addr_add_nat a.out j (by unfold Fits at hfit; omega)
      rw [ha]
      exact (hadm.writePerm _ (by
        change Within a.out 8 (addr (a.out + j))
        unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]; omega)).2
  obtain ⟨s16, hs16_def⟩ : ∃ s16, s16 = e.prog.evalInst i15 s15 := ⟨_, rfl⟩
  have hs16_eq : s16 = (s15.setMem (fc2.mem.write64 (addr a.out) (BitVec.ofNat 64 outValNat))).advancePC := by
    rw [hs16_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i15, execStr]
    have hea : evalAddrMode s15 (.Offset (.gpr 1#5) 0#64) = (addr a.out, none) := by
      dsimp only [evalAddrMode]; rw [hs15_x1, BitVec.add_zero]
    simp [checkRegSPAligned, checkAddrSPAligned, AddrMode.baseReg, hea, hs15_mem, MemWidth.bytes,
      hfc2_cw_out, Arm64.Memory.writeSized, hs15_x3]
  have hs16_run : s16.status = .Running := by rw [hs16_eq]; exact hs15_run
  have hs16_pc : s16.pc = e.base + 64#64 := by
    rw [hs16_eq]; dsimp only [State.advancePC, State.setMem]; rw [hs15_pc, BitVec.add_assoc]; rfl
  have hs16_sp : s16.sp = s0.sp - 32#64 := by rw [hs16_eq]; exact hs15_sp
  have hs16_mem_eq : s16.mem = fc2.mem.write64 (addr a.out) (BitVec.ofNat 64 outValNat) := by
    rw [hs16_eq]; rfl
  have hs16_perm : ∀ p, s16.mem.perm p = s0.mem.perm p := by
    intro p; rw [hs16_mem_eq, perm_write64, hfc2_perm]
  have hs16_lazy : ∀ p, s0.mem.isLazyFree p = false → s16.mem.isLazyFree p = false := by
    intro p hp; rw [hs16_mem_eq]; exact isLazyFree_write64_false _ _ _ _ (hfc2_lazy p hp)
  have hs16_mem_outside : ∀ p, ¬spec.writable m a p → ¬stack e p → s16.mem.read8 p = m p := by
    intro p hnw hnst
    have hne : ∀ k < 8, p ≠ addr a.out + BitVec.ofNat 64 k := by
      intro k hk heq; apply hnw
      change Within a.out 8 p
      have hfit := hEnt.2.2.2.1; unfold Fits at hfit
      rw [heq, addr_add_nat a.out k (by omega)]
      unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    rw [hs16_mem_eq, read8_write64_ne_of_forall _ _ _ _ hne, hfc2_mem_noStack p hnst]
  have hs16_load : e.prog.CodeLoaded s16.mem := by
    refine codeLoaded_of_mem_eq hadm.loaded (fun i hi => ?_) hs16_perm hs16_lazy
    have himg : image e (e.prog.base + BitVec.ofNat 64 i) := by
      have hb : e.prog.base = e.base := by rw [hProg]; rfl
      have hlen : e.prog.code.length = bytes0.size := by rw [hProg, ofWords_code_length]; rfl
      unfold image Within; rw [hb]
      have htoNat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
        have hpl := hadm.placed; rw [hText] at hpl
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt (by rw [hlen] at hi; omega)]
      rw [htoNat, hText]; rw [hlen] at hi; omega
    have hnw : ¬spec.writable m a (e.prog.base + BitVec.ofNat 64 i) := fun hw =>
      hadm.dataApart _ hw himg
    have hnst : ¬stack e (e.prog.base + BitVec.ofNat 64 i) := fun hst =>
      (hadm.stackApart _ hst).1 himg
    exact (hs16_mem_outside _ hnw hnst).trans (hadm.memory _).symm
  have hs16_read_stack : ∀ p, stack e p → s16.mem.read8 p = fc2.mem.read8 p := by
    intro p hp
    have hne : ∀ k < 8, p ≠ addr a.out + BitVec.ofNat 64 k := by
      intro k hk heq; apply (hadm.stackApart p hp).2.2
      change Within a.out 8 p
      have hfit := hEnt.2.2.2.1; unfold Fits at hfit
      rw [heq, addr_add_nat a.out k (by omega)]
      unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    rw [hs16_mem_eq, read8_write64_ne_of_forall _ _ _ _ hne]
  have hs16_read_x29 : s16.mem.read64 (s0.sp - 32#64) = s0.readReg64 (argReg 29) := by
    have hr (k : Nat) (hk : k < 8) :
        s16.mem.read8 (s0.sp - 32#64 + BitVec.ofNat 64 k) = fc2.mem.read8 (s0.sp - 32#64 + BitVec.ofNat 64 k) := by
      apply hs16_read_stack
      rw [bv64_sub_add_j s0.sp 48 32 16 k rfl]
      exact hstackIn (16 + k) (by omega)
    have hreq : s16.mem.read64 (s0.sp - 32#64) = fc2.mem.read64 (s0.sp - 32#64) := by
      unfold Arm64.Memory.read64; dsimp only
      rw [hr 7 (by omega), hr 6 (by omega), hr 5 (by omega), hr 4 (by omega),
        hr 3 (by omega), hr 2 (by omega), hr 1 (by omega), hr 0 (by omega)]
    exact hreq.trans hfc2_read_x29
  have hs16_read_x30 : s16.mem.read64 (s0.sp - 24#64) = s0.readReg64 (argReg 30) := by
    have hr (k : Nat) (hk : k < 8) :
        s16.mem.read8 (s0.sp - 24#64 + BitVec.ofNat 64 k) = fc2.mem.read8 (s0.sp - 24#64 + BitVec.ofNat 64 k) := by
      apply hs16_read_stack
      rw [bv64_sub_add_j s0.sp 48 24 24 k rfl]
      exact hstackIn (24 + k) (by omega)
    have hreq : s16.mem.read64 (s0.sp - 24#64) = fc2.mem.read64 (s0.sp - 24#64) := by
      unfold Arm64.Memory.read64; dsimp only
      rw [hr 7 (by omega), hr 6 (by omega), hr 5 (by omega), hr 4 (by omega),
        hr 3 (by omega), hr 2 (by omega), hr 1 (by omega), hr 0 (by omega)]
    exact hreq.trans hfc2_read_x30
  have hs16_saved : ∀ k, 18 ≤ k → k ≤ 28 → s16.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk1 hk2; rw [hs16_eq]; exact hs15_saved k hk1 hk2
  -- Step 16: mov x0, #0
  have hf16 : e.prog.fetchMem s16.mem s16.pc = some i16 := by
    rw [hs16_pc]; simpa [callerLinkedArr, dec16] using hfetchAt ⟨16, by omega⟩ s16.mem (hProg ▸ hs16_load)
  obtain ⟨s17, hs17_def⟩ : ∃ s17, s17 = e.prog.evalInst i16 s16 := ⟨_, rfl⟩
  have hs17_eq : s17 = (s16.writeReg64 (.gpr 0#5) 0#64).advancePC := by
    rw [hs17_def]; simp [Arm64.Program.evalInst, execInstWithSvc, i16, execMoveWide, State.writeReg]
  have hs17_run : s17.status = .Running := by rw [hs17_eq]; exact hs16_run
  have hs17_pc : s17.pc = e.base + 68#64 := by
    rw [hs17_eq]; dsimp only [State.advancePC, State.writeReg64]; rw [hs16_pc, BitVec.add_assoc]; rfl
  have hs17_sp : s17.sp = s0.sp - 32#64 := by rw [hs17_eq]; exact hs16_sp
  have hs17_mem : s17.mem = s16.mem := by rw [hs17_eq]; rfl
  have hs17_x0 : s17.readReg64 (.gpr 0#5) = 0#64 := by
    rw [hs17_eq, readReg64_advancePC]; exact writeReg64_readReg64_same _ 0#5 (by decide) _
  have hs17_saved : ∀ k, 18 ≤ k → k ≤ 28 → s17.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hne : BitVec.ofNat 5 k ≠ 0#5 := by
      intro heq; have hn := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)] at hn; omega
    rw [hs17_eq, readReg64_advancePC]
    exact (writeReg64_readReg64_diff _ 0#5 (BitVec.ofNat 5 k) _ hne).trans (hs16_saved k hk1 hk2)
  -- Step 17: ldp x29, x30, [sp], #32
  have hf17 : e.prog.fetchMem s17.mem s17.pc = some i17 := by
    rw [hs17_pc, hs17_mem]; simpa [callerLinkedArr, dec17] using hfetchAt ⟨17, by omega⟩ s16.mem (hProg ▸ hs16_load)
  have hs16_cr32 : s16.mem.canRead (s0.sp - 32#64) 8 = true := by
    refine canRead_of_perm_mono hs16_perm hs16_lazy (s0.sp - 32#64) 8 ?_
    exact canRead8_of_canRead1 s0.mem (s0.sp - 32#64) fun j hj => by
      rw [bv64_sub_add_j s0.sp 48 32 16 j rfl]
      exact (hadm.stackPerm _ (hstackIn (16 + j) (by omega))).1
  have hs16_cr24 : s16.mem.canRead (s0.sp - 24#64) 8 = true := by
    refine canRead_of_perm_mono hs16_perm hs16_lazy (s0.sp - 24#64) 8 ?_
    exact canRead8_of_canRead1 s0.mem (s0.sp - 24#64) fun j hj => by
      rw [bv64_sub_add_j s0.sp 48 24 24 j rfl]
      exact (hadm.stackPerm _ (hstackIn (24 + j) (by omega))).1
  obtain ⟨s18, hs18_def⟩ : ∃ s18, s18 = e.prog.evalInst i17 s17 := ⟨_, rfl⟩
  have hsub32_add32 : s0.sp - 32#64 + 32#64 = s0.sp := bv_sub32_add32 s0.sp
  have hs18_eq : s18 = (((s17.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64
      (.gpr 30#5) (s0.readReg64 (argReg 30))).advancePC := by
    rw [hs18_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i17, execLdp]
    have hspA : checkAddrSPAligned s17 (.PostIndex .sp 32#64) = true := by
      unfold checkAddrSPAligned AddrMode.baseReg; change s17.spAligned = true
      unfold Arm64.State.spAligned; rw [hs17_sp]; exact hsp32_aligned
    have hea : evalAddrMode s17 (.PostIndex .sp 32#64) = (s0.sp - 32#64, some (.sp, s0.sp)) := by
      simp [evalAddrMode, State.readReg64, hs17_sp, hsub32_add32]
    simp only [hspA, hea, hs17_mem, Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes,
      hsub32_8, hs16_cr32, hs16_cr24, Arm64.Memory.readSized, hs16_read_x29, hs16_read_x30, argReg]
    rfl
  have hs18_run : s18.status = .Running := by rw [hs18_eq]; exact hs17_run
  have hs18_pc : s18.pc = e.base + 72#64 := by
    rw [hs18_eq]; dsimp only [State.advancePC, State.writeReg64]; rw [hs17_pc, BitVec.add_assoc]; rfl
  have hs18_sp : s18.sp = s0.sp := by
    rw [hs18_eq]; simp [State.advancePC, State.writeReg64]
  have hs18_mem : s18.mem = s16.mem := by rw [hs18_eq]; exact hs17_mem
  -- Step 18: ret
  have hf18 : e.prog.fetchMem s18.mem s18.pc = some i18 := by
    rw [hs18_pc, hs18_mem]; simpa [callerLinkedArr, dec18] using hfetchAt ⟨18, by omega⟩ s16.mem (hProg ▸ hs16_load)
  obtain ⟨f, hf_def⟩ : ∃ f, f = e.prog.evalInst i18 s18 := ⟨_, rfl⟩
  have hf_eq : f = s18.setPC (s18.readReg64 (.gpr 30#5)) := hf_def
  have hf_run : f.status = .Running := by rw [hf_eq]; exact hs18_run
  have hf_mem : f.mem = s16.mem := by rw [hf_eq]; exact hs18_mem
  have hf_pc : f.pc = Contract.ret e := by
    rw [hf_eq, hs18_eq]
    change (((s17.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64
      (.gpr 30#5) (s0.readReg64 (argReg 30))).advancePC.readReg64 (.gpr 30#5) = Contract.ret e
    rw [readReg64_advancePC, writeReg64_readReg64_same _ 30#5 (by decide)]; rfl
  have hf_sp : f.sp = s0.sp := by
    rw [hf_eq, hs18_eq]; simp [State.setPC, State.advancePC, State.writeReg64]
  have hf_x0 : (f.readReg64 (argReg 0)).toNat = Status.OK := by
    rw [hf_eq, hs18_eq, readReg64_setPC, readReg64_advancePC]
    change BitVec.toNat ((((s17.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64
      (.gpr 30#5) (s0.readReg64 (argReg 30))).readReg64 (.gpr 0#5)) = Status.OK
    rw [writeReg64_readReg64_diff _ 30#5 0#5 _ (by decide),
      writeReg64_readReg64_diff _ 29#5 0#5 _ (by decide)]
    exact congrArg BitVec.toNat hs17_x0
  have hf_saved : (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = s0.readReg64 (argReg k)) ∧
      f.readReg64 (argReg 18) = s0.readReg64 (argReg 18) := by
    have h18 : f.readReg64 (argReg 18) = s0.readReg64 (argReg 18) := by
      rw [hf_eq, hs18_eq, readReg64_setPC, readReg64_advancePC]
      change (((s17.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64
        (.gpr 30#5) (s0.readReg64 (argReg 30))).readReg64 (.gpr 18#5) = s0.readReg64 (argReg 18)
      rw [writeReg64_readReg64_diff _ 30#5 18#5 _ (by decide),
        writeReg64_readReg64_diff _ 29#5 18#5 _ (by decide)]
      exact hs17_saved 18 (by omega) (by omega)
    refine ⟨fun k hk1 hk2 => ?_, h18⟩
    by_cases hk29 : k = 29
    · subst hk29
      rw [hf_eq, hs18_eq, readReg64_setPC, readReg64_advancePC]
      change (((s17.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64
        (.gpr 30#5) (s0.readReg64 (argReg 30))).readReg64 (.gpr 29#5) = s0.readReg64 (argReg 29)
      rw [writeReg64_readReg64_diff _ 30#5 29#5 _ (by decide),
        writeReg64_readReg64_same _ 29#5 (by decide)]
    · have hne29 : BitVec.ofNat 5 k ≠ 29#5 := by
        intro heq; have hn := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)] at hn; omega
      have hne30 : BitVec.ofNat 5 k ≠ 30#5 := by
        intro heq; have hn := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)] at hn; omega
      rw [hf_eq, hs18_eq, readReg64_setPC, readReg64_advancePC]
      change (((s17.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (argReg 29))).writeReg64
        (.gpr 30#5) (s0.readReg64 (argReg 30))).readReg64 (.gpr (BitVec.ofNat 5 k)) = s0.readReg64 (argReg k)
      rw [writeReg64_readReg64_diff _ 30#5 (BitVec.ofNat 5 k) _ hne30,
        writeReg64_readReg64_diff _ 29#5 (BitVec.ofNat 5 k) _ hne29]
      exact hs17_saved k (by omega) (by omega)
  let evsPost : List Event :=
    [e.mkEvent i5 fc2, e.mkEvent i6 s6, e.mkEvent i7 s7, e.mkEvent i8 s8,
     e.mkEvent i9 s9, e.mkEvent i10 s10, e.mkEvent i11 s11, e.mkEvent i12 s12,
     e.mkEvent i13 s13, e.mkEvent i14 s14, e.mkEvent i15 s15, e.mkEvent i16 s16,
     e.mkEvent i17 s17, e.mkEvent i18 s18]
  let evsPre : List Event :=
    [e.mkEvent i0 s0, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3, e.mkEvent i4 s4]
  let evs : List Event := evsPre ++ evsC2 ++ evsPost
  have hw18 : DWalk e.prog e.mkEvent 0 s18 f [e.mkEvent i18 s18] :=
    hf_def ▸ .last hs18_run hf18 (by simp [i18, isReturn]) (hf_def ▸ hf_run)
  have hw17 : DWalk e.prog e.mkEvent 0 s17 f [e.mkEvent i17 s17, e.mkEvent i18 s18] :=
    dwalk_flat_step hs17_run hf17 (by simp [i17, isReturn]) (by simp [i17, isCall]) (hs18_def ▸ hw18)
  have hw16 : DWalk e.prog e.mkEvent 0 s16 f (e.mkEvent i16 s16 :: [e.mkEvent i17 s17, e.mkEvent i18 s18]) :=
    dwalk_flat_step hs16_run hf16 (by simp [i16, isReturn]) (by simp [i16, isCall]) (hs17_def ▸ hw17)
  have hw15 : DWalk e.prog e.mkEvent 0 s15 f (e.mkEvent i15 s15 :: e.mkEvent i16 s16 :: [e.mkEvent i17 s17, e.mkEvent i18 s18]) :=
    dwalk_flat_step hs15_run hf15 (by simp [i15, isReturn]) (by simp [i15, isCall]) (hs16_def ▸ hw16)
  have hw14 : DWalk e.prog e.mkEvent 0 s14 f (e.mkEvent i14 s14 :: e.mkEvent i15 s15 :: e.mkEvent i16 s16 :: [e.mkEvent i17 s17, e.mkEvent i18 s18]) :=
    dwalk_flat_step hs14_run hf14 (by simp [i14, isReturn]) (by simp [i14, isCall]) (hs15_def ▸ hw15)
  have hw13 : DWalk e.prog e.mkEvent 0 s13 f (e.mkEvent i13 s13 :: e.mkEvent i14 s14 :: e.mkEvent i15 s15 :: e.mkEvent i16 s16 :: [e.mkEvent i17 s17, e.mkEvent i18 s18]) :=
    dwalk_flat_step hs13_run hf13 (by simp [i13, isReturn]) (by simp [i13, isCall]) (hs14_def ▸ hw14)
  have hw12 : DWalk e.prog e.mkEvent 0 s12 f (e.mkEvent i12 s12 :: e.mkEvent i13 s13 :: e.mkEvent i14 s14 :: e.mkEvent i15 s15 :: e.mkEvent i16 s16 :: [e.mkEvent i17 s17, e.mkEvent i18 s18]) :=
    dwalk_flat_step hs12_run hf12 (by simp [i12, isReturn]) (by simp [i12, isCall]) (hs13_def ▸ hw13)
  have hrun7 : s7.status = .Running := by rw [hs7_eq]; exact hs6_run
  have hrun8 : s8.status = .Running := by rw [hs8_eq]; exact hrun7
  have hrun9 : s9.status = .Running := by rw [hs9_eq]; exact hrun8
  have hrun10 : s10.status = .Running := by rw [hs10_eq]; exact hrun9
  have hrun11 : s11.status = .Running := by rw [hs11_eq]; exact hrun10
  have hw11 : DWalk e.prog e.mkEvent 0 s11 f (e.mkEvent i11 s11 :: e.mkEvent i12 s12 :: e.mkEvent i13 s13 :: e.mkEvent i14 s14 :: e.mkEvent i15 s15 :: e.mkEvent i16 s16 :: [e.mkEvent i17 s17, e.mkEvent i18 s18]) :=
    dwalk_flat_step hrun11 hf11 (by simp [i11, isReturn]) (by simp [i11, isCall]) (hs12_def ▸ hw12)
  have hw10 : DWalk e.prog e.mkEvent 0 s10 f (e.mkEvent i10 s10 :: e.mkEvent i11 s11 :: e.mkEvent i12 s12 :: e.mkEvent i13 s13 :: e.mkEvent i14 s14 :: e.mkEvent i15 s15 :: e.mkEvent i16 s16 :: [e.mkEvent i17 s17, e.mkEvent i18 s18]) :=
    dwalk_flat_step hrun10 hf10 (by simp [i10, isReturn]) (by simp [i10, isCall]) (hs11_def ▸ hw11)
  have hw9 : DWalk e.prog e.mkEvent 0 s9 f (e.mkEvent i9 s9 :: e.mkEvent i10 s10 :: e.mkEvent i11 s11 :: e.mkEvent i12 s12 :: e.mkEvent i13 s13 :: e.mkEvent i14 s14 :: e.mkEvent i15 s15 :: e.mkEvent i16 s16 :: [e.mkEvent i17 s17, e.mkEvent i18 s18]) :=
    dwalk_flat_step hrun9 hf9 (by simp [i9, isReturn]) (by simp [i9, isCall]) (hs10_def ▸ hw10)
  have hw8 : DWalk e.prog e.mkEvent 0 s8 f (e.mkEvent i8 s8 :: e.mkEvent i9 s9 :: e.mkEvent i10 s10 :: e.mkEvent i11 s11 :: e.mkEvent i12 s12 :: e.mkEvent i13 s13 :: e.mkEvent i14 s14 :: e.mkEvent i15 s15 :: e.mkEvent i16 s16 :: [e.mkEvent i17 s17, e.mkEvent i18 s18]) :=
    dwalk_flat_step hrun8 hf8 (by simp [i8, isReturn]) (by simp [i8, isCall]) (hs9_def ▸ hw9)
  have hw7 : DWalk e.prog e.mkEvent 0 s7 f (e.mkEvent i7 s7 :: e.mkEvent i8 s8 :: e.mkEvent i9 s9 :: e.mkEvent i10 s10 :: e.mkEvent i11 s11 :: e.mkEvent i12 s12 :: e.mkEvent i13 s13 :: e.mkEvent i14 s14 :: e.mkEvent i15 s15 :: e.mkEvent i16 s16 :: [e.mkEvent i17 s17, e.mkEvent i18 s18]) :=
    dwalk_flat_step hrun7 hf7 (by simp [i7, isReturn]) (by simp [i7, isCall]) (hs8_def ▸ hw8)
  have hw6 : DWalk e.prog e.mkEvent 0 s6 f (e.mkEvent i6 s6 :: e.mkEvent i7 s7 :: e.mkEvent i8 s8 :: e.mkEvent i9 s9 :: e.mkEvent i10 s10 :: e.mkEvent i11 s11 :: e.mkEvent i12 s12 :: e.mkEvent i13 s13 :: e.mkEvent i14 s14 :: e.mkEvent i15 s15 :: e.mkEvent i16 s16 :: [e.mkEvent i17 s17, e.mkEvent i18 s18]) :=
    dwalk_flat_step hs6_run hf6 (by simp [i6, isReturn]) (by simp [i6, isCall]) (hs7_def ▸ hw7)
  have hw5 : DWalk e.prog e.mkEvent 0 fc2 f evsPost :=
    dwalk_flat_step hfc2_run hf5 (by simp [i5, isReturn]) (by simp [i5, isCall]) (hs6_def ▸ hw6)
  have hwC2_lifted : DWalk e.prog e.mkEvent 1 s5 f (evsC2 ++ evsPost) := by
    rw [hProg, hMkEv]
    exact dwalk_compose_call (Nat.le_refl 1) hwC2_mk (by rw [← hProg, ← hMkEv]; exact hw5)
  have hw4 : DWalk e.prog e.mkEvent 0 s4 f (e.mkEvent i4 s4 :: (evsC2 ++ evsPost)) :=
    .step hs4_run hf4 (by simp [i4, isReturn]) (by rw [depthAfter_call 0 (by simp [i4, isCall])]; exact hs5_def ▸ hwC2_lifted)
  have hw3 : DWalk e.prog e.mkEvent 0 s3 f (e.mkEvent i3 s3 :: e.mkEvent i4 s4 :: (evsC2 ++ evsPost)) :=
    dwalk_flat_step hs3_run hf3 (by simp [i3, isReturn]) (by simp [i3, isCall]) (hs4_def ▸ hw4)
  have hw2 : DWalk e.prog e.mkEvent 0 s2 f (e.mkEvent i2 s2 :: e.mkEvent i3 s3 :: e.mkEvent i4 s4 :: (evsC2 ++ evsPost)) :=
    dwalk_flat_step hs2_run hf2 (by simp [i2, isReturn]) (by simp [i2, isCall]) (hs3_def ▸ hw3)
  have hw1 : DWalk e.prog e.mkEvent 0 s1 f (e.mkEvent i1 s1 :: e.mkEvent i2 s2 :: e.mkEvent i3 s3 :: e.mkEvent i4 s4 :: (evsC2 ++ evsPost)) :=
    dwalk_flat_step hs1_run hf1 (by simp [i1, isReturn]) (by simp [i1, isCall]) (hs2_def ▸ hw2)
  have hw0 : DWalk e.prog e.mkEvent 0 s0 f evs := by
    simpa [evs, evsPre, List.cons_append, List.append_assoc] using
      dwalk_flat_step hadm.running hf0 (by simp [i0, isReturn]) (by simp [i0, isCall]) (hs1_def ▸ hw1)
  have hHoldsOut : HoldsU64 f.mem.read8 a.out (maxEffectiveBalance a.preset m a.validator) := by
    rw [hf_mem, hs16_mem_eq]
    exact holdsU64_write64_val fc2.mem a.out outValNat hEnt.2.2.2.1 (maxEffectiveBalance_lt _ _ _)
  have hUnchanged : ∀ p, ¬spec.writable m a p → ¬stack e p → f.mem.read8 p = m p := by
    intro p hnw hnst; rw [hf_mem]; exact hs16_mem_outside p hnw hnst
  have ha0 : e.mkEvent i0 s0 = ⟨s0.pc, s0.sp,
      [{ write := true, address := s0.sp - 32#64, bytes := 8 },
       { write := true, address := s0.sp - 24#64, bytes := 8 }], none⟩ := by
    rw [hMkEv]; simp [mkEvent, i0, dataAccesses, evalAddrMode, State.readReg64, MemWidth.bytes]
    exact ⟨bv_add_neg32 s0.sp, bv_add_neg32_8 s0.sp⟩
  have ha1 : e.mkEvent i1 s1 = { pc := s1.pc, low := s1.sp, accesses := [], target := none } := by rw [hMkEv]; rfl
  have ha2 : e.mkEvent i2 s2 = ⟨s2.pc, s2.sp,
      [{ write := true, address := s0.sp - 16#64, bytes := 8 }], none⟩ := by
    rw [hMkEv]; simp [mkEvent, i2, dataAccesses, evalAddrMode, State.readReg64, hs2_sp, hsub32_16, MemWidth.bytes]
  have ha3 : e.mkEvent i3 s3 = { pc := s3.pc, low := s3.sp, accesses := [], target := none } := by rw [hMkEv]; rfl
  have ha4 : e.mkEvent i4 s4 = { pc := s4.pc, low := s4.sp, accesses := [], target := some c2Base } := by
    rw [hMkEv]; simp only [mkEvent, i4, dataAccesses]
    have ht : s4.pc + ((callImm (e.base + 16#64) c2Base).signExtend 64 <<< 2) = c2Base := by
      rw [hs4_pc]; exact call_target_of_reach _ _ hReach2
    rw [ht]
  have ha5 : e.mkEvent i5 fc2 = ⟨fc2.pc, fc2.sp,
      [{ write := false, address := s0.sp - 8#64, bytes := 8 }], none⟩ := by
    rw [hMkEv]; simp [mkEvent, i5, dataAccesses, evalAddrMode, State.readReg64, hfc2_sp, hsub32_24, MemWidth.bytes]
  have ha6 : e.mkEvent i6 s6 = { pc := s6.pc, low := s6.sp, accesses := [], target := none } := by rw [hMkEv]; rfl
  have ha7 : e.mkEvent i7 s7 = { pc := s7.pc, low := s7.sp, accesses := [], target := none } := by rw [hMkEv]; rfl
  have ha8 : e.mkEvent i8 s8 = { pc := s8.pc, low := s8.sp, accesses := [], target := none } := by rw [hMkEv]; rfl
  have ha9 : e.mkEvent i9 s9 = { pc := s9.pc, low := s9.sp, accesses := [], target := none } := by rw [hMkEv]; rfl
  have ha10 : e.mkEvent i10 s10 = { pc := s10.pc, low := s10.sp, accesses := [], target := none } := by rw [hMkEv]; rfl
  have ha11 : e.mkEvent i11 s11 = { pc := s11.pc, low := s11.sp, accesses := [], target := none } := by rw [hMkEv]; rfl
  have ha12 : e.mkEvent i12 s12 = { pc := s12.pc, low := s12.sp, accesses := [], target := none } := by rw [hMkEv]; rfl
  have ha13 : e.mkEvent i13 s13 = { pc := s13.pc, low := s13.sp, accesses := [], target := none } := by rw [hMkEv]; rfl
  have ha14 : e.mkEvent i14 s14 = ⟨s14.pc, s14.sp,
      [{ write := false, address := s0.sp - 16#64, bytes := 8 }], none⟩ := by
    rw [hMkEv]; simp [mkEvent, i14, dataAccesses, evalAddrMode, State.readReg64, hs14_sp, hsub32_16, MemWidth.bytes]
  have ha15 : e.mkEvent i15 s15 = ⟨s15.pc, s15.sp,
      [{ write := true, address := addr a.out, bytes := 8 }], none⟩ := by
    rw [hMkEv]; dsimp only [mkEvent, i15, dataAccesses, evalAddrMode, MemWidth.bytes]
    rw [hs15_x1, BitVec.add_zero]
  have ha16 : e.mkEvent i16 s16 = { pc := s16.pc, low := s16.sp, accesses := [], target := none } := by rw [hMkEv]; rfl
  have ha17 : e.mkEvent i17 s17 = ⟨s17.pc, s17.sp,
      [{ write := false, address := s0.sp - 32#64, bytes := 8 },
       { write := false, address := s0.sp - 24#64, bytes := 8 }], none⟩ := by
    rw [hMkEv]; simp [mkEvent, i17, dataAccesses, evalAddrMode, State.readReg64, hs17_sp, hsub32_8, MemWidth.bytes]
  have ha18 : e.mkEvent i18 s18 = { pc := s18.pc, low := s18.sp, accesses := [], target := none } := by rw [hMkEv]; rfl
  have hadd48 : addr a.validator + 48#64 = addr (a.validator + 48) := by
    apply BitVec.eq_of_toNat_eq
    have := hEnt.2.1; unfold Fits at this
    simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.validator < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.validator + 48 < 2 ^ 64)]
  have hAccR : dataBytes e false evs =
      [addr (a.validator + 48)].filter (fun p => !decide (stack e p) && !decide (image e p)) := by
    have hfl : (evs.flatMap Event.accesses).filter (fun da => da.write == false) =
        [{ write := false, address := addr (a.validator + 48), bytes := 1 },
         { write := false, address := s0.sp - 48#64, bytes := 8 },
         { write := false, address := s0.sp - 40#64, bytes := 8 },
         { write := false, address := s0.sp - 8#64, bytes := 8 },
         { write := false, address := s0.sp - 16#64, bytes := 8 },
         { write := false, address := s0.sp - 32#64, bytes := 8 },
         { write := false, address := s0.sp - 24#64, bytes := 8 }] := by
      dsimp only [evs, evsPre, evsPost]
      simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_nil,
        List.filter_cons, List.filter_append, List.filter_nil,
        ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18]
      rw [hReadsC2, hs5_x0, hs5_sp, hadd48]
      have hs32_16 : s0.sp - 32#64 - 16#64 = s0.sp - 48#64 := bv_sub32_sub16 s0.sp
      have hs32_8' : s0.sp - 32#64 - 8#64 = s0.sp - 40#64 := bv_sub32_sub8 s0.sp
      rw [hs32_16, hs32_8']
      rfl
    unfold dataBytes; rw [hfl]
    have hs48 : s0.sp - 48#64 = s0.sp - 48#64 + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
    have hs40 : s0.sp - 40#64 = s0.sp - 48#64 + BitVec.ofNat 64 8 := bv64_sub_eq_sub48_add s0.sp 40 8 rfl
    have hs32 : s0.sp - 32#64 = s0.sp - 48#64 + BitVec.ofNat 64 16 := bv64_sub_eq_sub48_add s0.sp 32 16 rfl
    have hs24 : s0.sp - 24#64 = s0.sp - 48#64 + BitVec.ofNat 64 24 := bv64_sub_eq_sub48_add s0.sp 24 24 rfl
    have hs16 : s0.sp - 16#64 = s0.sp - 48#64 + BitVec.ofNat 64 32 := bv64_sub_eq_sub48_add s0.sp 16 32 rfl
    have hs8  : s0.sp - 8#64  = s0.sp - 48#64 + BitVec.ofNat 64 40 := bv64_sub_eq_sub48_add s0.sp 8 40 rfl
    have hf48 := hStackFilter 0 (by omega) 8 (by omega)
    have hf40 := hStackFilter 8 (by omega) 8 (by omega)
    have hf32 := hStackFilter 16 (by omega) 8 (by omega)
    have hf24 := hStackFilter 24 (by omega) 8 (by omega)
    have hf16 := hStackFilter 32 (by omega) 8 (by omega)
    have hf8  := hStackFilter 40 (by omega) 8 (by omega)
    rw [← hs48] at hf48; rw [← hs40] at hf40; rw [← hs32] at hf32
    rw [← hs24] at hf24; rw [← hs16] at hf16; rw [← hs8] at hf8
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, DataAccess.addresses, List.filter_append,
      hf48, hf40, hf32, hf24, hf16, hf8, List.append_nil]
    simp [List.range_succ, BitVec.add_zero]
  have hAccW : dataBytes e true evs =
      ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j)).filter
        (fun p => !decide (stack e p) && !decide (image e p)) := by
    have hfl : (evs.flatMap Event.accesses).filter (fun da => da.write == true) =
        [{ write := true, address := s0.sp - 32#64, bytes := 8 },
         { write := true, address := s0.sp - 24#64, bytes := 8 },
         { write := true, address := s0.sp - 16#64, bytes := 8 },
         { write := true, address := s0.sp - 48#64, bytes := 8 },
         { write := true, address := s0.sp - 40#64, bytes := 8 },
         { write := true, address := s0.sp - 8#64, bytes := 8 },
         { write := true, address := addr a.out, bytes := 8 }] := by
      dsimp only [evs, evsPre, evsPost]
      simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_nil,
        List.filter_cons, List.filter_append, List.filter_nil,
        ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18]
      rw [hWritesC2, hs5_x1, hs5_sp]
      have hs32_16 : s0.sp - 32#64 - 16#64 = s0.sp - 48#64 := bv_sub32_sub16 s0.sp
      have hs32_8' : s0.sp - 32#64 - 8#64 = s0.sp - 40#64 := bv_sub32_sub8 s0.sp
      rw [hs32_16, hs32_8']
      rfl
    unfold dataBytes; rw [hfl]
    have hs48 : s0.sp - 48#64 = s0.sp - 48#64 + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
    have hs40 : s0.sp - 40#64 = s0.sp - 48#64 + BitVec.ofNat 64 8 := bv64_sub_eq_sub48_add s0.sp 40 8 rfl
    have hs32 : s0.sp - 32#64 = s0.sp - 48#64 + BitVec.ofNat 64 16 := bv64_sub_eq_sub48_add s0.sp 32 16 rfl
    have hs24 : s0.sp - 24#64 = s0.sp - 48#64 + BitVec.ofNat 64 24 := bv64_sub_eq_sub48_add s0.sp 24 24 rfl
    have hs16 : s0.sp - 16#64 = s0.sp - 48#64 + BitVec.ofNat 64 32 := bv64_sub_eq_sub48_add s0.sp 16 32 rfl
    have hs8  : s0.sp - 8#64  = s0.sp - 48#64 + BitVec.ofNat 64 40 := bv64_sub_eq_sub48_add s0.sp 8 40 rfl
    have hf48 := hStackFilter 0 (by omega) 8 (by omega)
    have hf40 := hStackFilter 8 (by omega) 8 (by omega)
    have hf32 := hStackFilter 16 (by omega) 8 (by omega)
    have hf24 := hStackFilter 24 (by omega) 8 (by omega)
    have hf16 := hStackFilter 32 (by omega) 8 (by omega)
    have hf8  := hStackFilter 40 (by omega) 8 (by omega)
    rw [← hs48] at hf48; rw [← hs40] at hf40; rw [← hs32] at hf32
    rw [← hs24] at hf24; rw [← hs16] at hf16; rw [← hs8] at hf8
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, DataAccess.addresses, List.filter_append,
      hf48, hf40, hf32, hf24, hf16, hf8, List.nil_append, List.append_nil]
  have hReadsMem : ∀ p ∈ dataBytes e false evs, spec.readable m a p ∨ spec.writable m a p := by
    intro p hp; rw [hAccR] at hp
    simp only [List.mem_filter, List.mem_singleton] at hp
    rcases hp with ⟨rfl, _⟩; left
    change Within a.validator 128 (addr (a.validator + 48))
    unfold Within; have := hEnt.2.1; unfold Fits at this
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hWritesMem : ∀ p ∈ dataBytes e true evs, spec.writable m a p := by
    intro p hp; rw [hAccW] at hp
    simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
    change Within a.out 8 (addr a.out + BitVec.ofNat 64 j)
    unfold Within; have := hEnt.2.2.2.1; unfold Fits at this
    simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.out + j < 2 ^ 64)]; omega
  have hCallsEq : calls e evs =
      ["lantern_has_compounding_withdrawal_credential",
       "lantern_is_compounding_withdrawal_credential"] := by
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
    unfold calls; dsimp only [evs, evsPre, evsPost]
    simp [List.filterMap_append, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11,
      ha12, ha13, ha14, ha15, ha16, ha17, ha18, hc2_fm, hC2Name]
  have hStackUse : stackUse e evs ≤ 48 := by
    apply stackUse_le_of_all
    intro ev hev
    simp only [evs, evsPre, evsPost, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with (hpre | hev2) | hpost
    · rcases hpre with rfl | rfl | rfl | rfl | rfl
      · rw [ha0, sub_self_toNat]; omega
      · rw [ha1, hs1_sp, sub_sub_32_toNat]; omega
      · rw [ha2, hs2_sp, sub_sub_32_toNat]; omega
      · rw [ha3, hs3_sp, sub_sub_32_toNat]; omega
      · rw [ha4, hs4_sp, sub_sub_32_toNat]; omega
    · rcases hLowC2 ev hev2 with hlow | hlow
      · rw [hlow, hs5_sp]; dsimp only [s0]; rw [sub_sub_32_toNat]; omega
      · rw [hlow, hs5_sp]; dsimp only [s0]; rw [bv64_sub32_sub16 e.state.sp, sub_sub_48_toNat]; omega
    · rcases hpost with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [ha5, hfc2_sp, sub_sub_32_toNat]; omega
      · rw [ha6, hs6_sp, sub_sub_32_toNat]; omega
      · rw [ha7, hs7_sp, sub_sub_32_toNat]; omega
      · rw [ha8, hs8_sp, sub_sub_32_toNat]; omega
      · rw [ha9, hs9_sp, sub_sub_32_toNat]; omega
      · rw [ha10, hs10_sp, sub_sub_32_toNat]; omega
      · rw [ha11, hs11_sp, sub_sub_32_toNat]; omega
      · rw [ha12, hs12_sp, sub_sub_32_toNat]; omega
      · rw [ha13, hs13_sp, sub_sub_32_toNat]; omega
      · rw [ha14, hs14_sp, sub_sub_32_toNat]; omega
      · rw [ha15, hs15_sp, sub_sub_32_toNat]; omega
      · rw [ha16, hs16_sp, sub_sub_32_toNat]; omega
      · rw [ha17, hs17_sp, sub_sub_32_toNat]; omega
      · rw [ha18, hs18_sp, sub_self_toNat]; omega
  have hLenEq : evs.length = stepBound m a := by
    dsimp only [evs, evsPre, evsPost, stepBound]; simp [hLenC2]
  exact ⟨f, evs, hw0, ⟨hf_pc, hf_sp, hf_saved.1, hf_saved.2⟩, hf_x0, hHoldsOut,
    hUnchanged, hReadsMem, hWritesMem, fun c hc => by
      rw [hCallsEq] at hc; simp at hc; rcases hc with rfl | rfl <;> simp [spec],
    hStackUse, Nat.le_of_eq hLenEq, hAccR, hAccW, hCallsEq, hLenEq⟩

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
  · simp only [project, hAccR1, hAccR2]
    exact hfilt _
  · simp only [project, hAccW1, hAccW2]
    exact hfilt _
  · simp [project, hCalls1, hCalls2]
  · simp [project, hLen1, hLen2, stepBound]

section Witness

private def wBase : BitVec 64 := 0x1000#64
private def wC2Base : BitVec 64 := 0x2000#64
private def wC3Base : BitVec 64 := 0x3000#64
private def wSp : BitVec 64 := 0x400000#64
private def wArgs : Args := ⟨.mainnet, 0x200000, 0x200100⟩

private def wProg : Arm64.Program := Arm64.Program.ofWords wBase (linkedWords wBase wC2Base)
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
      else if Within (wSp.toNat - 48) 48 p then some (some Perm.rw, 0#8)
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
    if p = wC2Base then "lantern_has_compounding_withdrawal_credential"
    else if p = wC3Base then "lantern_is_compounding_withdrawal_credential"
    else ""
  mkEvent := mkEvent
  stackBytes := 48
  entryOffset := 0

private theorem wProg_loaded : wProg.CodeLoaded wMem := by
  have hbaseLoad := mkCodeMem_codeLoaded wBase (callerLinkedArr wBase wC2Base) (by decide) (by decide)
  have heqProg : Arm64.Program.ofWords wBase (callerLinkedArr wBase wC2Base).toList = wProg := rfl
  rw [heqProg] at hbaseLoad
  unfold Arm64.Program.CodeLoaded at hbaseLoad ⊢
  refine ⟨hbaseLoad.1, hbaseLoad.2.1, fun i hi => ?_⟩
  have hi76 : i < 76 := by
    have hlen : wProg.code.length = 76 := by rw [wProg, ofWords_code_length]; rfl
    rwa [hlen] at hi
  have haddr : (wProg.base + BitVec.ofNat 64 i).toNat = 0x1000 + i := by
    change (wBase + BitVec.ofNat 64 i).toNat = 0x1000 + i
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      show wBase.toNat = 0x1000 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hc1 : ¬Within wArgs.validator 128 (wProg.base + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc2 : ¬Within wArgs.out 8 (wProg.base + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc3 : ¬Within (wSp.toNat - 48) 48 (wProg.base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wSp.toNat = 0x400000 from rfl]; omega
  have hc4 : ¬Within wC2Base.toNat
      Lantern.Models.ARM64.lantern_has_compounding_withdrawal_credential.bytes0.size
      (wProg.base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC2Base.toNat = 0x2000 from rfl]; omega
  have hc5 : ¬Within wC3Base.toNat
      Lantern.Models.ARM64.lantern_is_compounding_withdrawal_credential.bytes0.size
      (wProg.base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC3Base.toNat = 0x3000 from rfl]; omega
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

private theorem wC2Prog_loaded : wC2Prog.CodeLoaded wMem := by
  have hbaseLoad := mkCodeMem_codeLoaded wC2Base (c2LinkedArr wC2Base wC3Base) (by decide) (by decide)
  have heqProg : Arm64.Program.ofWords wC2Base (c2LinkedArr wC2Base wC3Base).toList = wC2Prog := rfl
  rw [heqProg] at hbaseLoad
  unfold Arm64.Program.CodeLoaded at hbaseLoad ⊢
  refine ⟨hbaseLoad.1, hbaseLoad.2.1, fun i hi => ?_⟩
  have hi24 : i < 24 := by
    have hlen : wC2Prog.code.length = 24 := by rw [wC2Prog, ofWords_code_length]; rfl
    rwa [hlen] at hi
  have haddr : (wC2Prog.base + BitVec.ofNat 64 i).toNat = 0x2000 + i := by
    change (wC2Base + BitVec.ofNat 64 i).toNat = 0x2000 + i
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      show wC2Base.toNat = 0x2000 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hc1 : ¬Within wArgs.validator 128 (wC2Prog.base + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc2 : ¬Within wArgs.out 8 (wC2Prog.base + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc3 : ¬Within (wSp.toNat - 48) 48 (wC2Prog.base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wSp.toNat = 0x400000 from rfl]; omega
  have hc4 : Within wC2Base.toNat
      Lantern.Models.ARM64.lantern_has_compounding_withdrawal_credential.bytes0.size
      (wC2Prog.base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC2Base.toNat = 0x2000 from rfl]
    change 0x2000 ≤ 0x2000 + i ∧ 0x2000 + i < 0x2000 + 24; omega
  have hpt := hbaseLoad.2.2 i hi
  have hcell : wMem.cells (wC2Prog.base + BitVec.ofNat 64 i) =
      (mkCodeMem wC2Base wC2Prog).cells (wC2Prog.base + BitVec.ofNat 64 i) := by
    simp [wMem, hc1, hc2, hc3, hc4]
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
  have haddr : (wC3Prog.base + BitVec.ofNat 64 i).toNat = 0x3000 + i := by
    change (wC3Base + BitVec.ofNat 64 i).toNat = 0x3000 + i
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      show wC3Base.toNat = 0x3000 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hc1 : ¬Within wArgs.validator 128 (wC3Prog.base + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc2 : ¬Within wArgs.out 8 (wC3Prog.base + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc3 : ¬Within (wSp.toNat - 48) 48 (wC3Prog.base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wSp.toNat = 0x400000 from rfl]; omega
  have hc4 : ¬Within wC2Base.toNat
      Lantern.Models.ARM64.lantern_has_compounding_withdrawal_credential.bytes0.size
      (wC3Prog.base + BitVec.ofNat 64 i) := by
    unfold Within
    rw [haddr, show wC2Base.toNat = 0x2000 from rfl,
      show Lantern.Models.ARM64.lantern_has_compounding_withdrawal_credential.bytes0.size = 24 from rfl]
    omega
  have hc5 : Within wC3Base.toNat
      Lantern.Models.ARM64.lantern_is_compounding_withdrawal_credential.bytes0.size
      (wC3Prog.base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC3Base.toNat = 0x3000 from rfl]
    change 0x3000 ≤ 0x3000 + i ∧ 0x3000 + i < 0x3000 + 24; omega
  have hpt := hbaseLoad.2.2 i hi
  have hcell : wMem.cells (wC3Prog.base + BitVec.ofNat 64 i) =
      (mkCodeMem wC3Base wC3Prog).cells (wC3Prog.base + BitVec.ofNat 64 i) := by
    simp [wMem, hc1, hc2, hc3, hc4, hc5]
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
  · refine ⟨rfl, rfl, rfl, wC2Base, wC3Base, rfl, ?_, ?_, by decide, by decide,
      wC2Prog_loaded, wC3Prog_loaded, ?_, ?_⟩
    · unfold CallReach callImm; decide
    · unfold CallReach callImm; decide
    · intro p hw hst
      unfold Within at hw
      unfold stack at hst
      change 0x2000 ≤ p.toNat ∧ p.toNat < 0x2000 + 24 at hw
      change 0x400000 - 48 ≤ p.toNat ∧ p.toNat < 0x400000 at hst
      omega
    · intro p hw hst
      unfold Within at hw
      unfold stack at hst
      change 0x3000 ≤ p.toNat ∧ p.toNat < 0x3000 + 24 at hw
      change 0x400000 - 48 ≤ p.toNat ∧ p.toNat < 0x400000 at hst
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
      change wSp.toNat - 48 ≤ p.toNat ∧ p.toNat < wSp.toNat at hp
      rw [show wSp.toNat = 0x400000 from rfl] at hp
      refine ⟨?_, ?_, ?_⟩
      · intro hc; unfold image Within at hc
        change wBase.toNat ≤ p.toNat ∧ p.toNat < wBase.toNat + 76 at hc
        rw [show wBase.toNat = 0x1000 from rfl] at hc; omega
      · intro hr; change Within wArgs.validator 128 p at hr
        unfold Within wArgs at hr; dsimp only at hr; omega
      · intro hw; change Within wArgs.out 8 p at hw
        unfold Within wArgs at hw; dsimp only at hw; omega
    · intro p hw hc
      change Within wArgs.out 8 p at hw
      unfold Within wArgs at hw; dsimp only at hw
      unfold image Within at hc
      change wBase.toNat ≤ p.toNat ∧ p.toNat < wBase.toNat + 76 at hc
      rw [show wBase.toNat = 0x1000 from rfl] at hc; omega
    · intro p hp
      unfold stack at hp
      change wSp.toNat - 48 ≤ p.toNat ∧ p.toNat < wSp.toNat at hp
      rw [show wSp.toNat = 0x400000 from rfl] at hp
      have hc1 : ¬Within wArgs.validator 128 p := by unfold Within wArgs; dsimp only; omega
      have hc2 : ¬Within wArgs.out 8 p := by unfold Within wArgs; dsimp only; omega
      have hc3 : Within (wSp.toNat - 48) 48 p := by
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

end Lantern.Proofs.ARM64.lantern_get_max_effective_balance

namespace Lantern.ARM64.lantern_get_max_effective_balance

abbrev machine : Lantern.Contract.Machine Lantern.Reference.GetMaxEffectiveBalance.Args :=
  Lantern.Proofs.ARM64.lantern_get_max_effective_balance.machine

abbrev stepBound :
    Lantern.Reference.Memory → Lantern.Reference.GetMaxEffectiveBalance.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_get_max_effective_balance.stepBound

theorem equal :
    Lantern.Reference.GetMaxEffectiveBalance.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_get_max_effective_balance.equal

theorem publicTrace :
    Lantern.Reference.GetMaxEffectiveBalance.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_get_max_effective_balance.publicTrace

theorem nonVacuity :
    ∃ e m a,
      Lantern.Reference.GetMaxEffectiveBalance.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_get_max_effective_balance.nonVacuity

end Lantern.ARM64.lantern_get_max_effective_balance
