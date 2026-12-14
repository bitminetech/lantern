import LanternReference.U256Lo
import LanternReference.IsValidTerminalPowBlock
import LanternModels.ARM64.lantern_u256_loImage
import LanternModels.ARM64.lantern_is_valid_terminal_pow_blockImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers
import LanternProofs.ARM64.lantern_u256_lo.Equal

/-!
ARM64 (`Armv8.0-A`, AAPCS64) `equal`, `publicTrace`, and `nonVacuity`
proofs for `lantern_is_valid_terminal_pow_block` (`bellatrix`, `mainnet` and `minimal`),
composing `Lantern.ARM64.lantern_u256_lo.equal` across the two `bl` call sites at
`+0x18` and `+0x34`.
-/
namespace Lantern.Proofs.ARM64.lantern_is_valid_terminal_pow_block

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_is_valid_terminal_pow_block
open Lantern.Reference
open Lantern.Reference.IsValidTerminalPowBlock
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.IsValidTerminalPowBlock.spec

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 83

def mkEvent (inst : Arm64.Instr) (s : Arm64.State) : Event :=
  { pc := s.pc
    low := s.sp
    accesses := dataAccesses inst s
    target := match inst with
      | .bl offset => some (s.pc + offset)
      | .blr rn => some (s.readReg64 rn)
      | _ => none }

def blWord (imm : BitVec 26) : BitVec 32 :=
  (0b100101#6 : BitVec 6) ++ imm

def callImm (site target : BitVec 64) : BitVec 26 :=
  ((target - site) >>> 2).setWidth 26

def CallReach (site target : BitVec 64) : Prop :=
  (callImm site target).signExtend 64 <<< 2 = target - site

def linkedWords (base c1Base : BitVec 64) : List (BitVec 32) :=
  [words0[0], words0[1], words0[2], words0[3], words0[4], words0[5],
   blWord (callImm (base + 24#64) c1Base),
   words0[7], words0[8], words0[9], words0[10], words0[11], words0[12],
   blWord (callImm (base + 52#64) c1Base),
   words0[14], words0[15], words0[16], words0[17], words0[18], words0[19], words0[20]]

def fixEnv (e : Contract.Env) : Prop :=
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.mkEvent = mkEvent ∧
  ∃ c1Base : BitVec 64,
    e.prog = Arm64.Program.ofWords e.base (linkedWords e.base c1Base) ∧
    CallReach (e.base + 24#64) c1Base ∧
    CallReach (e.base + 52#64) c1Base ∧
    e.calleeName c1Base = "lantern_u256_lo" ∧
    (Arm64.Program.ofWords c1Base
      Lantern.Models.ARM64.lantern_u256_lo.words0.toList).CodeLoaded e.state.mem ∧
    (∀ p, Within c1Base.toNat
      Lantern.Models.ARM64.lantern_u256_lo.bytes0.size p → ¬stack e p)

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv

/-! ## Decoded Caller Instructions -/

private def i0  : Arm64.Instr := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-64#64))
private def i1  : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false
private def i2  : Arm64.Instr := .stp .W64 (.gpr 0#5) (.gpr 1#5) (.Offset .sp 16#64)
private def i3  : Arm64.Instr := .stp .W64 (.gpr 2#5) (.gpr 3#5) (.Offset .sp 32#64)
private def i4  : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 0x40#12 false
private def i5  : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 2#5) 0x3b8#12 false
private def i7  : Arm64.Instr := .logicalImm .W64 .EOR (.gpr 9#5) (.gpr 0#5) 1#64
private def i8  : Arm64.Instr := .str .X64 (.gpr 9#5) (.Offset .sp 48#64)
private def i9  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 0#5) (.Offset .sp 24#64)
private def i10 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 0x40#12 false
private def i11 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 1#5) (.Offset .sp 32#64)
private def i12 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 1#5) 0x3b8#12 false
private def i14 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 9#5) (.Offset .sp 48#64)
private def i15 : Arm64.Instr := .logicalShift .W64 .AND (.gpr 9#5) (.gpr 9#5) (.gpr 0#5) .LSL 0
private def i16 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 3#5) (.Offset .sp 40#64)
private def i17 : Arm64.Instr := .str .X64 (.gpr 9#5) (.Offset (.gpr 3#5) 0#64)
private def i18 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def i19 : Arm64.Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 64#64)
private def i20 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec0  : decode words0[0]  = some i0  := by decide
private theorem dec1  : decode words0[1]  = some i1  := by decide
private theorem dec2  : decode words0[2]  = some i2  := by decide
private theorem dec3  : decode words0[3]  = some i3  := by decide
private theorem dec4  : decode words0[4]  = some i4  := by decide
private theorem dec5  : decode words0[5]  = some i5  := by decide
private theorem dec7  : decode words0[7]  = some i7  := by decide
private theorem dec8  : decode words0[8]  = some i8  := by decide
private theorem dec9  : decode words0[9]  = some i9  := by decide
private theorem dec10 : decode words0[10] = some i10 := by decide
private theorem dec11 : decode words0[11] = some i11 := by decide
private theorem dec12 : decode words0[12] = some i12 := by decide
private theorem dec14 : decode words0[14] = some i14 := by decide
private theorem dec15 : decode words0[15] = some i15 := by decide
private theorem dec16 : decode words0[16] = some i16 := by decide
private theorem dec17 : decode words0[17] = some i17 := by decide
private theorem dec18 : decode words0[18] = some i18 := by decide
private theorem dec19 : decode words0[19] = some i19 := by decide
private theorem dec20 : decode words0[20] = some i20 := by decide

/-! ## `blWord` Decode & Call Composition Helpers -/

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

private theorem dwalk_u256_to_caller {P : Arm64.Program}
    {d : Nat} {s t : Arm64.State} {evs : List Event}
    (hw : DWalk P Lantern.Proofs.ARM64.lantern_u256_lo.mkEvent d s t evs)
    (hnocall : ∀ ev ∈ evs, ev.target = none) :
    DWalk P mkEvent d s t evs := by
  induction hw with
  | @last s0 inst hrun hfetch hret hrun' =>
    have hnc : isCall inst = false := by cases inst <;> simp_all [isReturn, isCall]
    have hme : Lantern.Proofs.ARM64.lantern_u256_lo.mkEvent inst s0 = mkEvent inst s0 := by
      cases inst <;> simp [isCall] at hnc <;> rfl
    rw [hme]
    exact .last hrun hfetch hret hrun'
  | @step d s0 _ inst evsRest hrun hfetch hinner _ ih =>
    have htgt : (Lantern.Proofs.ARM64.lantern_u256_lo.mkEvent inst s0).target = none :=
      hnocall _ (List.mem_cons_self ..)
    have hnc : isCall inst = false := by
      cases hc : isCall inst
      · rfl
      · simp [Lantern.Proofs.ARM64.lantern_u256_lo.mkEvent, hc] at htgt
    have hme : Lantern.Proofs.ARM64.lantern_u256_lo.mkEvent inst s0 = mkEvent inst s0 := by
      cases inst <;> simp [isCall] at hnc <;> rfl
    rw [hme]
    exact .step hrun hfetch hinner (ih fun ev hev => hnocall ev (List.mem_cons_of_mem _ hev))

/-! ## Memory, BitVec, and Stack Helpers -/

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
    (hne : ∀ k < 8, p ≠ a + BitVec.ofNat 64 k) :
    (m.write64 a v).read8 p = m.read8 p := by
  simp only [Arm64.Memory.write64]
  rw [read8_write8_ne _ _ (hne 7 (by omega)), read8_write8_ne _ _ (hne 6 (by omega)),
    read8_write8_ne _ _ (hne 5 (by omega)), read8_write8_ne _ _ (hne 4 (by omega)),
    read8_write8_ne _ _ (hne 3 (by omega)), read8_write8_ne _ _ (hne 2 (by omega)),
    read8_write8_ne _ _ (hne 1 (by omega)), read8_write8_ne _ _ (hne 0 (by omega))]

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

private theorem read8_write64_byte_raw (m : Arm64.Memory) (a v : BitVec 64) (j : Nat) (hj : j < 8) :
    (m.write64 a v).read8 (a + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8 := by
  have hInj : ∀ k < 8, k ≠ j → a + BitVec.ofNat 64 j ≠ a + BitVec.ofNat 64 k := by
    intro k hk hne heq
    exfalso; bv_omega
  simp only [Arm64.Memory.write64]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 5 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 4 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 3 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 2 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 1 (by omega) (by omega)),
      read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 5 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 4 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 3 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 2 (by omega) (by omega)),
      read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 5 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 4 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 3 (by omega) (by omega)),
      read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 5 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 4 (by omega) (by omega)),
      read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 5 (by omega) (by omega)),
      read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 6 (by omega) (by omega)),
      read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 7 (by omega) (by omega)),
      read8_write8_eq]
  · exact read8_write8_eq _ _ _

private theorem read64_write64 (m : Arm64.Memory) (a v : BitVec 64) :
    (m.write64 a v).read64 a = v := by
  unfold Arm64.Memory.read64
  dsimp only
  have hb (j : Nat) (hj : j < 8) := read8_write64_byte_raw m a v j hj
  have h0 : (m.write64 a v).read8 (a + 0#64) = v.extractLsb' 0 8 := by
    simpa [BitVec.add_zero] using hb 0 (by omega)
  have h1 := hb 1 (by omega); have h2 := hb 2 (by omega); have h3 := hb 3 (by omega)
  have h4 := hb 4 (by omega); have h5 := hb 5 (by omega); have h6 := hb 6 (by omega)
  have h7 := hb 7 (by omega)
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  exact pack_extractLsb8 v

private theorem bv64_sub64_add_off (x : BitVec 64) (a b : Nat) (h : a + b = 64) :
    x - 64#64 + BitVec.ofNat 64 a = x - BitVec.ofNat 64 b := by
  have hc : (64#64 : BitVec 64) = BitVec.ofNat 64 a + BitVec.ofNat 64 b := by
    apply BitVec.eq_of_toNat_eq; simp [← h]
  rw [hc]; bv_omega

private theorem bv64_sub_add_j (x : BitVec 64) (a b c j : Nat) (h : b + c = a) :
    x - BitVec.ofNat 64 b + BitVec.ofNat 64 j = x - BitVec.ofNat 64 a + BitVec.ofNat 64 (c + j) := by
  have hc : BitVec.ofNat 64 a = BitVec.ofNat 64 b + BitVec.ofNat 64 c := by
    apply BitVec.eq_of_toNat_eq; simp [← h]
  have hj : BitVec.ofNat 64 (c + j) = BitVec.ofNat 64 c + BitVec.ofNat 64 j := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [hc, hj]; bv_omega

private theorem bv64_sub64_add_off_toNat (sp : BitVec 64) (h64 : 64 ≤ sp.toNat) (off : Nat) (hoff : off < 64) :
    (sp - 64#64 + BitVec.ofNat 64 off).toNat = sp.toNat - 64 + off := by
  have := sp.isLt; bv_omega

private theorem bv64_sub64_toNat (sp : BitVec 64) (h64 : 64 ≤ sp.toNat) :
    (sp - 64#64).toNat = sp.toNat - 64 := by bv_omega

private theorem bv64_sub64_add64 (sp : BitVec 64) : sp - 64#64 + 64#64 = sp := by bv_omega

private theorem bv64_add_add (x a b c : BitVec 64) (h : a + b = c) : x + a + b = x + c := by
  rw [BitVec.add_assoc, h]

private theorem bv64_sub64_sub_self_toNat (sp : BitVec 64) (_h64 : 64 ≤ sp.toNat) :
    (sp - (sp - 64#64)).toNat = 64 := by
  have := sp.isLt; bv_omega

private theorem sub_self_toNat (sp : BitVec 64) : (sp - sp).toNat = 0 := by simp

private theorem holdsU64_write64 (m : Arm64.Memory) (a : Nat) (hfit : Fits a 8) (v : BitVec 64)
    (hv : v.toNat = 0 ∨ v.toNat = 1) :
    HoldsU64 (m.write64 (addr a) v).read8 a v.toNat := by
  refine ⟨by omega, ?_⟩
  have hbyte : ∀ j < 8, ((m.write64 (addr a) v).read8 (addr (a + j))).toNat =
      (v.extractLsb' (8 * j) 8).toNat := by
    intro j hj
    rw [read8_write64_byte m a hfit v j hj]
  simp only [u64At, readLE, byteAt, UInt8.toNat, Nat.add_assoc]
  rw [show a + (1 + 1) = a + 2 from by omega,
    show a + (1 + (1 + 1)) = a + 3 from by omega,
    show a + (1 + (1 + (1 + 1))) = a + 4 from by omega,
    show a + (1 + (1 + (1 + (1 + 1)))) = a + 5 from by omega,
    show a + (1 + (1 + (1 + (1 + (1 + 1))))) = a + 6 from by omega,
    show a + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))) = a + 7 from by omega,
    show (m.write64 (addr a) v).read8 (addr a) =
      (m.write64 (addr a) v).read8 (addr (a + 0)) from rfl]
  rcases hv with hv0 | hv1
  · have hveq : v = 0#64 := BitVec.eq_of_toNat_eq hv0
    subst hveq
    rw [hbyte 0 (by omega), hbyte 1 (by omega), hbyte 2 (by omega), hbyte 3 (by omega),
      hbyte 4 (by omega), hbyte 5 (by omega), hbyte 6 (by omega), hbyte 7 (by omega)]
    decide
  · have hveq : v = 1#64 := BitVec.eq_of_toNat_eq hv1
    subst hveq
    rw [hbyte 0 (by omega), hbyte 1 (by omega), hbyte 2 (by omega), hbyte 3 (by omega),
      hbyte 4 (by omega), hbyte 5 (by omega), hbyte 6 (by omega), hbyte 7 (by omega)]
    decide

private theorem callerLinkedArr_size (base c1Base : BitVec 64) :
    (linkedWords base c1Base).toArray.size = 21 := by simp [linkedWords]

private theorem caller_fetchAt {e : Contract.Env} {c1Base : BitVec 64}
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords e.base c1Base)) :
    ∀ (idx : Fin 21) (mem : Arm64.Memory),
      e.prog.CodeLoaded mem →
      e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * idx.val)) =
        Arm64.decode ((linkedWords e.base c1Base).toArray[idx.val]'(by
          rw [callerLinkedArr_size]; exact idx.isLt)) := by
  intro idx mem hload
  rw [hProg] at hload ⊢
  let arr := (linkedWords e.base c1Base).toArray
  have hlen : arr.size = 21 := callerLinkedArr_size e.base c1Base
  simpa [arr] using fetch_word_at e.base arr mem hload ⟨idx.val, by rw [hlen]; exact idx.isLt⟩

/-! ## Callee `lantern_u256_lo` Trace Analysis (ARM64) -/

private noncomputable def nonStackImageFilter (e : Contract.Env) (p : Lantern.Reference.Address) : Bool :=
  !decide (stack e p) && !decide (image e p)

private def acc8Addrs (p : Nat) : List Lantern.Reference.Address :=
  DataAccess.addresses ⟨false, addr p, 8⟩

private def limbsReadsFrom : Nat → Lantern.Reference.Memory → U256Lo.Args → List Lantern.Reference.Address
  | 0, _m, x => acc8Addrs x.a ++ acc8Addrs x.b
  | n + 1, m, x =>
    let ak := u64At m (x.a + 8 * (n + 1))
    let bk := u64At m (x.b + 8 * (n + 1))
    acc8Addrs (x.a + 8 * (n + 1)) ++ acc8Addrs (x.b + 8 * (n + 1)) ++
      (if ak = bk then limbsReadsFrom n m x else [])

private def limbsStepsFrom : Nat → Lantern.Reference.Memory → U256Lo.Args → Nat
  | 0, m, x =>
    let a0 := u64At m x.a
    let b0 := u64At m x.b
    if a0 < b0 then 6 else if b0 < a0 then 7 else 9
  | n + 1, m, x =>
    let ak := u64At m (x.a + 8 * (n + 1))
    let bk := u64At m (x.b + 8 * (n + 1))
    if ak < bk then 6 else if bk < ak then 7 else 7 + limbsStepsFrom n m x

private theorem limbsStepsFrom_le : ∀ (n : Nat) (m : Lantern.Reference.Memory) (x : U256Lo.Args),
    limbsStepsFrom n m x ≤ 7 * n + 9
  | 0, m, x => by
    unfold limbsStepsFrom; dsimp only
    split
    · omega
    · split <;> omega
  | n + 1, m, x => by
    have ih := limbsStepsFrom_le n m x
    unfold limbsStepsFrom; dsimp only
    split
    · omega
    · split <;> omega

private theorem acc8Addrs_within (base len off : Nat) (hFits : Fits base len)
    (hOff : off + 8 ≤ len) :
    ∀ p ∈ acc8Addrs (base + off), Within base len p := by
  intro p hp
  simp only [acc8Addrs, DataAccess.addresses, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨j, hj, rfl⟩
  exact addr_within_sub hFits hOff hj

private theorem limbsReadsFrom_readable : ∀ (n : Nat) (_hn : n ≤ 3) (m : Lantern.Reference.Memory)
    (x : U256Lo.Args) (_hent : U256Lo.spec.entry m x) (p : Lantern.Reference.Address),
    p ∈ limbsReadsFrom n m x → U256Lo.spec.readable m x p
  | 0, _, m, x, hent, p, hp => by
    rcases hent with ⟨_, ha_fit, _, hb_fit⟩
    simp only [limbsReadsFrom, List.mem_append] at hp
    rcases hp with hp | hp
    · exact Or.inl (acc8Addrs_within x.a 32 0 ha_fit (by omega) p (by simpa using hp))
    · exact Or.inr (acc8Addrs_within x.b 32 0 hb_fit (by omega) p (by simpa using hp))
  | n + 1, hn, m, x, hent, p, hp => by
    have hent' := hent
    rcases hent' with ⟨_, ha_fit, _, hb_fit⟩
    simp only [limbsReadsFrom, List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · exact Or.inl (acc8Addrs_within x.a 32 (8 * (n + 1)) ha_fit (by omega) p hp)
    · exact Or.inr (acc8Addrs_within x.b 32 (8 * (n + 1)) hb_fit (by omega) p hp)
    · split at hp
      · exact limbsReadsFrom_readable n (by omega) m x hent p hp
      · simp at hp

private theorem u64At_congr {m₁ m₂ : Lantern.Reference.Memory} (base len off : Nat)
    (hFits : Fits base len) (hOff : off + 8 ≤ len)
    (h : ∀ p, Within base len p → m₁ p = m₂ p) :
    u64At m₁ (base + off) = u64At m₂ (base + off) := by
  have hb : ∀ j < 8, byteAt m₁ (base + off + j) = byteAt m₂ (base + off + j) := by
    intro j hj
    apply congrArg (fun b => (⟨b⟩ : UInt8))
    apply h
    unfold Within
    have hlt : base + off + j < 2 ^ 64 := by unfold Fits at hFits; omega
    simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    omega
  have b0 : byteAt m₁ (base + off) = byteAt m₂ (base + off) := by simpa using hb 0 (by omega)
  have b1 := hb 1 (by omega); have b2 := hb 2 (by omega); have b3 := hb 3 (by omega)
  have b4 := hb 4 (by omega); have b5 := hb 5 (by omega); have b6 := hb 6 (by omega); have b7 := hb 7 (by omega)
  simp only [u64At, readLE, Nat.add_assoc] at *
  rw [b0, b1, b2, b3, b4, b5, b6, b7]

private theorem limbsFrom_congr : ∀ (n : Nat) (_hn : n ≤ 3) {m₁ m₂ : Lantern.Reference.Memory}
    {x : U256Lo.Args} (_hent : U256Lo.spec.entry m₁ x)
    (_hmem : ∀ p, U256Lo.spec.readable m₁ x p → m₁ p = m₂ p),
    limbsReadsFrom n m₁ x = limbsReadsFrom n m₂ x ∧ limbsStepsFrom n m₁ x = limbsStepsFrom n m₂ x
  | 0, _, m₁, m₂, x, hent, hmem => by
    rcases hent with ⟨_, ha_fit, _, hb_fit⟩
    have ha0 : u64At m₁ x.a = u64At m₂ x.a := by
      simpa using u64At_congr x.a 32 0 ha_fit (by omega) (fun p hp => hmem p (Or.inl hp))
    have hb0 : u64At m₁ x.b = u64At m₂ x.b := by
      simpa using u64At_congr x.b 32 0 hb_fit (by omega) (fun p hp => hmem p (Or.inr hp))
    simp [limbsReadsFrom, limbsStepsFrom, ha0, hb0]
  | n + 1, hn, m₁, m₂, x, hent, hmem => by
    have hent' := hent
    rcases hent' with ⟨_, ha_fit, _, hb_fit⟩
    have ih := limbsFrom_congr n (by omega) hent hmem
    have ha : u64At m₁ (x.a + 8 * (n + 1)) = u64At m₂ (x.a + 8 * (n + 1)) :=
      u64At_congr x.a 32 (8 * (n + 1)) ha_fit (by omega) (fun p hp => hmem p (Or.inl hp))
    have hb : u64At m₁ (x.b + 8 * (n + 1)) = u64At m₂ (x.b + 8 * (n + 1)) :=
      u64At_congr x.b 32 (8 * (n + 1)) hb_fit (by omega) (fun p hp => hmem p (Or.inr hp))
    simp [limbsReadsFrom, limbsStepsFrom, ha, hb, ih.1, ih.2]

private theorem u256Lo_congr {m₁ m₂ : Lantern.Reference.Memory} {x : U256Lo.Args}
    (hx : U256Lo.spec.entry m₁ x)
    (hmem : ∀ p, U256Lo.spec.readable m₁ x p → m₁ p = m₂ p) :
    U256Lo.u256Lo m₁ x = U256Lo.u256Lo m₂ x := by
  rcases hx with ⟨_, ha, _, hb⟩
  have h0a : u64At m₁ x.a = u64At m₂ x.a := by
    simpa using u64At_congr x.a 32 0 ha (by omega) (fun p hp => hmem p (Or.inl hp))
  have h0b : u64At m₁ x.b = u64At m₂ x.b := by
    simpa using u64At_congr x.b 32 0 hb (by omega) (fun p hp => hmem p (Or.inr hp))
  simp only [U256Lo.u256Lo_eq_limbsLo]
  rw [u64At_congr x.a 32 24 ha (by omega) (fun p hp => hmem p (Or.inl hp)),
      u64At_congr x.a 32 16 ha (by omega) (fun p hp => hmem p (Or.inl hp)),
      u64At_congr x.a 32 8  ha (by omega) (fun p hp => hmem p (Or.inl hp)),
      h0a,
      u64At_congr x.b 32 24 hb (by omega) (fun p hp => hmem p (Or.inr hp)),
      u64At_congr x.b 32 16 hb (by omega) (fun p hp => hmem p (Or.inr hp)),
      u64At_congr x.b 32 8  hb (by omega) (fun p hp => hmem p (Or.inr hp)),
      h0b]

private def ci0  : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 4#5) 24#16 0
private def ci1  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 2#5) (.RegOffset (.gpr 0#5) (.gpr 4#5) .UXTX 0)
private def ci2  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 3#5) (.RegOffset (.gpr 1#5) (.gpr 4#5) .UXTX 0)
private def ci3  : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 2#5) (.gpr 3#5) .LSL 0
private def ci4  : Arm64.Instr := .bCond .CC 24#64
private def ci5  : Arm64.Instr := .bCond .HI 12#64
private def ci6  : Arm64.Instr := .addSubImm .W64 .SUBS (.gpr 4#5) (.gpr 4#5) 8#12 false
private def ci7  : Arm64.Instr := .bCond .CS 0xffffffffffffffe8#64
private def ci8  : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def ci9  : Arm64.Instr := .ret (.gpr 30#5)
private def ci10 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 1#16 0
private def ci11 : Arm64.Instr := .ret (.gpr 30#5)

private theorem cdec0  : decode Lantern.Models.ARM64.lantern_u256_lo.words0[0]  = some ci0  := by decide
private theorem cdec1  : decode Lantern.Models.ARM64.lantern_u256_lo.words0[1]  = some ci1  := by decide
private theorem cdec2  : decode Lantern.Models.ARM64.lantern_u256_lo.words0[2]  = some ci2  := by decide
private theorem cdec3  : decode Lantern.Models.ARM64.lantern_u256_lo.words0[3]  = some ci3  := by decide
private theorem cdec4  : decode Lantern.Models.ARM64.lantern_u256_lo.words0[4]  = some ci4  := by decide
private theorem cdec5  : decode Lantern.Models.ARM64.lantern_u256_lo.words0[5]  = some ci5  := by decide
private theorem cdec6  : decode Lantern.Models.ARM64.lantern_u256_lo.words0[6]  = some ci6  := by decide
private theorem cdec7  : decode Lantern.Models.ARM64.lantern_u256_lo.words0[7]  = some ci7  := by decide
private theorem cdec8  : decode Lantern.Models.ARM64.lantern_u256_lo.words0[8]  = some ci8  := by decide
private theorem cdec9  : decode Lantern.Models.ARM64.lantern_u256_lo.words0[9]  = some ci9  := by decide
private theorem cdec10 : decode Lantern.Models.ARM64.lantern_u256_lo.words0[10] = some ci10 := by decide
private theorem cdec11 : decode Lantern.Models.ARM64.lantern_u256_lo.words0[11] = some ci11 := by decide

private theorem cfetchAt (cBase : BitVec 64) (mem : Arm64.Memory) (idx : Fin 12)
    (hLoad : (Arm64.Program.ofWords cBase Lantern.Models.ARM64.lantern_u256_lo.words0.toList).CodeLoaded mem) :
    (Arm64.Program.ofWords cBase Lantern.Models.ARM64.lantern_u256_lo.words0.toList).fetchMem mem
        (cBase + BitVec.ofNat 64 (4 * idx.val)) =
      decode Lantern.Models.ARM64.lantern_u256_lo.words0[idx.val] :=
  fetch_word_at cBase Lantern.Models.ARM64.lantern_u256_lo.words0 mem hLoad idx

private theorem sub_carry64_sum (x y : BitVec 64) :
    (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).toNat = 2 ^ 64 + x.toNat - y.toNat := by
  have hx := x.isLt
  have hy := y.isLt
  have hny : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := by rw [BitVec.toNat_not]
  have hny65 : ((~~~y).setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat := by
    rw [BitVec.toNat_setWidth, hny]; exact Nat.mod_eq_of_lt (by omega)
  have hx65 : (x.setWidth 65).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have h165 : (1#65 : BitVec 65).toNat = 1 := rfl
  have hinner : ((~~~y).setWidth 65 + x.setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat + x.toNat := by
    rw [BitVec.toNat_add, hny65, hx65]; exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, h165, hinner, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem sub_carry64_c (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  unfold AddWithCarry64; dsimp only
  change (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).msb = decide (y.toNat ≤ x.toNat)
  have hx := x.isLt; have hy := y.isLt
  rw [BitVec.msb_eq_decide, sub_carry64_sum]
  by_cases h : y.toNat ≤ x.toNat <;> simp [h] <;> omega

private theorem sub_carry64_z (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.z = decide (x = y) := by
  unfold AddWithCarry64; dsimp only
  change ((1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).setWidth 64 == 0#64) = decide (x = y)
  have hres : (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).setWidth 64 = x - y := by
    apply BitVec.eq_of_toNat_eq
    have hx := x.isLt; have hy := y.isLt
    rw [BitVec.toNat_setWidth, sub_carry64_sum, BitVec.toNat_sub]; omega
  rw [hres, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  exact ⟨fun h => by bv_omega, fun h => by rw [h]; bv_omega⟩

private theorem sub_carry64_res (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).1 = x - y := by
  unfold AddWithCarry64; dsimp only
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt; have hy := y.isLt
  change (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).toNat % 2 ^ 64 = (x - y).toNat
  rw [sub_carry64_sum, BitVec.toNat_sub]; omega

private theorem step_ldr_reg (prog : Arm64.Program) (s : Arm64.State) (rt rn rm : BitVec 5)
    (hrt : rt ≠ 31#5) (_hrn : rn ≠ 31#5)
    (hcan : s.mem.canRead (s.readReg64 (.gpr rn) + s.readReg64 (.gpr rm)) 8 = true) :
    let i : Arm64.Instr := .ldr .W64 .X64 false (.gpr rt) (.RegOffset (.gpr rn) (.gpr rm) .UXTX 0)
    let ea := s.readReg64 (.gpr rn) + s.readReg64 (.gpr rm)
    let s' := prog.evalInst i s
    s'.pc = s.pc + 4#64 ∧
    s'.readReg64 (.gpr rt) = s.mem.readSized .X64 false ea ∧
    (∀ k : BitVec 5, k ≠ rt → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.status = s.status ∧
    dataAccesses i s = [⟨false, ea, 8⟩] := by
  have heval : prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.RegOffset (.gpr rn) (.gpr rm) .UXTX 0)) s =
      (s.writeReg64 (.gpr rt) (s.mem.readSized .X64 false (s.readReg64 (.gpr rn) + s.readReg64 (.gpr rm)))).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc Arm64.execLdr
    simp [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, evalAddrMode, extendVal, hcan]
    rfl
  dsimp only; rw [heval]
  refine ⟨rfl, ?_, ?_, rfl, rfl, rfl, ?_⟩
  · exact writeReg64_readReg64_same _ _ hrt _
  · intro k hk; exact writeReg64_readReg64_diff _ _ _ _ hk
  · simp [dataAccesses, evalAddrMode, extendVal]

private theorem step_subs_xzr (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst ci3 s
    s'.pc = s.pc + 4#64 ∧
    s'.pstate.c = decide ((s.readReg64 (.gpr 3#5)).toNat ≤ (s.readReg64 (.gpr 2#5)).toNat) ∧
    s'.pstate.z = decide (s.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 3#5)) ∧
    (∀ r : BitVec 5, s'.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.status = s.status := by
  have heval : prog.evalInst ci3 s =
      (s.setPState (AddWithCarry64 (s.readReg64 (.gpr 2#5)) (~~~(s.readReg64 (.gpr 3#5))) true).2).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc ci3 Arm64.execAddSubShift
    simp [shiftVal, shift64, evalAddSub, Arm64.State.writeReg, Arm64.State.readReg]
    rfl
  rw [heval]
  refine ⟨rfl, sub_carry64_c _ _, sub_carry64_z _ _, fun _ => rfl, rfl, rfl, rfl⟩

private theorem step_subs_x4 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst ci6 s
    s'.pc = s.pc + 4#64 ∧
    s'.readReg64 (.gpr 4#5) = s.readReg64 (.gpr 4#5) - 8#64 ∧
    s'.pstate.c = decide (8 ≤ (s.readReg64 (.gpr 4#5)).toNat) ∧
    (∀ r : BitVec 5, r ≠ 4#5 → s'.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.status = s.status := by
  have heval : prog.evalInst ci6 s =
      ((s.writeReg64 (.gpr 4#5) (AddWithCarry64 (s.readReg64 (.gpr 4#5)) (~~~8#64) true).1).setPState
        (AddWithCarry64 (s.readReg64 (.gpr 4#5)) (~~~8#64) true).2).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc ci6 Arm64.execAddSubImm
    simp [evalAddSub, Arm64.State.writeReg, Arm64.State.readReg]
  rw [heval]
  refine ⟨rfl, ?_, sub_carry64_c _ _, ?_, rfl, rfl, rfl⟩
  · change (s.writeReg64 (.gpr 4#5) _).readReg64 (.gpr 4#5) = _
    rw [writeReg64_readReg64_same _ _ (by decide), sub_carry64_res]
  · intro r hr
    change (s.writeReg64 (.gpr 4#5) _).readReg64 (.gpr r) = _
    exact writeReg64_readReg64_diff _ _ _ _ hr

private theorem step_bCond (prog : Arm64.Program) (s : Arm64.State) (cond : CondCode) (imm : BitVec 64) :
    let s' := prog.evalInst (.bCond cond imm) s
    s'.pc = (if ConditionHolds cond s.pstate then s.pc + imm else s.pc + 4#64) ∧
    s'.pstate = s.pstate ∧
    (∀ r : BitVec 5, s'.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.status = s.status := by
  dsimp only [Arm64.Program.evalInst, execInstWithSvc]
  by_cases hc : ConditionHolds cond s.pstate = true
  · simp [hc, State.setPC, State.readReg64]
  · simp [hc, State.advancePC, State.readReg64]

private theorem u256_ret0_info (cBase : BitVec 64)
    (s fc : Arm64.State) (evs : List Event)
    (hLoad : (Arm64.Program.ofWords cBase Lantern.Models.ARM64.lantern_u256_lo.words0.toList).CodeLoaded s.mem)
    (hPc : s.pc = cBase + 32#64)
    (hw : DWalk (Arm64.Program.ofWords cBase Lantern.Models.ARM64.lantern_u256_lo.words0.toList)
      Lantern.Proofs.ARM64.lantern_u256_lo.mkEvent 0 s fc evs) :
    fc.mem = s.mem ∧
    (∀ ev ∈ evs, ev.low = s.sp ∧ ev.target = none) ∧
    (evs.flatMap Event.accesses).filter (fun da => da.write == true) = [] ∧
    ((evs.flatMap Event.accesses).filter (fun da => da.write == false)).flatMap DataAccess.addresses = [] ∧
    evs.length = 2 := by
  let prog := Arm64.Program.ofWords cBase Lantern.Models.ARM64.lantern_u256_lo.words0.toList
  have hf8 : prog.fetchMem s.mem (cBase + 32#64) = some ci8 := by
    rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 (4 * (⟨8, by decide⟩ : Fin 12).val) by decide,
      cfetchAt cBase s.mem ⟨8, by decide⟩ hLoad]; exact cdec8
  rcases hw with ⟨_, hfetch8, hisret8, _⟩ | ⟨_, hfetch8, _, hw9⟩
  · rw [hPc, hf8] at hfetch8; cases hfetch8; simp [ci8, isReturn] at hisret8
  · rw [hPc, hf8] at hfetch8; cases hfetch8
    obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = prog.evalInst ci8 s := ⟨_, rfl⟩
    have hs1_mem : s1.mem = s.mem := by rw [hs1_def]; rfl
    have hs1_sp : s1.sp = s.sp := by rw [hs1_def]; rfl
    have hs1_pc : s1.pc = cBase + 36#64 := by
      rw [hs1_def]; dsimp only [ci8, Arm64.Program.evalInst, execInstWithSvc, execMoveWide]
      simp [State.advancePC, State.writeReg, State.writeReg64, hPc]; bv_omega
    rw [← hs1_def, depthAfter_flat 0 (by decide) (by decide)] at hw9
    have hf9 : prog.fetchMem s1.mem (cBase + 36#64) = some ci9 := by
      rw [hs1_mem, show (36#64 : BitVec 64) = BitVec.ofNat 64 (4 * (⟨9, by decide⟩ : Fin 12).val) by decide,
        cfetchAt cBase s.mem ⟨9, by decide⟩ hLoad]; exact cdec9
    rcases hw9 with ⟨_, hfetch9, _, _⟩ | ⟨_, hfetch9, hinner9, _⟩
    · rw [hs1_pc, hf9] at hfetch9; cases hfetch9
      refine ⟨hs1_mem, ?_, ?_, ?_, rfl⟩
      · intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl
        · exact ⟨rfl, rfl⟩
        · exact ⟨hs1_sp, rfl⟩
      · simp [Lantern.Proofs.ARM64.lantern_u256_lo.mkEvent, ci8, ci9, dataAccesses]
      · simp [Lantern.Proofs.ARM64.lantern_u256_lo.mkEvent, ci8, ci9, dataAccesses]
    · rw [hs1_pc, hf9] at hfetch9; cases hfetch9; exact absurd ⟨rfl, rfl⟩ hinner9

private theorem u256_ret1_info (cBase : BitVec 64)
    (s fc : Arm64.State) (evs : List Event)
    (hLoad : (Arm64.Program.ofWords cBase Lantern.Models.ARM64.lantern_u256_lo.words0.toList).CodeLoaded s.mem)
    (hPc : s.pc = cBase + 40#64)
    (hw : DWalk (Arm64.Program.ofWords cBase Lantern.Models.ARM64.lantern_u256_lo.words0.toList)
      Lantern.Proofs.ARM64.lantern_u256_lo.mkEvent 0 s fc evs) :
    fc.mem = s.mem ∧
    (∀ ev ∈ evs, ev.low = s.sp ∧ ev.target = none) ∧
    (evs.flatMap Event.accesses).filter (fun da => da.write == true) = [] ∧
    ((evs.flatMap Event.accesses).filter (fun da => da.write == false)).flatMap DataAccess.addresses = [] ∧
    evs.length = 2 := by
  let prog := Arm64.Program.ofWords cBase Lantern.Models.ARM64.lantern_u256_lo.words0.toList
  have hf10 : prog.fetchMem s.mem (cBase + 40#64) = some ci10 := by
    rw [show (40#64 : BitVec 64) = BitVec.ofNat 64 (4 * (⟨10, by decide⟩ : Fin 12).val) by decide,
      cfetchAt cBase s.mem ⟨10, by decide⟩ hLoad]; exact cdec10
  rcases hw with ⟨_, hfetch10, hisret10, _⟩ | ⟨_, hfetch10, _, hw11⟩
  · rw [hPc, hf10] at hfetch10; cases hfetch10; simp [ci10, isReturn] at hisret10
  · rw [hPc, hf10] at hfetch10; cases hfetch10
    obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = prog.evalInst ci10 s := ⟨_, rfl⟩
    have hs1_mem : s1.mem = s.mem := by rw [hs1_def]; rfl
    have hs1_sp : s1.sp = s.sp := by rw [hs1_def]; rfl
    have hs1_pc : s1.pc = cBase + 44#64 := by
      rw [hs1_def]; dsimp only [ci10, Arm64.Program.evalInst, execInstWithSvc, execMoveWide]
      simp [State.advancePC, State.writeReg, State.writeReg64, hPc]; bv_omega
    rw [← hs1_def, depthAfter_flat 0 (by decide) (by decide)] at hw11
    have hf11 : prog.fetchMem s1.mem (cBase + 44#64) = some ci11 := by
      rw [hs1_mem, show (44#64 : BitVec 64) = BitVec.ofNat 64 (4 * (⟨11, by decide⟩ : Fin 12).val) by decide,
        cfetchAt cBase s.mem ⟨11, by decide⟩ hLoad]; exact cdec11
    rcases hw11 with ⟨_, hfetch11, _, _⟩ | ⟨_, hfetch11, hinner11, _⟩
    · rw [hs1_pc, hf11] at hfetch11; cases hfetch11
      refine ⟨hs1_mem, ?_, ?_, ?_, rfl⟩
      · intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl
        · exact ⟨rfl, rfl⟩
        · exact ⟨hs1_sp, rfl⟩
      · simp [Lantern.Proofs.ARM64.lantern_u256_lo.mkEvent, ci10, ci11, dataAccesses]
      · simp [Lantern.Proofs.ARM64.lantern_u256_lo.mkEvent, ci10, ci11, dataAccesses]
    · rw [hs1_pc, hf11] at hfetch11; cases hfetch11; exact absurd ⟨rfl, rfl⟩ hinner11

private theorem u256_cmp_prefix (cBase : BitVec 64) (x : U256Lo.Args)
    (k : Nat) (hfitA : Fits (x.a + k) 8) (hfitB : Fits (x.b + k) 8)
    (s fc : Arm64.State) (evs : List Event)
    (hLoad : (Arm64.Program.ofWords cBase Lantern.Models.ARM64.lantern_u256_lo.words0.toList).CodeLoaded s.mem)
    (hPc : s.pc = cBase + 4#64)
    (hX0 : s.readReg64 (.gpr 0#5) = addr x.a)
    (hX1 : s.readReg64 (.gpr 1#5) = addr x.b)
    (hX4 : s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 k)
    (hCanA : s.mem.canRead (addr (x.a + k)) 8 = true)
    (hCanB : s.mem.canRead (addr (x.b + k)) 8 = true)
    (hw : DWalk (Arm64.Program.ofWords cBase Lantern.Models.ARM64.lantern_u256_lo.words0.toList)
      Lantern.Proofs.ARM64.lantern_u256_lo.mkEvent 0 s fc evs) :
    ∃ s3 evs3,
      evs =
        { pc := s.pc, low := s.sp, accesses := [⟨false, addr (x.a + k), 8⟩], target := none } ::
        { pc := s.pc + 4#64, low := s.sp, accesses := [⟨false, addr (x.b + k), 8⟩], target := none } ::
        { pc := s.pc + 8#64, low := s.sp, accesses := [], target := none } :: evs3 ∧
      s3.mem = s.mem ∧ s3.sp = s.sp ∧ s3.pc = cBase + 16#64 ∧
      s3.readReg64 (.gpr 0#5) = addr x.a ∧
      s3.readReg64 (.gpr 1#5) = addr x.b ∧
      s3.readReg64 (.gpr 4#5) = BitVec.ofNat 64 k ∧
      s3.pstate.c = decide (u64At s.mem.read8 (x.b + k) ≤ u64At s.mem.read8 (x.a + k)) ∧
      s3.pstate.z = decide (u64At s.mem.read8 (x.a + k) = u64At s.mem.read8 (x.b + k)) ∧
      DWalk (Arm64.Program.ofWords cBase Lantern.Models.ARM64.lantern_u256_lo.words0.toList)
        Lantern.Proofs.ARM64.lantern_u256_lo.mkEvent 0 s3 fc evs3 := by
  let prog := Arm64.Program.ofWords cBase Lantern.Models.ARM64.lantern_u256_lo.words0.toList
  have ha_ea : s.readReg64 (.gpr 0#5) + s.readReg64 (.gpr 4#5) = addr (x.a + k) := by
    rw [hX0, hX4, addr_add_nat x.a _ (by unfold Fits at hfitA; omega)]
  have hf1 : prog.fetchMem s.mem (cBase + 4#64) = some ci1 := by
    rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 (4 * (⟨1, by decide⟩ : Fin 12).val) by decide,
      cfetchAt cBase s.mem ⟨1, by decide⟩ hLoad]; exact cdec1
  rcases hw with ⟨_, hfetch1, hisret1, _⟩ | ⟨_, hfetch1, _, hw2⟩
  · rw [hPc, hf1] at hfetch1; cases hfetch1; simp [ci1, isReturn] at hisret1
  · rw [hPc, hf1] at hfetch1; cases hfetch1
    obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = prog.evalInst ci1 s := ⟨_, rfl⟩
    have hcanA' : s.mem.canRead (s.readReg64 (.gpr 0#5) + s.readReg64 (.gpr 4#5)) 8 = true := by
      rw [ha_ea]; exact hCanA
    have hst1 := step_ldr_reg prog s 2#5 0#5 4#5 (by decide) (by decide) hcanA'
    dsimp only at hst1
    unfold ci1 at hs1_def
    rw [← hs1_def] at hst1
    have hs1_mem : s1.mem = s.mem := hst1.2.2.2.1
    have hs1_sp : s1.sp = s.sp := hst1.2.2.2.2.1
    have hs1_pc : s1.pc = cBase + 8#64 := by rw [hst1.1, hPc]; bv_omega
    have hs1_x0 : s1.readReg64 (.gpr 0#5) = addr x.a := (hst1.2.2.1 0#5 (by decide)).trans hX0
    have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr x.b := (hst1.2.2.1 1#5 (by decide)).trans hX1
    have hs1_x4 : s1.readReg64 (.gpr 4#5) = BitVec.ofNat 64 k := (hst1.2.2.1 4#5 (by decide)).trans hX4
    have hs1_x2_toNat : (s1.readReg64 (.gpr 2#5)).toNat = u64At s.mem.read8 (x.a + k) := by
      rw [hst1.2.1, ha_ea]
      exact read64_toNat_eq_u64At s.mem s.mem.read8 (fun _ => rfl) (x.a + k)
    have ha1_ev : Lantern.Proofs.ARM64.lantern_u256_lo.mkEvent ci1 s =
        { pc := s.pc, low := s.sp, accesses := [⟨false, addr (x.a + k), 8⟩], target := none } := by
      change ({ pc := s.pc, low := s.sp, accesses := dataAccesses ci1 s, target := none } : Event) = _
      unfold ci1; rw [hst1.2.2.2.2.2.2, ha_ea]
    unfold ci1 at hw2; rw [← hs1_def, depthAfter_flat 0 (by decide) (by decide)] at hw2
    have hb_ea : s1.readReg64 (.gpr 1#5) + s1.readReg64 (.gpr 4#5) = addr (x.b + k) := by
      rw [hs1_x1, hs1_x4, addr_add_nat x.b _ (by unfold Fits at hfitB; omega)]
    have hf2 : prog.fetchMem s1.mem (cBase + 8#64) = some ci2 := by
      rw [hs1_mem, show (8#64 : BitVec 64) = BitVec.ofNat 64 (4 * (⟨2, by decide⟩ : Fin 12).val) by decide,
        cfetchAt cBase s.mem ⟨2, by decide⟩ hLoad]; exact cdec2
    rcases hw2 with ⟨_, hfetch2, hisret2, _⟩ | ⟨_, hfetch2, _, hw3⟩
    · rw [hs1_pc, hf2] at hfetch2; cases hfetch2; simp [ci2, isReturn] at hisret2
    · rw [hs1_pc, hf2] at hfetch2; cases hfetch2
      obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = prog.evalInst ci2 s1 := ⟨_, rfl⟩
      have hcanB' : s1.mem.canRead (s1.readReg64 (.gpr 1#5) + s1.readReg64 (.gpr 4#5)) 8 = true := by
        rw [hs1_mem, hb_ea]; exact hCanB
      have hst2 := step_ldr_reg prog s1 3#5 1#5 4#5 (by decide) (by decide) hcanB'
      dsimp only at hst2
      unfold ci2 at hs2_def
      rw [← hs2_def] at hst2
      have hs2_mem : s2.mem = s.mem := hst2.2.2.2.1.trans hs1_mem
      have hs2_sp : s2.sp = s.sp := hst2.2.2.2.2.1.trans hs1_sp
      have hs2_pc : s2.pc = cBase + 12#64 := by rw [hst2.1, hs1_pc]; bv_omega
      have hs2_x0 : s2.readReg64 (.gpr 0#5) = addr x.a := (hst2.2.2.1 0#5 (by decide)).trans hs1_x0
      have hs2_x1 : s2.readReg64 (.gpr 1#5) = addr x.b := (hst2.2.2.1 1#5 (by decide)).trans hs1_x1
      have hs2_x4 : s2.readReg64 (.gpr 4#5) = BitVec.ofNat 64 k := (hst2.2.2.1 4#5 (by decide)).trans hs1_x4
      have hs2_x2_toNat : (s2.readReg64 (.gpr 2#5)).toNat = u64At s.mem.read8 (x.a + k) :=
        by rw [hst2.2.2.1 2#5 (by decide)]; exact hs1_x2_toNat
      have hs2_x3_toNat : (s2.readReg64 (.gpr 3#5)).toNat = u64At s.mem.read8 (x.b + k) := by
        rw [hst2.2.1, hs1_mem, hb_ea]
        exact read64_toNat_eq_u64At s.mem s.mem.read8 (fun _ => rfl) (x.b + k)
      have hs1_pc_s : s1.pc = s.pc + 4#64 := by rw [hs1_pc, hPc]; bv_omega
      have ha2_ev : Lantern.Proofs.ARM64.lantern_u256_lo.mkEvent ci2 s1 =
          { pc := s.pc + 4#64, low := s.sp, accesses := [⟨false, addr (x.b + k), 8⟩], target := none } := by
        change ({ pc := s1.pc, low := s1.sp, accesses := dataAccesses ci2 s1, target := none } : Event) = _
        unfold ci2; rw [hst2.2.2.2.2.2.2, hb_ea, hs1_pc_s, hs1_sp]
      unfold ci2 at hw3; rw [← hs2_def, depthAfter_flat 0 (by decide) (by decide)] at hw3
      have hf3 : prog.fetchMem s2.mem (cBase + 12#64) = some ci3 := by
        rw [hs2_mem, show (12#64 : BitVec 64) = BitVec.ofNat 64 (4 * (⟨3, by decide⟩ : Fin 12).val) by decide,
          cfetchAt cBase s.mem ⟨3, by decide⟩ hLoad]; exact cdec3
      rcases hw3 with ⟨_, hfetch3, hisret3, _⟩ | ⟨_, hfetch3, _, hw4⟩
      · rw [hs2_pc, hf3] at hfetch3; cases hfetch3; simp [ci3, isReturn] at hisret3
      · rw [hs2_pc, hf3] at hfetch3; cases hfetch3
        obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = prog.evalInst ci3 s2 := ⟨_, rfl⟩
        have hst3 := step_subs_xzr prog s2
        rw [← hs3_def] at hst3
        have hs3_pc : s3.pc = cBase + 16#64 := by rw [hst3.1, hs2_pc]; bv_omega
        have hs3_c : s3.pstate.c = decide (u64At s.mem.read8 (x.b + k) ≤ u64At s.mem.read8 (x.a + k)) := by
          rw [hst3.2.1, hs2_x2_toNat, hs2_x3_toNat]
        have hs3_z : s3.pstate.z = decide (u64At s.mem.read8 (x.a + k) = u64At s.mem.read8 (x.b + k)) := by
          rw [hst3.2.2.1, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
          constructor
          · intro h; have ht := congrArg BitVec.toNat h; rwa [hs2_x2_toNat, hs2_x3_toNat] at ht
          · intro h; apply BitVec.eq_of_toNat_eq; rwa [hs2_x2_toNat, hs2_x3_toNat]
        have ha3_ev : Lantern.Proofs.ARM64.lantern_u256_lo.mkEvent ci3 s2 =
            { pc := s.pc + 8#64, low := s.sp, accesses := [], target := none } := by
          simp [Lantern.Proofs.ARM64.lantern_u256_lo.mkEvent, ci3, dataAccesses, isCall, hs2_pc, hPc, hs2_sp]
          bv_omega
        rw [← hs3_def, depthAfter_flat 0 (by decide) (by decide)] at hw4
        refine ⟨s3, _, ?_, hst3.2.2.2.2.1.trans hs2_mem, hst3.2.2.2.2.2.1.trans hs2_sp, hs3_pc,
          (hst3.2.2.2.1 0#5).trans hs2_x0, (hst3.2.2.2.1 1#5).trans hs2_x1,
          (hst3.2.2.2.1 4#5).trans hs2_x4, hs3_c, hs3_z, hw4⟩
        rw [ha1_ev, ha2_ev, ha3_ev]

private theorem u256_loop_info (cBase : BitVec 64) (x : U256Lo.Args)
    (s0 : Arm64.State)
    (hFitA : Fits x.a 32) (hFitB : Fits x.b 32)
    (hCanA : ∀ off, off + 8 ≤ 32 → s0.mem.canRead (addr (x.a + off)) 8 = true)
    (hCanB : ∀ off, off + 8 ≤ 32 → s0.mem.canRead (addr (x.b + off)) 8 = true)
    (hLoad : (Arm64.Program.ofWords cBase Lantern.Models.ARM64.lantern_u256_lo.words0.toList).CodeLoaded s0.mem) :
    ∀ (n : Nat) (_hn : n ≤ 3) (s fc : Arm64.State) (evs : List Event),
      s.mem = s0.mem → s.sp = s0.sp → s.pc = cBase + 4#64 →
      s.readReg64 (.gpr 0#5) = addr x.a → s.readReg64 (.gpr 1#5) = addr x.b →
      s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (8 * n) →
      DWalk (Arm64.Program.ofWords cBase Lantern.Models.ARM64.lantern_u256_lo.words0.toList)
        Lantern.Proofs.ARM64.lantern_u256_lo.mkEvent 0 s fc evs →
      fc.mem = s0.mem ∧
      (∀ ev ∈ evs, ev.low = s0.sp ∧ ev.target = none) ∧
      (evs.flatMap Event.accesses).filter (fun da => da.write == true) = [] ∧
      ((evs.flatMap Event.accesses).filter (fun da => da.write == false)).flatMap DataAccess.addresses =
        limbsReadsFrom n s0.mem.read8 x ∧
      evs.length = limbsStepsFrom n s0.mem.read8 x := by
  intro n
  induction n with
  | zero =>
    intro hn s fc evs hmem hsp hpc hx0 hx1 hx4 hw
    let prog := Arm64.Program.ofWords cBase Lantern.Models.ARM64.lantern_u256_lo.words0.toList
    obtain ⟨s3, evs3, hevs, hs3_mem, hs3_sp, hs3_pc, _, _, hs3_x4, hs3_c, hs3_z, hw3⟩ :=
      u256_cmp_prefix cBase x 0 (by unfold Fits at hFitA ⊢; omega) (by unfold Fits at hFitB ⊢; omega)
        s fc _ (hmem.symm ▸ hLoad) hpc hx0 hx1 hx4 (hmem.symm ▸ hCanA 0 (by omega)) (hmem.symm ▸ hCanB 0 (by omega)) hw
    have ha3_eq : s3.mem.read8 = s0.mem.read8 := by rw [hs3_mem, hmem]
    have hlt_or : u64At s0.mem.read8 x.a < u64At s0.mem.read8 x.b ∨
        u64At s0.mem.read8 x.b < u64At s0.mem.read8 x.a ∨
        u64At s0.mem.read8 x.a = u64At s0.mem.read8 x.b := by omega
    have hf4 : prog.fetchMem s3.mem (cBase + 16#64) = some ci4 := by
      rw [hs3_mem, hmem, show (16#64 : BitVec 64) = BitVec.ofNat 64 (4 * (⟨4, by decide⟩ : Fin 12).val) by decide,
          cfetchAt cBase s0.mem ⟨4, by decide⟩ hLoad]; exact cdec4
    rcases hlt_or with hlt | hgt | heq
    · rcases hw3 with ⟨_, hfetch4, hisret4, _⟩ | ⟨_, hfetch4, _, hw4⟩
      · rw [hs3_pc, hf4] at hfetch4; cases hfetch4; simp [ci4, isReturn] at hisret4
      · rw [hs3_pc, hf4] at hfetch4; cases hfetch4
        obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = prog.evalInst ci4 s3 := ⟨_, rfl⟩
        have hst4 := step_bCond prog s3 .CC 24#64
        unfold ci4 at hs4_def
        rw [← hs4_def] at hst4
        have hcond4 : ConditionHolds .CC s3.pstate = true := by
          simp only [ConditionHolds, hs3_c, hmem, Nat.add_zero, Bool.not_eq_true']
          exact decide_eq_false (by omega)
        have hs4_pc : s4.pc = cBase + 40#64 := by
          rw [hst4.1]; simp only [hcond4, ↓reduceIte, hs3_pc]; bv_omega
        have hs4_mem : s4.mem = s0.mem := hst4.2.2.2.1.trans (hs3_mem.trans hmem)
        have hs4_sp : s4.sp = s0.sp := hst4.2.2.2.2.1.trans (hs3_sp.trans hsp)
        unfold ci4 at hw4; rw [← hs4_def, depthAfter_flat 0 (by decide) (by decide)] at hw4
        obtain ⟨hfc_mem, hevs4, hwr4, hrd4, hlen4⟩ := u256_ret1_info cBase s4 fc _ (hs4_mem.symm ▸ hLoad) hs4_pc hw4
        have hlt' : u64At s0.mem.read8 x.a < u64At s0.mem.read8 x.b := hlt
        refine ⟨hfc_mem.trans hs4_mem, ?_, ?_, ?_, ?_⟩
        · intro ev hev; rw [hevs] at hev
          simp only [List.mem_cons] at hev
          rcases hev with rfl | rfl | rfl | rfl | hev'
          · exact ⟨hsp, rfl⟩
          · exact ⟨hsp, rfl⟩
          · exact ⟨hsp, rfl⟩
          · exact ⟨hs3_sp.trans hsp, rfl⟩
          · have := hevs4 ev hev'; exact ⟨this.1.trans hs4_sp, this.2⟩
        · rw [hevs]; simpa [List.flatMap_cons, List.flatMap_append, Lantern.Proofs.ARM64.lantern_u256_lo.mkEvent, ci4, dataAccesses, dataAccesses, isCall] using hwr4
        · rw [hevs]; simpa [List.flatMap_cons, List.flatMap_append, Lantern.Proofs.ARM64.lantern_u256_lo.mkEvent, ci4, dataAccesses, acc8Addrs, limbsReadsFrom, dataAccesses, isCall, acc8Addrs, limbsReadsFrom] using hrd4
        · rw [hevs]; simp [hlen4, limbsStepsFrom, hlt']
    · rcases hw3 with ⟨_, hfetch4, hisret4, _⟩ | ⟨_, hfetch4, _, hw4⟩
      · rw [hs3_pc, hf4] at hfetch4; cases hfetch4; simp [ci4, isReturn] at hisret4
      · rw [hs3_pc, hf4] at hfetch4; cases hfetch4
        obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = prog.evalInst ci4 s3 := ⟨_, rfl⟩
        have hst4 := step_bCond prog s3 .CC 24#64
        unfold ci4 at hs4_def
        rw [← hs4_def] at hst4
        have hcond4 : ConditionHolds .CC s3.pstate = false := by
          simp only [ConditionHolds, hs3_c, hmem, Nat.add_zero, Bool.not_eq_false']
          exact decide_eq_true (by omega)
        have hs4_pc : s4.pc = cBase + 20#64 := by
          rw [hst4.1]; simp only [hcond4, Bool.false_eq_true, ↓reduceIte, hs3_pc]; bv_omega
        have hs4_mem : s4.mem = s0.mem := hst4.2.2.2.1.trans (hs3_mem.trans hmem)
        have hs4_sp : s4.sp = s0.sp := hst4.2.2.2.2.1.trans (hs3_sp.trans hsp)
        unfold ci4 at hw4; rw [← hs4_def, depthAfter_flat 0 (by decide) (by decide)] at hw4
        have hf5 : prog.fetchMem s4.mem (cBase + 20#64) = some ci5 := by
          rw [hs4_mem, show (20#64 : BitVec 64) = BitVec.ofNat 64 (4 * (⟨5, by decide⟩ : Fin 12).val) by decide,
          cfetchAt cBase s0.mem ⟨5, by decide⟩ hLoad]; exact cdec5
        rcases hw4 with ⟨_, hfetch5, hisret5, _⟩ | ⟨_, hfetch5, _, hw5⟩
        · rw [hs4_pc, hf5] at hfetch5; cases hfetch5; simp [ci5, isReturn] at hisret5
        · rw [hs4_pc, hf5] at hfetch5; cases hfetch5
          obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = prog.evalInst ci5 s4 := ⟨_, rfl⟩
          have hst5 := step_bCond prog s4 .HI 12#64
          unfold ci5 at hs5_def
          rw [← hs5_def] at hst5
          have hcond5 : ConditionHolds .HI s4.pstate = true := by
            simp only [ConditionHolds, hst4.2.1, hs3_c, hs3_z, hmem, Nat.add_zero, Bool.and_eq_true, Bool.not_eq_true']
            exact ⟨decide_eq_true (by omega), decide_eq_false (by omega)⟩
          have hs5_pc : s5.pc = cBase + 32#64 := by
            rw [hst5.1]; simp only [hcond5, ↓reduceIte, hs4_pc]; bv_omega
          have hs5_mem : s5.mem = s0.mem := hst5.2.2.2.1.trans hs4_mem
          have hs5_sp : s5.sp = s0.sp := hst5.2.2.2.2.1.trans hs4_sp
          unfold ci5 at hw5; rw [← hs5_def, depthAfter_flat 0 (by decide) (by decide)] at hw5
          obtain ⟨hfc_mem, hevs5, hwr5, hrd5, hlen5⟩ := u256_ret0_info cBase s5 fc _ (hs5_mem.symm ▸ hLoad) hs5_pc hw5
          have hltF : ¬(u64At s0.mem.read8 x.a < u64At s0.mem.read8 x.b) := by omega
          refine ⟨hfc_mem.trans hs5_mem, ?_, ?_, ?_, ?_⟩
          · intro ev hev; rw [hevs] at hev
            simp only [List.mem_cons] at hev
            rcases hev with rfl | rfl | rfl | rfl | rfl | hev'
            · exact ⟨hsp, rfl⟩
            · exact ⟨hsp, rfl⟩
            · exact ⟨hsp, rfl⟩
            · exact ⟨hs3_sp.trans hsp, rfl⟩
            · exact ⟨hs4_sp, rfl⟩
            · have := hevs5 ev hev'; exact ⟨this.1.trans hs5_sp, this.2⟩
          · rw [hevs]; simpa [List.flatMap_cons, List.flatMap_append, Lantern.Proofs.ARM64.lantern_u256_lo.mkEvent, ci4, ci5, dataAccesses, dataAccesses, isCall] using hwr5
          · rw [hevs]; simpa [List.flatMap_cons, List.flatMap_append, Lantern.Proofs.ARM64.lantern_u256_lo.mkEvent, ci4, ci5, dataAccesses, acc8Addrs, limbsReadsFrom, dataAccesses, isCall, acc8Addrs, limbsReadsFrom] using hrd5
          · rw [hevs]; simp [hlen5, limbsStepsFrom, hltF, hgt]
    · rcases hw3 with ⟨_, hfetch4, hisret4, _⟩ | ⟨_, hfetch4, _, hw4⟩
      · rw [hs3_pc, hf4] at hfetch4; cases hfetch4; simp [ci4, isReturn] at hisret4
      · rw [hs3_pc, hf4] at hfetch4; cases hfetch4
        obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = prog.evalInst ci4 s3 := ⟨_, rfl⟩
        have hst4 := step_bCond prog s3 .CC 24#64
        unfold ci4 at hs4_def
        rw [← hs4_def] at hst4
        have hcond4 : ConditionHolds .CC s3.pstate = false := by
          simp only [ConditionHolds, hs3_c, hmem, Nat.add_zero, Bool.not_eq_false']
          exact decide_eq_true (by omega)
        have hs4_pc : s4.pc = cBase + 20#64 := by
          rw [hst4.1]; simp only [hcond4, Bool.false_eq_true, ↓reduceIte, hs3_pc]; bv_omega
        have hs4_mem : s4.mem = s0.mem := hst4.2.2.2.1.trans (hs3_mem.trans hmem)
        have hs4_sp : s4.sp = s0.sp := hst4.2.2.2.2.1.trans (hs3_sp.trans hsp)
        have hs4_x4 : s4.readReg64 (.gpr 4#5) = BitVec.ofNat 64 0 := (hst4.2.2.1 4#5).trans hs3_x4
        unfold ci4 at hw4; rw [← hs4_def, depthAfter_flat 0 (by decide) (by decide)] at hw4
        have hf5 : prog.fetchMem s4.mem (cBase + 20#64) = some ci5 := by
          rw [hs4_mem, show (20#64 : BitVec 64) = BitVec.ofNat 64 (4 * (⟨5, by decide⟩ : Fin 12).val) by decide,
          cfetchAt cBase s0.mem ⟨5, by decide⟩ hLoad]; exact cdec5
        rcases hw4 with ⟨_, hfetch5, hisret5, _⟩ | ⟨_, hfetch5, _, hw5⟩
        · rw [hs4_pc, hf5] at hfetch5; cases hfetch5; simp [ci5, isReturn] at hisret5
        · rw [hs4_pc, hf5] at hfetch5; cases hfetch5
          obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = prog.evalInst ci5 s4 := ⟨_, rfl⟩
          have hst5 := step_bCond prog s4 .HI 12#64
          unfold ci5 at hs5_def
          rw [← hs5_def] at hst5
          have hcond5 : ConditionHolds .HI s4.pstate = false := by
            simp only [ConditionHolds, hst4.2.1, hs3_z, hmem, Nat.add_zero, heq, decide_true, Bool.not_true, Bool.and_false]
          have hs5_pc : s5.pc = cBase + 24#64 := by
            rw [hst5.1]; simp only [hcond5, Bool.false_eq_true, ↓reduceIte, hs4_pc]; bv_omega
          have hs5_mem : s5.mem = s0.mem := hst5.2.2.2.1.trans hs4_mem
          have hs5_sp : s5.sp = s0.sp := hst5.2.2.2.2.1.trans hs4_sp
          have hs5_x4 : s5.readReg64 (.gpr 4#5) = BitVec.ofNat 64 0 := (hst5.2.2.1 4#5).trans hs4_x4
          unfold ci5 at hw5; rw [← hs5_def, depthAfter_flat 0 (by decide) (by decide)] at hw5
          have hf6 : prog.fetchMem s5.mem (cBase + 24#64) = some ci6 := by
            rw [hs5_mem, show (24#64 : BitVec 64) = BitVec.ofNat 64 (4 * (⟨6, by decide⟩ : Fin 12).val) by decide,
          cfetchAt cBase s0.mem ⟨6, by decide⟩ hLoad]; exact cdec6
          rcases hw5 with ⟨_, hfetch6, hisret6, _⟩ | ⟨_, hfetch6, _, hw6⟩
          · rw [hs5_pc, hf6] at hfetch6; cases hfetch6; simp [ci6, isReturn] at hisret6
          · rw [hs5_pc, hf6] at hfetch6; cases hfetch6
            obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = prog.evalInst ci6 s5 := ⟨_, rfl⟩
            have hst6 := step_subs_x4 prog s5
            rw [← hs6_def] at hst6
            have hs6_pc : s6.pc = cBase + 28#64 := by rw [hst6.1, hs5_pc]; bv_omega
            have hs6_mem : s6.mem = s0.mem := hst6.2.2.2.2.1.trans hs5_mem
            have hs6_sp : s6.sp = s0.sp := hst6.2.2.2.2.2.1.trans hs5_sp
            have hs6_c : s6.pstate.c = false := by rw [hst6.2.2.1, hs5_x4]; decide
            rw [← hs6_def, depthAfter_flat 0 (by decide) (by decide)] at hw6
            have hf7 : prog.fetchMem s6.mem (cBase + 28#64) = some ci7 := by
              rw [hs6_mem, show (28#64 : BitVec 64) = BitVec.ofNat 64 (4 * (⟨7, by decide⟩ : Fin 12).val) by decide,
          cfetchAt cBase s0.mem ⟨7, by decide⟩ hLoad]; exact cdec7
            rcases hw6 with ⟨_, hfetch7, hisret7, _⟩ | ⟨_, hfetch7, _, hw7⟩
            · rw [hs6_pc, hf7] at hfetch7; cases hfetch7; simp [ci7, isReturn] at hisret7
            · rw [hs6_pc, hf7] at hfetch7; cases hfetch7
              obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = prog.evalInst ci7 s6 := ⟨_, rfl⟩
              have hst7 := step_bCond prog s6 .CS 0xffffffffffffffe8#64
              unfold ci7 at hs7_def
              rw [← hs7_def] at hst7
              have hcond7 : ConditionHolds .CS s6.pstate = false := by simp [ConditionHolds, hs6_c]
              have hs7_pc : s7.pc = cBase + 32#64 := by
                rw [hst7.1]; simp only [hcond7, Bool.false_eq_true, ↓reduceIte, hs6_pc]; bv_omega
              have hs7_mem : s7.mem = s0.mem := hst7.2.2.2.1.trans hs6_mem
              have hs7_sp : s7.sp = s0.sp := hst7.2.2.2.2.1.trans hs6_sp
              unfold ci7 at hw7; rw [← hs7_def, depthAfter_flat 0 (by decide) (by decide)] at hw7
              obtain ⟨hfc_mem, hevs7, hwr7, hrd7, hlen7⟩ := u256_ret0_info cBase s7 fc _ (hs7_mem.symm ▸ hLoad) hs7_pc hw7
              have hltF : ¬(u64At s0.mem.read8 x.a < u64At s0.mem.read8 x.b) := by omega
              have hgtF : ¬(u64At s0.mem.read8 x.b < u64At s0.mem.read8 x.a) := by omega
              refine ⟨hfc_mem.trans hs7_mem, ?_, ?_, ?_, ?_⟩
              · intro ev hev; rw [hevs] at hev
                simp only [List.mem_cons] at hev
                rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hev'
                · exact ⟨hsp, rfl⟩
                · exact ⟨hsp, rfl⟩
                · exact ⟨hsp, rfl⟩
                · exact ⟨hs3_sp.trans hsp, rfl⟩
                · exact ⟨hs4_sp, rfl⟩
                · exact ⟨hs5_sp, rfl⟩
                · exact ⟨hs6_sp, rfl⟩
                · have := hevs7 ev hev'; exact ⟨this.1.trans hs7_sp, this.2⟩
              · rw [hevs]; simpa [List.flatMap_cons, List.flatMap_append, Lantern.Proofs.ARM64.lantern_u256_lo.mkEvent, ci4, ci5, ci6, ci7, dataAccesses, dataAccesses, isCall] using hwr7
              · rw [hevs]; simpa [List.flatMap_cons, List.flatMap_append, Lantern.Proofs.ARM64.lantern_u256_lo.mkEvent, ci4, ci5, ci6, ci7, dataAccesses, acc8Addrs, limbsReadsFrom, dataAccesses, isCall, acc8Addrs, limbsReadsFrom] using hrd7
              · rw [hevs]; simp [hlen7, limbsStepsFrom, hltF, hgtF]
  | succ m' ih =>
    intro hn s fc evs hmem hsp hpc hx0 hx1 hx4 hw
    let prog := Arm64.Program.ofWords cBase Lantern.Models.ARM64.lantern_u256_lo.words0.toList
    obtain ⟨s3, evs3, hevs, hs3_mem, hs3_sp, hs3_pc, hs3_x0, hs3_x1, hs3_x4, hs3_c, hs3_z, hw3⟩ :=
      u256_cmp_prefix cBase x (8 * (m' + 1))
        (by unfold Fits at hFitA ⊢; omega) (by unfold Fits at hFitB ⊢; omega)
        s fc _ (hmem.symm ▸ hLoad) hpc hx0 hx1 hx4
        (hmem.symm ▸ hCanA (8 * (m' + 1)) (by omega)) (hmem.symm ▸ hCanB (8 * (m' + 1)) (by omega)) hw
    have ha3_eq : s3.mem.read8 = s0.mem.read8 := by rw [hs3_mem, hmem]
    have hlt_or : u64At s0.mem.read8 (x.a + 8 * (m' + 1)) < u64At s0.mem.read8 (x.b + 8 * (m' + 1)) ∨
        u64At s0.mem.read8 (x.b + 8 * (m' + 1)) < u64At s0.mem.read8 (x.a + 8 * (m' + 1)) ∨
        u64At s0.mem.read8 (x.a + 8 * (m' + 1)) = u64At s0.mem.read8 (x.b + 8 * (m' + 1)) := by omega
    have hf4 : prog.fetchMem s3.mem (cBase + 16#64) = some ci4 := by
      rw [hs3_mem, hmem, show (16#64 : BitVec 64) = BitVec.ofNat 64 (4 * (⟨4, by decide⟩ : Fin 12).val) by decide,
          cfetchAt cBase s0.mem ⟨4, by decide⟩ hLoad]; exact cdec4
    rcases hlt_or with hlt | hgt | heq
    · rcases hw3 with ⟨_, hfetch4, hisret4, _⟩ | ⟨_, hfetch4, _, hw4⟩
      · rw [hs3_pc, hf4] at hfetch4; cases hfetch4; simp [ci4, isReturn] at hisret4
      · rw [hs3_pc, hf4] at hfetch4; cases hfetch4
        obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = prog.evalInst ci4 s3 := ⟨_, rfl⟩
        have hst4 := step_bCond prog s3 .CC 24#64
        unfold ci4 at hs4_def
        rw [← hs4_def] at hst4
        have hcond4 : ConditionHolds .CC s3.pstate = true := by
          simp only [ConditionHolds, hs3_c, hmem, Bool.not_eq_true']
          exact decide_eq_false (by omega)
        have hs4_pc : s4.pc = cBase + 40#64 := by
          rw [hst4.1]; simp only [hcond4, ↓reduceIte, hs3_pc]; bv_omega
        have hs4_mem : s4.mem = s0.mem := hst4.2.2.2.1.trans (hs3_mem.trans hmem)
        have hs4_sp : s4.sp = s0.sp := hst4.2.2.2.2.1.trans (hs3_sp.trans hsp)
        unfold ci4 at hw4; rw [← hs4_def, depthAfter_flat 0 (by decide) (by decide)] at hw4
        obtain ⟨hfc_mem, hevs4, hwr4, hrd4, hlen4⟩ := u256_ret1_info cBase s4 fc _ (hs4_mem.symm ▸ hLoad) hs4_pc hw4
        have hne : u64At s0.mem.read8 (x.a + 8 * (m' + 1)) ≠ u64At s0.mem.read8 (x.b + 8 * (m' + 1)) := by omega
        refine ⟨hfc_mem.trans hs4_mem, ?_, ?_, ?_, ?_⟩
        · intro ev hev; rw [hevs] at hev
          simp only [List.mem_cons] at hev
          rcases hev with rfl | rfl | rfl | rfl | hev'
          · exact ⟨hsp, rfl⟩
          · exact ⟨hsp, rfl⟩
          · exact ⟨hsp, rfl⟩
          · exact ⟨hs3_sp.trans hsp, rfl⟩
          · have := hevs4 ev hev'; exact ⟨this.1.trans hs4_sp, this.2⟩
        · rw [hevs]; simpa [List.flatMap_cons, List.flatMap_append, Lantern.Proofs.ARM64.lantern_u256_lo.mkEvent, ci4, dataAccesses, dataAccesses, isCall] using hwr4
        · rw [hevs]; simpa [List.flatMap_cons, List.flatMap_append, Lantern.Proofs.ARM64.lantern_u256_lo.mkEvent, ci4, dataAccesses, acc8Addrs, limbsReadsFrom, hne, dataAccesses, isCall, acc8Addrs, limbsReadsFrom] using hrd4
        · rw [hevs]; simp [hlen4, limbsStepsFrom, hlt]
    · rcases hw3 with ⟨_, hfetch4, hisret4, _⟩ | ⟨_, hfetch4, _, hw4⟩
      · rw [hs3_pc, hf4] at hfetch4; cases hfetch4; simp [ci4, isReturn] at hisret4
      · rw [hs3_pc, hf4] at hfetch4; cases hfetch4
        obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = prog.evalInst ci4 s3 := ⟨_, rfl⟩
        have hst4 := step_bCond prog s3 .CC 24#64
        unfold ci4 at hs4_def
        rw [← hs4_def] at hst4
        have hcond4 : ConditionHolds .CC s3.pstate = false := by
          simp only [ConditionHolds, hs3_c, hmem, Bool.not_eq_false']
          exact decide_eq_true (by omega)
        have hs4_pc : s4.pc = cBase + 20#64 := by
          rw [hst4.1]; simp only [hcond4, Bool.false_eq_true, ↓reduceIte, hs3_pc]; bv_omega
        have hs4_mem : s4.mem = s0.mem := hst4.2.2.2.1.trans (hs3_mem.trans hmem)
        have hs4_sp : s4.sp = s0.sp := hst4.2.2.2.2.1.trans (hs3_sp.trans hsp)
        unfold ci4 at hw4; rw [← hs4_def, depthAfter_flat 0 (by decide) (by decide)] at hw4
        have hf5 : prog.fetchMem s4.mem (cBase + 20#64) = some ci5 := by
          rw [hs4_mem, show (20#64 : BitVec 64) = BitVec.ofNat 64 (4 * (⟨5, by decide⟩ : Fin 12).val) by decide,
          cfetchAt cBase s0.mem ⟨5, by decide⟩ hLoad]; exact cdec5
        rcases hw4 with ⟨_, hfetch5, hisret5, _⟩ | ⟨_, hfetch5, _, hw5⟩
        · rw [hs4_pc, hf5] at hfetch5; cases hfetch5; simp [ci5, isReturn] at hisret5
        · rw [hs4_pc, hf5] at hfetch5; cases hfetch5
          obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = prog.evalInst ci5 s4 := ⟨_, rfl⟩
          have hst5 := step_bCond prog s4 .HI 12#64
          unfold ci5 at hs5_def
          rw [← hs5_def] at hst5
          have hcond5 : ConditionHolds .HI s4.pstate = true := by
            simp only [ConditionHolds, hst4.2.1, hs3_c, hs3_z, hmem, Bool.and_eq_true, Bool.not_eq_true']
            exact ⟨decide_eq_true (by omega), decide_eq_false (by omega)⟩
          have hs5_pc : s5.pc = cBase + 32#64 := by
            rw [hst5.1]; simp only [hcond5, ↓reduceIte, hs4_pc]; bv_omega
          have hs5_mem : s5.mem = s0.mem := hst5.2.2.2.1.trans hs4_mem
          have hs5_sp : s5.sp = s0.sp := hst5.2.2.2.2.1.trans hs4_sp
          unfold ci5 at hw5; rw [← hs5_def, depthAfter_flat 0 (by decide) (by decide)] at hw5
          obtain ⟨hfc_mem, hevs5, hwr5, hrd5, hlen5⟩ := u256_ret0_info cBase s5 fc _ (hs5_mem.symm ▸ hLoad) hs5_pc hw5
          have hltF : ¬(u64At s0.mem.read8 (x.a + 8 * (m' + 1)) < u64At s0.mem.read8 (x.b + 8 * (m' + 1))) := by omega
          have hne : u64At s0.mem.read8 (x.a + 8 * (m' + 1)) ≠ u64At s0.mem.read8 (x.b + 8 * (m' + 1)) := by omega
          refine ⟨hfc_mem.trans hs5_mem, ?_, ?_, ?_, ?_⟩
          · intro ev hev; rw [hevs] at hev
            simp only [List.mem_cons] at hev
            rcases hev with rfl | rfl | rfl | rfl | rfl | hev'
            · exact ⟨hsp, rfl⟩
            · exact ⟨hsp, rfl⟩
            · exact ⟨hsp, rfl⟩
            · exact ⟨hs3_sp.trans hsp, rfl⟩
            · exact ⟨hs4_sp, rfl⟩
            · have := hevs5 ev hev'; exact ⟨this.1.trans hs5_sp, this.2⟩
          · rw [hevs]; simpa [List.flatMap_cons, List.flatMap_append, Lantern.Proofs.ARM64.lantern_u256_lo.mkEvent, ci4, ci5, dataAccesses, dataAccesses, isCall] using hwr5
          · rw [hevs]; simpa [List.flatMap_cons, List.flatMap_append, Lantern.Proofs.ARM64.lantern_u256_lo.mkEvent, ci4, ci5, dataAccesses, acc8Addrs, limbsReadsFrom, hne, dataAccesses, isCall, acc8Addrs, limbsReadsFrom] using hrd5
          · rw [hevs]; simp [hlen5, limbsStepsFrom, hltF, hgt]
    · rcases hw3 with ⟨_, hfetch4, hisret4, _⟩ | ⟨_, hfetch4, _, hw4⟩
      · rw [hs3_pc, hf4] at hfetch4; cases hfetch4; simp [ci4, isReturn] at hisret4
      · rw [hs3_pc, hf4] at hfetch4; cases hfetch4
        obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = prog.evalInst ci4 s3 := ⟨_, rfl⟩
        have hst4 := step_bCond prog s3 .CC 24#64
        unfold ci4 at hs4_def
        rw [← hs4_def] at hst4
        have hcond4 : ConditionHolds .CC s3.pstate = false := by
          simp only [ConditionHolds, hs3_c, hmem, Bool.not_eq_false']
          exact decide_eq_true (by omega)
        have hs4_pc : s4.pc = cBase + 20#64 := by
          rw [hst4.1]; simp only [hcond4, Bool.false_eq_true, ↓reduceIte, hs3_pc]; bv_omega
        have hs4_mem : s4.mem = s0.mem := hst4.2.2.2.1.trans (hs3_mem.trans hmem)
        have hs4_sp : s4.sp = s0.sp := hst4.2.2.2.2.1.trans (hs3_sp.trans hsp)
        have hs4_x0 : s4.readReg64 (.gpr 0#5) = addr x.a := (hst4.2.2.1 0#5).trans hs3_x0
        have hs4_x1 : s4.readReg64 (.gpr 1#5) = addr x.b := (hst4.2.2.1 1#5).trans hs3_x1
        have hs4_x4 : s4.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (8 * (m' + 1)) := (hst4.2.2.1 4#5).trans hs3_x4
        unfold ci4 at hw4; rw [← hs4_def, depthAfter_flat 0 (by decide) (by decide)] at hw4
        have hf5 : prog.fetchMem s4.mem (cBase + 20#64) = some ci5 := by
          rw [hs4_mem, show (20#64 : BitVec 64) = BitVec.ofNat 64 (4 * (⟨5, by decide⟩ : Fin 12).val) by decide,
          cfetchAt cBase s0.mem ⟨5, by decide⟩ hLoad]; exact cdec5
        rcases hw4 with ⟨_, hfetch5, hisret5, _⟩ | ⟨_, hfetch5, _, hw5⟩
        · rw [hs4_pc, hf5] at hfetch5; cases hfetch5; simp [ci5, isReturn] at hisret5
        · rw [hs4_pc, hf5] at hfetch5; cases hfetch5
          obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = prog.evalInst ci5 s4 := ⟨_, rfl⟩
          have hst5 := step_bCond prog s4 .HI 12#64
          unfold ci5 at hs5_def
          rw [← hs5_def] at hst5
          have hcond5 : ConditionHolds .HI s4.pstate = false := by
            simp only [ConditionHolds, hst4.2.1, hs3_z, hmem, heq, decide_true, Bool.not_true, Bool.and_false]
          have hs5_pc : s5.pc = cBase + 24#64 := by
            rw [hst5.1]; simp only [hcond5, Bool.false_eq_true, ↓reduceIte, hs4_pc]; bv_omega
          have hs5_mem : s5.mem = s0.mem := hst5.2.2.2.1.trans hs4_mem
          have hs5_sp : s5.sp = s0.sp := hst5.2.2.2.2.1.trans hs4_sp
          have hs5_x0 : s5.readReg64 (.gpr 0#5) = addr x.a := (hst5.2.2.1 0#5).trans hs4_x0
          have hs5_x1 : s5.readReg64 (.gpr 1#5) = addr x.b := (hst5.2.2.1 1#5).trans hs4_x1
          have hs5_x4 : s5.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (8 * (m' + 1)) := (hst5.2.2.1 4#5).trans hs4_x4
          unfold ci5 at hw5; rw [← hs5_def, depthAfter_flat 0 (by decide) (by decide)] at hw5
          have hf6 : prog.fetchMem s5.mem (cBase + 24#64) = some ci6 := by
            rw [hs5_mem, show (24#64 : BitVec 64) = BitVec.ofNat 64 (4 * (⟨6, by decide⟩ : Fin 12).val) by decide,
          cfetchAt cBase s0.mem ⟨6, by decide⟩ hLoad]; exact cdec6
          rcases hw5 with ⟨_, hfetch6, hisret6, _⟩ | ⟨_, hfetch6, _, hw6⟩
          · rw [hs5_pc, hf6] at hfetch6; cases hfetch6; simp [ci6, isReturn] at hisret6
          · rw [hs5_pc, hf6] at hfetch6; cases hfetch6
            obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = prog.evalInst ci6 s5 := ⟨_, rfl⟩
            have hst6 := step_subs_x4 prog s5
            rw [← hs6_def] at hst6
            have hs6_pc : s6.pc = cBase + 28#64 := by rw [hst6.1, hs5_pc]; bv_omega
            have hs6_mem : s6.mem = s0.mem := hst6.2.2.2.2.1.trans hs5_mem
            have hs6_sp : s6.sp = s0.sp := hst6.2.2.2.2.2.1.trans hs5_sp
            have hs6_x0 : s6.readReg64 (.gpr 0#5) = addr x.a := (hst6.2.2.2.1 0#5 (by decide)).trans hs5_x0
            have hs6_x1 : s6.readReg64 (.gpr 1#5) = addr x.b := (hst6.2.2.2.1 1#5 (by decide)).trans hs5_x1
            have hs6_x4 : s6.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (8 * m') := by
              rw [hst6.2.1, hs5_x4]
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : 8 * (m' + 1) < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : 8 < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : 8 * m' < 2 ^ 64)]
              omega
            have hs6_c : s6.pstate.c = true := by
              rw [hst6.2.2.1, hs5_x4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * (m' + 1) < 2 ^ 64)]
              exact decide_eq_true (by omega)
            rw [← hs6_def, depthAfter_flat 0 (by decide) (by decide)] at hw6
            have hf7 : prog.fetchMem s6.mem (cBase + 28#64) = some ci7 := by
              rw [hs6_mem, show (28#64 : BitVec 64) = BitVec.ofNat 64 (4 * (⟨7, by decide⟩ : Fin 12).val) by decide,
          cfetchAt cBase s0.mem ⟨7, by decide⟩ hLoad]; exact cdec7
            rcases hw6 with ⟨_, hfetch7, hisret7, _⟩ | ⟨_, hfetch7, _, hw7⟩
            · rw [hs6_pc, hf7] at hfetch7; cases hfetch7; simp [ci7, isReturn] at hisret7
            · rw [hs6_pc, hf7] at hfetch7; cases hfetch7
              obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = prog.evalInst ci7 s6 := ⟨_, rfl⟩
              have hst7 := step_bCond prog s6 .CS 0xffffffffffffffe8#64
              unfold ci7 at hs7_def
              rw [← hs7_def] at hst7
              have hcond7 : ConditionHolds .CS s6.pstate = true := by simp [ConditionHolds, hs6_c]
              have hs7_pc : s7.pc = cBase + 4#64 := by
                rw [hst7.1]; simp only [hcond7, ↓reduceIte, hs6_pc]; bv_omega
              have hs7_mem : s7.mem = s0.mem := hst7.2.2.2.1.trans hs6_mem
              have hs7_sp : s7.sp = s0.sp := hst7.2.2.2.2.1.trans hs6_sp
              have hs7_x0 : s7.readReg64 (.gpr 0#5) = addr x.a := (hst7.2.2.1 0#5).trans hs6_x0
              have hs7_x1 : s7.readReg64 (.gpr 1#5) = addr x.b := (hst7.2.2.1 1#5).trans hs6_x1
              have hs7_x4 : s7.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (8 * m') := (hst7.2.2.1 4#5).trans hs6_x4
              unfold ci7 at hw7; rw [← hs7_def, depthAfter_flat 0 (by decide) (by decide)] at hw7
              obtain ⟨hfc_mem, hevs7, hwr7, hrd7, hlen7⟩ :=
                ih (by omega) s7 fc _ hs7_mem hs7_sp hs7_pc hs7_x0 hs7_x1 hs7_x4 hw7
              have hltF : ¬(u64At s0.mem.read8 (x.a + 8 * (m' + 1)) < u64At s0.mem.read8 (x.b + 8 * (m' + 1))) := by omega
              have hgtF : ¬(u64At s0.mem.read8 (x.b + 8 * (m' + 1)) < u64At s0.mem.read8 (x.a + 8 * (m' + 1))) := by omega
              refine ⟨hfc_mem, ?_, ?_, ?_, ?_⟩
              · intro ev hev; rw [hevs] at hev
                simp only [List.mem_cons] at hev
                rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hev'
                · exact ⟨hsp, rfl⟩
                · exact ⟨hsp, rfl⟩
                · exact ⟨hsp, rfl⟩
                · exact ⟨hs3_sp.trans hsp, rfl⟩
                · exact ⟨hs4_sp, rfl⟩
                · exact ⟨hs5_sp, rfl⟩
                · exact ⟨hs6_sp, rfl⟩
                · exact hevs7 ev hev'
              · rw [hevs]; simpa [List.flatMap_cons, List.flatMap_append, Lantern.Proofs.ARM64.lantern_u256_lo.mkEvent, ci4, ci5, ci6, ci7, dataAccesses, dataAccesses, isCall] using hwr7
              · rw [hevs]; simpa [List.flatMap_cons, List.flatMap_append, Lantern.Proofs.ARM64.lantern_u256_lo.mkEvent, ci4, ci5, ci6, ci7, dataAccesses, acc8Addrs, limbsReadsFrom, heq, dataAccesses, isCall, acc8Addrs, limbsReadsFrom] using hrd7
              · rw [hevs]; simp [hlen7, limbsStepsFrom, hltF, hgtF]; omega

private theorem u256_trace_info (cBase : BitVec 64) (x : U256Lo.Args)
    (s0 fc : Arm64.State) (evs : List Event)
    (hFitA : Fits x.a 32) (hFitB : Fits x.b 32)
    (hPc : s0.pc = cBase)
    (hX0 : s0.readReg64 (.gpr 0#5) = addr x.a)
    (hX1 : s0.readReg64 (.gpr 1#5) = addr x.b)
    (hCanA : ∀ off, off + 8 ≤ 32 → s0.mem.canRead (addr (x.a + off)) 8 = true)
    (hCanB : ∀ off, off + 8 ≤ 32 → s0.mem.canRead (addr (x.b + off)) 8 = true)
    (hLoad : (Arm64.Program.ofWords cBase Lantern.Models.ARM64.lantern_u256_lo.words0.toList).CodeLoaded s0.mem)
    (hw : DWalk (Arm64.Program.ofWords cBase Lantern.Models.ARM64.lantern_u256_lo.words0.toList)
      Lantern.Proofs.ARM64.lantern_u256_lo.mkEvent 0 s0 fc evs) :
    fc.mem = s0.mem ∧
    (∀ ev ∈ evs, ev.low = s0.sp ∧ ev.target = none) ∧
    (evs.flatMap Event.accesses).filter (fun da => da.write == true) = [] ∧
    ((evs.flatMap Event.accesses).filter (fun da => da.write == false)).flatMap DataAccess.addresses =
      limbsReadsFrom 3 s0.mem.read8 x ∧
    evs.length = 1 + limbsStepsFrom 3 s0.mem.read8 x := by
  let prog := Arm64.Program.ofWords cBase Lantern.Models.ARM64.lantern_u256_lo.words0.toList
  have hf0 : prog.fetchMem s0.mem cBase = some ci0 := by
    rw [show cBase = cBase + BitVec.ofNat 64 (4 * (⟨0, by decide⟩ : Fin 12).val) by simp,
      cfetchAt cBase s0.mem ⟨0, by decide⟩ hLoad]; exact cdec0
  rcases hw with ⟨_, hfetch0, hisret0, _⟩ | ⟨_, hfetch0, _, hw1⟩
  · rw [hPc, hf0] at hfetch0; cases hfetch0; simp [ci0, isReturn] at hisret0
  · rw [hPc, hf0] at hfetch0; cases hfetch0
    obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = prog.evalInst ci0 s0 := ⟨_, rfl⟩
    have hs1_eq : s1 = (s0.writeReg64 (.gpr 4#5) 24#64).advancePC := by
      rw [hs1_def]; rfl
    have hs1_mem : s1.mem = s0.mem := by rw [hs1_eq]; rfl
    have hs1_sp : s1.sp = s0.sp := by rw [hs1_eq]; rfl
    have hs1_pc : s1.pc = cBase + 4#64 := by rw [hs1_eq]; simp [State.advancePC, State.writeReg64, hPc]
    have hs1_x0 : s1.readReg64 (.gpr 0#5) = addr x.a := by
      rw [hs1_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 4#5 0#5 _ (by decide), hX0]
    have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr x.b := by
      rw [hs1_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 4#5 1#5 _ (by decide), hX1]
    have hs1_x4 : s1.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (8 * 3) := by
      rw [hs1_eq, readReg64_advancePC, writeReg64_readReg64_same _ 4#5 (by decide)]
    rw [← hs1_def, depthAfter_flat 0 (by decide) (by decide)] at hw1
    obtain ⟨hfc_mem, hevs1, hwr1, hrd1, hlen1⟩ :=
      u256_loop_info cBase x s0 hFitA hFitB hCanA hCanB hLoad 3 (by decide) s1 fc _ hs1_mem hs1_sp hs1_pc hs1_x0 hs1_x1 hs1_x4 hw1
    refine ⟨hfc_mem, ?_, ?_, ?_, ?_⟩
    · intro ev hev; simp only [List.mem_cons] at hev
      rcases hev with rfl | hev'
      · exact ⟨rfl, rfl⟩
      · exact hevs1 ev hev'
    · simpa [List.flatMap_cons, Lantern.Proofs.ARM64.lantern_u256_lo.mkEvent, ci0, dataAccesses, isCall] using hwr1
    · simpa [List.flatMap_cons, Lantern.Proofs.ARM64.lantern_u256_lo.mkEvent, ci0, dataAccesses, isCall] using hrd1
    · simp [hlen1, Nat.add_comm]

private theorem step_ldr_sp (prog : Arm64.Program) (s : Arm64.State)
    (rt : BitVec 5) (_hrt : rt ≠ 31#5) (off : BitVec 64)
    (hspA : s.spAligned = true)
    (hcr : s.mem.canRead (s.sp + off) 8 = true) :
    let i : Arm64.Instr := .ldr .W64 .X64 false (.gpr rt) (.Offset .sp off)
    let s' := prog.evalInst i s
    s' = (s.writeReg64 (.gpr rt) (s.mem.read64 (s.sp + off))).advancePC := by
  dsimp only [Arm64.Program.evalInst, execInstWithSvc, execLdr]
  have hspA' : checkAddrSPAligned s (.Offset .sp off) = true := by
    unfold checkAddrSPAligned AddrMode.baseReg; exact hspA
  have hea : evalAddrMode s (.Offset .sp off) = (s.sp + off, none) := by
    simp [evalAddrMode, State.readReg64]
  simp [hspA', hea, MemWidth.bytes, hcr, Arm64.Memory.readSized, State.writeReg, State.writeReg64]

private theorem step_str_sp (prog : Arm64.Program) (s : Arm64.State)
    (rt : BitVec 5) (off : BitVec 64)
    (hspA : s.spAligned = true)
    (hcw : s.mem.canWrite (s.sp + off) 8 = true) :
    let i : Arm64.Instr := .str .X64 (.gpr rt) (.Offset .sp off)
    let s' := prog.evalInst i s
    s' = (s.setMem (s.mem.write64 (s.sp + off) (s.readReg64 (.gpr rt)))).advancePC := by
  dsimp only [Arm64.Program.evalInst, execInstWithSvc, execStr]
  have hspA' : checkAddrSPAligned s (.Offset .sp off) = true := by
    unfold checkAddrSPAligned AddrMode.baseReg; exact hspA
  have hea : evalAddrMode s (.Offset .sp off) = (s.sp + off, none) := by
    simp [evalAddrMode, State.readReg64]
  simp [hspA', hea, MemWidth.bytes, hcw, Arm64.Memory.writeSized, State.readReg64]

private theorem step_str_reg0 (prog : Arm64.Program) (s : Arm64.State)
    (rt rn : BitVec 5) (_hrn : rn ≠ 31#5)
    (hcw : s.mem.canWrite (s.readReg64 (.gpr rn)) 8 = true) :
    let i : Arm64.Instr := .str .X64 (.gpr rt) (.Offset (.gpr rn) 0#64)
    let s' := prog.evalInst i s
    s' = (s.setMem (s.mem.write64 (s.readReg64 (.gpr rn)) (s.readReg64 (.gpr rt)))).advancePC := by
  dsimp only [Arm64.Program.evalInst, execInstWithSvc, execStr]
  have hspA' : checkAddrSPAligned s (.Offset (.gpr rn) 0#64) = true := rfl
  have hea : evalAddrMode s (.Offset (.gpr rn) 0#64) = (s.readReg64 (.gpr rn), none) := by
    simp [evalAddrMode, State.readReg64]
  simp [hspA', hea, MemWidth.bytes, hcw, Arm64.Memory.writeSized, State.setMem]

private theorem step_add_imm (prog : Arm64.Program) (s : Arm64.State)
    (rd rn : BitVec 5) (imm12 : BitVec 12) :
    let i : Arm64.Instr := .addSubImm .W64 .ADD (.gpr rd) (.gpr rn) imm12 false
    let s' := prog.evalInst i s
    s' = (s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) + imm12.zeroExtend 64)).advancePC := by
  dsimp only [Arm64.Program.evalInst, execInstWithSvc, execAddSubImm]
  simp [evalAddSub, State.readReg, State.readReg64, addWithCarry64_false_res,
    BitVec.zeroExtend, State.writeReg, State.writeReg64]

private theorem step_eor_imm1 (prog : Arm64.Program) (s : Arm64.State) :
    let i : Arm64.Instr := .logicalImm .W64 .EOR (.gpr 9#5) (.gpr 0#5) 1#64
    let s' := prog.evalInst i s
    s' = (s.writeReg64 (.gpr 9#5) (s.readReg64 (.gpr 0#5) ^^^ 1#64)).advancePC := by
  dsimp only [Arm64.Program.evalInst, execInstWithSvc, execLogicalImm]
  simp [evalLogical, State.readReg, State.readReg64, State.writeReg, State.writeReg64]

private theorem step_and_reg (prog : Arm64.Program) (s : Arm64.State) :
    let i : Arm64.Instr := .logicalShift .W64 .AND (.gpr 9#5) (.gpr 9#5) (.gpr 0#5) .LSL 0
    let s' := prog.evalInst i s
    s' = (s.writeReg64 (.gpr 9#5) (s.readReg64 (.gpr 9#5) &&& s.readReg64 (.gpr 0#5))).advancePC := by
  dsimp only [Arm64.Program.evalInst, execInstWithSvc, execLogicalShift]
  simp [shiftVal, shift64, evalLogical,
    State.readReg, State.readReg64, State.writeReg, State.writeReg64]

private theorem callReach_eq (pc target : BitVec 64) (h : CallReach pc target) :
    pc + ((callImm pc target).signExtend 64 <<< 2) = target := by
  rw [h]; bv_omega

private theorem bv64_add_neg64_add8 (sp : BitVec 64) :
    sp + (-64#64) = sp - 64#64 ∧ (sp + (-64#64)) + 8#64 = sp - 56#64 :=
  ⟨by bv_omega, by bv_omega⟩

private theorem readReg64_setMem (s : Arm64.State) (m : Arm64.Memory) (r : Reg) :
    (s.setMem m).readReg64 r = s.readReg64 r := rfl

private theorem writeReg64_sp_readReg64_gpr (s : Arm64.State) (v : BitVec 64) (r : BitVec 5) :
    (s.writeReg64 .sp v).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  simp [State.writeReg64, State.readReg64]

private theorem dwalk_flat_step_eq {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s s' t : Arm64.State} {i : Arm64.Instr} {evs : List Event}
    (hdef : s' = prog.evalInst i s)
    (hrun : s.status = .Running) (hfetch : prog.fetchMem s.mem s.pc = some i)
    (hret : isReturn i = false) (hcall : isCall i = false)
    (hrest : DWalk prog mkEv 0 s' t evs) :
    DWalk prog mkEv 0 s t (mkEv i s :: evs) :=
  dwalk_flat_step hrun hfetch hret hcall (hdef ▸ hrest)

/-! ## Main Equivalence Proof -/

set_option maxHeartbeats 800000 in
private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ f evs, DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) ∧
      Returned e f ∧
      dataBytes e false evs =
        (limbsReadsFrom 3 m (blockU256Args a) ++ limbsReadsFrom 3 m (parentU256Args a)).filter
          (nonStackImageFilter e) ∧
      dataBytes e true evs =
        ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j)).filter
          (nonStackImageFilter e) ∧
      calls e evs = ["lantern_u256_lo", "lantern_u256_lo"] ∧
      evs.length = 23 + limbsStepsFrom 3 m (blockU256Args a) + limbsStepsFrom 3 m (parentU256Args a) := by
  rcases hfix with ⟨hText, hEntry, hMkEv, c1Base, hProg, hReach1, hReach2, hC1Name, hC1Load0, hC1Apart⟩
  let hfetchAt := caller_fetchAt hProg
  have hsp64 : 64 ≤ e.state.sp.toNat := by
    have h := hadm.stackRoom; dsimp only [spec] at h; exact h
  have hstackIn : ∀ j < 64, stack e (e.state.sp - 64#64 + BitVec.ofNat 64 j) := by
    intro j hj; unfold stack
    have hbd : e.stackBytes = 64 := hadm.stackBytes
    rw [hbd]
    rw [bv64_sub64_add_off_toNat e.state.sp hsp64 j hj]; omega
  let s0 := e.state
  have hsp0_aligned : s0.spAligned = true := by
    unfold Arm64.State.spAligned
    rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 15 from rfl,
      Nat.and_two_pow_sub_one_eq_mod _ 4, hadm.spAligned]; rfl
  have hsp64_aligned : ((s0.sp - 64#64) &&& 15#64 == 0#64) = true := by
    rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 15 from rfl,
      Nat.and_two_pow_sub_one_eq_mod _ 4, bv64_sub64_toNat s0.sp hsp64]
    have hm16 := hadm.spAligned
    change s0.sp.toNat % 16 = 0 at hm16
    have hq : s0.sp.toNat = 16 * (s0.sp.toNat / 16) := by omega
    change (s0.sp.toNat - 64) % 16 = 0
    omega
  have hpc0 : s0.pc = e.base := by simpa [hEntry] using hadm.pc
  have hx0_0 : s0.readReg64 (.gpr 0#5) = addr a.block := by simpa [argsList, argReg] using hadm.argRegs 0 (by simp [argsList])
  have hx1_0 : s0.readReg64 (.gpr 1#5) = addr a.parent := by simpa [argsList, argReg] using hadm.argRegs 1 (by simp [argsList])
  have hx2_0 : s0.readReg64 (.gpr 2#5) = addr a.config := by simpa [argsList, argReg] using hadm.argRegs 2 (by simp [argsList])
  have hx3_0 : s0.readReg64 (.gpr 3#5) = addr a.out := by simpa [argsList, argReg] using hadm.argRegs 3 (by simp [argsList])
  have hStackFilter : ∀ (off n : Nat), off + n ≤ 64 →
      ((List.range n).map (fun j => (s0.sp - 64#64 + BitVec.ofNat 64 off) + BitVec.ofNat 64 j)).filter
        (nonStackImageFilter e) = [] := by
    intro off n hn
    rw [List.filter_eq_nil_iff]
    intro p hp
    simp only [List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hd : decide (stack e (s0.sp - 64#64 + BitVec.ofNat 64 (off + j))) = true :=
      decide_eq_true (hstackIn (off + j) (by omega))
    simp [nonStackImageFilter, hd]
  have hPermS0 : ∀ off, off + 8 ≤ 64 →
      s0.mem.canRead (s0.sp - 64#64 + BitVec.ofNat 64 off) 8 = true ∧
      s0.mem.canWrite (s0.sp - 64#64 + BitVec.ofNat 64 off) 8 = true := by
    intro off hoff
    refine ⟨canRead8_of_canRead1 s0.mem _ fun j hj => ?_, canWrite8_of_canWrite1 s0.mem _ fun j hj => ?_⟩
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (hadm.stackPerm _ (hstackIn (off + j) (by omega))).1
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (hadm.stackPerm _ (hstackIn (off + j) (by omega))).2
  -- Step 0: i0 (stp x29, x30, [sp, #-64]!) at +0
  have hf0 : e.prog.fetchMem s0.mem s0.pc = some i0 := by
    rw [hpc0, show (e.base : BitVec 64) = e.base + BitVec.ofNat 64 (4 * 0) by simp]
    simpa [linkedWords, dec0] using hfetchAt ⟨0, by decide⟩ s0.mem hadm.loaded
  have hcw0_a : s0.mem.canWrite (s0.sp - 64#64) 8 = true := by
    simpa using (hPermS0 0 (by omega)).2
  have hcw0_b : s0.mem.canWrite (s0.sp - 56#64) 8 = true := by
    have ha := bv64_sub64_add_off s0.sp 8 56 rfl
    rw [← ha]; exact (hPermS0 8 (by omega)).2
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = e.prog.evalInst i0 s0 := ⟨_, rfl⟩
  have hsub64_8 : s0.sp - 64#64 + 8#64 = s0.sp - 56#64 := bv64_sub64_add_off s0.sp 8 56 rfl
  have hs1_eq : s1 = (((s0.setMem ((s0.mem.write64 (s0.sp - 64#64) (s0.readReg64 (.gpr 29#5))).write64
      (s0.sp - 56#64) (s0.readReg64 (.gpr 30#5)))).writeReg64 .sp (s0.sp - 64#64)).advancePC) := by
    rw [hs1_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i0, execStp]
    have hspA : checkAddrSPAligned s0 (.PreIndex .sp (-64#64)) = true := by
      unfold checkAddrSPAligned AddrMode.baseReg; exact hsp0_aligned
    have hea : evalAddrMode s0 (.PreIndex .sp (-64#64)) = (s0.sp - 64#64, some (.sp, s0.sp - 64#64)) := by
      simp [evalAddrMode, State.readReg64]; bv_omega
    simp only [hspA, hea, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, MemWidth.bytes, hsub64_8, hcw0_a, hcw0_b, Arm64.Memory.writeSized]
    rfl
  have hs1_run : s1.status = .Running := by rw [hs1_eq]; exact hadm.running
  have hs1_pc : s1.pc = e.base + 4#64 := by
    have hst : s1.pc = s0.pc + 4#64 := by rw [hs1_eq]; rfl
    rw [hst, hpc0]
  have hs1_sp : s1.sp = s0.sp - 64#64 := by rw [hs1_eq]; rfl
  have hs1_mem_eq : s1.mem = (s0.mem.write64 (s0.sp - 64#64) (s0.readReg64 (.gpr 29#5))).write64
      (s0.sp - 56#64) (s0.readReg64 (.gpr 30#5)) := by rw [hs1_eq]; rfl
  have hs1_perm : ∀ p, s1.mem.perm p = s0.mem.perm p := fun p => by
    rw [hs1_mem_eq, perm_write64, perm_write64]
  have hs1_lazy : ∀ p, s0.mem.isLazyFree p = false → s1.mem.isLazyFree p = false := fun p hp => by
    rw [hs1_mem_eq]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hp)
  have hs1_mem_out : ∀ p, ¬stack e p → s1.mem.read8 p = s0.mem.read8 p := by
    intro p hp; rw [hs1_mem_eq]
    rw [read8_write64_ne_of_forall _ _ _ _ (fun j hj heq => hp (by
      rw [heq, bv64_sub_add_j s0.sp 64 56 8 j rfl]; exact hstackIn (8 + j) (by omega)))]
    exact read8_write64_ne_of_forall _ _ _ _ (fun j hj heq => hp (by
      rw [heq]; exact hstackIn j (by omega)))
  -- Step 1: i1 (mov x29, sp) at +4
  have hs1_load : e.prog.CodeLoaded s1.mem := by
    refine codeLoaded_of_mem_eq hadm.loaded (fun i hi => ?_) hs1_perm hs1_lazy
    apply hs1_mem_out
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
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [hs1_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 (4 * 1) by decide]
    simpa [linkedWords, dec1] using hfetchAt ⟨1, by decide⟩ s1.mem hs1_load
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  have hs2_eq : s2 = (s1.writeReg64 (.gpr 29#5) s1.sp).advancePC := by
    rw [hs2_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i1, execAddSubImm]
    simp [evalAddSub, State.readReg, State.readReg64, addWithCarry64_false_res, State.writeReg, State.writeReg64]
  have hs2_run : s2.status = .Running := by rw [hs2_eq]; exact hs1_run
  have hs2_pc : s2.pc = e.base + 8#64 := by
    have hst : s2.pc = s1.pc + 4#64 := by rw [hs2_eq]; rfl
    rw [hst, hs1_pc, bv64_add_add e.base 4#64 4#64 8#64 rfl]
  have hs2_sp : s2.sp = s0.sp - 64#64 := by rw [hs2_eq]; exact hs1_sp
  have hs2_mem : s2.mem = s1.mem := by rw [hs2_eq]; rfl
  -- Step 2: i2 (stp x0, x1, [sp, #16]) at +8
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    rw [hs2_pc, hs2_mem, show (8#64 : BitVec 64) = BitVec.ofNat 64 (4 * 2) by decide]
    simpa [linkedWords, dec2] using hfetchAt ⟨2, by decide⟩ s1.mem hs1_load
  have hcw2_a : s2.mem.canWrite (s0.sp - 48#64) 8 = true := by
    rw [hs2_mem, canWrite_of_perm_eq hs1_perm, ← bv64_sub64_add_off s0.sp 16 48 rfl]
    exact (hPermS0 16 (by omega)).2
  have hcw2_b : s2.mem.canWrite (s0.sp - 40#64) 8 = true := by
    rw [hs2_mem, canWrite_of_perm_eq hs1_perm, ← bv64_sub64_add_off s0.sp 24 40 rfl]
    exact (hPermS0 24 (by omega)).2
  have hsub48_8 : s0.sp - 48#64 + 8#64 = s0.sp - 40#64 := by bv_omega
  have hsub64_16 : s0.sp - 64#64 + 16#64 = s0.sp - 48#64 := bv64_sub64_add_off s0.sp 16 48 rfl
  have hs2_x0 : s2.readReg64 (.gpr 0#5) = addr a.block := by
    rw [hs2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 29#5 0#5 _ (by decide),
      hs1_eq, readReg64_advancePC]
    simpa [State.setMem, State.writeReg64, State.readReg64] using hx0_0
  have hs2_x1 : s2.readReg64 (.gpr 1#5) = addr a.parent := by
    rw [hs2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 29#5 1#5 _ (by decide),
      hs1_eq, readReg64_advancePC]
    simpa [State.setMem, State.writeReg64, State.readReg64] using hx1_0
  have hs2_x2 : s2.readReg64 (.gpr 2#5) = addr a.config := by
    rw [hs2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 29#5 2#5 _ (by decide),
      hs1_eq, readReg64_advancePC]
    simpa [State.setMem, State.writeReg64, State.readReg64] using hx2_0
  have hs2_x3 : s2.readReg64 (.gpr 3#5) = addr a.out := by
    rw [hs2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 29#5 3#5 _ (by decide),
      hs1_eq, readReg64_advancePC]
    simpa [State.setMem, State.writeReg64, State.readReg64] using hx3_0
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
  have hs3_eq : s3 = (s2.setMem ((s2.mem.write64 (s0.sp - 48#64) (addr a.block)).write64
      (s0.sp - 40#64) (addr a.parent))).advancePC := by
    rw [hs3_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i2, execStp]
    have hspA : checkAddrSPAligned s2 (.Offset .sp 16#64) = true := by
      unfold checkAddrSPAligned AddrMode.baseReg; change s2.spAligned = true
      unfold Arm64.State.spAligned; rw [hs2_sp]; exact hsp64_aligned
    have hea : evalAddrMode s2 (.Offset .sp 16#64) = (s0.sp - 48#64, none) := by
      simp [evalAddrMode, State.readReg64, hs2_sp, hsub64_16]
    simp only [hspA, hea, Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes,
      hsub48_8, hs2_x0, hs2_x1, hcw2_a, hcw2_b, Arm64.Memory.writeSized]
    rfl
  have hs3_run : s3.status = .Running := by rw [hs3_eq]; exact hs2_run
  have hs3_pc : s3.pc = e.base + 12#64 := by
    have hst : s3.pc = s2.pc + 4#64 := by rw [hs3_eq]; rfl
    rw [hst, hs2_pc, bv64_add_add e.base 8#64 4#64 12#64 rfl]
  have hs3_sp : s3.sp = s0.sp - 64#64 := by rw [hs3_eq]; exact hs2_sp
  have hs3_mem_eq : s3.mem = (s2.mem.write64 (s0.sp - 48#64) (addr a.block)).write64
      (s0.sp - 40#64) (addr a.parent) := by rw [hs3_eq]; rfl
  have hs3_perm : ∀ p, s3.mem.perm p = s0.mem.perm p := fun p => by
    rw [hs3_mem_eq, perm_write64, perm_write64, hs2_mem, hs1_perm]
  have hs3_lazy : ∀ p, s0.mem.isLazyFree p = false → s3.mem.isLazyFree p = false := fun p hp => by
    rw [hs3_mem_eq]
    exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ (hs2_mem ▸ hs1_lazy p hp))
  have hs3_mem_out : ∀ p, ¬stack e p → s3.mem.read8 p = s0.mem.read8 p := by
    intro p hp; rw [hs3_mem_eq]
    rw [read8_write64_ne_of_forall _ _ _ _ (fun j hj heq => hp (by
      rw [heq, bv64_sub_add_j s0.sp 64 40 24 j rfl]; exact hstackIn (24 + j) (by omega)))]
    rw [read8_write64_ne_of_forall _ _ _ _ (fun j hj heq => hp (by
      rw [heq, bv64_sub_add_j s0.sp 64 48 16 j rfl]; exact hstackIn (16 + j) (by omega)))]
    exact hs2_mem ▸ hs1_mem_out p hp
  -- Step 3: i3 (stp x2, x3, [sp, #32]) at +12
  have hs3_load : e.prog.CodeLoaded s3.mem := by
    refine codeLoaded_of_mem_eq hadm.loaded (fun i hi => ?_) hs3_perm hs3_lazy
    apply hs3_mem_out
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
  have hf3 : e.prog.fetchMem s3.mem s3.pc = some i3 := by
    rw [hs3_pc, show (12#64 : BitVec 64) = BitVec.ofNat 64 (4 * 3) by decide]
    simpa [linkedWords, dec3] using hfetchAt ⟨3, by decide⟩ s3.mem hs3_load
  have hcw3_a : s3.mem.canWrite (s0.sp - 32#64) 8 = true := by
    rw [canWrite_of_perm_eq hs3_perm, ← bv64_sub64_add_off s0.sp 32 32 rfl]
    exact (hPermS0 32 (by omega)).2
  have hcw3_b : s3.mem.canWrite (s0.sp - 24#64) 8 = true := by
    rw [canWrite_of_perm_eq hs3_perm, ← bv64_sub64_add_off s0.sp 40 24 rfl]
    exact (hPermS0 40 (by omega)).2
  have hsub32_8 : s0.sp - 32#64 + 8#64 = s0.sp - 24#64 := by bv_omega
  have hsub64_32 : s0.sp - 64#64 + 32#64 = s0.sp - 32#64 := bv64_sub64_add_off s0.sp 32 32 rfl
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = e.prog.evalInst i3 s3 := ⟨_, rfl⟩
  have hs4_eq : s4 = (s3.setMem ((s3.mem.write64 (s0.sp - 32#64) (addr a.config)).write64
      (s0.sp - 24#64) (addr a.out))).advancePC := by
    rw [hs4_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i3, execStp]
    have hspA : checkAddrSPAligned s3 (.Offset .sp 32#64) = true := by
      unfold checkAddrSPAligned AddrMode.baseReg; change s3.spAligned = true
      unfold Arm64.State.spAligned; rw [hs3_sp]; exact hsp64_aligned
    have hea : evalAddrMode s3 (.Offset .sp 32#64) = (s0.sp - 32#64, none) := by
      simp [evalAddrMode, State.readReg64, hs3_sp, hsub64_32]
    have hs3_x2 : s3.readReg64 (.gpr 2#5) = addr a.config := by rw [hs3_eq]; exact hs2_x2
    have hs3_x3 : s3.readReg64 (.gpr 3#5) = addr a.out := by rw [hs3_eq]; exact hs2_x3
    simp only [hspA, hea, Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes,
      hsub32_8, hs3_x2, hs3_x3, hcw3_a, hcw3_b, Arm64.Memory.writeSized]
    rfl
  have hs4_run : s4.status = .Running := by rw [hs4_eq]; exact hs3_run
  have hs4_pc : s4.pc = e.base + 16#64 := by
    have hst : s4.pc = s3.pc + 4#64 := by rw [hs4_eq]; rfl
    rw [hst, hs3_pc, bv64_add_add e.base 12#64 4#64 16#64 rfl]
  have hs4_sp : s4.sp = s0.sp - 64#64 := by rw [hs4_eq]; exact hs3_sp
  have hs4_mem_eq : s4.mem = (s3.mem.write64 (s0.sp - 32#64) (addr a.config)).write64
      (s0.sp - 24#64) (addr a.out) := by rw [hs4_eq]; rfl
  have hs4_perm : ∀ p, s4.mem.perm p = s0.mem.perm p := fun p => by
    rw [hs4_mem_eq, perm_write64, perm_write64, hs3_perm]
  have hs4_lazy : ∀ p, s0.mem.isLazyFree p = false → s4.mem.isLazyFree p = false := fun p hp => by
    rw [hs4_mem_eq]
    exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ (hs3_lazy p hp))
  have hs4_mem_out : ∀ p, ¬stack e p → s4.mem.read8 p = s0.mem.read8 p := by
    intro p hp; rw [hs4_mem_eq]
    rw [read8_write64_ne_of_forall _ _ _ _ (fun j hj heq => hp (by
      rw [heq, bv64_sub_add_j s0.sp 64 24 40 j rfl]; exact hstackIn (40 + j) (by omega)))]
    rw [read8_write64_ne_of_forall _ _ _ _ (fun j hj heq => hp (by
      rw [heq, bv64_sub_add_j s0.sp 64 32 32 j rfl]; exact hstackIn (32 + j) (by omega)))]
    exact hs3_mem_out p hp
  have hs4_load : e.prog.CodeLoaded s4.mem := by
    refine codeLoaded_of_mem_eq hadm.loaded (fun i hi => ?_) hs4_perm hs4_lazy
    apply hs4_mem_out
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
  have hs4_c1Load : (Arm64.Program.ofWords c1Base Lantern.Models.ARM64.lantern_u256_lo.words0.toList).CodeLoaded s4.mem := by
    refine codeLoaded_of_mem_eq hC1Load0 (fun i hi => ?_) hs4_perm hs4_lazy
    apply hs4_mem_out
    have hcl := hC1Load0; rw [Arm64.Program.CodeLoaded] at hcl
    have hlen : (Arm64.Program.ofWords c1Base Lantern.Models.ARM64.lantern_u256_lo.words0.toList).code.length =
        Lantern.Models.ARM64.lantern_u256_lo.bytes0.size := by
      rw [ofWords_code_length]; rfl
    have hbase : (Arm64.Program.ofWords c1Base Lantern.Models.ARM64.lantern_u256_lo.words0.toList).base = c1Base := rfl
    have htoNat : (c1Base + BitVec.ofNat 64 i).toNat = c1Base.toNat + i := by
      have hfit := hcl.2.1; rw [hlen, hbase] at hfit; rw [hlen] at hi
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]
    apply hC1Apart; unfold Within; rw [hbase, htoNat]; rw [hlen] at hi; omega
  have hs4_read_x29 : s4.mem.read64 (s0.sp - 64#64) = s0.readReg64 (.gpr 29#5) := by
    have hr : ∀ j < 8, s4.mem.read8 (s0.sp - 64#64 + BitVec.ofNat 64 j) =
        (s0.mem.write64 (s0.sp - 64#64) (s0.readReg64 (.gpr 29#5))).read8 (s0.sp - 64#64 + BitVec.ofNat 64 j) := by
      intro j hj; rw [hs4_mem_eq]
      rw [read8_write64_ne_of_forall _ _ _ _ (fun k hk heq => by exfalso; bv_omega)]
      rw [read8_write64_ne_of_forall _ _ _ _ (fun k hk heq => by exfalso; bv_omega)]
      rw [hs3_mem_eq]
      rw [read8_write64_ne_of_forall _ _ _ _ (fun k hk heq => by exfalso; bv_omega)]
      rw [read8_write64_ne_of_forall _ _ _ _ (fun k hk heq => by exfalso; bv_omega)]
      rw [hs2_mem, hs1_mem_eq]
      exact read8_write64_ne_of_forall _ _ _ _ (fun k hk heq => by exfalso; bv_omega)
    unfold Arm64.Memory.read64
    have h0 := hr 0 (by omega); have h1 := hr 1 (by omega); have h2 := hr 2 (by omega); have h3 := hr 3 (by omega)
    have h4 := hr 4 (by omega); have h5 := hr 5 (by omega); have h6 := hr 6 (by omega); have h7 := hr 7 (by omega)
    rw [h0, h1, h2, h3, h4, h5, h6, h7]; exact read64_write64 _ _ _
  have hs4_read_x30 : s4.mem.read64 (s0.sp - 56#64) = s0.readReg64 (.gpr 30#5) := by
    have hr : ∀ j < 8, s4.mem.read8 (s0.sp - 56#64 + BitVec.ofNat 64 j) =
        s1.mem.read8 (s0.sp - 56#64 + BitVec.ofNat 64 j) := by
      intro j hj; rw [hs4_mem_eq]
      rw [read8_write64_ne_of_forall _ _ _ _ (fun k hk heq => by exfalso; bv_omega)]
      rw [read8_write64_ne_of_forall _ _ _ _ (fun k hk heq => by exfalso; bv_omega)]
      rw [hs3_mem_eq]
      rw [read8_write64_ne_of_forall _ _ _ _ (fun k hk heq => by exfalso; bv_omega)]
      rw [read8_write64_ne_of_forall _ _ _ _ (fun k hk heq => by exfalso; bv_omega)]
      rw [hs2_mem]
    have hreq : s4.mem.read64 (s0.sp - 56#64) = s1.mem.read64 (s0.sp - 56#64) := by
      unfold Arm64.Memory.read64
      have h0 := hr 0 (by omega); have h1 := hr 1 (by omega); have h2 := hr 2 (by omega); have h3 := hr 3 (by omega)
      have h4 := hr 4 (by omega); have h5 := hr 5 (by omega); have h6 := hr 6 (by omega); have h7 := hr 7 (by omega)
      rw [h0, h1, h2, h3, h4, h5, h6, h7]
    rw [hreq, hs1_mem_eq]; exact read64_write64 _ _ _
  have hs4_read_parent : s4.mem.read64 (s0.sp - 40#64) = addr a.parent := by
    have hr : ∀ j < 8, s4.mem.read8 (s0.sp - 40#64 + BitVec.ofNat 64 j) =
        s3.mem.read8 (s0.sp - 40#64 + BitVec.ofNat 64 j) := by
      intro j hj; rw [hs4_mem_eq]
      rw [read8_write64_ne_of_forall _ _ _ _ (fun k hk heq => by exfalso; bv_omega)]
      exact read8_write64_ne_of_forall _ _ _ _ (fun k hk heq => by exfalso; bv_omega)
    have hreq : s4.mem.read64 (s0.sp - 40#64) = s3.mem.read64 (s0.sp - 40#64) := by
      unfold Arm64.Memory.read64
      have h0 := hr 0 (by omega); have h1 := hr 1 (by omega); have h2 := hr 2 (by omega); have h3 := hr 3 (by omega)
      have h4 := hr 4 (by omega); have h5 := hr 5 (by omega); have h6 := hr 6 (by omega); have h7 := hr 7 (by omega)
      rw [h0, h1, h2, h3, h4, h5, h6, h7]
    rw [hreq, hs3_mem_eq]; exact read64_write64 _ _ _
  have hs4_read_config : s4.mem.read64 (s0.sp - 32#64) = addr a.config := by
    have hr : ∀ j < 8, s4.mem.read8 (s0.sp - 32#64 + BitVec.ofNat 64 j) =
        (s3.mem.write64 (s0.sp - 32#64) (addr a.config)).read8 (s0.sp - 32#64 + BitVec.ofNat 64 j) := by
      intro j hj; rw [hs4_mem_eq]
      exact read8_write64_ne_of_forall _ _ _ _ (fun k hk heq => by exfalso; bv_omega)
    have hreq : s4.mem.read64 (s0.sp - 32#64) = (s3.mem.write64 (s0.sp - 32#64) (addr a.config)).read64 (s0.sp - 32#64) := by
      unfold Arm64.Memory.read64
      have h0 := hr 0 (by omega); have h1 := hr 1 (by omega); have h2 := hr 2 (by omega); have h3 := hr 3 (by omega)
      have h4 := hr 4 (by omega); have h5 := hr 5 (by omega); have h6 := hr 6 (by omega); have h7 := hr 7 (by omega)
      rw [h0, h1, h2, h3, h4, h5, h6, h7]
    rw [hreq]; exact read64_write64 _ _ _
  have hs4_read_out : s4.mem.read64 (s0.sp - 24#64) = addr a.out := by
    rw [hs4_mem_eq]; exact read64_write64 _ _ _
  -- Step 4: i4 (add x0, x0, #0x40) at +16
  have hf4 : e.prog.fetchMem s4.mem s4.pc = some i4 := by
    rw [hs4_pc, show (16#64 : BitVec 64) = BitVec.ofNat 64 (4 * 4) by decide]
    simpa [linkedWords, dec4] using hfetchAt ⟨4, by decide⟩ s4.mem hs4_load
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = e.prog.evalInst i4 s4 := ⟨_, rfl⟩
  have hs5_eq : s5 = (s4.writeReg64 (.gpr 0#5) (addr a.block + 64#64)).advancePC := by
    rw [hs5_def]; unfold i4
    have hst := step_add_imm e.prog s4 0#5 0#5 64#12
    have h0 : s4.readReg64 (.gpr 0#5) = addr a.block := by rw [hs4_eq, hs3_eq]; exact hs2_x0
    simpa [h0, show (64#12 : BitVec 12).zeroExtend 64 = 64#64 from rfl] using hst
  have hs5_run : s5.status = .Running := by rw [hs5_eq]; exact hs4_run
  have hs5_pc : s5.pc = e.base + 20#64 := by
    have hst : s5.pc = s4.pc + 4#64 := by rw [hs5_eq]; rfl
    rw [hst, hs4_pc, bv64_add_add e.base 16#64 4#64 20#64 rfl]
  have hs5_sp : s5.sp = s0.sp - 64#64 := by rw [hs5_eq]; exact hs4_sp
  have hs5_mem : s5.mem = s4.mem := by rw [hs5_eq]; rfl
  -- Step 5: i5 (add x1, x2, #0x3b8) at +20
  have hf5 : e.prog.fetchMem s5.mem s5.pc = some i5 := by
    rw [hs5_pc, hs5_mem, show (20#64 : BitVec 64) = BitVec.ofNat 64 (4 * 5) by decide]
    simpa [linkedWords, dec5] using hfetchAt ⟨5, by decide⟩ s4.mem hs4_load
  obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = e.prog.evalInst i5 s5 := ⟨_, rfl⟩
  have hs6_eq : s6 = (s5.writeReg64 (.gpr 1#5) (addr a.config + 952#64)).advancePC := by
    rw [hs6_def]; unfold i5
    have hst := step_add_imm e.prog s5 1#5 2#5 952#12
    have h2 : s5.readReg64 (.gpr 2#5) = addr a.config := by
      rw [hs5_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 0#5 2#5 _ (by decide), hs4_eq, hs3_eq]; exact hs2_x2
    simpa [h2, show (952#12 : BitVec 12).zeroExtend 64 = 952#64 from rfl] using hst
  have hs6_run : s6.status = .Running := by rw [hs6_eq]; exact hs5_run
  have hs6_pc : s6.pc = e.base + 24#64 := by
    have hst : s6.pc = s5.pc + 4#64 := by rw [hs6_eq]; rfl
    rw [hst, hs5_pc, bv64_add_add e.base 20#64 4#64 24#64 rfl]
  have hs6_sp : s6.sp = s0.sp - 64#64 := by rw [hs6_eq]; exact hs5_sp
  have hs6_mem : s6.mem = s4.mem := by rw [hs6_eq]; exact hs5_mem
  -- Step 6: i6 (bl c1Base) at +24
  let i6 : Arm64.Instr := .bl ((callImm (e.base + 24#64) c1Base).signExtend 64 <<< 2)
  have hf6 : e.prog.fetchMem s6.mem s6.pc = some i6 := by
    rw [hs6_pc, hs6_mem, show (24#64 : BitVec 64) = BitVec.ofNat 64 (4 * 6) by decide]
    simpa [linkedWords, decode_blWord, i6] using hfetchAt ⟨6, by decide⟩ s4.mem hs4_load
  obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = e.prog.evalInst i6 s6 := ⟨_, rfl⟩
  have hs7_eq : s7 = (s6.writeReg64 (.gpr 30#5) (e.base + 28#64)).setPC c1Base := by
    rw [hs7_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i6]
    have hcr : e.base + 24#64 + ((callImm (e.base + 24#64) c1Base).signExtend 64 <<< 2) = c1Base :=
      callReach_eq _ _ hReach1
    have hpc28 : e.base + 24#64 + 4#64 = e.base + 28#64 := bv64_add_add e.base 24#64 4#64 28#64 rfl
    simp [State.setPC, State.writeReg64, hs6_pc, hcr, hpc28]
  have hs7_run : s7.status = .Running := by rw [hs7_eq]; exact hs6_run
  have hs7_pc : s7.pc = c1Base := by rw [hs7_eq]; rfl
  have hs7_sp : s7.sp = s0.sp - 64#64 := by rw [hs7_eq]; exact hs6_sp
  have hs7_mem : s7.mem = s4.mem := by rw [hs7_eq]; exact hs6_mem
  have hs7_lr : s7.readReg64 (.gpr 30#5) = e.base + 28#64 := by
    rw [hs7_eq, readReg64_setPC]; exact writeReg64_readReg64_same s6 30#5 (by decide) _
  have hs7_x0 : s7.readReg64 (.gpr 0#5) = addr (a.block + powBlockTotalDifficultyOffset) := by
    rw [hs7_eq, readReg64_setPC, writeReg64_readReg64_diff _ 30#5 0#5 _ (by decide),
      hs6_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 1#5 0#5 _ (by decide),
      hs5_eq, readReg64_advancePC, writeReg64_readReg64_same _ 0#5 (by decide)]
    exact addr_add_nat a.block 64 (by have := hent.2.1; unfold Fits powBlockBytes at this; omega)
  have hs7_x1 : s7.readReg64 (.gpr 1#5) = addr (a.config + terminalTotalDifficultyOffset) := by
    rw [hs7_eq, readReg64_setPC, writeReg64_readReg64_diff _ 30#5 1#5 _ (by decide),
      hs6_eq, readReg64_advancePC, writeReg64_readReg64_same _ 1#5 (by decide)]
    exact addr_add_nat a.config 952 (by have := hent.2.2.2.2.2.1; unfold Fits configSize at this; omega)
  have hs7_saved : ∀ k, 18 ≤ k → k ≤ 28 → s7.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hne0 : BitVec.ofNat 5 k ≠ 0#5 := by
      intro h; have ht := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at ht; omega
    have hne1 : BitVec.ofNat 5 k ≠ 1#5 := by
      intro h; have ht := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at ht; omega
    have hne29 : BitVec.ofNat 5 k ≠ 29#5 := by
      intro h; have ht := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at ht; omega
    have hne30 : BitVec.ofNat 5 k ≠ 30#5 := by
      intro h; have ht := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at ht; omega
    have hmem_rr : ∀ (st : Arm64.State) (mm : Arm64.Memory) (r : Reg), (st.setMem mm).readReg64 r = st.readReg64 r :=
      fun _ _ _ => rfl
    unfold argReg
    rw [hs7_eq, readReg64_setPC, writeReg64_readReg64_diff _ 30#5 _ _ hne30,
      hs6_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 1#5 _ _ hne1,
      hs5_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 0#5 _ _ hne0,
      hs4_eq, readReg64_advancePC, hmem_rr,
      hs3_eq, readReg64_advancePC, hmem_rr,
      hs2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 29#5 _ _ hne29,
      hs1_eq]
    rfl
  -- Call 1: lantern_u256_lo(block.total_difficulty, config.TERMINAL_TOTAL_DIFFICULTY)
  let c1Args := blockU256Args a
  have hc1Ent : U256Lo.spec.entry s7.mem.read8 c1Args := by
    change U256Lo.spec.entry m c1Args
    exact @blockU256Args_entry m a hent
  have hc1Adm : Lantern.ARM64.lantern_u256_lo.machine.admissible
      { state := s7
        prog := Arm64.Program.ofWords c1Base Lantern.Models.ARM64.lantern_u256_lo.words0.toList
        base := c1Base
        textBytes := 48
        calleeName := e.calleeName
        mkEvent := Lantern.Proofs.ARM64.lantern_u256_lo.mkEvent
        stackBytes := 0
        entryOffset := 0 } s7.mem.read8 c1Args := by
    refine ⟨⟨Lantern.Models.ARM64.lantern_u256_lo.variants.head (by decide), List.mem_cons_self .., rfl, rfl, rfl, rfl⟩, ?_⟩
    have hc1Loaded : (Arm64.Program.ofWords c1Base Lantern.Models.ARM64.lantern_u256_lo.words0.toList).CodeLoaded s7.mem := hs7_mem ▸ hs4_c1Load
    have hc1Placed : c1Base.toNat + 48 ≤ 2 ^ 64 := by
      have hcl := hc1Loaded; rw [Arm64.Program.CodeLoaded] at hcl
      have hlen : (Arm64.Program.ofWords c1Base Lantern.Models.ARM64.lantern_u256_lo.words0.toList).code.length = 48 := by
        rw [ofWords_code_length]; rfl
      rw [← hlen]; exact hcl.2.1
    exact
      { loaded := hc1Loaded
        placed := hc1Placed
        running := hs7_run
        pc := by simp [hs7_pc]
        memory := fun _ => rfl
        argCount := by simp [U256Lo.argsList]
        argRegs := fun i hi => by
          match i with
          | 0 =>
            change s7.readReg64 (.gpr 0#5) = addr (a.block + powBlockTotalDifficultyOffset)
            exact hs7_x0
          | 1 =>
            change s7.readReg64 (.gpr 1#5) = addr (a.config + terminalTotalDifficultyOffset)
            exact hs7_x1
          | _ + 2 => simp [U256Lo.argsList] at hi; omega
        argFit := fun v hv => by
          rcases hc1Ent with ⟨_, ha_fit, _, hb_fit⟩
          simp only [U256Lo.argsList, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · exact Nat.lt_of_lt_of_le (by omega) ha_fit
          · exact Nat.lt_of_lt_of_le (by omega) hb_fit
        spAligned := by
          have := hsp64_aligned; unfold Arm64.State.spAligned at this
          rw [beq_iff_eq] at this
          have ht := congrArg BitVec.toNat this
          rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 15 from rfl,
            Nat.and_two_pow_sub_one_eq_mod _ 4] at ht
          change s7.sp.toNat % 16 = 0; rw [hs7_sp]; exact ht
        stackBytes := rfl
        stackRoom := Nat.zero_le _
        stackApart := fun p hp => by
          unfold stack at hp; dsimp only at hp; rw [Nat.sub_zero] at hp; exact False.elim (Nat.not_lt_of_ge hp.1 hp.2)
        dataApart := fun p hp _ => False.elim hp
        stackPerm := fun p hp => by
          unfold stack at hp; dsimp only at hp; rw [Nat.sub_zero] at hp; exact False.elim (Nat.not_lt_of_ge hp.1 hp.2)
        readPerm := fun p hp => by
          have hrp : spec.readable m a p := @blockU256Args_readable m a hent _ hp
          rw [hs7_mem]
          exact canRead_of_perm_mono hs4_perm hs4_lazy p 1 (hadm.readPerm p hrp)
        writePerm := fun p hp => False.elim hp }
  obtain ⟨⟨fc1, runC1, evsC1, hwC1, rfl⟩, hForallC1⟩ :=
    Lantern.ARM64.lantern_u256_lo.equal _ s7.mem.read8 c1Args hc1Ent hc1Adm
  obtain ⟨hGC1, hRetC1⟩ := hForallC1 fc1 _ ⟨evsC1, hwC1, rfl⟩
  change Arm64.State at fc1
  have hCanA1 : ∀ off, off + 8 ≤ 32 → s7.mem.canRead (addr (c1Args.a + off)) 8 = true := by
    intro off hoff; apply canRead8_of_canRead1; intro j hj
    have hrp : spec.readable m a (addr (c1Args.a + off) + BitVec.ofNat 64 j) :=
      @blockU256Args_readable m a hent _ (Or.inl (addr_within_sub hc1Ent.2.1 hoff hj))
    rw [hs7_mem]; exact canRead_of_perm_mono hs4_perm hs4_lazy _ 1 (hadm.readPerm _ hrp)
  have hCanB1 : ∀ off, off + 8 ≤ 32 → s7.mem.canRead (addr (c1Args.b + off)) 8 = true := by
    intro off hoff; apply canRead8_of_canRead1; intro j hj
    have hrp : spec.readable m a (addr (c1Args.b + off) + BitVec.ofNat 64 j) :=
      @blockU256Args_readable m a hent _ (Or.inr (addr_within_sub hc1Ent.2.2.2 hoff hj))
    rw [hs7_mem]; exact canRead_of_perm_mono hs4_perm hs4_lazy _ 1 (hadm.readPerm _ hrp)
  obtain ⟨hfc1_mem, hevsC1_info, hC1_wr, hC1_rd, hC1_len⟩ :=
    u256_trace_info c1Base c1Args s7 fc1 evsC1 hc1Ent.2.1 hc1Ent.2.2.2 hs7_pc hs7_x0 hs7_x1 hCanA1 hCanB1 (hs7_mem ▸ hs4_c1Load) hwC1
  have hfc1_run : fc1.status = .Running := hwC1.alive
  have hfc1_pc : fc1.pc = e.base + 28#64 := by rw [hRetC1.1]; dsimp only [Contract.ret]; exact hs7_lr
  have hfc1_sp : fc1.sp = s0.sp - 64#64 := by simpa [hs7_sp] using hRetC1.2.1
  have hfc1_x0_val : fc1.readReg64 (.gpr 0#5) = if U256Lo.u256Lo m (blockU256Args a) then 1#64 else 0#64 := by
    have hr := hGC1.result.2
    change (fc1.readReg64 (argReg 0)).toNat = if U256Lo.u256Lo s7.mem.read8 c1Args then 1 else 0 at hr
    have hagree : U256Lo.u256Lo s7.mem.read8 c1Args = U256Lo.u256Lo m (blockU256Args a) := by
      apply u256Lo_congr hc1Ent
      intro p hp; rw [hs7_mem]; exact (hs4_mem_out p (fun hst => (hadm.stackApart p hst).2.1 (@blockU256Args_readable m a hent _ hp))).trans (hadm.memory p)
    rw [hagree] at hr
    apply BitVec.eq_of_toNat_eq
    change (fc1.readReg64 (.gpr 0#5)).toNat = if U256Lo.u256Lo m (blockU256Args a) then 1 else 0 at hr
    cases hb : U256Lo.u256Lo m (blockU256Args a) <;> simp [hb] at hr ⊢ <;> exact hr
  have hfc1_saved : ∀ k, 18 ≤ k → k ≤ 28 → fc1.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk1 hk2
    by_cases hk18 : k = 18
    · subst hk18; exact hRetC1.2.2.2.trans (hs7_saved 18 (by omega) (by omega))
    · exact (hRetC1.2.2.1 k (by omega) (by omega)).trans (hs7_saved k hk1 hk2)
  have hb1_congr := limbsFrom_congr 3 (by decide) (m₂ := m) hc1Ent
    (fun p hp => by rw [hs7_mem]; exact (hs4_mem_out p (fun hst => (hadm.stackApart p hst).2.1 (@blockU256Args_readable m a hent _ hp))).trans (hadm.memory p))
  have hfc1_mem_s4 : fc1.mem = s4.mem := hfc1_mem.trans hs7_mem
  -- Step 7: i7 (eor x9, x0, #1) at +28
  have hf7 : e.prog.fetchMem fc1.mem fc1.pc = some i7 := by
    rw [hfc1_pc, hfc1_mem_s4, show (28#64 : BitVec 64) = BitVec.ofNat 64 (4 * 7) by decide]
    simpa [linkedWords, dec7] using hfetchAt ⟨7, by decide⟩ s4.mem hs4_load
  obtain ⟨s8, hs8_def⟩ : ∃ s8, s8 = e.prog.evalInst i7 fc1 := ⟨_, rfl⟩
  have hb1_x9 : fc1.readReg64 (.gpr 0#5) ^^^ 1#64 =
      if (!U256Lo.u256Lo m (blockU256Args a)) then 1#64 else 0#64 := by
    rw [hfc1_x0_val]
    cases U256Lo.u256Lo m (blockU256Args a) <;> decide
  have hs8_eq : s8 = (fc1.writeReg64 (.gpr 9#5)
      (if (!U256Lo.u256Lo m (blockU256Args a)) then 1#64 else 0#64)).advancePC := by
    rw [hs8_def]; unfold i7
    have hst := step_eor_imm1 e.prog fc1
    simpa [hb1_x9] using hst
  have hs8_run : s8.status = .Running := by rw [hs8_eq]; exact hfc1_run
  have hs8_pc : s8.pc = e.base + 32#64 := by
    have hst : s8.pc = fc1.pc + 4#64 := by rw [hs8_eq]; rfl
    rw [hst, hfc1_pc, bv64_add_add e.base 28#64 4#64 32#64 rfl]
  have hs8_sp : s8.sp = s0.sp - 64#64 := by rw [hs8_eq]; exact hfc1_sp
  have hs8_mem : s8.mem = s4.mem := by rw [hs8_eq]; exact hfc1_mem_s4
  have hs8_x9 : s8.readReg64 (.gpr 9#5) =
      if (!U256Lo.u256Lo m (blockU256Args a)) then 1#64 else 0#64 := by
    rw [hs8_eq, readReg64_advancePC]; exact writeReg64_readReg64_same _ 9#5 (by decide) _
  -- Step 8: i8 (str x9, [sp, #48]) at +32 -> writes [sp-16]
  have hf8 : e.prog.fetchMem s8.mem s8.pc = some i8 := by
    rw [hs8_pc, hs8_mem, show (32#64 : BitVec 64) = BitVec.ofNat 64 (4 * 8) by decide]
    simpa [linkedWords, dec8] using hfetchAt ⟨8, by decide⟩ s4.mem hs4_load
  have hcw8 : s8.mem.canWrite (s0.sp - 16#64) 8 = true := by
    rw [hs8_mem, canWrite_of_perm_eq hs4_perm, ← bv64_sub64_add_off s0.sp 48 16 rfl]
    exact (hPermS0 48 (by omega)).2
  have hsub64_48 : s0.sp - 64#64 + 48#64 = s0.sp - 16#64 := bv64_sub64_add_off s0.sp 48 16 rfl
  obtain ⟨s9, hs9_def⟩ : ∃ s9, s9 = e.prog.evalInst i8 s8 := ⟨_, rfl⟩
  have hs9_eq : s9 = (s8.setMem (s4.mem.write64 (s0.sp - 16#64)
      (if (!U256Lo.u256Lo m (blockU256Args a)) then 1#64 else 0#64))).advancePC := by
    rw [hs9_def]; unfold i8
    have hspA : s8.spAligned = true := by unfold Arm64.State.spAligned; rw [hs8_sp]; exact hsp64_aligned
    have hcw8' : s8.mem.canWrite (s8.sp + 48#64) 8 = true := by rw [hs8_sp, hsub64_48]; exact hcw8
    have hst := step_str_sp e.prog s8 9#5 48#64 hspA hcw8'
    simpa [hs8_mem, hs8_sp, hsub64_48, hs8_x9] using hst
  have hs9_run : s9.status = .Running := by rw [hs9_eq]; exact hs8_run
  have hs9_pc : s9.pc = e.base + 36#64 := by
    have hst : s9.pc = s8.pc + 4#64 := by rw [hs9_eq]; rfl
    rw [hst, hs8_pc, bv64_add_add e.base 32#64 4#64 36#64 rfl]
  have hs9_sp : s9.sp = s0.sp - 64#64 := by rw [hs9_eq]; exact hs8_sp
  have hs9_mem_eq : s9.mem = s4.mem.write64 (s0.sp - 16#64)
      (if (!U256Lo.u256Lo m (blockU256Args a)) then 1#64 else 0#64) := by rw [hs9_eq]; rfl
  have hs9_perm : ∀ p, s9.mem.perm p = s0.mem.perm p := fun p => by
    rw [hs9_mem_eq, perm_write64, hs4_perm]
  have hs9_lazy : ∀ p, s0.mem.isLazyFree p = false → s9.mem.isLazyFree p = false := fun p hp => by
    rw [hs9_mem_eq]; exact isLazyFree_write64_false _ _ _ _ (hs4_lazy p hp)
  have hs9_mem_out : ∀ p, ¬stack e p → s9.mem.read8 p = s0.mem.read8 p := by
    intro p hp; rw [hs9_mem_eq]
    rw [read8_write64_ne_of_forall _ _ _ _ (fun j hj heq => hp (by
      rw [heq, bv64_sub_add_j s0.sp 64 16 48 j rfl]; exact hstackIn (48 + j) (by omega)))]
    exact hs4_mem_out p hp
  have hs9_load : e.prog.CodeLoaded s9.mem := by
    refine codeLoaded_of_mem_eq hadm.loaded (fun i hi => ?_) hs9_perm hs9_lazy
    apply hs9_mem_out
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
  have hs9_c1Load : (Arm64.Program.ofWords c1Base Lantern.Models.ARM64.lantern_u256_lo.words0.toList).CodeLoaded s9.mem := by
    refine codeLoaded_of_mem_eq hC1Load0 (fun i hi => ?_) hs9_perm hs9_lazy
    apply hs9_mem_out
    have hcl := hC1Load0; rw [Arm64.Program.CodeLoaded] at hcl
    have hlen : (Arm64.Program.ofWords c1Base Lantern.Models.ARM64.lantern_u256_lo.words0.toList).code.length =
        Lantern.Models.ARM64.lantern_u256_lo.bytes0.size := by
      rw [ofWords_code_length]; rfl
    have hbase : (Arm64.Program.ofWords c1Base Lantern.Models.ARM64.lantern_u256_lo.words0.toList).base = c1Base := rfl
    have htoNat : (c1Base + BitVec.ofNat 64 i).toNat = c1Base.toNat + i := by
      have hfit := hcl.2.1; rw [hlen, hbase] at hfit; rw [hlen] at hi
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]
    apply hC1Apart; unfold Within; rw [hbase, htoNat]; rw [hlen] at hi; omega
  have hs9_read_low : ∀ off, off + 8 ≤ 48 →
      s9.mem.read64 (s0.sp - 64#64 + BitVec.ofNat 64 off) =
        s4.mem.read64 (s0.sp - 64#64 + BitVec.ofNat 64 off) := by
    intro off hoff
    have hr : ∀ j < 8, s9.mem.read8 (s0.sp - 64#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) =
        s4.mem.read8 (s0.sp - 64#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
      intro j hj; rw [hs9_mem_eq]
      exact read8_write64_ne_of_forall _ _ _ _ (fun k hk heq => by exfalso; bv_omega)
    unfold Arm64.Memory.read64
    have h0 := hr 0 (by omega); have h1 := hr 1 (by omega); have h2 := hr 2 (by omega); have h3 := hr 3 (by omega)
    have h4 := hr 4 (by omega); have h5 := hr 5 (by omega); have h6 := hr 6 (by omega); have h7 := hr 7 (by omega)
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
  have hs9_read_x29 : s9.mem.read64 (s0.sp - 64#64) = s0.readReg64 (.gpr 29#5) := by
    have h0 := hs9_read_low 0 (by omega)
    rw [BitVec.add_zero] at h0
    exact h0.trans hs4_read_x29
  have hs9_read_x30 : s9.mem.read64 (s0.sp - 56#64) = s0.readReg64 (.gpr 30#5) := by
    rw [← bv64_sub64_add_off s0.sp 8 56 rfl]; exact (hs9_read_low 8 (by omega)).trans (by rw [bv64_sub64_add_off s0.sp 8 56 rfl]; exact hs4_read_x30)
  have hs9_read_parent : s9.mem.read64 (s0.sp - 40#64) = addr a.parent := by
    rw [← bv64_sub64_add_off s0.sp 24 40 rfl]; exact (hs9_read_low 24 (by omega)).trans (by rw [bv64_sub64_add_off s0.sp 24 40 rfl]; exact hs4_read_parent)
  have hs9_read_config : s9.mem.read64 (s0.sp - 32#64) = addr a.config := by
    rw [← bv64_sub64_add_off s0.sp 32 32 rfl]; exact (hs9_read_low 32 (by omega)).trans (by rw [bv64_sub64_add_off s0.sp 32 32 rfl]; exact hs4_read_config)
  have hs9_read_out : s9.mem.read64 (s0.sp - 24#64) = addr a.out := by
    rw [← bv64_sub64_add_off s0.sp 40 24 rfl]; exact (hs9_read_low 40 (by omega)).trans (by rw [bv64_sub64_add_off s0.sp 40 24 rfl]; exact hs4_read_out)
  have hs9_read_b1 : s9.mem.read64 (s0.sp - 16#64) =
      (if (!U256Lo.u256Lo m (blockU256Args a)) then 1#64 else 0#64) := by
    rw [hs9_mem_eq]; exact read64_write64 _ _ _
  -- Step 9: i9 (ldr x0, [sp, #24]) at +36 -> reads [sp-40]
  have hf9 : e.prog.fetchMem s9.mem s9.pc = some i9 := by
    rw [hs9_pc, show (36#64 : BitVec 64) = BitVec.ofNat 64 (4 * 9) by decide]
    simpa [linkedWords, dec9] using hfetchAt ⟨9, by decide⟩ s9.mem hs9_load
  have hcr9 : s9.mem.canRead (s0.sp - 40#64) 8 = true := by
    refine canRead_of_perm_mono hs9_perm hs9_lazy _ 8 ?_
    rw [← bv64_sub64_add_off s0.sp 24 40 rfl]; exact (hPermS0 24 (by omega)).1
  have hsub64_24 : s0.sp - 64#64 + 24#64 = s0.sp - 40#64 := bv64_sub64_add_off s0.sp 24 40 rfl
  obtain ⟨s10, hs10_def⟩ : ∃ s10, s10 = e.prog.evalInst i9 s9 := ⟨_, rfl⟩
  have hs10_eq : s10 = (s9.writeReg64 (.gpr 0#5) (addr a.parent)).advancePC := by
    rw [hs10_def]; unfold i9
    have hspA : s9.spAligned = true := by unfold Arm64.State.spAligned; rw [hs9_sp]; exact hsp64_aligned
    have hcr9' : s9.mem.canRead (s9.sp + 24#64) 8 = true := by rw [hs9_sp, hsub64_24]; exact hcr9
    have hst := step_ldr_sp e.prog s9 0#5 (by decide) 24#64 hspA hcr9'
    simpa [hs9_sp, hsub64_24, hs9_read_parent] using hst
  have hs10_run : s10.status = .Running := by rw [hs10_eq]; exact hs9_run
  have hs10_pc : s10.pc = e.base + 40#64 := by
    have hst : s10.pc = s9.pc + 4#64 := by rw [hs10_eq]; rfl
    rw [hst, hs9_pc, bv64_add_add e.base 36#64 4#64 40#64 rfl]
  have hs10_sp : s10.sp = s0.sp - 64#64 := by rw [hs10_eq]; exact hs9_sp
  have hs10_mem : s10.mem = s9.mem := by rw [hs10_eq]; rfl
  -- Step 10: i10 (add x0, x0, #0x40) at +40
  have hf10 : e.prog.fetchMem s10.mem s10.pc = some i10 := by
    rw [hs10_pc, hs10_mem, show (40#64 : BitVec 64) = BitVec.ofNat 64 (4 * 10) by decide]
    simpa [linkedWords, dec10] using hfetchAt ⟨10, by decide⟩ s9.mem hs9_load
  obtain ⟨s11, hs11_def⟩ : ∃ s11, s11 = e.prog.evalInst i10 s10 := ⟨_, rfl⟩
  have hs11_eq : s11 = (s10.writeReg64 (.gpr 0#5) (addr a.parent + 64#64)).advancePC := by
    rw [hs11_def]; unfold i10
    have hst := step_add_imm e.prog s10 0#5 0#5 64#12
    have h0 : s10.readReg64 (.gpr 0#5) = addr a.parent := by
      rw [hs10_eq, readReg64_advancePC]; exact writeReg64_readReg64_same _ 0#5 (by decide) _
    simpa [h0, show (64#12 : BitVec 12).zeroExtend 64 = 64#64 from rfl] using hst
  have hs11_run : s11.status = .Running := by rw [hs11_eq]; exact hs10_run
  have hs11_pc : s11.pc = e.base + 44#64 := by
    have hst : s11.pc = s10.pc + 4#64 := by rw [hs11_eq]; rfl
    rw [hst, hs10_pc, bv64_add_add e.base 40#64 4#64 44#64 rfl]
  have hs11_sp : s11.sp = s0.sp - 64#64 := by rw [hs11_eq]; exact hs10_sp
  have hs11_mem : s11.mem = s9.mem := by rw [hs11_eq]; exact hs10_mem
  -- Step 11: i11 (ldr x1, [sp, #32]) at +44 -> reads [sp-32]
  have hf11 : e.prog.fetchMem s11.mem s11.pc = some i11 := by
    rw [hs11_pc, hs11_mem, show (44#64 : BitVec 64) = BitVec.ofNat 64 (4 * 11) by decide]
    simpa [linkedWords, dec11] using hfetchAt ⟨11, by decide⟩ s9.mem hs9_load
  have hcr11 : s11.mem.canRead (s0.sp - 32#64) 8 = true := by
    rw [hs11_mem]; refine canRead_of_perm_mono hs9_perm hs9_lazy _ 8 ?_
    rw [← bv64_sub64_add_off s0.sp 32 32 rfl]; exact (hPermS0 32 (by omega)).1
  obtain ⟨s12, hs12_def⟩ : ∃ s12, s12 = e.prog.evalInst i11 s11 := ⟨_, rfl⟩
  have hs12_eq : s12 = (s11.writeReg64 (.gpr 1#5) (addr a.config)).advancePC := by
    rw [hs12_def]; unfold i11
    have hspA : s11.spAligned = true := by unfold Arm64.State.spAligned; rw [hs11_sp]; exact hsp64_aligned
    have hcr11' : s11.mem.canRead (s11.sp + 32#64) 8 = true := by rw [hs11_sp, hsub64_32]; exact hcr11
    have hst := step_ldr_sp e.prog s11 1#5 (by decide) 32#64 hspA hcr11'
    simpa [hs11_mem, hs11_sp, hsub64_32, hs9_read_config] using hst
  have hs12_run : s12.status = .Running := by rw [hs12_eq]; exact hs11_run
  have hs12_pc : s12.pc = e.base + 48#64 := by
    have hst : s12.pc = s11.pc + 4#64 := by rw [hs12_eq]; rfl
    rw [hst, hs11_pc, bv64_add_add e.base 44#64 4#64 48#64 rfl]
  have hs12_sp : s12.sp = s0.sp - 64#64 := by rw [hs12_eq]; exact hs11_sp
  have hs12_mem : s12.mem = s9.mem := by rw [hs12_eq]; exact hs11_mem
  -- Step 12: i12 (add x1, x1, #0x3b8) at +48
  have hf12 : e.prog.fetchMem s12.mem s12.pc = some i12 := by
    rw [hs12_pc, hs12_mem, show (48#64 : BitVec 64) = BitVec.ofNat 64 (4 * 12) by decide]
    simpa [linkedWords, dec12] using hfetchAt ⟨12, by decide⟩ s9.mem hs9_load
  obtain ⟨s13, hs13_def⟩ : ∃ s13, s13 = e.prog.evalInst i12 s12 := ⟨_, rfl⟩
  have hs13_eq : s13 = (s12.writeReg64 (.gpr 1#5) (addr a.config + 952#64)).advancePC := by
    rw [hs13_def]; unfold i12
    have hst := step_add_imm e.prog s12 1#5 1#5 952#12
    have h1 : s12.readReg64 (.gpr 1#5) = addr a.config := by
      rw [hs12_eq, readReg64_advancePC]; exact writeReg64_readReg64_same _ 1#5 (by decide) _
    simpa [h1, show (952#12 : BitVec 12).zeroExtend 64 = 952#64 from rfl] using hst
  have hs13_run : s13.status = .Running := by rw [hs13_eq]; exact hs12_run
  have hs13_pc : s13.pc = e.base + 52#64 := by
    have hst : s13.pc = s12.pc + 4#64 := by rw [hs13_eq]; rfl
    rw [hst, hs12_pc, bv64_add_add e.base 48#64 4#64 52#64 rfl]
  have hs13_sp : s13.sp = s0.sp - 64#64 := by rw [hs13_eq]; exact hs12_sp
  have hs13_mem : s13.mem = s9.mem := by rw [hs13_eq]; exact hs12_mem
  -- Step 13: i13 (bl c1Base) at +52
  let i13 : Arm64.Instr := .bl ((callImm (e.base + 52#64) c1Base).signExtend 64 <<< 2)
  have hf13 : e.prog.fetchMem s13.mem s13.pc = some i13 := by
    rw [hs13_pc, hs13_mem, show (52#64 : BitVec 64) = BitVec.ofNat 64 (4 * 13) by decide]
    simpa [linkedWords, decode_blWord, i13] using hfetchAt ⟨13, by decide⟩ s9.mem hs9_load
  obtain ⟨s14, hs14_def⟩ : ∃ s14, s14 = e.prog.evalInst i13 s13 := ⟨_, rfl⟩
  have hs14_eq : s14 = (s13.writeReg64 (.gpr 30#5) (e.base + 56#64)).setPC c1Base := by
    rw [hs14_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i13]
    have hcr : e.base + 52#64 + ((callImm (e.base + 52#64) c1Base).signExtend 64 <<< 2) = c1Base :=
      callReach_eq _ _ hReach2
    have hpc56 : e.base + 52#64 + 4#64 = e.base + 56#64 := bv64_add_add e.base 52#64 4#64 56#64 rfl
    simp [State.setPC, State.writeReg64, hs13_pc, hcr, hpc56]
  have hs14_run : s14.status = .Running := by rw [hs14_eq]; exact hs13_run
  have hs14_pc : s14.pc = c1Base := by rw [hs14_eq]; rfl
  have hs14_sp : s14.sp = s0.sp - 64#64 := by rw [hs14_eq]; exact hs13_sp
  have hs14_mem : s14.mem = s9.mem := by rw [hs14_eq]; exact hs13_mem
  have hs14_lr : s14.readReg64 (.gpr 30#5) = e.base + 56#64 := by
    rw [hs14_eq, readReg64_setPC]; exact writeReg64_readReg64_same s13 30#5 (by decide) _
  have hs14_x0 : s14.readReg64 (.gpr 0#5) = addr (a.parent + powBlockTotalDifficultyOffset) := by
    rw [hs14_eq, readReg64_setPC, writeReg64_readReg64_diff _ 30#5 0#5 _ (by decide),
      hs13_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 1#5 0#5 _ (by decide),
      hs12_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 1#5 0#5 _ (by decide),
      hs11_eq, readReg64_advancePC, writeReg64_readReg64_same _ 0#5 (by decide)]
    exact addr_add_nat a.parent 64 (by have := hent.2.2.2.1; unfold Fits powBlockBytes at this; omega)
  have hs14_x1 : s14.readReg64 (.gpr 1#5) = addr (a.config + terminalTotalDifficultyOffset) := by
    rw [hs14_eq, readReg64_setPC, writeReg64_readReg64_diff _ 30#5 1#5 _ (by decide),
      hs13_eq, readReg64_advancePC, writeReg64_readReg64_same _ 1#5 (by decide)]
    exact addr_add_nat a.config 952 (by have := hent.2.2.2.2.2.1; unfold Fits configSize at this; omega)
  have hs14_saved : ∀ k, 18 ≤ k → k ≤ 28 → s14.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hne0 : BitVec.ofNat 5 k ≠ 0#5 := by
      intro h; have ht := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at ht; omega
    have hne1 : BitVec.ofNat 5 k ≠ 1#5 := by
      intro h; have ht := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at ht; omega
    have hne9 : BitVec.ofNat 5 k ≠ 9#5 := by
      intro h; have ht := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at ht; omega
    have hne30 : BitVec.ofNat 5 k ≠ 30#5 := by
      intro h; have ht := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at ht; omega
    unfold argReg
    rw [hs14_eq, readReg64_setPC, writeReg64_readReg64_diff _ 30#5 _ _ hne30,
      hs13_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 1#5 _ _ hne1,
      hs12_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 1#5 _ _ hne1,
      hs11_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 0#5 _ _ hne0,
      hs10_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 0#5 _ _ hne0,
      hs9_eq, readReg64_advancePC, readReg64_setMem, hs8_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 9#5 _ _ hne9]
    exact hfc1_saved k hk1 hk2
  -- Call 2: lantern_u256_lo(parent.total_difficulty, config.TERMINAL_TOTAL_DIFFICULTY)
  let c2Args := parentU256Args a
  have hc2Ent : U256Lo.spec.entry s14.mem.read8 c2Args := by
    change U256Lo.spec.entry m c2Args
    exact @parentU256Args_entry m a hent
  have hc2Adm : Lantern.ARM64.lantern_u256_lo.machine.admissible
      { state := s14
        prog := Arm64.Program.ofWords c1Base Lantern.Models.ARM64.lantern_u256_lo.words0.toList
        base := c1Base
        textBytes := 48
        calleeName := e.calleeName
        mkEvent := Lantern.Proofs.ARM64.lantern_u256_lo.mkEvent
        stackBytes := 0
        entryOffset := 0 } s14.mem.read8 c2Args := by
    refine ⟨⟨Lantern.Models.ARM64.lantern_u256_lo.variants.head (by decide), List.mem_cons_self .., rfl, rfl, rfl, rfl⟩, ?_⟩
    have hc2Loaded : (Arm64.Program.ofWords c1Base Lantern.Models.ARM64.lantern_u256_lo.words0.toList).CodeLoaded s14.mem := hs14_mem ▸ hs9_c1Load
    have hc2Placed : c1Base.toNat + 48 ≤ 2 ^ 64 := by
      have hcl := hc2Loaded; rw [Arm64.Program.CodeLoaded] at hcl
      have hlen : (Arm64.Program.ofWords c1Base Lantern.Models.ARM64.lantern_u256_lo.words0.toList).code.length = 48 := by
        rw [ofWords_code_length]; rfl
      rw [← hlen]; exact hcl.2.1
    exact
      { loaded := hc2Loaded
        placed := hc2Placed
        running := hs14_run
        pc := by simp [hs14_pc]
        memory := fun _ => rfl
        argCount := by simp [U256Lo.argsList]
        argRegs := fun i hi => by
          match i with
          | 0 =>
            change s14.readReg64 (.gpr 0#5) = addr (a.parent + powBlockTotalDifficultyOffset)
            exact hs14_x0
          | 1 =>
            change s14.readReg64 (.gpr 1#5) = addr (a.config + terminalTotalDifficultyOffset)
            exact hs14_x1
          | _ + 2 => simp [U256Lo.argsList] at hi; omega
        argFit := fun v hv => by
          rcases hc2Ent with ⟨_, ha_fit, _, hb_fit⟩
          simp only [U256Lo.argsList, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · exact Nat.lt_of_lt_of_le (by omega) ha_fit
          · exact Nat.lt_of_lt_of_le (by omega) hb_fit
        spAligned := by
          have := hsp64_aligned; unfold Arm64.State.spAligned at this
          rw [beq_iff_eq] at this
          have ht := congrArg BitVec.toNat this
          rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 15 from rfl,
            Nat.and_two_pow_sub_one_eq_mod _ 4] at ht
          change s14.sp.toNat % 16 = 0; rw [hs14_sp]; exact ht
        stackBytes := rfl
        stackRoom := Nat.zero_le _
        stackApart := fun p hp => by
          unfold stack at hp; dsimp only at hp; rw [Nat.sub_zero] at hp; exact False.elim (Nat.not_lt_of_ge hp.1 hp.2)
        dataApart := fun p hp _ => False.elim hp
        stackPerm := fun p hp => by
          unfold stack at hp; dsimp only at hp; rw [Nat.sub_zero] at hp; exact False.elim (Nat.not_lt_of_ge hp.1 hp.2)
        readPerm := fun p hp => by
          have hrp : spec.readable m a p := @parentU256Args_readable m a hent _ hp
          rw [hs14_mem]
          exact canRead_of_perm_mono hs9_perm hs9_lazy p 1 (hadm.readPerm p hrp)
        writePerm := fun p hp => False.elim hp }
  obtain ⟨⟨fc2, runC2, evsC2, hwC2, rfl⟩, hForallC2⟩ :=
    Lantern.ARM64.lantern_u256_lo.equal _ s14.mem.read8 c2Args hc2Ent hc2Adm
  obtain ⟨hGC2, hRetC2⟩ := hForallC2 fc2 _ ⟨evsC2, hwC2, rfl⟩
  change Arm64.State at fc2
  have hCanA2 : ∀ off, off + 8 ≤ 32 → s14.mem.canRead (addr (c2Args.a + off)) 8 = true := by
    intro off hoff; apply canRead8_of_canRead1; intro j hj
    have hrp : spec.readable m a (addr (c2Args.a + off) + BitVec.ofNat 64 j) :=
      @parentU256Args_readable m a hent _ (Or.inl (addr_within_sub hc2Ent.2.1 hoff hj))
    rw [hs14_mem]; exact canRead_of_perm_mono hs9_perm hs9_lazy _ 1 (hadm.readPerm _ hrp)
  have hCanB2 : ∀ off, off + 8 ≤ 32 → s14.mem.canRead (addr (c2Args.b + off)) 8 = true := by
    intro off hoff; apply canRead8_of_canRead1; intro j hj
    have hrp : spec.readable m a (addr (c2Args.b + off) + BitVec.ofNat 64 j) :=
      @parentU256Args_readable m a hent _ (Or.inr (addr_within_sub hc2Ent.2.2.2 hoff hj))
    rw [hs14_mem]; exact canRead_of_perm_mono hs9_perm hs9_lazy _ 1 (hadm.readPerm _ hrp)
  obtain ⟨hfc2_mem, hevsC2_info, hC2_wr, hC2_rd, hC2_len⟩ :=
    u256_trace_info c1Base c2Args s14 fc2 evsC2 hc2Ent.2.1 hc2Ent.2.2.2 hs14_pc hs14_x0 hs14_x1 hCanA2 hCanB2 (hs14_mem ▸ hs9_c1Load) hwC2
  have hfc2_run : fc2.status = .Running := hwC2.alive
  have hfc2_pc : fc2.pc = e.base + 56#64 := by rw [hRetC2.1]; dsimp only [Contract.ret]; exact hs14_lr
  have hfc2_sp : fc2.sp = s0.sp - 64#64 := by simpa [hs14_sp] using hRetC2.2.1
  have hfc2_x0_val : fc2.readReg64 (.gpr 0#5) = if U256Lo.u256Lo m (parentU256Args a) then 1#64 else 0#64 := by
    have hr := hGC2.result.2
    change (fc2.readReg64 (argReg 0)).toNat = if U256Lo.u256Lo s14.mem.read8 c2Args then 1 else 0 at hr
    have hagree : U256Lo.u256Lo s14.mem.read8 c2Args = U256Lo.u256Lo m (parentU256Args a) := by
      apply u256Lo_congr hc2Ent
      intro p hp; rw [hs14_mem]; exact (hs9_mem_out p (fun hst => (hadm.stackApart p hst).2.1 (@parentU256Args_readable m a hent _ hp))).trans (hadm.memory p)
    rw [hagree] at hr
    apply BitVec.eq_of_toNat_eq
    change (fc2.readReg64 (.gpr 0#5)).toNat = if U256Lo.u256Lo m (parentU256Args a) then 1 else 0 at hr
    cases hb : U256Lo.u256Lo m (parentU256Args a) <;> simp [hb] at hr ⊢ <;> exact hr
  have hfc2_saved : ∀ k, 18 ≤ k → k ≤ 28 → fc2.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk1 hk2
    by_cases hk18 : k = 18
    · subst hk18; exact hRetC2.2.2.2.trans (hs14_saved 18 (by omega) (by omega))
    · exact (hRetC2.2.2.1 k (by omega) (by omega)).trans (hs14_saved k hk1 hk2)
  have hb2_congr := limbsFrom_congr 3 (by decide) (m₂ := m) hc2Ent
    (fun p hp => by rw [hs14_mem]; exact (hs9_mem_out p (fun hst => (hadm.stackApart p hst).2.1 (@parentU256Args_readable m a hent _ hp))).trans (hadm.memory p))
  have hfc2_mem_s9 : fc2.mem = s9.mem := hfc2_mem.trans hs14_mem
  -- Step 14: i14 (ldr x9, [sp, #48]) at +56 -> reads [sp-16]
  have hf14 : e.prog.fetchMem fc2.mem fc2.pc = some i14 := by
    rw [hfc2_pc, hfc2_mem_s9, show (56#64 : BitVec 64) = BitVec.ofNat 64 (4 * 14) by decide]
    simpa [linkedWords, dec14] using hfetchAt ⟨14, by decide⟩ s9.mem hs9_load
  have hcr14 : fc2.mem.canRead (s0.sp - 16#64) 8 = true := by
    rw [hfc2_mem_s9]; refine canRead_of_perm_mono hs9_perm hs9_lazy _ 8 ?_
    rw [← bv64_sub64_add_off s0.sp 48 16 rfl]; exact (hPermS0 48 (by omega)).1
  obtain ⟨s15, hs15_def⟩ : ∃ s15, s15 = e.prog.evalInst i14 fc2 := ⟨_, rfl⟩
  have hs15_eq : s15 = (fc2.writeReg64 (.gpr 9#5)
      (if (!U256Lo.u256Lo m (blockU256Args a)) then 1#64 else 0#64)).advancePC := by
    rw [hs15_def]; unfold i14
    have hspA : fc2.spAligned = true := by unfold Arm64.State.spAligned; rw [hfc2_sp]; exact hsp64_aligned
    have hcr14' : fc2.mem.canRead (fc2.sp + 48#64) 8 = true := by rw [hfc2_sp, hsub64_48]; exact hcr14
    have hst := step_ldr_sp e.prog fc2 9#5 (by decide) 48#64 hspA hcr14'
    simpa [hfc2_mem_s9, hfc2_sp, hsub64_48, hs9_read_b1] using hst
  have hs15_run : s15.status = .Running := by rw [hs15_eq]; exact hfc2_run
  have hs15_pc : s15.pc = e.base + 60#64 := by
    have hst : s15.pc = fc2.pc + 4#64 := by rw [hs15_eq]; rfl
    rw [hst, hfc2_pc, bv64_add_add e.base 56#64 4#64 60#64 rfl]
  have hs15_sp : s15.sp = s0.sp - 64#64 := by rw [hs15_eq]; exact hfc2_sp
  have hs15_mem : s15.mem = s9.mem := by rw [hs15_eq]; exact hfc2_mem_s9
  -- Step 15: i15 (and x9, x9, x0) at +60
  have hf15 : e.prog.fetchMem s15.mem s15.pc = some i15 := by
    rw [hs15_pc, hs15_mem, show (60#64 : BitVec 64) = BitVec.ofNat 64 (4 * 15) by decide]
    simpa [linkedWords, dec15] using hfetchAt ⟨15, by decide⟩ s9.mem hs9_load
  obtain ⟨s16, hs16_def⟩ : ∃ s16, s16 = e.prog.evalInst i15 s15 := ⟨_, rfl⟩
  have hand_val : (if (!U256Lo.u256Lo m (blockU256Args a)) then 1#64 else 0#64) &&&
      (if U256Lo.u256Lo m (parentU256Args a) then 1#64 else 0#64) =
      if expectedValid m a then 1#64 else 0#64 := by
    rw [expectedValid_eq_u256Lo]
    cases U256Lo.u256Lo m (blockU256Args a) <;> cases U256Lo.u256Lo m (parentU256Args a) <;> decide
  have hs16_eq : s16 = (s15.writeReg64 (.gpr 9#5) (if expectedValid m a then 1#64 else 0#64)).advancePC := by
    rw [hs16_def]; unfold i15
    have hst := step_and_reg e.prog s15
    have h9 : s15.readReg64 (.gpr 9#5) = if (!U256Lo.u256Lo m (blockU256Args a)) then 1#64 else 0#64 := by
      rw [hs15_eq, readReg64_advancePC]; exact writeReg64_readReg64_same _ 9#5 (by decide) _
    have h0 : s15.readReg64 (.gpr 0#5) = if U256Lo.u256Lo m (parentU256Args a) then 1#64 else 0#64 := by
      rw [hs15_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 9#5 0#5 _ (by decide), hfc2_x0_val]
    rw [hst, h9, h0, hand_val]
  have hs16_run : s16.status = .Running := by rw [hs16_eq]; exact hs15_run
  have hs16_pc : s16.pc = e.base + 64#64 := by
    have hst : s16.pc = s15.pc + 4#64 := by rw [hs16_eq]; rfl
    rw [hst, hs15_pc, bv64_add_add e.base 60#64 4#64 64#64 rfl]
  have hs16_sp : s16.sp = s0.sp - 64#64 := by rw [hs16_eq]; exact hs15_sp
  have hs16_mem : s16.mem = s9.mem := by rw [hs16_eq]; exact hs15_mem
  have hs16_x9 : s16.readReg64 (.gpr 9#5) = if expectedValid m a then 1#64 else 0#64 := by
    rw [hs16_eq, readReg64_advancePC, writeReg64_readReg64_same _ 9#5 (by decide)]
  -- Step 16: i16 (ldr x3, [sp, #40]) at +64 -> reads [sp-24]
  have hf16 : e.prog.fetchMem s16.mem s16.pc = some i16 := by
    rw [hs16_pc, hs16_mem, show (64#64 : BitVec 64) = BitVec.ofNat 64 (4 * 16) by decide]
    simpa [linkedWords, dec16] using hfetchAt ⟨16, by decide⟩ s9.mem hs9_load
  have hcr16 : s16.mem.canRead (s0.sp - 24#64) 8 = true := by
    rw [hs16_mem]; refine canRead_of_perm_mono hs9_perm hs9_lazy _ 8 ?_
    rw [← bv64_sub64_add_off s0.sp 40 24 rfl]; exact (hPermS0 40 (by omega)).1
  have hsub64_40 : s0.sp - 64#64 + 40#64 = s0.sp - 24#64 := bv64_sub64_add_off s0.sp 40 24 rfl
  obtain ⟨s17, hs17_def⟩ : ∃ s17, s17 = e.prog.evalInst i16 s16 := ⟨_, rfl⟩
  have hs17_eq : s17 = (s16.writeReg64 (.gpr 3#5) (addr a.out)).advancePC := by
    rw [hs17_def]; unfold i16
    have hspA : s16.spAligned = true := by unfold Arm64.State.spAligned; rw [hs16_sp]; exact hsp64_aligned
    have hcr16' : s16.mem.canRead (s16.sp + 40#64) 8 = true := by rw [hs16_sp, hsub64_40]; exact hcr16
    have hst := step_ldr_sp e.prog s16 3#5 (by decide) 40#64 hspA hcr16'
    simpa [hs16_mem, hs16_sp, hsub64_40, hs9_read_out] using hst
  have hs17_run : s17.status = .Running := by rw [hs17_eq]; exact hs16_run
  have hs17_pc : s17.pc = e.base + 68#64 := by
    have hst : s17.pc = s16.pc + 4#64 := by rw [hs17_eq]; rfl
    rw [hst, hs16_pc, bv64_add_add e.base 64#64 4#64 68#64 rfl]
  have hs17_sp : s17.sp = s0.sp - 64#64 := by rw [hs17_eq]; exact hs16_sp
  have hs17_mem : s17.mem = s9.mem := by rw [hs17_eq]; exact hs16_mem
  have hs17_x3 : s17.readReg64 (.gpr 3#5) = addr a.out := by
    rw [hs17_eq, readReg64_advancePC, writeReg64_readReg64_same _ 3#5 (by decide)]
  have hs17_x9 : s17.readReg64 (.gpr 9#5) = if expectedValid m a then 1#64 else 0#64 := by
    rw [hs17_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 3#5 9#5 _ (by decide), hs16_x9]
  -- Step 17: i17 (str x9, [x3]) at +68 -> writes [addr a.out]
  have hf17 : e.prog.fetchMem s17.mem s17.pc = some i17 := by
    rw [hs17_pc, hs17_mem, show (68#64 : BitVec 64) = BitVec.ofNat 64 (4 * 17) by decide]
    simpa [linkedWords, dec17] using hfetchAt ⟨17, by decide⟩ s9.mem hs9_load
  have hfit_out : Fits a.out 8 := hent.2.2.2.2.2.2.2.1
  have hcw17 : s17.mem.canWrite (addr a.out) 8 = true := by
    rw [hs17_mem, canWrite_of_perm_eq hs9_perm]
    apply canWrite8_of_canWrite1; intro j hj
    have hw : spec.writable m a (addr a.out + BitVec.ofNat 64 j) := by
      change Within a.out 8 (addr a.out + BitVec.ofNat 64 j)
      simpa only [Nat.add_zero] using addr_within_sub (off := 0) hfit_out (by omega) hj
    exact (hadm.writePerm _ hw).2
  obtain ⟨s18, hs18_def⟩ : ∃ s18, s18 = e.prog.evalInst i17 s17 := ⟨_, rfl⟩
  have hs18_eq : s18 = (s17.setMem (s9.mem.write64 (addr a.out)
      (if expectedValid m a then 1#64 else 0#64))).advancePC := by
    rw [hs18_def]; unfold i17
    have hcw17' : s17.mem.canWrite (s17.readReg64 (.gpr 3#5)) 8 = true := by rw [hs17_x3]; exact hcw17
    have hst := step_str_reg0 e.prog s17 9#5 3#5 (by decide) hcw17'
    simpa [hs17_mem, hs17_x3, hs17_x9] using hst
  have hs18_run : s18.status = .Running := by rw [hs18_eq]; exact hs17_run
  have hs18_pc : s18.pc = e.base + 72#64 := by
    have hst : s18.pc = s17.pc + 4#64 := by rw [hs18_eq]; rfl
    rw [hst, hs17_pc, bv64_add_add e.base 68#64 4#64 72#64 rfl]
  have hs18_sp : s18.sp = s0.sp - 64#64 := by rw [hs18_eq]; exact hs17_sp
  have hs18_mem_eq : s18.mem = s9.mem.write64 (addr a.out)
      (if expectedValid m a then 1#64 else 0#64) := by rw [hs18_eq]; rfl
  have hs18_perm : ∀ p, s18.mem.perm p = s0.mem.perm p := fun p => by
    rw [hs18_mem_eq, perm_write64, hs9_perm]
  have hs18_lazy : ∀ p, s0.mem.isLazyFree p = false → s18.mem.isLazyFree p = false := fun p hp => by
    rw [hs18_mem_eq]; exact isLazyFree_write64_false _ _ _ _ (hs9_lazy p hp)
  have hs18_mem_unch : ∀ p, ¬spec.writable m a p → ¬stack e p → s18.mem.read8 p = m p := by
    intro p hnw hnst; rw [hs18_mem_eq, read8_write64_outside _ a.out hfit_out _ _ hnw, hs9_mem_out p hnst, hadm.memory p]
  have hs18_load : e.prog.CodeLoaded s18.mem := by
    refine codeLoaded_of_mem_eq hadm.loaded (fun i hi => ?_) hs18_perm hs18_lazy
    have himg : image e (e.prog.base + BitVec.ofNat 64 i) := by
      have hb : e.prog.base = e.base := by rw [hProg]; rfl
      have hlen : e.prog.code.length = bytes0.size := by rw [hProg, ofWords_code_length]; rfl
      unfold image Within; rw [hb]
      have htoNat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
        have hpl := hadm.placed; rw [hText] at hpl
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt (by rw [hlen] at hi; omega)]
      rw [htoNat, hText]; rw [hlen] at hi; omega
    rw [hs18_mem_unch _ (hadm.dataApart _ · himg) (fun hst => (hadm.stackApart _ hst).1 himg), hadm.memory]
  have hs18_read_x29 : s18.mem.read64 (s0.sp - 64#64) = s0.readReg64 (.gpr 29#5) := by
    have hr : ∀ j < 8, s18.mem.read8 (s0.sp - 64#64 + BitVec.ofNat 64 j) =
        s9.mem.read8 (s0.sp - 64#64 + BitVec.ofNat 64 j) := by
      intro j hj; rw [hs18_mem_eq]
      exact read8_write64_outside _ a.out hfit_out _ _ (fun hw => (hadm.stackApart _ (hstackIn j (by omega))).2.2 hw)
    have hreq : s18.mem.read64 (s0.sp - 64#64) = s9.mem.read64 (s0.sp - 64#64) := by
      unfold Arm64.Memory.read64
      have h0 := hr 0 (by omega); have h1 := hr 1 (by omega); have h2 := hr 2 (by omega); have h3 := hr 3 (by omega)
      have h4 := hr 4 (by omega); have h5 := hr 5 (by omega); have h6 := hr 6 (by omega); have h7 := hr 7 (by omega)
      rw [h0, h1, h2, h3, h4, h5, h6, h7]
    exact hreq.trans hs9_read_x29
  have hs18_read_x30 : s18.mem.read64 (s0.sp - 56#64) = s0.readReg64 (.gpr 30#5) := by
    have hr : ∀ j < 8, s18.mem.read8 (s0.sp - 56#64 + BitVec.ofNat 64 j) =
        s9.mem.read8 (s0.sp - 56#64 + BitVec.ofNat 64 j) := by
      intro j hj; rw [hs18_mem_eq]
      rw [bv64_sub_add_j s0.sp 64 56 8 j rfl]
      exact read8_write64_outside _ a.out hfit_out _ _ (fun hw => (hadm.stackApart _ (hstackIn (8 + j) (by omega))).2.2 hw)
    have hreq : s18.mem.read64 (s0.sp - 56#64) = s9.mem.read64 (s0.sp - 56#64) := by
      unfold Arm64.Memory.read64
      have h0 := hr 0 (by omega); have h1 := hr 1 (by omega); have h2 := hr 2 (by omega); have h3 := hr 3 (by omega)
      have h4 := hr 4 (by omega); have h5 := hr 5 (by omega); have h6 := hr 6 (by omega); have h7 := hr 7 (by omega)
      rw [h0, h1, h2, h3, h4, h5, h6, h7]
    exact hreq.trans hs9_read_x30
  -- Step 18: i18 (mov x0, #0) at +72
  have hf18 : e.prog.fetchMem s18.mem s18.pc = some i18 := by
    rw [hs18_pc, show (72#64 : BitVec 64) = BitVec.ofNat 64 (4 * 18) by decide]
    simpa [linkedWords, dec18] using hfetchAt ⟨18, by decide⟩ s18.mem hs18_load
  obtain ⟨s19, hs19_def⟩ : ∃ s19, s19 = e.prog.evalInst i18 s18 := ⟨_, rfl⟩
  have hs19_eq : s19 = (s18.writeReg64 (.gpr 0#5) 0#64).advancePC := by
    rw [hs19_def]; rfl
  have hs19_run : s19.status = .Running := by rw [hs19_eq]; exact hs18_run
  have hs19_pc : s19.pc = e.base + 76#64 := by
    have hst : s19.pc = s18.pc + 4#64 := by rw [hs19_eq]; rfl
    rw [hst, hs18_pc, bv64_add_add e.base 72#64 4#64 76#64 rfl]
  have hs19_sp : s19.sp = s0.sp - 64#64 := by rw [hs19_eq]; exact hs18_sp
  have hs19_mem : s19.mem = s18.mem := by rw [hs19_eq]; rfl
  -- Step 19: i19 (ldp x29, x30, [sp], #64) at +76
  have hf19 : e.prog.fetchMem s19.mem s19.pc = some i19 := by
    rw [hs19_pc, hs19_mem, show (76#64 : BitVec 64) = BitVec.ofNat 64 (4 * 19) by decide]
    simpa [linkedWords, dec19] using hfetchAt ⟨19, by decide⟩ s18.mem hs18_load
  have hcr19_a : s19.mem.canRead (s0.sp - 64#64) 8 = true := by
    rw [hs19_mem]; refine canRead_of_perm_mono hs18_perm hs18_lazy _ 8 ?_
    simpa using (hPermS0 0 (by omega)).1
  have hcr19_b : s19.mem.canRead (s0.sp - 56#64) 8 = true := by
    rw [hs19_mem]; refine canRead_of_perm_mono hs18_perm hs18_lazy _ 8 ?_
    rw [← bv64_sub64_add_off s0.sp 8 56 rfl]; exact (hPermS0 8 (by omega)).1
  obtain ⟨s20, hs20_def⟩ : ∃ s20, s20 = e.prog.evalInst i19 s19 := ⟨_, rfl⟩
  have hs20_eq : s20 = (((s19.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5) (s0.readReg64 (.gpr 29#5))).writeReg64
      (.gpr 30#5) (s0.readReg64 (.gpr 30#5))).advancePC := by
    rw [hs20_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i19, execLdp]
    have hspA : checkAddrSPAligned s19 (.PostIndex .sp 64#64) = true := by
      unfold checkAddrSPAligned AddrMode.baseReg; change s19.spAligned = true
      unfold Arm64.State.spAligned; rw [hs19_sp]; exact hsp64_aligned
    have hea : evalAddrMode s19 (.PostIndex .sp 64#64) = (s0.sp - 64#64, some (.sp, s0.sp)) := by
      simp [evalAddrMode, State.readReg64, hs19_sp, bv64_sub64_add64]
    have hcr19_a' : s18.mem.canRead (s0.sp - 64#64) 8 = true := hs19_mem ▸ hcr19_a
    have hcr19_b' : s18.mem.canRead (s0.sp - 56#64) 8 = true := hs19_mem ▸ hcr19_b
    simp only [hspA, hea, Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes,
      hsub64_8, hs19_mem, hcr19_a', hcr19_b', Arm64.Memory.readSized, hs18_read_x29, hs18_read_x30,
      State.writeReg, State.writeReg64]
    rfl
  have hs20_run : s20.status = .Running := by rw [hs20_eq]; exact hs19_run
  have hs20_pc : s20.pc = e.base + 80#64 := by
    have hst : s20.pc = s19.pc + 4#64 := by rw [hs20_eq]; rfl
    rw [hst, hs19_pc, bv64_add_add e.base 76#64 4#64 80#64 rfl]
  have hs20_sp : s20.sp = s0.sp := by
    rw [hs20_eq]; simp [State.advancePC, State.writeReg64]
  have hs20_mem : s20.mem = s18.mem := by rw [hs20_eq]; exact hs19_mem
  have hs20_x30 : s20.readReg64 (.gpr 30#5) = ret e := by
    rw [hs20_eq, readReg64_advancePC, writeReg64_readReg64_same _ 30#5 (by decide)]; rfl
  have hs20_x0 : s20.readReg64 (.gpr 0#5) = 0#64 := by
    rw [hs20_eq, readReg64_advancePC,
      writeReg64_readReg64_diff _ 30#5 0#5 _ (by decide),
      writeReg64_readReg64_diff _ 29#5 0#5 _ (by decide),
      writeReg64_sp_readReg64_gpr,
      hs19_eq, readReg64_advancePC, writeReg64_readReg64_same _ 0#5 (by decide)]
  have hs20_saved : ∀ k, 18 ≤ k → k ≤ 29 → s20.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hne0 : BitVec.ofNat 5 k ≠ 0#5 := by
      intro h; have ht := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at ht; omega
    have hne3 : BitVec.ofNat 5 k ≠ 3#5 := by
      intro h; have ht := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at ht; omega
    have hne9 : BitVec.ofNat 5 k ≠ 9#5 := by
      intro h; have ht := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at ht; omega
    have hne30 : BitVec.ofNat 5 k ≠ 30#5 := by
      intro h; have ht := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at ht; omega
    have hne31 : BitVec.ofNat 5 k ≠ 31#5 := by
      intro h; have ht := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at ht; omega
    by_cases hk29 : k = 29
    · subst hk29
      unfold argReg
      rw [hs20_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 30#5 29#5 _ (by decide),
        writeReg64_readReg64_same _ 29#5 (by decide)]
    · have hne29 : BitVec.ofNat 5 k ≠ 29#5 := by
        intro h; have ht := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at ht; omega
      unfold argReg
      rw [hs20_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 30#5 _ _ hne30,
        writeReg64_readReg64_diff _ 29#5 _ _ hne29, writeReg64_sp_readReg64_gpr,
        hs19_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 0#5 _ _ hne0,
        hs18_eq, readReg64_advancePC, readReg64_setMem, hs17_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 3#5 _ _ hne3,
        hs16_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 9#5 _ _ hne9,
        hs15_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 9#5 _ _ hne9]
      exact hfc2_saved k hk1 (by omega)
  -- Step 20: i20 (ret x30) at +80
  have hf20 : e.prog.fetchMem s20.mem s20.pc = some i20 := by
    rw [hs20_pc, hs20_mem, show (80#64 : BitVec 64) = BitVec.ofNat 64 (4 * 20) by decide]
    simpa [linkedWords, dec20] using hfetchAt ⟨20, by decide⟩ s18.mem hs18_load
  obtain ⟨f, hf_def⟩ : ∃ f, f = e.prog.evalInst i20 s20 := ⟨_, rfl⟩
  have hf_eq : f = s20.setPC (s20.readReg64 (.gpr 30#5)) := by rw [hf_def]; rfl
  have hf_run : f.status = .Running := by rw [hf_eq]; exact hs20_run
  have hf_pc : f.pc = ret e := by rw [hf_eq]; exact hs20_x30
  have hf_sp : f.sp = s0.sp := by rw [hf_eq]; exact hs20_sp
  have hf_mem : f.mem = s18.mem := by rw [hf_eq]; exact hs20_mem
  have hf_x0 : (f.readReg64 (argReg 0)).toNat = Status.OK := by
    change (f.readReg64 (.gpr 0#5)).toNat = Status.OK
    rw [hf_eq, readReg64_setPC, hs20_x0]; rfl
  have hf_saved : (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = s0.readReg64 (argReg k)) ∧
      f.readReg64 (argReg 18) = s0.readReg64 (argReg 18) := by
    refine ⟨fun k hk1 hk2 => ?_, ?_⟩
    · rw [hf_eq, readReg64_setPC]; exact hs20_saved k (by omega) hk2
    · rw [hf_eq, readReg64_setPC]; exact hs20_saved 18 (by omega) (by omega)
  -- Compose DWalk
  have hwC2_mk : DWalk (Arm64.Program.ofWords c1Base Lantern.Models.ARM64.lantern_u256_lo.words0.toList) e.mkEvent 0 s14 fc2 evsC2 := by
    rw [hMkEv]
    exact dwalk_u256_to_caller hwC2 (fun ev hev => (hevsC2_info ev hev).2)
  have hwC1_mk : DWalk (Arm64.Program.ofWords c1Base Lantern.Models.ARM64.lantern_u256_lo.words0.toList) e.mkEvent 0 s7 fc1 evsC1 := by
    rw [hMkEv]
    exact dwalk_u256_to_caller hwC1 (fun ev hev => (hevsC1_info ev hev).2)
  have hw20 : DWalk e.prog e.mkEvent 0 s20 f [e.mkEvent i20 s20] :=
    hf_def ▸ .last hs20_run hf20 (by simp [i20, isReturn]) (hf_def ▸ hf_run)
  have hw19 := dwalk_flat_step_eq hs20_def hs19_run hf19 (by simp [i19, isReturn]) (by simp [i19, isCall]) hw20
  have hw18 := dwalk_flat_step_eq hs19_def hs18_run hf18 (by simp [i18, isReturn]) (by simp [i18, isCall]) hw19
  have hw17 := dwalk_flat_step_eq hs18_def hs17_run hf17 (by simp [i17, isReturn]) (by simp [i17, isCall]) hw18
  have hw16 := dwalk_flat_step_eq hs17_def hs16_run hf16 (by simp [i16, isReturn]) (by simp [i16, isCall]) hw17
  have hw15 := dwalk_flat_step_eq hs16_def hs15_run hf15 (by simp [i15, isReturn]) (by simp [i15, isCall]) hw16
  have hw14 := dwalk_flat_step_eq hs15_def hfc2_run hf14 (by simp [i14, isReturn]) (by simp [i14, isCall]) hw15
  have hwC2_lifted : DWalk e.prog e.mkEvent 1 s14 f (evsC2 ++ [e.mkEvent i14 fc2, e.mkEvent i15 s15,
      e.mkEvent i16 s16, e.mkEvent i17 s17, e.mkEvent i18 s18, e.mkEvent i19 s19, e.mkEvent i20 s20]) := by
    rw [hProg]; exact dwalk_compose_call (Nat.le_refl 1) hwC2_mk (by rw [← hProg]; exact hw14)
  have hw13 : DWalk e.prog e.mkEvent 0 s13 f (e.mkEvent i13 s13 :: (evsC2 ++ [e.mkEvent i14 fc2,
      e.mkEvent i15 s15, e.mkEvent i16 s16, e.mkEvent i17 s17, e.mkEvent i18 s18, e.mkEvent i19 s19, e.mkEvent i20 s20])) :=
    .step hs13_run hf13 (by simp [i13, isReturn]) (by rw [depthAfter_call 0 (by simp [i13, isCall])]; exact hs14_def ▸ hwC2_lifted)
  have hw12 := dwalk_flat_step_eq hs13_def hs12_run hf12 (by simp [i12, isReturn]) (by simp [i12, isCall]) hw13
  have hw11 := dwalk_flat_step_eq hs12_def hs11_run hf11 (by simp [i11, isReturn]) (by simp [i11, isCall]) hw12
  have hw10 := dwalk_flat_step_eq hs11_def hs10_run hf10 (by simp [i10, isReturn]) (by simp [i10, isCall]) hw11
  have hw9  := dwalk_flat_step_eq hs10_def hs9_run  hf9  (by simp [i9,  isReturn]) (by simp [i9,  isCall]) hw10
  have hw8  := dwalk_flat_step_eq hs9_def  hs8_run  hf8  (by simp [i8,  isReturn]) (by simp [i8,  isCall]) hw9
  have hw7  := dwalk_flat_step_eq hs8_def  hfc1_run hf7  (by simp [i7,  isReturn]) (by simp [i7,  isCall]) hw8
  have hwC1_lifted : DWalk e.prog e.mkEvent 1 s7 f (evsC1 ++ (e.mkEvent i7 fc1 :: e.mkEvent i8 s8 ::
      e.mkEvent i9 s9 :: e.mkEvent i10 s10 :: e.mkEvent i11 s11 :: e.mkEvent i12 s12 :: e.mkEvent i13 s13 ::
      (evsC2 ++ [e.mkEvent i14 fc2, e.mkEvent i15 s15, e.mkEvent i16 s16, e.mkEvent i17 s17,
        e.mkEvent i18 s18, e.mkEvent i19 s19, e.mkEvent i20 s20]))) := by
    rw [hProg]; exact dwalk_compose_call (Nat.le_refl 1) hwC1_mk (by rw [← hProg]; exact hw7)
  have hw6 : DWalk e.prog e.mkEvent 0 s6 f (e.mkEvent i6 s6 :: (evsC1 ++ (e.mkEvent i7 fc1 :: e.mkEvent i8 s8 ::
      e.mkEvent i9 s9 :: e.mkEvent i10 s10 :: e.mkEvent i11 s11 :: e.mkEvent i12 s12 :: e.mkEvent i13 s13 ::
      (evsC2 ++ [e.mkEvent i14 fc2, e.mkEvent i15 s15, e.mkEvent i16 s16, e.mkEvent i17 s17,
        e.mkEvent i18 s18, e.mkEvent i19 s19, e.mkEvent i20 s20])))) :=
    .step hs6_run hf6 (by simp [i6, isReturn]) (by rw [depthAfter_call 0 (by simp [i6, isCall])]; exact hs7_def ▸ hwC1_lifted)
  have hw5 := dwalk_flat_step_eq hs6_def hs5_run hf5 (by simp [i5, isReturn]) (by simp [i5, isCall]) hw6
  have hw4 := dwalk_flat_step_eq hs5_def hs4_run hf4 (by simp [i4, isReturn]) (by simp [i4, isCall]) hw5
  have hw3 := dwalk_flat_step_eq hs4_def hs3_run hf3 (by simp [i3, isReturn]) (by simp [i3, isCall]) hw4
  have hw2 := dwalk_flat_step_eq hs3_def hs2_run hf2 (by simp [i2, isReturn]) (by simp [i2, isCall]) hw3
  have hw1 := dwalk_flat_step_eq hs2_def hs1_run hf1 (by simp [i1, isReturn]) (by simp [i1, isCall]) hw2
  have hw0 := dwalk_flat_step_eq hs1_def hadm.running hf0 (by simp [i0, isReturn]) (by simp [i0, isCall]) hw1
  let evsMid : List Event :=
    [e.mkEvent i7 fc1, e.mkEvent i8 s8, e.mkEvent i9 s9, e.mkEvent i10 s10,
     e.mkEvent i11 s11, e.mkEvent i12 s12, e.mkEvent i13 s13]
  let evsEnd : List Event :=
    [e.mkEvent i14 fc2, e.mkEvent i15 s15, e.mkEvent i16 s16, e.mkEvent i17 s17,
     e.mkEvent i18 s18, e.mkEvent i19 s19, e.mkEvent i20 s20]
  let evsPre : List Event :=
    [e.mkEvent i0 s0, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3,
     e.mkEvent i4 s4, e.mkEvent i5 s5, e.mkEvent i6 s6]
  let evs := evsPre ++ (evsC1 ++ (evsMid ++ (evsC2 ++ evsEnd)))
  -- Event descriptions
  have ha0 : e.mkEvent i0 s0 = ⟨s0.pc, s0.sp,
      [{ write := true, address := s0.sp - 64#64, bytes := 8 },
       { write := true, address := s0.sp - 56#64, bytes := 8 }], none⟩ := by
    have h0a := bv64_add_neg64_add8 s0.sp
    rw [hMkEv]; simp [mkEvent, i0, dataAccesses, evalAddrMode, State.readReg64, MemWidth.bytes]
    exact ⟨h0a.1, h0a.2⟩
  have ha1 : e.mkEvent i1 s1 = { pc := s1.pc, low := s1.sp, accesses := [], target := none } := by rw [hMkEv]; rfl
  have ha2 : e.mkEvent i2 s2 = ⟨s2.pc, s2.sp,
      [{ write := true, address := s0.sp - 48#64, bytes := 8 },
       { write := true, address := s0.sp - 40#64, bytes := 8 }], none⟩ := by
    rw [hMkEv]; simp [mkEvent, i2, dataAccesses, evalAddrMode, State.readReg64, hs2_sp, hsub64_16, hsub48_8, MemWidth.bytes]
  have ha3 : e.mkEvent i3 s3 = ⟨s3.pc, s3.sp,
      [{ write := true, address := s0.sp - 32#64, bytes := 8 },
       { write := true, address := s0.sp - 24#64, bytes := 8 }], none⟩ := by
    rw [hMkEv]; simp [mkEvent, i3, dataAccesses, evalAddrMode, State.readReg64, hs3_sp, hsub64_32, hsub32_8, MemWidth.bytes]
  have ha4 : e.mkEvent i4 s4 = { pc := s4.pc, low := s4.sp, accesses := [], target := none } := by rw [hMkEv]; rfl
  have ha5 : e.mkEvent i5 s5 = { pc := s5.pc, low := s5.sp, accesses := [], target := none } := by rw [hMkEv]; rfl
  have ha6 : e.mkEvent i6 s6 = { pc := s6.pc, low := s6.sp, accesses := [], target := some c1Base } := by
    rw [hMkEv]; simp only [mkEvent, i6, dataAccesses]
    have ht : s6.pc + ((callImm (e.base + 24#64) c1Base).signExtend 64 <<< 2) = c1Base := by
      rw [hs6_pc]; exact callReach_eq _ _ hReach1
    rw [ht]
  have ha7 : e.mkEvent i7 fc1 = { pc := fc1.pc, low := fc1.sp, accesses := [], target := none } := by rw [hMkEv]; rfl
  have ha8 : e.mkEvent i8 s8 = ⟨s8.pc, s8.sp,
      [{ write := true, address := s0.sp - 16#64, bytes := 8 }], none⟩ := by
    rw [hMkEv]; simp [mkEvent, i8, dataAccesses, evalAddrMode, State.readReg64, hs8_sp, hsub64_48, MemWidth.bytes]
  have ha9 : e.mkEvent i9 s9 = ⟨s9.pc, s9.sp,
      [{ write := false, address := s0.sp - 40#64, bytes := 8 }], none⟩ := by
    rw [hMkEv]; simp [mkEvent, i9, dataAccesses, evalAddrMode, State.readReg64, hs9_sp, hsub64_24, MemWidth.bytes]
  have ha10 : e.mkEvent i10 s10 = { pc := s10.pc, low := s10.sp, accesses := [], target := none } := by rw [hMkEv]; rfl
  have ha11 : e.mkEvent i11 s11 = ⟨s11.pc, s11.sp,
      [{ write := false, address := s0.sp - 32#64, bytes := 8 }], none⟩ := by
    rw [hMkEv]; simp [mkEvent, i11, dataAccesses, evalAddrMode, State.readReg64, hs11_sp, hsub64_32, MemWidth.bytes]
  have ha12 : e.mkEvent i12 s12 = { pc := s12.pc, low := s12.sp, accesses := [], target := none } := by rw [hMkEv]; rfl
  have ha13 : e.mkEvent i13 s13 = { pc := s13.pc, low := s13.sp, accesses := [], target := some c1Base } := by
    rw [hMkEv]; simp only [mkEvent, i13, dataAccesses]
    have ht : s13.pc + ((callImm (e.base + 52#64) c1Base).signExtend 64 <<< 2) = c1Base := by
      rw [hs13_pc]; exact callReach_eq _ _ hReach2
    rw [ht]
  have ha14 : e.mkEvent i14 fc2 = ⟨fc2.pc, fc2.sp,
      [{ write := false, address := s0.sp - 16#64, bytes := 8 }], none⟩ := by
    rw [hMkEv]; simp [mkEvent, i14, dataAccesses, evalAddrMode, State.readReg64, hfc2_sp, hsub64_48, MemWidth.bytes]
  have ha15 : e.mkEvent i15 s15 = { pc := s15.pc, low := s15.sp, accesses := [], target := none } := by rw [hMkEv]; rfl
  have ha16 : e.mkEvent i16 s16 = ⟨s16.pc, s16.sp,
      [{ write := false, address := s0.sp - 24#64, bytes := 8 }], none⟩ := by
    rw [hMkEv]; simp [mkEvent, i16, dataAccesses, evalAddrMode, State.readReg64, hs16_sp, hsub64_40, MemWidth.bytes]
  have ha17 : e.mkEvent i17 s17 = ⟨s17.pc, s17.sp,
      [{ write := true, address := addr a.out, bytes := 8 }], none⟩ := by
    have hs17_r3 : s17.regs.read 3#5 = addr a.out := hs17_x3
    rw [hMkEv]; simp [mkEvent, i17, dataAccesses, evalAddrMode, State.readReg64, hs17_r3, MemWidth.bytes]
  have ha18 : e.mkEvent i18 s18 = { pc := s18.pc, low := s18.sp, accesses := [], target := none } := by rw [hMkEv]; rfl
  have ha19 : e.mkEvent i19 s19 = ⟨s19.pc, s19.sp,
      [{ write := false, address := s0.sp - 64#64, bytes := 8 },
       { write := false, address := s0.sp - 56#64, bytes := 8 }], none⟩ := by
    rw [hMkEv]; simp [mkEvent, i19, dataAccesses, evalAddrMode, State.readReg64, hs19_sp, hsub64_8, MemWidth.bytes]
  have ha20 : e.mkEvent i20 s20 = { pc := s20.pc, low := s20.sp, accesses := [], target := none } := by rw [hMkEv]; rfl
  have hHoldsOut : HoldsU64 f.mem.read8 a.out (if expectedValid m a then 1 else 0) := by
    rw [hf_mem, hs18_mem_eq]
    have hv : (if expectedValid m a then (1#64 : BitVec 64) else 0#64).toNat =
        if expectedValid m a then 1 else 0 := by cases expectedValid m a <;> decide
    have h0 := holdsU64_write64 s9.mem a.out hfit_out (if expectedValid m a then 1#64 else 0#64) (by
      cases expectedValid m a
      · left; decide
      · right; decide)
    rwa [hv] at h0
  have hUnch : ∀ p, ¬spec.writable m a p → ¬stack e p → f.mem.read8 p = m p := by
    intro p hnw hnst; rw [hf_mem]; exact hs18_mem_unch p hnw hnst
  have hDataR : dataBytes e false evs =
      (limbsReadsFrom 3 m (blockU256Args a) ++ limbsReadsFrom 3 m (parentU256Args a)).filter
        (nonStackImageFilter e) := by
    have hfilt_stack : ∀ (off : Nat), off + 8 ≤ 64 →
        (DataAccess.addresses ⟨false, s0.sp - BitVec.ofNat 64 (64 - off), 8⟩).filter
          (nonStackImageFilter e) = [] := by
      intro off hoff
      rw [← bv64_sub64_add_off s0.sp off (64 - off) (by omega)]
      exact hStackFilter off 8 hoff
    have hf64 := hfilt_stack 0 (by omega)
    have hf56 := hfilt_stack 8 (by omega)
    have hf40 := hfilt_stack 24 (by omega)
    have hf32 := hfilt_stack 32 (by omega)
    have hf24 := hfilt_stack 40 (by omega)
    have hf16 := hfilt_stack 48 (by omega)
    simp only [Nat.sub_zero, show 64 - 8 = 56 by decide, show 64 - 24 = 40 by decide,
      show 64 - 32 = 32 by decide, show 64 - 40 = 24 by decide, show 64 - 48 = 16 by decide] at hf64 hf56 hf40 hf32 hf24 hf16
    change (((evs.flatMap Event.accesses).filter (fun da => da.write == false)).flatMap DataAccess.addresses).filter
        (nonStackImageFilter e) = _
    dsimp only [evs, evsPre, evsMid, evsEnd]
    simp only [List.flatMap_append, List.filter_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.nil_append, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10,
      ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19, ha20, List.filter_cons, List.filter_nil]
    rw [hC1_rd, hC2_rd, hb1_congr.1, hb2_congr.1]
    simp only [Bool.true_beq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append]
    rw [hf40, hf32, hf16, hf24, hf64, hf56]
    simp [c1Args, c2Args]
  have hDataW : dataBytes e true evs =
      ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j)).filter
        (nonStackImageFilter e) := by
    have hfilt_stack : ∀ (off : Nat), off + 8 ≤ 64 →
        (DataAccess.addresses ⟨true, s0.sp - BitVec.ofNat 64 (64 - off), 8⟩).filter
          (nonStackImageFilter e) = [] := by
      intro off hoff
      rw [← bv64_sub64_add_off s0.sp off (64 - off) (by omega)]
      exact hStackFilter off 8 hoff
    have hf64 := hfilt_stack 0 (by omega)
    have hf56 := hfilt_stack 8 (by omega)
    have hf48 := hfilt_stack 16 (by omega)
    have hf40 := hfilt_stack 24 (by omega)
    have hf32 := hfilt_stack 32 (by omega)
    have hf24 := hfilt_stack 40 (by omega)
    have hf16 := hfilt_stack 48 (by omega)
    simp only [Nat.sub_zero, show 64 - 8 = 56 by decide, show 64 - 16 = 48 by decide,
      show 64 - 24 = 40 by decide, show 64 - 32 = 32 by decide, show 64 - 40 = 24 by decide,
      show 64 - 48 = 16 by decide] at hf64 hf56 hf48 hf40 hf32 hf24 hf16
    change (((evs.flatMap Event.accesses).filter (fun da => da.write == true)).flatMap DataAccess.addresses).filter
        (nonStackImageFilter e) = _
    dsimp only [evs, evsPre, evsMid, evsEnd]
    simp only [List.flatMap_append, List.filter_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.nil_append, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10,
      ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19, ha20, List.filter_cons, List.filter_nil]
    rw [hC1_wr, hC2_wr]
    simp only [Bool.false_beq, beq_self_eq_true, ↓reduceIte,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append]
    rw [hf64, hf56, hf48, hf40, hf32, hf24, hf16]
    simp [DataAccess.addresses]
  have hCalls : calls e evs = ["lantern_u256_lo", "lantern_u256_lo"] := by
    unfold calls
    have hc1_fm : evsC1.filterMap (fun ev => ev.target.map e.calleeName) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro ev hev; simp [(hevsC1_info ev hev).2]
    have hc2_fm : evsC2.filterMap (fun ev => ev.target.map e.calleeName) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro ev hev; simp [(hevsC2_info ev hev).2]
    dsimp only [evs, evsPre, evsMid, evsEnd]
    simp [List.filterMap_append, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10,
      ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19, ha20, hc1_fm, hc2_fm, hC1Name]
  have hStack : stackUse e evs ≤ 64 := by
    apply stackUse_le_of_all
    intro ev hev
    dsimp only [evs, evsPre, evsMid, evsEnd] at hev
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hev1 |
        (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hev2 |
        (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · rw [ha0, sub_self_toNat]; omega
    · rw [ha1, hs1_sp, bv64_sub64_sub_self_toNat s0.sp hsp64]; omega
    · rw [ha2, hs2_sp, bv64_sub64_sub_self_toNat s0.sp hsp64]; omega
    · rw [ha3, hs3_sp, bv64_sub64_sub_self_toNat s0.sp hsp64]; omega
    · rw [ha4, hs4_sp, bv64_sub64_sub_self_toNat s0.sp hsp64]; omega
    · rw [ha5, hs5_sp, bv64_sub64_sub_self_toNat s0.sp hsp64]; omega
    · rw [ha6, hs6_sp, bv64_sub64_sub_self_toNat s0.sp hsp64]; omega
    · rw [(hevsC1_info ev hev1).1, hs7_sp, bv64_sub64_sub_self_toNat s0.sp hsp64]; omega
    · rw [ha7, hfc1_sp, bv64_sub64_sub_self_toNat s0.sp hsp64]; omega
    · rw [ha8, hs8_sp, bv64_sub64_sub_self_toNat s0.sp hsp64]; omega
    · rw [ha9, hs9_sp, bv64_sub64_sub_self_toNat s0.sp hsp64]; omega
    · rw [ha10, hs10_sp, bv64_sub64_sub_self_toNat s0.sp hsp64]; omega
    · rw [ha11, hs11_sp, bv64_sub64_sub_self_toNat s0.sp hsp64]; omega
    · rw [ha12, hs12_sp, bv64_sub64_sub_self_toNat s0.sp hsp64]; omega
    · rw [ha13, hs13_sp, bv64_sub64_sub_self_toNat s0.sp hsp64]; omega
    · rw [(hevsC2_info ev hev2).1, hs14_sp, bv64_sub64_sub_self_toNat s0.sp hsp64]; omega
    · rw [ha14, hfc2_sp, bv64_sub64_sub_self_toNat s0.sp hsp64]; omega
    · rw [ha15, hs15_sp, bv64_sub64_sub_self_toNat s0.sp hsp64]; omega
    · rw [ha16, hs16_sp, bv64_sub64_sub_self_toNat s0.sp hsp64]; omega
    · rw [ha17, hs17_sp, bv64_sub64_sub_self_toNat s0.sp hsp64]; omega
    · rw [ha18, hs18_sp, bv64_sub64_sub_self_toNat s0.sp hsp64]; omega
    · rw [ha19, hs19_sp, bv64_sub64_sub_self_toNat s0.sp hsp64]; omega
    · rw [ha20, hs20_sp, sub_self_toNat]; omega
  have hLen : evs.length = 23 + limbsStepsFrom 3 m (blockU256Args a) + limbsStepsFrom 3 m (parentU256Args a) := by
    dsimp only [evs, evsPre, evsMid, evsEnd]
    simp only [List.length_append, List.length_cons, List.length_nil]
    rw [hC1_len, hC2_len, hb1_congr.2, hb2_congr.2]
    dsimp only [c1Args, c2Args]
    omega
  have hReads : ∀ p ∈ (project e f evs).reads, spec.readable m a p ∨ spec.writable m a p := by
    intro p hp
    change p ∈ dataBytes e false evs at hp
    rw [hDataR] at hp
    simp only [List.mem_filter, List.mem_append] at hp
    left
    rcases hp.1 with hp1 | hp2
    · exact @blockU256Args_readable m a hent p (limbsReadsFrom_readable 3 (by decide) m (blockU256Args a) (@blockU256Args_entry m a hent) p hp1)
    · exact @parentU256Args_readable m a hent p (limbsReadsFrom_readable 3 (by decide) m (parentU256Args a) (@parentU256Args_entry m a hent) p hp2)
  have hWrites : ∀ p ∈ (project e f evs).writes, spec.writable m a p := by
    intro p hp
    change p ∈ dataBytes e true evs at hp
    rw [hDataW] at hp
    simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
    change Within a.out 8 (addr a.out + BitVec.ofNat 64 j)
    simpa using addr_within_sub (off := 0) hfit_out (by omega) hj
  have hStepBound : (project e f evs).steps ≤ stepBound m a := by
    change evs.length ≤ stepBound m a
    rw [hLen, stepBound]
    have h1 := limbsStepsFrom_le 3 m (blockU256Args a)
    have h2 := limbsStepsFrom_le 3 m (parentU256Args a)
    omega
  refine ⟨f, evs, hw0, ?_, ⟨hf_pc, hf_sp, hf_saved.1, hf_saved.2⟩, hDataR, hDataW, hCalls, hLen⟩
  exact
    { result := ⟨hf_x0, hHoldsOut⟩
      writes := fun p hp => Or.inl (hWrites p hp)
      reads := fun p hp => match hReads p hp with | Or.inl h => Or.inl h | Or.inr h => Or.inr (Or.inl h)
      unchanged := fun p hnw _ hnst => hUnch p hnw hnst
      rollback := fun _ p hst => False.elim hst
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by
        change c ∈ calls e evs at hc
        rw [hCalls] at hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> decide
      effects := rfl
      stack := hStack
      steps := hStepBound }

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm⟩
  obtain ⟨f, evs, hw, hguar, hret, _⟩ := eval_fn e m a hent hfix hadm
  refine ⟨⟨f, project e f evs, evs, hw, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hw', hproj⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw hw'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1⟩ ⟨hfix2, hadm2⟩ hpub hnonsec hex1 hex2
  change Lantern.Proofs.ARM64.Contract.Env at e₁ e₂
  obtain ⟨_, evs₁, hw₁, _, _, hR1, hW1, hC1, hL1⟩ := eval_fn e₁ m₁ a hent1 hfix1 hadm1
  obtain ⟨_, evs₂, hw₂, _, _, hR2, hW2, hC2, hL2⟩ := eval_fn e₂ m₂ a hent2 hfix2 hadm2
  rcases hex1 with ⟨evs1', hw1', rfl⟩
  rcases hex2 with ⟨evs2', hw2', rfl⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw₁ hw1'
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw₂ hw2'
  have hAgree1 : ∀ p, U256Lo.spec.readable m₁ (blockU256Args a) p → m₁ p = m₂ p :=
    fun p hp => hnonsec p (@blockU256Args_readable m₁ a hent1 p hp) (fun h => False.elim h)
  have hAgree2 : ∀ p, U256Lo.spec.readable m₁ (parentU256Args a) p → m₁ p = m₂ p :=
    fun p hp => hnonsec p (@parentU256Args_readable m₁ a hent1 p hp) (fun h => False.elim h)
  have hb1 := limbsFrom_congr 3 (by decide) (@blockU256Args_entry m₁ a hent1) hAgree1
  have hb2 := limbsFrom_congr 3 (by decide) (@parentU256Args_entry m₁ a hent1) hAgree2
  have hfilt : ∀ (l : List Lantern.Reference.Address),
      l.filter (nonStackImageFilter e₁) = l.filter (nonStackImageFilter e₂) := by
    intro l
    apply List.filter_congr
    intro p _
    have hstk : stack e₁ p ↔ stack e₂ p := by
      unfold stack
      rw [hpub.2.2.2.1, hpub.2.2.2.2.2.1]
    have himg : image e₁ p ↔ image e₂ p := by
      unfold image
      rw [hpub.1, hpub.2.1]
    simp only [nonStackImageFilter]
    have hd1 : decide (stack e₁ p) = decide (stack e₂ p) := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]; exact hstk
    have hd2 : decide (image e₁ p) = decide (image e₂ p) := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]; exact himg
    rw [hd1, hd2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change dataBytes e₁ false evs₁ = dataBytes e₂ false evs₂
    rw [hR1, hR2, hb1.1, hb2.1]; exact hfilt _
  · change dataBytes e₁ true evs₁ = dataBytes e₂ true evs₂
    rw [hW1, hW2]; exact hfilt _
  · change calls e₁ evs₁ = calls e₂ evs₂
    rw [hC1, hC2]
  · rfl
  · change evs₁.length = evs₂.length
    rw [hL1, hL2, hb1.2, hb2.2]

section Witness

private def wBase : BitVec 64 := 0x1000#64
private def wC1Base : BitVec 64 := 0x2000#64
private def wSp : BitVec 64 := 0x400000#64
private def wArgs : Args := ⟨0x200000, 0x200100, 0x201000, 0x202000⟩

private def wProg : Arm64.Program := Arm64.Program.ofWords wBase (linkedWords wBase wC1Base)
private def wC1Prog : Arm64.Program :=
  Arm64.Program.ofWords wC1Base Lantern.Models.ARM64.lantern_u256_lo.words0.toList

private def wMem : Arm64.Memory :=
  { cells := fun p =>
      if Within wArgs.block powBlockBytes p then some (some Perm.rw, 0#8)
      else if Within wArgs.parent powBlockBytes p then some (some Perm.rw, 0#8)
      else if Within wArgs.config configSize p then some (some Perm.rw, 0#8)
      else if Within wArgs.out 8 p then some (some Perm.rw, 0#8)
      else if Within (wSp.toNat - 64) 64 p then some (some Perm.rw, 0#8)
      else if Within wC1Base.toNat Lantern.Models.ARM64.lantern_u256_lo.bytes0.size p then
        (mkCodeMem wC1Base wC1Prog).cells p
      else (mkCodeMem wBase wProg).cells p }

private def wState : Arm64.State :=
  let s0 : Arm64.State := { (default : Arm64.State) with mem := wMem }
  let s1 := s0.writeReg64 (argReg 0) (addr wArgs.block)
  let s2 := s1.writeReg64 (argReg 1) (addr wArgs.parent)
  let s3 := s2.writeReg64 (argReg 2) (addr wArgs.config)
  let s4 := s3.writeReg64 (argReg 3) (addr wArgs.out)
  let s5 := s4.writeReg64 .sp wSp
  { s5 with pc := wBase }

private def wEnv : Contract.Env where
  state := wState
  prog := wProg
  base := wBase
  textBytes := bytes0.size
  calleeName _ := "lantern_u256_lo"
  mkEvent := mkEvent
  stackBytes := 64
  entryOffset := 0

private theorem wProg_loaded : wProg.CodeLoaded wMem := by
  let arr := (linkedWords wBase wC1Base).toArray
  have hbaseLoad := mkCodeMem_codeLoaded wBase arr (by decide) (by decide)
  have heqProg : Arm64.Program.ofWords wBase arr.toList = wProg := rfl
  rw [heqProg] at hbaseLoad
  rw [Arm64.Program.CodeLoaded] at hbaseLoad ⊢
  refine ⟨hbaseLoad.1, hbaseLoad.2.1, fun i hi => ?_⟩
  have hi84 : i < 84 := by
    have hlen : wProg.code.length = 84 := by rw [wProg, ofWords_code_length]; rfl
    rwa [hlen] at hi
  have haddr : (wProg.base + BitVec.ofNat 64 i).toNat = 0x1000 + i := by
    change (wBase + BitVec.ofNat 64 i).toNat = 0x1000 + i
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      show wBase.toNat = 0x1000 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hc1 : ¬Within wArgs.block powBlockBytes (wProg.base + BitVec.ofNat 64 i) := by
    unfold Within wArgs powBlockBytes; dsimp only; rw [haddr]; omega
  have hc2 : ¬Within wArgs.parent powBlockBytes (wProg.base + BitVec.ofNat 64 i) := by
    unfold Within wArgs powBlockBytes; dsimp only; rw [haddr]; omega
  have hc3 : ¬Within wArgs.config configSize (wProg.base + BitVec.ofNat 64 i) := by
    unfold Within wArgs configSize; dsimp only; rw [haddr]; omega
  have hc4 : ¬Within wArgs.out 8 (wProg.base + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc5 : ¬Within (wSp.toNat - 64) 64 (wProg.base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wSp.toNat = 0x400000 from rfl]; omega
  have hc6 : ¬Within wC1Base.toNat Lantern.Models.ARM64.lantern_u256_lo.bytes0.size
      (wProg.base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC1Base.toNat = 0x2000 from rfl]; omega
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
    Lantern.Models.ARM64.lantern_u256_lo.words0 (by decide) (by decide)
  have heqProg : Arm64.Program.ofWords wC1Base
      Lantern.Models.ARM64.lantern_u256_lo.words0.toList = wC1Prog := rfl
  rw [heqProg] at hbaseLoad
  rw [Arm64.Program.CodeLoaded] at hbaseLoad ⊢
  refine ⟨hbaseLoad.1, hbaseLoad.2.1, fun i hi => ?_⟩
  have hi48 : i < 48 := by
    have hlen : wC1Prog.code.length = 48 := by rw [wC1Prog, ofWords_code_length]; rfl
    rwa [hlen] at hi
  have haddr : (wC1Prog.base + BitVec.ofNat 64 i).toNat = 0x2000 + i := by
    change (wC1Base + BitVec.ofNat 64 i).toNat = 0x2000 + i
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      show wC1Base.toNat = 0x2000 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hc1 : ¬Within wArgs.block powBlockBytes (wC1Prog.base + BitVec.ofNat 64 i) := by
    unfold Within wArgs powBlockBytes; dsimp only; rw [haddr]; omega
  have hc2 : ¬Within wArgs.parent powBlockBytes (wC1Prog.base + BitVec.ofNat 64 i) := by
    unfold Within wArgs powBlockBytes; dsimp only; rw [haddr]; omega
  have hc3 : ¬Within wArgs.config configSize (wC1Prog.base + BitVec.ofNat 64 i) := by
    unfold Within wArgs configSize; dsimp only; rw [haddr]; omega
  have hc4 : ¬Within wArgs.out 8 (wC1Prog.base + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [haddr]; omega
  have hc5 : ¬Within (wSp.toNat - 64) 64 (wC1Prog.base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wSp.toNat = 0x400000 from rfl]; omega
  have hc6 : Within wC1Base.toNat Lantern.Models.ARM64.lantern_u256_lo.bytes0.size
      (wC1Prog.base + BitVec.ofNat 64 i) := by
    unfold Within; rw [haddr, show wC1Base.toNat = 0x2000 from rfl]
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi48 _⟩
  have hpt := hbaseLoad.2.2 i hi
  have hcell : wMem.cells (wC1Prog.base + BitVec.ofNat 64 i) =
      (mkCodeMem wC1Base wC1Prog).cells (wC1Prog.base + BitVec.ofNat 64 i) := by
    simp [wMem, hc1, hc2, hc3, hc4, hc5, hc6]
  change wMem.read8 (wC1Prog.base + BitVec.ofNat 64 i) = wC1Prog.code[i] ∧
    wMem.perm (wC1Prog.base + BitVec.ofNat 64 i) = some Perm.rx ∧
    wMem.isLazyFree (wC1Prog.base + BitVec.ofNat 64 i) = false
  exact ⟨by rw [Arm64.Memory.read8, hcell]; exact hpt.1,
    by rw [Arm64.Memory.perm, hcell]; exact hpt.2.1,
    by rw [Arm64.Memory.isLazyFree, hcell]; exact hpt.2.2⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨wEnv, wMem.read8, wArgs, ?_, ?_, ?_⟩
  · show entry wMem.read8 wArgs
    unfold entry Fits Apart wArgs powBlockBytes configSize
    decide
  · refine ⟨rfl, rfl, rfl, wC1Base, rfl, ?_, ?_, rfl, ?_, fun p hp => ?_⟩
    · unfold CallReach callImm; decide
    · unfold CallReach callImm; decide
    · rw [show wEnv.state.mem = wMem from rfl]; exact wC1Prog_loaded
    · unfold stack wEnv wState
      simp [Arm64.State.writeReg64, wSp]
      unfold Within at hp; rw [show wC1Base.toNat = 0x2000 from rfl] at hp
      change 0x2000 ≤ p.toNat ∧ p.toNat < 0x2000 + 48 at hp; omega
  · refine
      { loaded := by rw [show wEnv.prog = wProg from rfl, show wEnv.state.mem = wMem from rfl]; exact wProg_loaded
        placed := by decide
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := fun i hi => by
          match i with
          | 0 => rfl
          | 1 => rfl
          | 2 => rfl
          | 3 => rfl
        argFit := fun v hv => by
          simp only [argsList, wArgs, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl <;> decide
        spAligned := by decide
        stackBytes := rfl
        stackRoom := by decide
        stackApart := ?_
        dataApart := ?_
        stackPerm := ?_
        readPerm := ?_
        writePerm := ?_ }
    · intro p hp
      unfold stack wEnv wState at hp
      simp only [Arm64.State.writeReg64, wSp] at hp
      change wSp.toNat - 64 ≤ p.toNat ∧ p.toNat < wSp.toNat at hp
      have hsp : wSp.toNat = 0x400000 := rfl
      rw [hsp] at hp
      refine ⟨?_, ?_, ?_⟩
      · intro hc; unfold image Within wEnv at hc
        rw [show wBase.toNat = 0x1000 from rfl] at hc
        change 0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 84 at hc; omega
      · intro hr; dsimp only [spec, readable] at hr
        rcases hr with hr | hr | hr
        · unfold Within wArgs powBlockBytes at hr; dsimp only at hr; omega
        · unfold Within wArgs powBlockBytes at hr; dsimp only at hr; omega
        · unfold Within wArgs configSize at hr; dsimp only at hr; omega
      · intro hw; change Within wArgs.out 8 p at hw; unfold Within wArgs at hw; dsimp only at hw; omega
    · intro p hp hc
      change Within wArgs.out 8 p at hp; unfold Within wArgs at hp; dsimp only at hp
      unfold image Within wEnv at hc
      rw [show wBase.toNat = 0x1000 from rfl] at hc
      change 0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 84 at hc; omega
    · intro p hp
      unfold stack wEnv wState at hp
      simp only [Arm64.State.writeReg64, wSp] at hp
      change wSp.toNat - 64 ≤ p.toNat ∧ p.toNat < wSp.toNat at hp
      have hsp : wSp.toNat = 0x400000 := rfl
      rw [hsp] at hp
      have h1 : ¬Within wArgs.block powBlockBytes p := by unfold Within wArgs powBlockBytes; dsimp only; omega
      have h2 : ¬Within wArgs.parent powBlockBytes p := by unfold Within wArgs powBlockBytes; dsimp only; omega
      have h3 : ¬Within wArgs.config configSize p := by unfold Within wArgs configSize; dsimp only; omega
      have h4 : ¬Within wArgs.out 8 p := by unfold Within wArgs; dsimp only; omega
      have h5 : Within (wSp.toNat - 64) 64 p := by unfold Within; rw [hsp]; exact hp
      have hcell : wMem.cells p = some (some Perm.rw, 0#8) := by simp [wMem, h1, h2, h3, h4, h5]
      have hmRw : wEnv.state.mem.perm p = some Perm.rw ∧ wEnv.state.mem.isLazyFree p = false := by
        rw [show wEnv.state.mem = wMem from rfl]
        exact ⟨by simp [Arm64.Memory.perm, hcell]; rfl, by simp [Arm64.Memory.isLazyFree, hcell]; rfl⟩
      refine ⟨?_, ?_⟩
      · simp [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
          hmRw.1, hmRw.2]; decide
      · simp [Arm64.Memory.canWrite, Arm64.Memory.allPerm, hmRw.1]; decide
    · intro p hp
      dsimp only [spec, readable] at hp
      rcases hp with hp | hp | hp
      · have h1 : Within wArgs.block powBlockBytes p := hp
        have hcell : wMem.cells p = some (some Perm.rw, 0#8) := by simp [wMem, h1]
        have hmRw : wEnv.state.mem.perm p = some Perm.rw ∧ wEnv.state.mem.isLazyFree p = false := by
          rw [show wEnv.state.mem = wMem from rfl]
          exact ⟨by simp [Arm64.Memory.perm, hcell]; rfl, by simp [Arm64.Memory.isLazyFree, hcell]; rfl⟩
        simp [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
          hmRw.1, hmRw.2]; decide
      · have h1 : ¬Within wArgs.block powBlockBytes p := by
          unfold Within wArgs powBlockBytes at hp ⊢; dsimp only at hp ⊢; omega
        have h2 : Within wArgs.parent powBlockBytes p := hp
        have hcell : wMem.cells p = some (some Perm.rw, 0#8) := by simp [wMem, h1, h2]
        have hmRw : wEnv.state.mem.perm p = some Perm.rw ∧ wEnv.state.mem.isLazyFree p = false := by
          rw [show wEnv.state.mem = wMem from rfl]
          exact ⟨by simp [Arm64.Memory.perm, hcell]; rfl, by simp [Arm64.Memory.isLazyFree, hcell]; rfl⟩
        simp [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
          hmRw.1, hmRw.2]; decide
      · have h1 : ¬Within wArgs.block powBlockBytes p := by
          unfold Within wArgs configSize at hp; unfold Within wArgs powBlockBytes; dsimp only at hp ⊢; omega
        have h2 : ¬Within wArgs.parent powBlockBytes p := by
          unfold Within wArgs configSize at hp; unfold Within wArgs powBlockBytes; dsimp only at hp ⊢; omega
        have h3 : Within wArgs.config configSize p := hp
        have hcell : wMem.cells p = some (some Perm.rw, 0#8) := by simp [wMem, h1, h2, h3]
        have hmRw : wEnv.state.mem.perm p = some Perm.rw ∧ wEnv.state.mem.isLazyFree p = false := by
          rw [show wEnv.state.mem = wMem from rfl]
          exact ⟨by simp [Arm64.Memory.perm, hcell]; rfl, by simp [Arm64.Memory.isLazyFree, hcell]; rfl⟩
        simp [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
          hmRw.1, hmRw.2]; decide
    · intro p hp
      change Within wArgs.out 8 p at hp; unfold Within wArgs at hp; dsimp only at hp
      have h1 : ¬Within wArgs.block powBlockBytes p := by
        unfold Within wArgs powBlockBytes; dsimp only; omega
      have h2 : ¬Within wArgs.parent powBlockBytes p := by
        unfold Within wArgs powBlockBytes; dsimp only; omega
      have h3 : ¬Within wArgs.config configSize p := by
        unfold Within wArgs configSize; dsimp only; omega
      have h4 : Within wArgs.out 8 p := by unfold Within wArgs; dsimp only; exact hp
      have hcell : wMem.cells p = some (some Perm.rw, 0#8) := by simp [wMem, h1, h2, h3, h4]
      have hmRw : wEnv.state.mem.perm p = some Perm.rw ∧ wEnv.state.mem.isLazyFree p = false := by
        rw [show wEnv.state.mem = wMem from rfl]
        exact ⟨by simp [Arm64.Memory.perm, hcell]; rfl, by simp [Arm64.Memory.isLazyFree, hcell]; rfl⟩
      refine ⟨?_, ?_⟩
      · simp [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
          hmRw.1, hmRw.2]; decide
      · simp [Arm64.Memory.canWrite, Arm64.Memory.allPerm, hmRw.1]; decide

end Witness

end Lantern.Proofs.ARM64.lantern_is_valid_terminal_pow_block

namespace Lantern.ARM64.lantern_is_valid_terminal_pow_block

abbrev machine : Lantern.Contract.Machine Lantern.Reference.IsValidTerminalPowBlock.Args :=
  Lantern.Proofs.ARM64.lantern_is_valid_terminal_pow_block.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.IsValidTerminalPowBlock.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_is_valid_terminal_pow_block.stepBound

theorem equal :
    Lantern.Reference.IsValidTerminalPowBlock.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_is_valid_terminal_pow_block.equal

theorem publicTrace :
    Lantern.Reference.IsValidTerminalPowBlock.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_is_valid_terminal_pow_block.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.IsValidTerminalPowBlock.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_is_valid_terminal_pow_block.nonVacuity

end Lantern.ARM64.lantern_is_valid_terminal_pow_block
