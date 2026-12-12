import LanternReference.CompressedLen
import LanternReference.MaxMessageSize
import LanternModels.ARM64.lantern_compressed_lenImage
import LanternModels.ARM64.lantern_max_message_sizeImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers
import LanternProofs.ARM64.lantern_compressed_len.Equal

/-!
ARM64 (`Armv8.0-A`, AAPCS64) formal verification (`equal`, `publicTrace`, `nonVacuity`)
for `lantern_max_message_size` (`<fork>.o`, all 8 forks × `mainnet`/`minimal`, all 3 OSes),
composing directly with `Lantern.ARM64.lantern_compressed_len.equal` across `bl` at `+0x10` (`words0[4]`).
-/
namespace Lantern.Proofs.ARM64.lantern_max_message_size

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_max_message_size
open Lantern.Reference
open Lantern.Reference.MaxMessageSize
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.MaxMessageSize.spec
abbrev argsList := Lantern.Reference.MaxMessageSize.argsList

def stepBound : Lantern.Reference.Memory → Args → Nat := fun _ _ => 22

def mkEvent (inst : Arm64.Instr) (s : Arm64.State) : Event :=
  { pc := s.pc
    low := s.sp
    accesses := dataAccesses inst s
    target := match inst with
      | .bl offset => some (s.pc + offset)
      | .blr rn => some (s.readReg64 rn)
      | _ => none }

def callImm (pc target : BitVec 64) : BitVec 26 :=
  ((target - pc) >>> 2).extractLsb' 0 26

def blWord (imm : BitVec 26) : BitVec 32 :=
  0b100101#6 ++ imm

def CallReach (pc target : BitVec 64) : Prop :=
  pc + ((callImm pc target).signExtend 64 <<< 2) = target

def linkedWords (base cBase : BitVec 64) : List (BitVec 32) :=
  [words0[0], words0[1], words0[2], words0[3],
   blWord (callImm (base + 16#64) cBase),
   words0[5], words0[6], words0[7], words0[8], words0[9],
   words0[10], words0[11], words0[12], words0[13], words0[14],
   words0[15], words0[16], words0[17], words0[18]]

private def linkedArr (base cBase : BitVec 64) : Array (BitVec 32) :=
  (linkedWords base cBase).toArray

private abbrev cWords : Array (BitVec 32) := Lantern.Models.ARM64.lantern_compressed_len.words0
private abbrev cBytes : ByteArray := Lantern.Models.ARM64.lantern_compressed_len.bytes0

def fixEnv (e : Contract.Env) : Prop :=
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.mkEvent = mkEvent

def HasCallee (e : Contract.Env) : Prop :=
  ∃ cBase : BitVec 64,
    e.prog = Arm64.Program.ofWords e.base (linkedWords e.base cBase) ∧
    CallReach (e.base + 16#64) cBase ∧
    e.calleeName cBase = "lantern_compressed_len" ∧
    (Arm64.Program.ofWords cBase cWords.toList).CodeLoaded e.state.mem ∧
    (∀ q, Within cBase.toNat (4 * cWords.size) q → ¬stack e q)

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ HasCallee e }

@[reducible] private def i0  : Arm64.Instr := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-32#64))
@[reducible] private def i1  : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false
@[reducible] private def i2  : Arm64.Instr := .str .X64 (.gpr 1#5) (.Offset .sp 16#64)
@[reducible] private def i3  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.gpr 0#5) 336#64)
@[reducible] private def i5  : Arm64.Instr := .bCond .CS 44#64
@[reducible] private def i6  : Arm64.Instr := .addSubImm .W64 .ADDS (.gpr 0#5) (.gpr 0#5) 1024#12 false
@[reducible] private def i7  : Arm64.Instr := .bCond .CS 36#64
@[reducible] private def i8  : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 9#5) 16#16 16
@[reducible] private def i9  : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 0#5) (.gpr 9#5) .LSL 0
@[reducible] private def i10 : Arm64.Instr := .condSelect .W64 .CSEL (.gpr 0#5) (.gpr 0#5) (.gpr 9#5) .CS
@[reducible] private def i11 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 1#5) (.Offset .sp 16#64)
@[reducible] private def i12 : Arm64.Instr := .str .X64 (.gpr 0#5) (.Offset (.gpr 1#5) 0#64)
@[reducible] private def i13 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
@[reducible] private def i14 : Arm64.Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 32#64)
@[reducible] private def i15 : Arm64.Instr := .ret (.gpr 30#5)
@[reducible] private def i16 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 4#16 0
@[reducible] private def i17 : Arm64.Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 32#64)
@[reducible] private def i18 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec0  : decode words0[0]  = some i0  := by decide
private theorem dec1  : decode words0[1]  = some i1  := by decide
private theorem dec2  : decode words0[2]  = some i2  := by decide
private theorem dec3  : decode words0[3]  = some i3  := by decide
private theorem dec5  : decode words0[5]  = some i5  := by decide
private theorem dec6  : decode words0[6]  = some i6  := by decide
private theorem dec7  : decode words0[7]  = some i7  := by decide
private theorem dec8  : decode words0[8]  = some i8  := by decide
private theorem dec9  : decode words0[9]  = some i9  := by decide
private theorem dec10 : decode words0[10] = some i10 := by decide
private theorem dec11 : decode words0[11] = some i11 := by decide
private theorem dec12 : decode words0[12] = some i12 := by decide
private theorem dec13 : decode words0[13] = some i13 := by decide
private theorem dec14 : decode words0[14] = some i14 := by decide
private theorem dec15 : decode words0[15] = some i15 := by decide
private theorem dec16 : decode words0[16] = some i16 := by decide
private theorem dec17 : decode words0[17] = some i17 := by decide
private theorem dec18 : decode words0[18] = some i18 := by decide

-- Callee instructions (`lantern_compressed_len`)
@[reducible] private def ci0 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 9#5) 6#16 0
@[reducible] private def ci1 : Arm64.Instr := .dataProc2 .W64 .UDIV (.gpr 9#5) (.gpr 0#5) (.gpr 9#5)
@[reducible] private def ci2 : Arm64.Instr := .addSubImm .W64 .ADDS (.gpr 0#5) (.gpr 0#5) 32#12 false
@[reducible] private def ci3 : Arm64.Instr := .bCond .CS 8#64
@[reducible] private def ci4 : Arm64.Instr := .addSubShift .W64 .ADDS (.gpr 0#5) (.gpr 0#5) (.gpr 9#5) .LSL 0
@[reducible] private def ci5 : Arm64.Instr := .ret (.gpr 30#5)

private theorem cdec0 : decode cWords[0] = some ci0 := by decide
private theorem cdec1 : decode cWords[1] = some ci1 := by decide
private theorem cdec2 : decode cWords[2] = some ci2 := by decide
private theorem cdec3 : decode cWords[3] = some ci3 := by decide
private theorem cdec4 : decode cWords[4] = some ci4 := by decide
private theorem cdec5 : decode cWords[5] = some ci5 := by decide

/-! ### Bitvector, Memory, Decode & Composition Helpers -/

private theorem bv64_sub32_add8 (sp : BitVec 64) : sp - 32#64 + 8#64 = sp - 24#64 := by bv_omega
private theorem bv64_sub32_add16 (sp : BitVec 64) : sp - 32#64 + 16#64 = sp - 16#64 := by bv_omega
private theorem bv64_sub32_add32 (sp : BitVec 64) : sp - 32#64 + 32#64 = sp := by bv_omega
private theorem bv64_sub32_toNat (sp : BitVec 64) (h : 32 ≤ sp.toNat) :
    (sp - 32#64).toNat = sp.toNat - 32 := by bv_omega

private theorem bv64_sub_add_j (x : BitVec 64) (a b c j : Nat) (h : b + c = a) :
    x - BitVec.ofNat 64 b + BitVec.ofNat 64 j = x - BitVec.ofNat 64 a + BitVec.ofNat 64 (c + j) := by
  have h1 : BitVec.ofNat 64 (c + j) = BitVec.ofNat 64 c + BitVec.ofNat 64 j := by bv_omega
  have h2 : x - BitVec.ofNat 64 a + BitVec.ofNat 64 c = x - BitVec.ofNat 64 b := by
    subst h; simp [BitVec.ofNat_add]; bv_omega
  rw [h1, ← BitVec.add_assoc, h2]

private theorem bv64_sub32_add_j_toNat (sp : BitVec 64) (h : 32 ≤ sp.toNat) (j : Nat) (hj : j < 32) :
    (sp - 32#64 + BitVec.ofNat 64 j).toNat = sp.toNat - 32 + j := by bv_omega

private theorem bv64_sub32_aligned (sp : BitVec 64) (h32 : 32 ≤ sp.toNat) (hal : sp.toNat % 16 = 0) :
    ((sp - 32#64) &&& 15#64 == 0#64) = true := by
  apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, bv64_sub32_toNat sp h32]
  change (sp.toNat - 32) % 16 = 0
  omega

private theorem bv64_add_add (base a b c : BitVec 64) (h : a + b = c) :
    base + a + b = base + c := by
  rw [BitVec.add_assoc, h]

private theorem readReg64_advancePC (s : Arm64.State) (r : Arm64.Reg) :
    s.advancePC.readReg64 r = s.readReg64 r := rfl

private theorem readReg64_setPC (s : Arm64.State) (pc : BitVec 64) (r : Arm64.Reg) :
    (s.setPC pc).readReg64 r = s.readReg64 r := rfl

private theorem readReg64_setPState (s : Arm64.State) (ps : PState) (r : Arm64.Reg) :
    (s.setPState ps).readReg64 r = s.readReg64 r := rfl

private theorem sub_carry64_sum (x y : BitVec 64) :
    (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).toNat = 2 ^ 64 + x.toNat - y.toNat := by
  have hx := x.isLt; have hy := y.isLt
  have hny : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := by
    rw [BitVec.toNat_not]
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
  unfold AddWithCarry64
  dsimp only
  change (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).msb = decide (y.toNat ≤ x.toNat)
  have hx := x.isLt; have hy := y.isLt
  rw [BitVec.msb_eq_decide, sub_carry64_sum]
  by_cases h : y.toNat ≤ x.toNat <;> simp [h] <;> omega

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
    rw [depthAfter_ret (0 + k) hisret, Nat.zero_add, heval]
    exact hafter
  | d, s, t, _, k, hk, .step hrun hfetch hinner hrest, hafter => by
    have hfetch2 := (fetchMem_ofWords_eq base1 base2 w1 w2 s.mem s.pc).symm.trans hfetch
    have heval : ∀ instr, (Arm64.Program.ofWords base2 w2).evalInst instr s =
        (Arm64.Program.ofWords base1 w1).evalInst instr s := fun _ => rfl
    dsimp only [List.cons_append]
    refine .step hrun hfetch2 (fun h => by omega) ?_
    rw [depthAfter_shift _ d k hinner, heval]
    exact dwalk_compose_call hk hrest hafter

private theorem dwalk_flat_step_state {P : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s t f : Arm64.State} {i : Arm64.Instr} {evs : List Event}
    (hrun : s.status = .Running) (hfetch : P.fetchMem s.mem s.pc = some i)
    (hnr : isReturn i = false) (hnc : isCall i = false)
    (ht : t = P.evalInst i s) (hrest : DWalk P mkEv 0 t f evs) :
    DWalk P mkEv 0 s f (mkEv i s :: evs) :=
  dwalk_flat_step hrun hfetch hnr hnc (ht ▸ hrest)

private theorem caller_fetchAt {e : Contract.Env} {cBase : BitVec 64}
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords e.base cBase)) :
    ∀ (idx : Fin 19) (m : Arm64.Memory),
      e.prog.CodeLoaded m →
      ∀ (ins : Arm64.Instr),
        decode ((linkedArr e.base cBase)[idx.1]'(by simp [linkedArr, linkedWords])) = some ins →
        e.prog.fetchMem m (e.base + BitVec.ofNat 64 (4 * idx.1)) = some ins := by
  intro idx m hload ins hdec
  have h1 := fetch_word_at e.base (linkedArr e.base cBase) m (by
    change (Arm64.Program.ofWords e.base (linkedWords e.base cBase)).CodeLoaded m
    exact hProg ▸ hload) idx
  have hprog_eq : e.prog = Arm64.Program.ofWords e.base (linkedArr e.base cBase).toList := hProg
  rw [hprog_eq, h1, hdec]

private theorem read8_write64_ne_of_forall (m : Arm64.Memory) (a v p : BitVec 64)
    (hne : ∀ k < 8, p ≠ a + BitVec.ofNat 64 k) :
    (m.write64 a v).read8 p = m.read8 p := by
  rw [Arm64.Memory.write64]
  rw [read8_write8_ne _ _ (hne 7 (by omega)),
      read8_write8_ne _ _ (hne 6 (by omega)),
      read8_write8_ne _ _ (hne 5 (by omega)),
      read8_write8_ne _ _ (hne 4 (by omega)),
      read8_write8_ne _ _ (hne 3 (by omega)),
      read8_write8_ne _ _ (hne 2 (by omega)),
      read8_write8_ne _ _ (hne 1 (by omega)),
      read8_write8_ne _ _ (hne 0 (by omega))]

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
    (hcl : prog.CodeLoaded m1)
    (hread : ∀ i < prog.code.length, m2.read8 (prog.base + BitVec.ofNat 64 i) = m1.read8 (prog.base + BitVec.ofNat 64 i))
    (hperm : ∀ p, m2.perm p = m1.perm p)
    (hlazy : ∀ p, m1.isLazyFree p = false → m2.isLazyFree p = false) :
    prog.CodeLoaded m2 := by
  unfold Arm64.Program.CodeLoaded at hcl ⊢
  rcases hcl with ⟨hb, hn, hbytes⟩
  refine ⟨hb, hn, fun i hi => ?_⟩
  obtain ⟨hr, hp, hl⟩ := hbytes i hi
  exact ⟨(hread i hi).trans hr, (hperm _).trans hp, hlazy _ hl⟩

private theorem u64At_eq_of_agree {m1 m2 : Lantern.Reference.Memory} {a : Nat}
    (h : ∀ j < 8, m1 (addr (a + j)) = m2 (addr (a + j))) :
    u64At m1 a = u64At m2 a := by
  simp only [u64At, readLE, byteAt]
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega); have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  simp only [Nat.add_zero] at h0
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem mk_guarantees (isa : Lantern.Models.Isa) (sb : Lantern.Reference.Memory → Args → Nat)
    (stk : Lantern.Reference.Address → Prop) (m : Lantern.Reference.Memory) (a : Args) (r : Lantern.Contract.Run)
    (h1 : spec.result m a r.status r.after)
    (h2 : ∀ p ∈ r.writes, spec.writable m a p)
    (h3 : ∀ p ∈ r.reads, spec.readable m a p)
    (h4 : ∀ p, ¬spec.writable m a p → ¬stk p → r.after p = m p)
    (h7 : ∀ c ∈ r.calls, c ∈ spec.callees)
    (h8 : r.stack ≤ spec.stackBound isa m a)
    (h9 : r.steps ≤ sb m a)
    (h10 : r.effects = []) :
    spec.Guarantees isa sb stk m a r :=
  Lantern.Contract.Spec.Guarantees.mk
    h1
    (fun p hp => Or.inl (h2 p hp))
    (fun p hp => Or.inl (h3 p hp))
    (fun p hnw _ hnstk => h4 p hnw hnstk)
    (fun _ _ hst => by cases hst)
    (fun _ => h10)
    h7
    h8
    h9
    h10

private theorem within_of_add {base len j : Nat} (hfit : Fits base len) (hj : j < len) :
    Within base len (addr base + BitVec.ofNat 64 j) := by
  unfold Fits at hfit; unfold Within
  have hlt : base + j < 2 ^ 64 := by omega
  rw [addr, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : base < 2 ^ 64), Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
    Nat.mod_eq_of_lt hlt]
  omega

private theorem read8_write64_byte_bv (m : Arm64.Memory) (a v : BitVec 64) (j : Nat) (hj : j < 8) :
    (m.write64 a v).read8 (a + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8 := by
  have hne : ∀ k < 8, k ≠ j → a + BitVec.ofNat 64 j ≠ a + BitVec.ofNat 64 k := by
    intro k hk hkj heq; apply hkj; bv_omega
  simp only [Arm64.Memory.write64]
  have h07 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases h07 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [read8_write8_ne _ _ (hne 7 (by omega) (by omega)), read8_write8_ne _ _ (hne 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hne 5 (by omega) (by omega)), read8_write8_ne _ _ (hne 4 (by omega) (by omega)),
      read8_write8_ne _ _ (hne 3 (by omega) (by omega)), read8_write8_ne _ _ (hne 2 (by omega) (by omega)),
      read8_write8_ne _ _ (hne 1 (by omega) (by omega))]
    simpa [BitVec.add_zero] using read8_write8_eq m a (v.extractLsb' 0 8)
  · rw [read8_write8_ne _ _ (hne 7 (by omega) (by omega)), read8_write8_ne _ _ (hne 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hne 5 (by omega) (by omega)), read8_write8_ne _ _ (hne 4 (by omega) (by omega)),
      read8_write8_ne _ _ (hne 3 (by omega) (by omega)), read8_write8_ne _ _ (hne 2 (by omega) (by omega))]
    exact read8_write8_eq _ (a + 1#64) (v.extractLsb' 8 8)
  · rw [read8_write8_ne _ _ (hne 7 (by omega) (by omega)), read8_write8_ne _ _ (hne 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hne 5 (by omega) (by omega)), read8_write8_ne _ _ (hne 4 (by omega) (by omega)),
      read8_write8_ne _ _ (hne 3 (by omega) (by omega))]
    exact read8_write8_eq _ (a + 2#64) (v.extractLsb' 16 8)
  · rw [read8_write8_ne _ _ (hne 7 (by omega) (by omega)), read8_write8_ne _ _ (hne 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hne 5 (by omega) (by omega)), read8_write8_ne _ _ (hne 4 (by omega) (by omega))]
    exact read8_write8_eq _ (a + 3#64) (v.extractLsb' 24 8)
  · rw [read8_write8_ne _ _ (hne 7 (by omega) (by omega)), read8_write8_ne _ _ (hne 6 (by omega) (by omega)),
      read8_write8_ne _ _ (hne 5 (by omega) (by omega))]
    exact read8_write8_eq _ (a + 4#64) (v.extractLsb' 32 8)
  · rw [read8_write8_ne _ _ (hne 7 (by omega) (by omega)), read8_write8_ne _ _ (hne 6 (by omega) (by omega))]
    exact read8_write8_eq _ (a + 5#64) (v.extractLsb' 40 8)
  · rw [read8_write8_ne _ _ (hne 7 (by omega) (by omega))]
    exact read8_write8_eq _ (a + 6#64) (v.extractLsb' 48 8)
  · exact read8_write8_eq _ (a + 7#64) (v.extractLsb' 56 8)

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

private theorem read64_write64_eq (m : Arm64.Memory) (a v : BitVec 64) :
    (m.write64 a v).read64 a = v := by
  unfold Arm64.Memory.read64; dsimp only
  have hb (j : Nat) (hj : j < 8) := read8_write64_byte_bv m a v j hj
  have h0 : (m.write64 a v).read8 (a + 0#64) = v.extractLsb' 0 8 := by
    simpa [BitVec.add_zero] using hb 0 (by omega)
  have h1 := hb 1 (by omega); have h2 := hb 2 (by omega); have h3 := hb 3 (by omega)
  have h4 := hb 4 (by omega); have h5 := hb 5 (by omega); have h6 := hb 6 (by omega)
  have h7 := hb 7 (by omega)
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  exact pack_extractLsb8 v

private theorem read64_write64_disjoint (m : Arm64.Memory) (a b v : BitVec 64)
    (hdisj : ∀ j < 8, ∀ k < 8, a + BitVec.ofNat 64 j ≠ b + BitVec.ofNat 64 k) :
    (m.write64 b v).read64 a = m.read64 a := by
  unfold Arm64.Memory.read64; dsimp only
  have h0 : (m.write64 b v).read8 (a + 0#64) = m.read8 (a + 0#64) :=
    read8_write64_ne_of_forall m b v (a + 0#64) (fun k hk => hdisj 0 (by omega) k hk)
  rw [h0,
    read8_write64_ne_of_forall m b v (a + 1#64) (fun k hk => hdisj 1 (by omega) k hk),
    read8_write64_ne_of_forall m b v (a + 2#64) (fun k hk => hdisj 2 (by omega) k hk),
    read8_write64_ne_of_forall m b v (a + 3#64) (fun k hk => hdisj 3 (by omega) k hk),
    read8_write64_ne_of_forall m b v (a + 4#64) (fun k hk => hdisj 4 (by omega) k hk),
    read8_write64_ne_of_forall m b v (a + 5#64) (fun k hk => hdisj 5 (by omega) k hk),
    read8_write64_ne_of_forall m b v (a + 6#64) (fun k hk => hdisj 6 (by omega) k hk),
    read8_write64_ne_of_forall m b v (a + 7#64) (fun k hk => hdisj 7 (by omega) k hk)]

private theorem bv64_sub_disj_slot (sp : BitVec 64) (hsp : 32 ≤ sp.toNat) (a b : Nat)
    (ha : a ≤ 32) (hb : b ≤ 32) (hdisj : a + 8 ≤ b ∨ b + 8 ≤ a) :
    ∀ j < 8, ∀ k < 8, (sp - BitVec.ofNat 64 a) + BitVec.ofNat 64 j ≠
      (sp - BitVec.ofNat 64 b) + BitVec.ofNat 64 k := by
  intro j hj k hk heq
  have t1 : ((sp - BitVec.ofNat 64 a) + BitVec.ofNat 64 j).toNat = sp.toNat - a + j := by bv_omega
  have t2 : ((sp - BitVec.ofNat 64 b) + BitVec.ofNat 64 k).toNat = sp.toNat - b + k := by bv_omega
  have := congrArg BitVec.toNat heq; omega

private theorem bv64_sub32_toNat_diff (sp : BitVec 64) (_h : 32 ≤ sp.toNat) :
    (sp - (sp - 32#64)).toNat = 32 := by bv_omega

private theorem dataAccesses_stp_pre32 (s : Arm64.State) :
    dataAccesses i0 s = [⟨true, s.sp - 32#64, 8⟩, ⟨true, s.sp - 24#64, 8⟩] := by
  dsimp only [dataAccesses, i0, evalAddrMode, State.readReg64]
  rw [show s.sp + -32#64 = s.sp - 32#64 from by bv_omega, bv64_sub32_add8]

private theorem dataAccesses_str_sp16 (s : Arm64.State) :
    dataAccesses i2 s = [⟨true, s.sp + 16#64, 8⟩] := rfl

private theorem dataAccesses_ldp_post32 (s : Arm64.State) :
    dataAccesses i14 s = [⟨false, s.sp, 8⟩, ⟨false, s.sp + 8#64, 8⟩] := rfl

private theorem dataAccesses_ldp17_post32 (s : Arm64.State) :
    dataAccesses i17 s = [⟨false, s.sp, 8⟩, ⟨false, s.sp + 8#64, 8⟩] := rfl

private theorem dataBytes_eq_nil_of_subset_stack (e : Env) (w : Bool) (evs : List Event)
    (h : ∀ p ∈ ((evs.flatMap Event.accesses).filter fun a => a.write == w).flatMap DataAccess.addresses, stack e p) :
    dataBytes e w evs = [] := by
  unfold dataBytes
  rw [List.filter_eq_nil_iff]
  intro p hp
  simp [h p hp]

/-! ### Instruction Step Lemmas -/

private theorem step_movz (prog : Arm64.Program) (s : Arm64.State)
    (rd : BitVec 5) (hrd : rd ≠ 31#5) (imm16 : BitVec 16) (sh : Nat) :
    let s' := prog.evalInst (.moveWide .W64 .MOVZ (.gpr rd) imm16 sh) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rd) = imm16.zeroExtend 64 <<< sh ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.moveWide .W64 .MOVZ (.gpr rd) imm16 sh) s =
      (s.writeReg64 (.gpr rd) (imm16.zeroExtend 64 <<< sh)).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execMoveWide, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_ldr_off (prog : Arm64.Program) (s : Arm64.State)
    (rt rn : BitVec 5) (hrt : rt ≠ 31#5) (off ea : BitVec 64)
    (hea : s.readReg64 (.gpr rn) + off = ea)
    (hcan : s.mem.canRead ea 8 = true) :
    let s' := prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.Offset (.gpr rn) off)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rt) = s.mem.read64 ea ∧
    (∀ k : BitVec 5, k ≠ rt → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hmode : evalAddrMode s (.Offset (.gpr rn) off) = (ea, none) := by
    dsimp only [evalAddrMode]; rw [hea]
  have heq : prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.Offset (.gpr rn) off)) s =
      (s.writeReg64 (.gpr rt) (s.mem.read64 ea)).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, hmode, MemWidth.bytes, Arm64.Memory.readSized,
      hcan, Bool.not_true, Bool.false_eq_true, ite_false, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrt _

private theorem step_ldr_sp (prog : Arm64.Program) (s : Arm64.State)
    (rt : BitVec 5) (hrt : rt ≠ 31#5) (off ea : BitVec 64)
    (hspA : checkAddrSPAligned s (.Offset .sp off) = true)
    (hea : s.sp + off = ea)
    (hcan : s.mem.canRead ea 8 = true) :
    let s' := prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.Offset .sp off)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rt) = s.mem.read64 ea ∧
    (∀ k : BitVec 5, k ≠ rt → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hmode : evalAddrMode s (.Offset .sp off) = (ea, none) := by
    dsimp only [evalAddrMode, State.readReg64]; rw [hea]
  have heq : prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.Offset .sp off)) s =
      (s.writeReg64 (.gpr rt) (s.mem.read64 ea)).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLdr, hspA, hmode,
      MemWidth.bytes, Arm64.Memory.readSized, hcan, Bool.not_true, Bool.false_eq_true,
      ite_false, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrt _

private theorem step_str_off (prog : Arm64.Program) (s : Arm64.State)
    (rt rn : BitVec 5) (off ea v : BitVec 64)
    (hea : s.readReg64 (.gpr rn) + off = ea)
    (hrt : s.readReg64 (.gpr rt) = v)
    (hcan : s.mem.canWrite ea 8 = true) :
    let s' := prog.evalInst (.str .X64 (.gpr rt) (.Offset (.gpr rn) off)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem.write64 ea v ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hmode : evalAddrMode s (.Offset (.gpr rn) off) = (ea, none) := by
    dsimp only [evalAddrMode]; rw [hea]
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execStr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, hmode, MemWidth.bytes, Arm64.Memory.writeSized,
    hcan, hrt, Bool.not_true, Bool.false_eq_true, ite_false, Arm64.State.advancePC,
    Arm64.State.setMem]
  exact ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

private theorem step_ret (prog : Arm64.Program) (ins : Arm64.Instr) (s : Arm64.State)
    (hins : ins = .ret (.gpr 30#5)) :
    let s' := prog.evalInst ins s
    s'.pc = s.readReg64 (.gpr 30#5) ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  subst hins
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.setPC]
  exact ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

private theorem step_bCond_cs_taken (prog : Arm64.Program) (s : Arm64.State)
    (off : BitVec 64) (hc : s.pstate.c = true) :
    let s' := prog.evalInst (.bCond .CS off) s
    s'.pc = s.pc + off ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.bCond .CS off) s = s.setPC (s.pc + off) := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc
    simp [ConditionHolds, hc, Arm64.State.setPC]
  rw [heq]; exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_bCond_cs_fall (prog : Arm64.Program) (s : Arm64.State)
    (off : BitVec 64) (hc : s.pstate.c = false) :
    let s' := prog.evalInst (.bCond .CS off) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.bCond .CS off) s = s.advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc
    simp [ConditionHolds, hc, Arm64.State.advancePC]
  rw [heq]; exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_adds_x0_1024 (prog : Arm64.Program) (s : Arm64.State) :
    let x := s.readReg64 (.gpr 0#5)
    let s' := prog.evalInst i6 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 0#5) = x + 1024#64 ∧
    s'.pstate.c = decide (2 ^ 64 ≤ x.toNat + 1024) ∧
    (∀ k : BitVec 5, k ≠ 0#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heval : prog.evalInst i6 s =
      ((s.writeReg64 (.gpr 0#5) (AddWithCarry64 (s.readReg64 (.gpr 0#5)) 1024#64 false).1).setPState
        (AddWithCarry64 (s.readReg64 (.gpr 0#5)) 1024#64 false).2).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc i6 Arm64.execAddSubImm
    simp [evalAddSub, Arm64.State.writeReg, Arm64.State.readReg]
  rw [heval]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, fun k hk => ?_⟩
  · rw [readReg64_advancePC, readReg64_setPState, writeReg64_readReg64_same _ _ (by decide)]
    exact addWithCarry64_false_res _ _
  · simp only [Arm64.State.advancePC, Arm64.State.setPState]
    rw [addWithCarry64_false_c]
    rfl
  · rw [readReg64_advancePC]
    change ((s.writeReg64 (.gpr 0#5) _).setPState _).readReg64 (.gpr k) = s.readReg64 (.gpr k)
    simp only [Arm64.State.setPState]
    exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_cmp_x0_x9 (prog : Arm64.Program) (s : Arm64.State) :
    let x := s.readReg64 (.gpr 0#5)
    let y := s.readReg64 (.gpr 9#5)
    let s' := prog.evalInst i9 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate.c = decide (y.toNat ≤ x.toNat) ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heval : prog.evalInst i9 s =
      ((s.writeReg64 .xzr (AddWithCarry64 (s.readReg64 (.gpr 0#5)) (~~~(s.readReg64 (.gpr 9#5))) true).1).setPState
        (AddWithCarry64 (s.readReg64 (.gpr 0#5)) (~~~(s.readReg64 (.gpr 9#5))) true).2).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc i9 Arm64.execAddSubShift
    simp [shiftVal, shift64, evalAddSub, Arm64.State.writeReg, Arm64.State.readReg]
  rw [heval]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k => ?_⟩
  · simp only [Arm64.State.advancePC, Arm64.State.setPState]
    exact sub_carry64_c _ _
  · simp [Arm64.State.advancePC, Arm64.State.setPState, Arm64.State.writeReg64, Arm64.State.readReg64]

private theorem step_csel_hs_x0_x9 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i10 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 0#5) =
      (if s.pstate.c then s.readReg64 (.gpr 0#5) else s.readReg64 (.gpr 9#5)) ∧
    (∀ k : BitVec 5, k ≠ 0#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heval : prog.evalInst i10 s =
      (s.writeReg64 (.gpr 0#5)
        (if s.pstate.c then s.readReg64 (.gpr 0#5) else s.readReg64 (.gpr 9#5))).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc i10 Arm64.execCondSelect
    simp [ConditionHolds, Arm64.State.writeReg, Arm64.State.readReg]
    by_cases hc : s.pstate.c = true <;> simp [hc, Arm64.State.readReg64]
  rw [heval]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => by
    rw [readReg64_advancePC]; exact writeReg64_readReg64_diff _ _ _ _ hk⟩
  rw [readReg64_advancePC, writeReg64_readReg64_same _ _ (by decide)]

/-! ### Callee Trace Extraction (`lantern_compressed_len`) -/

private theorem callee_trace_info {cBase : BitVec 64} {s0 f : Arm64.State} {evs : List Event}
    {nVal : Nat}
    (hlod : (Arm64.Program.ofWords cBase cWords.toList).CodeLoaded s0.mem)
    (hrun0 : s0.status = .Running)
    (hpc0 : s0.pc = cBase)
    (hx0 : s0.readReg64 (.gpr 0#5) = BitVec.ofNat 64 nVal)
    (hn_lt : nVal < 2 ^ 64)
    (hwalk : DWalk (Arm64.Program.ofWords cBase cWords.toList)
      (fun i st => ⟨st.pc, st.sp, dataAccesses i st, if isCall i then some st.pc else none⟩)
      0 s0 f evs) :
    DWalk (Arm64.Program.ofWords cBase cWords.toList) mkEvent 0 s0 f evs ∧
    evs.flatMap Event.accesses = [] ∧
    evs.length = (if 2 ^ 64 ≤ nVal + 32 then 5 else 6) ∧
    (∀ ev ∈ evs, ev.target = none ∧ ev.low = s0.sp) ∧
    f.status = .Running ∧
    f.mem = s0.mem := by
  let P := Arm64.Program.ofWords cBase cWords.toList
  let mkC : Arm64.Instr → Arm64.State → Event := fun i st =>
    ⟨st.pc, st.sp, dataAccesses i st, if isCall i then some st.pc else none⟩
  have f0 : P.fetchMem s0.mem (cBase + 0#64) = some ci0 := by
    dsimp only [P]; rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 (4 * 0) from rfl,
      fetch_word_at cBase cWords s0.mem hlod ⟨0, by decide⟩, cdec0]
  have f1 : P.fetchMem s0.mem (cBase + 4#64) = some ci1 := by
    dsimp only [P]; rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 (4 * 1) from rfl,
      fetch_word_at cBase cWords s0.mem hlod ⟨1, by decide⟩, cdec1]
  have f2 : P.fetchMem s0.mem (cBase + 8#64) = some ci2 := by
    dsimp only [P]; rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 (4 * 2) from rfl,
      fetch_word_at cBase cWords s0.mem hlod ⟨2, by decide⟩, cdec2]
  have f3 : P.fetchMem s0.mem (cBase + 12#64) = some ci3 := by
    dsimp only [P]; rw [show (12#64 : BitVec 64) = BitVec.ofNat 64 (4 * 3) from rfl,
      fetch_word_at cBase cWords s0.mem hlod ⟨3, by decide⟩, cdec3]
  have f4 : P.fetchMem s0.mem (cBase + 16#64) = some ci4 := by
    dsimp only [P]; rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 (4 * 4) from rfl,
      fetch_word_at cBase cWords s0.mem hlod ⟨4, by decide⟩, cdec4]
  have f5 : P.fetchMem s0.mem (cBase + 20#64) = some ci5 := by
    dsimp only [P]; rw [show (20#64 : BitVec 64) = BitVec.ofNat 64 (4 * 5) from rfl,
      fetch_word_at cBase cWords s0.mem hlod ⟨5, by decide⟩, cdec5]
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = P.evalInst ci0 s0 := ⟨_, rfl⟩
  have h1 : s1.pc = cBase + 4#64 ∧ s1.readReg64 (.gpr 9#5) = 6#64 ∧
      s1.readReg64 (.gpr 0#5) = BitVec.ofNat 64 nVal ∧ s1.mem = s0.mem ∧ s1.sp = s0.sp ∧ s1.status = .Running := by
    have heq : s1 = (s0.writeReg64 (.gpr 9#5) 6#64).advancePC := hs1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [heq]; simp [State.advancePC, State.writeReg64, hpc0]
    · rw [heq, readReg64_advancePC, writeReg64_readReg64_same _ _ (by decide)]
    · rw [heq, readReg64_advancePC, writeReg64_readReg64_diff _ 9#5 0#5 _ (by decide), hx0]
    · rw [heq]; rfl
    · rw [heq]; rfl
    · rw [heq]; exact hrun0
  obtain ⟨hs1_pc, hs1_x9, hs1_x0, hs1_mem, hs1_sp, hs1_run⟩ := h1
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = P.evalInst ci1 s1 := ⟨_, rfl⟩
  have h2 : s2.pc = cBase + 8#64 ∧ s2.readReg64 (.gpr 0#5) = BitVec.ofNat 64 nVal ∧
      s2.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (nVal / 6) ∧ s2.mem = s0.mem ∧ s2.sp = s0.sp ∧ s2.status = .Running := by
    have heq : s2 = (s1.writeReg64 (.gpr 9#5) (s1.readReg64 (.gpr 0#5) / s1.readReg64 (.gpr 9#5))).advancePC := by
      rw [hs2]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, ci1, execDataProc2]
      have hne : (s1.regs.read 9#5 == 0#64) = false := by
        change (s1.readReg64 (.gpr 9#5) == 0#64) = false; rw [hs1_x9]; decide
      simp [State.readReg, State.readReg64, State.writeReg, State.writeReg64, hne]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [heq]; simp [State.advancePC, State.writeReg64, hs1_pc, BitVec.add_assoc]
    · rw [heq, readReg64_advancePC, writeReg64_readReg64_diff _ 9#5 0#5 _ (by decide), hs1_x0]
    · rw [heq, readReg64_advancePC, writeReg64_readReg64_same _ _ (by decide), hs1_x0, hs1_x9]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt, show (6#64 : BitVec 64).toNat = 6 from rfl,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : nVal / 6 < 2 ^ 64)]
    · rw [heq]; exact hs1_mem
    · rw [heq]; exact hs1_sp
    · rw [heq]; exact hs1_run
  obtain ⟨hs2_pc, hs2_x0, hs2_x9, hs2_mem, hs2_sp, hs2_run⟩ := h2
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = P.evalInst ci2 s2 := ⟨_, rfl⟩
  have hs3_eq : s3 = ((s2.writeReg64 (.gpr 0#5) (s2.readReg64 (.gpr 0#5) + 32#64)).setPState
      (AddWithCarry64 (s2.readReg64 (.gpr 0#5)) 32#64 false).2).advancePC := by
    rw [hs3]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, ci2, execAddSubImm, evalAddSub]
    simp only [State.readReg, State.readReg64, State.writeReg, State.writeReg64,
      show BitVec.zeroExtend 64 (32#12 : BitVec 12) = 32#64 from rfl,
      show (0#5 == 31#5) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    rw [addWithCarry64_false_res]
  have hs3_pc : s3.pc = cBase + 12#64 := by
    rw [hs3_eq]; simp [State.advancePC, State.setPState, State.writeReg64, hs2_pc, BitVec.add_assoc]
  have hs3_c : s3.pstate.c = decide (2 ^ 64 ≤ nVal + 32) := by
    rw [hs3_eq]
    change (AddWithCarry64 (s2.readReg64 (.gpr 0#5)) 32#64 false).2.c = _
    rw [addWithCarry64_false_c]; change decide (2 ^ 64 ≤ (s2.readReg64 (.gpr 0#5)).toNat + 32) = _
    rw [hs2_x0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt]
  have hs3_mem : s3.mem = s0.mem := by rw [hs3_eq]; exact hs2_mem
  have hs3_sp : s3.sp = s0.sp := by rw [hs3_eq]; exact hs2_sp
  have hs3_run : s3.status = .Running := by rw [hs3_eq]; exact hs2_run
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = P.evalInst ci3 s3 := ⟨_, rfl⟩
  by_cases hov1 : 2 ^ 64 ≤ nVal + 32
  · have hc_t : s3.pstate.c = true := by simp [hs3_c, hov1]
    have hs4_eq : s4 = { s3 with pc := s3.pc + 8#64 } := by
      rw [hs4]; change (if s3.pstate.c then { s3 with pc := s3.pc + 8#64 } else s3.advancePC) = _
      simp [hc_t]
    have hs4_pc : s4.pc = cBase + 20#64 := by rw [hs4_eq, hs3_pc, BitVec.add_assoc]; rfl
    have hs4_mem : s4.mem = s0.mem := by rw [hs4_eq]; exact hs3_mem
    have hs4_sp : s4.sp = s0.sp := by rw [hs4_eq]; exact hs3_sp
    have hs4_run : s4.status = .Running := by rw [hs4_eq]; exact hs3_run
    obtain ⟨f', hf'⟩ : ∃ f', f' = P.evalInst ci5 s4 := ⟨_, rfl⟩
    have hf'_mem : f'.mem = s0.mem := by rw [hf']; exact hs4_mem
    have hf'_run : f'.status = .Running := by rw [hf']; exact hs4_run
    let evsC := [mkC ci0 s0, mkC ci1 s1, mkC ci2 s2, mkC ci3 s3, mkC ci5 s4]
    have hwC : DWalk P mkC 0 s0 f' evsC := by
      refine dwalk_flat_step_state hrun0 (by rw [hpc0, ← BitVec.add_zero cBase]; exact f0) rfl rfl hs1
        (dwalk_flat_step_state hs1_run (by rw [hs1_pc, hs1_mem]; exact f1) rfl rfl hs2
        (dwalk_flat_step_state hs2_run (by rw [hs2_pc, hs2_mem]; exact f2) rfl rfl hs3
        (dwalk_flat_step_state hs3_run (by rw [hs3_pc, hs3_mem]; exact f3) rfl rfl hs4 ?_)))
      rw [hf']; exact .last hs4_run (by rw [hs4_pc, hs4_mem]; exact f5) rfl (by rw [← hf']; exact hf'_run)
    have hwMk : DWalk P mkEvent 0 s0 f' evsC := by
      have hm : ∀ i st, isCall i = false → mkC i st = mkEvent i st := fun i st hc => by
        cases i <;> simp [isCall] at hc <;> rfl
      rw [show evsC = [mkEvent ci0 s0, mkEvent ci1 s1, mkEvent ci2 s2, mkEvent ci3 s3, mkEvent ci5 s4] by
        dsimp only [evsC]; rw [hm ci0 s0 rfl, hm ci1 s1 rfl, hm ci2 s2 rfl, hm ci3 s3 rfl, hm ci5 s4 rfl]]
      refine dwalk_flat_step_state hrun0 (by rw [hpc0, ← BitVec.add_zero cBase]; exact f0) rfl rfl hs1
        (dwalk_flat_step_state hs1_run (by rw [hs1_pc, hs1_mem]; exact f1) rfl rfl hs2
        (dwalk_flat_step_state hs2_run (by rw [hs2_pc, hs2_mem]; exact f2) rfl rfl hs3
        (dwalk_flat_step_state hs3_run (by rw [hs3_pc, hs3_mem]; exact f3) rfl rfl hs4 ?_)))
      rw [hf']; exact .last hs4_run (by rw [hs4_pc, hs4_mem]; exact f5) rfl (by rw [← hf']; exact hf'_run)
    obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hwC
    refine ⟨hwMk, ?_, by simp [evsC, hov1], ?_, hf'_run, hf'_mem⟩
    · simp [evsC, mkC, dataAccesses]
    · intro ev hev
      simp only [evsC, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl <;>
        simp [mkC, isCall, hs1_sp, hs2_sp, hs3_sp, hs4_sp]; all_goals rfl
  · have hc_f : s3.pstate.c = false := by simp [hs3_c, hov1]
    have hs4_eq : s4 = s3.advancePC := by
      rw [hs4]; change (if s3.pstate.c then { s3 with pc := s3.pc + 8#64 } else s3.advancePC) = _
      simp [hc_f]
    have hs4_pc : s4.pc = cBase + 16#64 := by rw [hs4_eq]; simp [State.advancePC, hs3_pc, BitVec.add_assoc]
    have hs4_mem : s4.mem = s0.mem := by rw [hs4_eq]; exact hs3_mem
    have hs4_sp : s4.sp = s0.sp := by rw [hs4_eq]; exact hs3_sp
    have hs4_run : s4.status = .Running := by rw [hs4_eq]; exact hs3_run
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = P.evalInst ci4 s4 := ⟨_, rfl⟩
    have hs5_eq : s5 = ((s4.writeReg64 (.gpr 0#5)
        (AddWithCarry64 (s4.readReg64 (.gpr 0#5)) (s4.readReg64 (.gpr 9#5)) false).1).setPState
        (AddWithCarry64 (s4.readReg64 (.gpr 0#5)) (s4.readReg64 (.gpr 9#5)) false).2).advancePC := by
      rw [hs5]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, ci4, execAddSubShift, evalAddSub]
      simp [shiftVal, shift64, State.readReg, State.writeReg]
    have hs5_pc : s5.pc = cBase + 20#64 := by
      rw [hs5_eq]; simp [State.advancePC, State.setPState, State.writeReg64, hs4_pc, BitVec.add_assoc]
    have hs5_mem : s5.mem = s0.mem := by rw [hs5_eq]; exact hs4_mem
    have hs5_sp : s5.sp = s0.sp := by rw [hs5_eq]; exact hs4_sp
    have hs5_run : s5.status = .Running := by rw [hs5_eq]; exact hs4_run
    obtain ⟨f', hf'⟩ : ∃ f', f' = P.evalInst ci5 s5 := ⟨_, rfl⟩
    have hf'_mem : f'.mem = s0.mem := by rw [hf']; exact hs5_mem
    have hf'_run : f'.status = .Running := by rw [hf']; exact hs5_run
    let evsC := [mkC ci0 s0, mkC ci1 s1, mkC ci2 s2, mkC ci3 s3, mkC ci4 s4, mkC ci5 s5]
    have hwC : DWalk P mkC 0 s0 f' evsC := by
      refine dwalk_flat_step_state hrun0 (by rw [hpc0, ← BitVec.add_zero cBase]; exact f0) rfl rfl hs1
        (dwalk_flat_step_state hs1_run (by rw [hs1_pc, hs1_mem]; exact f1) rfl rfl hs2
        (dwalk_flat_step_state hs2_run (by rw [hs2_pc, hs2_mem]; exact f2) rfl rfl hs3
        (dwalk_flat_step_state hs3_run (by rw [hs3_pc, hs3_mem]; exact f3) rfl rfl hs4
        (dwalk_flat_step_state hs4_run (by rw [hs4_pc, hs4_mem]; exact f4) rfl rfl hs5 ?_))))
      rw [hf']; exact .last hs5_run (by rw [hs5_pc, hs5_mem]; exact f5) rfl (by rw [← hf']; exact hf'_run)
    have hwMk : DWalk P mkEvent 0 s0 f' evsC := by
      have hm : ∀ i st, isCall i = false → mkC i st = mkEvent i st := fun i st hc => by
        cases i <;> simp [isCall] at hc <;> rfl
      rw [show evsC = [mkEvent ci0 s0, mkEvent ci1 s1, mkEvent ci2 s2, mkEvent ci3 s3, mkEvent ci4 s4, mkEvent ci5 s5] by
        dsimp only [evsC]; rw [hm ci0 s0 rfl, hm ci1 s1 rfl, hm ci2 s2 rfl, hm ci3 s3 rfl, hm ci4 s4 rfl, hm ci5 s5 rfl]]
      refine dwalk_flat_step_state hrun0 (by rw [hpc0, ← BitVec.add_zero cBase]; exact f0) rfl rfl hs1
        (dwalk_flat_step_state hs1_run (by rw [hs1_pc, hs1_mem]; exact f1) rfl rfl hs2
        (dwalk_flat_step_state hs2_run (by rw [hs2_pc, hs2_mem]; exact f2) rfl rfl hs3
        (dwalk_flat_step_state hs3_run (by rw [hs3_pc, hs3_mem]; exact f3) rfl rfl hs4
        (dwalk_flat_step_state hs4_run (by rw [hs4_pc, hs4_mem]; exact f4) rfl rfl hs5 ?_))))
      rw [hf']; exact .last hs5_run (by rw [hs5_pc, hs5_mem]; exact f5) rfl (by rw [← hf']; exact hf'_run)
    obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hwC
    refine ⟨hwMk, ?_, by simp [evsC, hov1], ?_, hf'_run, hf'_mem⟩
    · simp [evsC, mkC, dataAccesses]
    · intro ev hev
      simp only [evsC, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [mkC, isCall, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp]; all_goals rfl

/-! ### Prefix Execution & PreState -/

private structure PreState (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  cBase : BitVec 64
  s1 : Arm64.State
  s2 : Arm64.State
  s3 : Arm64.State
  s4 : Arm64.State
  s5 : Arm64.State
  fc : Arm64.State
  evsPre : List Event
  evsC : List Event
  hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords e.base cBase)
  hsp32 : 32 ≤ e.state.sp.toNat
  hsp32_al : ((e.state.sp - 32#64) &&& 15#64 == 0#64) = true
  hstackIn : ∀ j < 32, stack e (e.state.sp - 32#64 + BitVec.ofNat 64 j)
  hfit_cfg : Fits a.config configSize
  hfit_out : Fits a.out 8
  hfc_pc : fc.pc = e.base + 20#64
  hfc_sp : fc.sp = e.state.sp - 32#64
  hfc_run : fc.status = .Running
  hfc_mem : fc.mem = s5.mem
  hfc_load : e.prog.CodeLoaded fc.mem
  hfc_perm : ∀ p, fc.mem.perm p = e.state.mem.perm p
  hfc_lazy : ∀ p, e.state.mem.isLazyFree p = false → fc.mem.isLazyFree p = false
  hfc_read_x29 : fc.mem.read64 (e.state.sp - 32#64) = e.state.readReg64 (argReg 29)
  hfc_read_x30 : fc.mem.read64 (e.state.sp - 24#64) = e.state.readReg64 (argReg 30)
  hfc_read_out : fc.mem.read64 (e.state.sp - 16#64) = addr a.out
  hfc_mem_nonstack : ∀ p, ¬stack e p → fc.mem.read8 p = m p
  hfc_saved : ∀ k, (19 ≤ k ∧ k ≤ 28 ∨ k = 18) → fc.readReg64 (argReg k) = e.state.readReg64 (argReg k)
  hfc_c : fc.pstate.c = decide (2 ^ 64 ≤ boundNat (maxPayloadSizeAt m a.config))
  hfc_x0 : boundNat (maxPayloadSizeAt m a.config) < 2 ^ 64 →
    fc.readReg64 (argReg 0) = BitVec.ofNat 64 (boundNat (maxPayloadSizeAt m a.config))
  hPre_acc : evsPre.flatMap Event.accesses =
    [⟨true, e.state.sp - 32#64, 8⟩, ⟨true, e.state.sp - 24#64, 8⟩,
     ⟨true, e.state.sp - 16#64, 8⟩, ⟨false, addr a.config + 336#64, 8⟩]
  hPre_calls : evsPre.filterMap (fun ev => ev.target.map e.calleeName) = ["lantern_compressed_len"]
  hPre_len : evsPre.length = 5 + (if 2 ^ 64 ≤ maxPayloadSizeAt m a.config + 32 then 5 else 6)
  hPre_low : ∀ ev ∈ evsPre, (e.state.sp - ev.low).toNat ≤ 32
  hw_lift : ∀ f evsTail, DWalk e.prog e.mkEvent 0 fc f evsTail →
    DWalk e.prog e.mkEvent 0 e.state f (evsPre ++ evsTail)

private theorem eval_pre (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e) (hcal : HasCallee e)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m) :
    Nonempty (PreState e m a) := by
  rcases hent with ⟨_hcfg_al, _hout_al, hfit_cfg, hfit_out, _hapart⟩
  rcases hfix with ⟨hText, hEntry, hMkEv⟩
  rcases hcal with ⟨cBase, hProg, hReach, hCName, hCLoad0, hCNotStk⟩
  have hfetchAt := caller_fetchAt hProg
  have hsp32 : 32 ≤ e.state.sp.toNat := by simpa [spec, MaxMessageSize.spec, stackBytes] using hadm.stackRoom
  have hsp32_al : ((e.state.sp - 32#64) &&& 15#64 == 0#64) = true :=
    bv64_sub32_aligned e.state.sp hsp32 hadm.spAligned
  have hstackBytes : e.stackBytes = 32 := hadm.stackBytes
  have hstackIn : ∀ j < 32, stack e (e.state.sp - 32#64 + BitVec.ofNat 64 j) := by
    intro j hj; unfold stack; rw [hstackBytes]
    rw [bv64_sub32_add_j_toNat e.state.sp hsp32 j hj]; omega
  let s0 := e.state
  have hpc0 : s0.pc = e.base := by simpa [hEntry] using hadm.pc
  have hx0_0 : s0.readReg64 (argReg 0) = addr a.config := by
    simpa [argsList, MaxMessageSize.argsList] using hadm.argRegs 0 (by simp [argsList, MaxMessageSize.argsList])
  have hx1_0 : s0.readReg64 (argReg 1) = addr a.out := by
    simpa [argsList, MaxMessageSize.argsList] using hadm.argRegs 1 (by simp [argsList, MaxMessageSize.argsList])
  have hfit_payload : Fits (a.config + maxPayloadSizeOffset) 8 := by
    dsimp only [Fits, configSize, maxPayloadSizeOffset] at hfit_cfg ⊢; omega
  have haddr_payload : addr a.config + 336#64 = addr (a.config + maxPayloadSizeOffset) := by
    apply BitVec.eq_of_toNat_eq
    dsimp only [Fits, configSize, maxPayloadSizeOffset] at hfit_cfg ⊢
    simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : a.config < 2 ^ 64),
      show (336 : Nat) % 2 ^ 64 = 336 from by decide,
      Nat.mod_eq_of_lt (by omega : a.config + 336 < 2 ^ 64)]
  -- Step 0: stp x29, x30, [sp, #-32]!
  have hf0 : e.prog.fetchMem s0.mem s0.pc = some i0 := by
    rw [hpc0, ← BitVec.add_zero e.base]; exact hfetchAt ⟨0, by omega⟩ s0.mem (hProg ▸ hadm.loaded) i0 dec0
  have hcw0_a : s0.mem.canWrite (s0.sp - 32#64) 8 = true :=
    canWrite8_of_canWrite1 s0.mem (s0.sp - 32#64) fun j hj => by
      have ha : s0.sp - 32#64 + BitVec.ofNat 64 j = s0.sp - 32#64 + BitVec.ofNat 64 (0 + j) := by simp
      rw [ha]; exact (hadm.stackPerm _ (hstackIn (0 + j) (by omega))).2
  have hcw0_b : s0.mem.canWrite (s0.sp - 24#64) 8 = true :=
    canWrite8_of_canWrite1 s0.mem (s0.sp - 24#64) fun j hj => by
      have ha : s0.sp - 24#64 + BitVec.ofNat 64 j = s0.sp - 32#64 + BitVec.ofNat 64 (8 + j) :=
        bv64_sub_add_j s0.sp 32 24 8 j rfl
      rw [ha]; exact (hadm.stackPerm _ (hstackIn (8 + j) (by omega))).2
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = e.prog.evalInst i0 s0 := ⟨_, rfl⟩
  have hs1_eq : s1 = (((s0.setMem ((s0.mem.write64 (s0.sp - 32#64) (s0.readReg64 (argReg 29))).write64
      (s0.sp - 24#64) (s0.readReg64 (argReg 30)))).writeReg64 .sp (s0.sp - 32#64)).advancePC) := by
    rw [hs1_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i0, execStp]
    have hspA : checkAddrSPAligned s0 (.PreIndex .sp (-32#64)) = true := by
      unfold checkAddrSPAligned AddrMode.baseReg; change s0.spAligned = true
      unfold Arm64.State.spAligned
      apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, hadm.spAligned]; rfl
    have hea : evalAddrMode s0 (.PreIndex .sp (-32#64)) = (s0.sp - 32#64, some (.sp, s0.sp - 32#64)) := by
      dsimp only [evalAddrMode, State.readReg64]; rw [show s0.sp + -32#64 = s0.sp - 32#64 from by bv_omega]
    simp only [hspA, hea, Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes,
      bv64_sub32_add8, hcw0_a, hcw0_b, Arm64.Memory.writeSized]
    rfl
  have hs1_run : s1.status = .Running := by rw [hs1_eq]; exact hadm.running
  have hs1_pc : s1.pc = e.base + 4#64 := by
    rw [hs1_eq]; simp [State.advancePC, State.writeReg64, State.setMem, hpc0]
  have hs1_sp : s1.sp = s0.sp - 32#64 := by rw [hs1_eq]; rfl
  have hs1_mem_eq : s1.mem = (s0.mem.write64 (s0.sp - 32#64) (s0.readReg64 (argReg 29))).write64
      (s0.sp - 24#64) (s0.readReg64 (argReg 30)) := by rw [hs1_eq]; rfl
  have hs1_perm : ∀ p, s1.mem.perm p = s0.mem.perm p := by
    intro p; rw [hs1_mem_eq, perm_write64, perm_write64]
  have hs1_lazy : ∀ p, s0.mem.isLazyFree p = false → s1.mem.isLazyFree p = false := by
    intro p hp; rw [hs1_mem_eq]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hp)
  have hs1_mem_outside : ∀ p, ¬stack e p → s1.mem.read8 p = s0.mem.read8 p := by
    intro p hp
    have hne1 : ∀ k < 8, p ≠ s0.sp - 32#64 + BitVec.ofNat 64 k := by
      intro k hk heq; exact hp (by rw [heq]; exact hstackIn k (by omega))
    have hne2 : ∀ k < 8, p ≠ s0.sp - 24#64 + BitVec.ofNat 64 k := by
      intro k hk heq; exact hp (by
        have ha : s0.sp - 24#64 + BitVec.ofNat 64 k = s0.sp - 32#64 + BitVec.ofNat 64 (8 + k) :=
          bv64_sub_add_j s0.sp 32 24 8 k rfl
        rw [heq, ha]; exact hstackIn (8 + k) (by omega))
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
  have hs1_keep : ∀ k : BitVec 5, s1.readReg64 (.gpr k) = s0.readReg64 (.gpr k) := by
    intro k; rw [hs1_eq]; rfl
  have hs1_read_x29 : s1.mem.read64 (s0.sp - 32#64) = s0.readReg64 (argReg 29) := by
    rw [hs1_mem_eq, read64_write64_disjoint _ _ _ _ (bv64_sub_disj_slot s0.sp hsp32 32 24 (by omega) (by omega) (Or.inr (by omega))),
      read64_write64_eq]
  have hs1_read_x30 : s1.mem.read64 (s0.sp - 24#64) = s0.readReg64 (argReg 30) := by
    rw [hs1_mem_eq, read64_write64_eq]
  -- Step 1: mov x29, sp (add x29, sp, #0)
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [hs1_pc]; exact hfetchAt ⟨1, by omega⟩ s1.mem hs1_load i1 dec1
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  have hs2_eq : s2 = (s1.writeReg64 (.gpr 29#5) (s1.sp + 0#64)).advancePC := by
    rw [hs2_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i1, execAddSubImm, evalAddSub]
    simp only [State.readReg, State.readReg64, State.writeReg, State.writeReg64,
      show BitVec.zeroExtend 64 (0#12 : BitVec 12) = 0#64 from rfl,
      show (29#5 == 31#5) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    rw [addWithCarry64_false_res]
  have hs2_run : s2.status = .Running := by rw [hs2_eq]; exact hs1_run
  have hs2_pc : s2.pc = e.base + 8#64 := by
    rw [hs2_eq, State.advancePC]; simp [State.writeReg64, hs1_pc, BitVec.add_assoc]
  have hs2_sp : s2.sp = s0.sp - 32#64 := by rw [hs2_eq]; exact hs1_sp
  have hs2_mem : s2.mem = s1.mem := by rw [hs2_eq]; rfl
  have hs2_load : e.prog.CodeLoaded s2.mem := hs2_mem ▸ hs1_load
  have hs2_keep : ∀ k : BitVec 5, k ≠ 29#5 → s2.readReg64 (.gpr k) = s0.readReg64 (.gpr k) := by
    intro k hk; rw [hs2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ 29#5 k _ hk, hs1_keep k]
  -- Step 2: str x1, [sp, #16]
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    rw [hs2_pc]; exact hfetchAt ⟨2, by omega⟩ s2.mem hs2_load i2 dec2
  have hs2_cw : s2.mem.canWrite (s0.sp - 16#64) 8 = true := by
    rw [hs2_mem, canWrite_of_perm_eq hs1_perm]
    exact canWrite8_of_canWrite1 s0.mem (s0.sp - 16#64) fun j hj => by
      have ha : s0.sp - 16#64 + BitVec.ofNat 64 j = s0.sp - 32#64 + BitVec.ofNat 64 (16 + j) :=
        bv64_sub_add_j s0.sp 32 16 16 j rfl
      rw [ha]; exact (hadm.stackPerm _ (hstackIn (16 + j) (by omega))).2
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
  have hs3_eq : s3 = (s2.setMem (s2.mem.write64 (s0.sp - 16#64) (addr a.out))).advancePC := by
    have hx1_2 : s2.readReg64 (.gpr 1#5) = addr a.out := by
      rw [hs2_keep 1#5 (by decide)]; exact hx1_0
    rw [hs3_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i2, execStr]
    have hspA : checkAddrSPAligned s2 (.Offset .sp 16#64) = true := by
      unfold checkAddrSPAligned AddrMode.baseReg; change s2.spAligned = true
      unfold Arm64.State.spAligned; rw [hs2_sp]; exact hsp32_al
    have hea : evalAddrMode s2 (.Offset .sp 16#64) = (s0.sp - 16#64, none) := by
      simp only [evalAddrMode, State.readReg64, hs2_sp, bv64_sub32_add16]
    simp only [hspA, hea, Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes,
      hx1_2, hs2_cw, Arm64.Memory.writeSized]
  have hs3_run : s3.status = .Running := by rw [hs3_eq]; exact hs2_run
  have hs3_pc : s3.pc = e.base + 12#64 := by
    rw [hs3_eq]; simp [State.advancePC, State.setMem, hs2_pc, BitVec.add_assoc]
  have hs3_sp : s3.sp = s0.sp - 32#64 := by rw [hs3_eq]; exact hs2_sp
  have hs3_mem_eq : s3.mem = s1.mem.write64 (s0.sp - 16#64) (addr a.out) := by
    rw [hs3_eq]; dsimp only [State.advancePC, State.setMem]; rw [hs2_mem]
  have hs3_perm : ∀ p, s3.mem.perm p = s0.mem.perm p := by
    intro p; rw [hs3_mem_eq, perm_write64, hs1_perm]
  have hs3_lazy : ∀ p, s0.mem.isLazyFree p = false → s3.mem.isLazyFree p = false := by
    intro p hp; rw [hs3_mem_eq]; exact isLazyFree_write64_false _ _ _ _ (hs1_lazy p hp)
  have hs3_mem_outside : ∀ p, ¬stack e p → s3.mem.read8 p = s0.mem.read8 p := by
    intro p hp
    have hne : ∀ k < 8, p ≠ s0.sp - 16#64 + BitVec.ofNat 64 k := by
      intro k hk heq; exact hp (by
        have ha : s0.sp - 16#64 + BitVec.ofNat 64 k = s0.sp - 32#64 + BitVec.ofNat 64 (16 + k) :=
          bv64_sub_add_j s0.sp 32 16 16 k rfl
        rw [heq, ha]; exact hstackIn (16 + k) (by omega))
    rw [hs3_mem_eq, read8_write64_ne_of_forall _ _ _ _ hne, hs1_mem_outside p hp]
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
  have hs3_keep : ∀ k : BitVec 5, k ≠ 29#5 → s3.readReg64 (.gpr k) = s0.readReg64 (.gpr k) := by
    intro k hk; rw [hs3_eq]; exact hs2_keep k hk
  have hs3_x0 : s3.readReg64 (.gpr 0#5) = addr a.config := by
    rw [hs3_keep 0#5 (by decide)]; exact hx0_0
  have hs3_read_x29 : s3.mem.read64 (s0.sp - 32#64) = s0.readReg64 (argReg 29) := by
    rw [hs3_mem_eq, read64_write64_disjoint _ _ _ _ (bv64_sub_disj_slot s0.sp hsp32 32 16 (by omega) (by omega) (Or.inr (by omega))),
      hs1_read_x29]
  have hs3_read_x30 : s3.mem.read64 (s0.sp - 24#64) = s0.readReg64 (argReg 30) := by
    rw [hs3_mem_eq, read64_write64_disjoint _ _ _ _ (bv64_sub_disj_slot s0.sp hsp32 24 16 (by omega) (by omega) (Or.inr (by omega))),
      hs1_read_x30]
  have hs3_read_out : s3.mem.read64 (s0.sp - 16#64) = addr a.out := by
    rw [hs3_mem_eq, read64_write64_eq]
  -- Step 3: ldr x0, [x0, #336]
  have hf3 : e.prog.fetchMem s3.mem s3.pc = some i3 := by
    rw [hs3_pc]; exact hfetchAt ⟨3, by omega⟩ s3.mem hs3_load i3 dec3
  have hs3_cr : s3.mem.canRead (addr a.config + 336#64) 8 = true := by
    apply canRead_of_perm_mono hs3_perm hs3_lazy
    exact canRead8_of_canRead1 s0.mem (addr a.config + 336#64) fun j hj => by
      rw [haddr_payload]
      have h1 : addr (a.config + maxPayloadSizeOffset) + BitVec.ofNat 64 j = addr ((a.config + maxPayloadSizeOffset) + j) := by
        simpa [addr] using addr_add_nat (a.config + maxPayloadSizeOffset) j (by unfold Fits at hfit_payload; omega)
      rw [h1]
      have hw : Within a.config configSize (addr ((a.config + maxPayloadSizeOffset) + j)) := by
        dsimp only [Fits, configSize, maxPayloadSizeOffset] at hfit_cfg ⊢
        unfold Within addr
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      exact hadm.readPerm _ hw
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = e.prog.evalInst i3 s3 := ⟨_, rfl⟩
  have hs4_st := step_ldr_off e.prog s3 0#5 0#5 (by decide) 336#64 (addr a.config + 336#64)
    (by rw [hs3_x0]) hs3_cr
  rw [← hs4_def] at hs4_st
  obtain ⟨hs4_pc0, hs4_mem, hs4_run0, hs4_sp0, _, hs4_x0_0, hs4_keep⟩ := hs4_st
  have hs4_pc : s4.pc = e.base + 16#64 := by
    rw [hs4_pc0, hs3_pc]; exact bv64_add_add e.base 12#64 4#64 16#64 rfl
  have hs4_sp : s4.sp = s0.sp - 32#64 := hs4_sp0.trans hs3_sp
  have hs4_run : s4.status = .Running := hs4_run0.trans hs3_run
  have hs4_load : e.prog.CodeLoaded s4.mem := hs4_mem ▸ hs3_load
  have hs4_x0 : s4.readReg64 (.gpr 0#5) = BitVec.ofNat 64 (maxPayloadSizeAt m a.config) := by
    rw [hs4_x0_0, haddr_payload]
    have hAgreeN : ∀ j < 8, s3.mem.read8 (addr (a.config + maxPayloadSizeOffset + j)) =
        m (addr (a.config + maxPayloadSizeOffset + j)) := by
      intro j hj
      have hw : Within a.config configSize (addr (a.config + maxPayloadSizeOffset + j)) := by
        dsimp only [Fits, configSize, maxPayloadSizeOffset] at hfit_cfg ⊢
        unfold Within addr
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hs3_mem_outside _ (fun hst => (hadm.stackApart _ hst).2.1 hw), hadm.memory _]
    have h64 : (s3.mem.read64 (addr (a.config + maxPayloadSizeOffset))).toNat = maxPayloadSizeAt m a.config := by
      rw [read64_toNat_eq_u64At s3.mem s3.mem.read8 (fun _ => rfl) (a.config + maxPayloadSizeOffset)]
      exact u64At_eq_of_agree hAgreeN
    apply BitVec.eq_of_toNat_eq
    rw [h64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (maxPayloadSizeAt_lt m a.config)]
  -- Step 4: bl cBase
  have hdec4 : decode ((linkedArr e.base cBase)[4]'(by simp [linkedArr, linkedWords])) =
      some (.bl ((callImm (e.base + 16#64) cBase).signExtend 64 <<< 2)) := by
    change decode (blWord (callImm (e.base + 16#64) cBase)) = _
    exact decode_blWord _
  have hf4 : e.prog.fetchMem s4.mem s4.pc =
      some (.bl ((callImm (e.base + 16#64) cBase).signExtend 64 <<< 2)) := by
    rw [hs4_pc]; exact hfetchAt ⟨4, by omega⟩ s4.mem hs4_load _ hdec4
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = e.prog.evalInst
      (.bl ((callImm (e.base + 16#64) cBase).signExtend 64 <<< 2)) s4 := ⟨_, rfl⟩
  have hs5_eq : s5 = (s4.writeReg64 (.gpr 30#5) (e.base + 20#64)).setPC cBase := by
    rw [hs5_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, State.writeReg]
    have hpc_off : e.base + 16#64 + (callImm (e.base + 16#64) cBase).signExtend 64 <<< 2 = cBase := hReach
    have hret_off : e.base + 16#64 + 4#64 = e.base + 20#64 := bv64_add_add e.base 16#64 4#64 20#64 rfl
    rw [hs4_pc, hpc_off, hret_off]
  have hs5_run : s5.status = .Running := by rw [hs5_eq]; exact hs4_run
  have hs5_pc : s5.pc = cBase := by rw [hs5_eq]; rfl
  have hs5_sp : s5.sp = s0.sp - 32#64 := by rw [hs5_eq]; exact hs4_sp
  have hs5_mem : s5.mem = s3.mem := by rw [hs5_eq]; exact hs4_mem
  have hs5_x0 : s5.readReg64 (.gpr 0#5) = BitVec.ofNat 64 (maxPayloadSizeAt m a.config) := by
    rw [hs5_eq, readReg64_setPC, writeReg64_readReg64_diff _ 30#5 0#5 _ (by decide), hs4_x0]
  have hs5_x30 : s5.readReg64 (argReg 30) = e.base + 20#64 := by
    rw [hs5_eq, readReg64_setPC]; exact writeReg64_readReg64_same _ 30#5 (by decide) _
  -- Callee setup & execution (`lantern_compressed_len`)
  let cProg := Arm64.Program.ofWords cBase cWords.toList
  have hCLoad5 : cProg.CodeLoaded s5.mem := by
    refine codeLoaded_of_mem_eq hCLoad0 (fun i hi => ?_) (fun p => hs5_mem ▸ hs3_perm p)
      (fun p hp => hs5_mem ▸ hs3_lazy p hp)
    rw [hs5_mem]; apply hs3_mem_outside
    apply hCNotStk
    have hb : cProg.base = cBase := rfl
    have hlen : cProg.code.length = 4 * cWords.size := by simp [cProg, ofWords_code_length]
    have hcl0 := hCLoad0; rw [Arm64.Program.CodeLoaded] at hcl0
    have hcpl : cBase.toNat + cProg.code.length ≤ 2 ^ 64 := hcl0.2.1
    unfold Within; rw [hb]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt (by rw [hlen] at hi; omega)]
    rw [hlen] at hi; omega
  let cArg : CompressedLen.Args := UInt64.ofNat (maxPayloadSizeAt m a.config)
  have hcArg_toNat : cArg.toNat = maxPayloadSizeAt m a.config :=
    UInt64.toNat_ofNat_of_lt' (maxPayloadSizeAt_lt m a.config)
  let eC : Contract.Env :=
    { state := s5
      prog := cProg
      base := cBase
      textBytes := cBytes.size
      calleeName := fun _ => ""
      mkEvent := fun i st =>
        ⟨st.pc, st.sp, dataAccesses i st, if isCall i then some st.pc else none⟩
      stackBytes := 0
      entryOffset := 0 }
  have hCAdm : Lantern.ARM64.lantern_compressed_len.machine.admissible eC s5.mem.read8 cArg := by
    refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_⟩
    refine
      { loaded := hCLoad5
        placed := by
          have hcl := hCLoad5; rw [Arm64.Program.CodeLoaded] at hcl
          have hlen : cProg.code.length = cBytes.size := by simp [cProg, ofWords_code_length]; decide
          show cBase.toNat + cBytes.size ≤ 2 ^ 64; rw [← hlen]; exact hcl.2.1
        running := hs5_run
        pc := by simp [eC, hs5_pc]
        memory := fun _ => rfl
        argCount := by simp
        argRegs := fun i hi => by
          have hlen : ([cArg.toNat] : List Nat).length = 1 := rfl
          have hi0 : i = 0 := by
            change i < ([cArg.toNat] : List Nat).length at hi; omega
          subst hi0
          change s5.readReg64 (argReg 0) = addr cArg.toNat
          rw [hcArg_toNat, addr]; exact hs5_x0
        argFit := fun x hx => by
          simp only [List.mem_singleton] at hx; subst hx; rw [hcArg_toNat]; exact maxPayloadSizeAt_lt m a.config
        spAligned := by
          change s5.sp.toNat % 16 = 0
          rw [hs5_sp, bv64_sub32_toNat s0.sp hsp32]
          have h16 : s0.sp.toNat % 16 = 0 := hadm.spAligned; omega
        stackBytes := rfl
        stackRoom := by dsimp only [eC]; exact Nat.zero_le _
        stackApart := fun p hp => by
          exfalso; unfold stack at hp; change s5.sp.toNat - 0 ≤ p.toNat ∧ p.toNat < s5.sp.toNat at hp; omega
        dataApart := fun _ h => False.elim h
        stackPerm := fun p hp => by
          exfalso; unfold stack at hp; change s5.sp.toNat - 0 ≤ p.toNat ∧ p.toNat < s5.sp.toNat at hp; omega
        readPerm := fun _ h => False.elim h
        writePerm := fun _ h => False.elim h }
  obtain ⟨⟨fc, rc, evsC, hwalkC, hprojC⟩, hUniqueC⟩ :=
    Lantern.ARM64.lantern_compressed_len.equal eC s5.mem.read8 cArg trivial hCAdm
  have ⟨hGuarC0, hRetC⟩ := hUniqueC fc rc ⟨evsC, hwalkC, hprojC⟩
  have hGuarC := hprojC ▸ hGuarC0
  obtain ⟨hwC_mk, hC_acc, hC_len, hC_info, hfc_run, hfc_mem⟩ :=
    callee_trace_info hCLoad5 hs5_run hs5_pc hs5_x0 (maxPayloadSizeAt_lt m a.config) hwalkC
  have hfc_pc : fc.pc = e.base + 20#64 := hRetC.1.1.trans hs5_x30
  have hfc_sp : fc.sp = s0.sp - 32#64 := hRetC.1.2.1.trans hs5_sp
  have hfc_load : e.prog.CodeLoaded fc.mem := hfc_mem ▸ hs5_mem ▸ hs3_load
  have hfc_perm : ∀ p, fc.mem.perm p = s0.mem.perm p := by
    intro p; rw [hfc_mem, hs5_mem, hs3_perm]
  have hfc_lazy : ∀ p, s0.mem.isLazyFree p = false → fc.mem.isLazyFree p = false := by
    intro p hp; rw [hfc_mem, hs5_mem]; exact hs3_lazy p hp
  have hfc_read_x29 : fc.mem.read64 (s0.sp - 32#64) = s0.readReg64 (argReg 29) := by
    rw [hfc_mem, hs5_mem, hs3_read_x29]
  have hfc_read_x30 : fc.mem.read64 (s0.sp - 24#64) = s0.readReg64 (argReg 30) := by
    rw [hfc_mem, hs5_mem, hs3_read_x30]
  have hfc_read_out : fc.mem.read64 (s0.sp - 16#64) = addr a.out := by
    rw [hfc_mem, hs5_mem, hs3_read_out]
  have hfc_mem_nonstack : ∀ p, ¬stack e p → fc.mem.read8 p = m p := by
    intro p hp; rw [hfc_mem, hs5_mem, hs3_mem_outside p hp, hadm.memory]
  have hfc_saved : ∀ k, (19 ≤ k ∧ k ≤ 28 ∨ k = 18) → fc.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk
    have hk_ne29 : BitVec.ofNat 5 k ≠ 29#5 := by
      intro h; have := congrArg BitVec.toNat h
      rcases hk with ⟨h1, h2⟩ | rfl; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega; simp at this
    have hk_ne30 : BitVec.ofNat 5 k ≠ 30#5 := by
      intro h; have := congrArg BitVec.toNat h
      rcases hk with ⟨h1, h2⟩ | rfl; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega; simp at this
    have hk_ne0 : BitVec.ofNat 5 k ≠ 0#5 := by
      intro h; have := congrArg BitVec.toNat h
      rcases hk with ⟨h1, h2⟩ | rfl; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega; simp at this
    have hcs : fc.readReg64 (argReg k) = s5.readReg64 (argReg k) := by
      rcases hk with ⟨h1, h2⟩ | rfl
      · exact hRetC.1.2.2.1 k h1 (by omega)
      · exact hRetC.1.2.2.2
    have h54 : s5.readReg64 (argReg k) = s4.readReg64 (argReg k) := by
      rw [hs5_eq, readReg64_setPC]; exact writeReg64_readReg64_diff _ 30#5 _ _ hk_ne30
    have h43 : s4.readReg64 (argReg k) = s3.readReg64 (argReg k) := by
      exact hs4_keep _ hk_ne0
    rw [hcs, h54, h43]; exact hs3_keep _ hk_ne29
  have hfc_c : fc.pstate.c = decide (2 ^ 64 ≤ boundNat (maxPayloadSizeAt m a.config)) := by
    rw [hRetC.2]
    change decide (2 ^ 64 ≤ CompressedLen.boundNat (s5.readReg64 (argReg 0)).toNat) = _
    rw [show s5.readReg64 (argReg 0) = BitVec.ofNat 64 (maxPayloadSizeAt m a.config) from hs5_x0,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (maxPayloadSizeAt_lt m a.config)]
  have hfc_x0 : boundNat (maxPayloadSizeAt m a.config) < 2 ^ 64 →
      fc.readReg64 (argReg 0) = BitVec.ofNat 64 (boundNat (maxPayloadSizeAt m a.config)) := by
    intro hlt_bn
    have hresC := hGuarC.result
    change CompressedLen.spec.result s5.mem.read8 cArg (fc.readReg64 (argReg 0)).toNat fc.mem.read8 at hresC
    have hst := hresC.2.1 (by rw [hcArg_toNat]; exact hlt_bn)
    apply BitVec.eq_of_toNat_eq
    rw [hst, hcArg_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_bn]
  -- Lift DWalk across caller + callee
  let evs03 := [e.mkEvent i0 s0, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3,
    e.mkEvent (.bl ((callImm (e.base + 16#64) cBase).signExtend 64 <<< 2)) s4]
  let evsPre := evs03 ++ evsC
  have hw_lift : ∀ f evsTail, DWalk e.prog e.mkEvent 0 fc f evsTail →
      DWalk e.prog e.mkEvent 0 e.state f (evsPre ++ evsTail) := by
    intro f evsTail htail
    have h4_eq : DWalk e.prog e.mkEvent 1 s5 f (evsC ++ evsTail) := by
      rw [hProg, hMkEv]
      exact dwalk_compose_call (Nat.le_refl 1) hwC_mk (by rw [← hProg, ← hMkEv]; exact htail)
    have h_bl : DWalk e.prog e.mkEvent 0 s4 f
        (e.mkEvent (.bl ((callImm (e.base + 16#64) cBase).signExtend 64 <<< 2)) s4 :: (evsC ++ evsTail)) :=
      .step hs4_run hf4 (by simp [isReturn])
        (by rw [depthAfter_call 0 (by simp [isCall]), ← hs5_def]; exact h4_eq)
    have hw3 : DWalk e.prog e.mkEvent 0 s3 f
        (e.mkEvent i3 s3 :: e.mkEvent (.bl ((callImm (e.base + 16#64) cBase).signExtend 64 <<< 2)) s4 :: (evsC ++ evsTail)) :=
      dwalk_flat_step_state hs3_run hf3 rfl rfl hs4_def h_bl
    have hw2 : DWalk e.prog e.mkEvent 0 s2 f
        (e.mkEvent i2 s2 :: e.mkEvent i3 s3 :: e.mkEvent (.bl ((callImm (e.base + 16#64) cBase).signExtend 64 <<< 2)) s4 :: (evsC ++ evsTail)) :=
      dwalk_flat_step_state hs2_run hf2 rfl rfl hs3_def hw3
    have hw1 : DWalk e.prog e.mkEvent 0 s1 f
        (e.mkEvent i1 s1 :: e.mkEvent i2 s2 :: e.mkEvent i3 s3 :: e.mkEvent (.bl ((callImm (e.base + 16#64) cBase).signExtend 64 <<< 2)) s4 :: (evsC ++ evsTail)) :=
      dwalk_flat_step_state hs1_run hf1 rfl rfl hs2_def hw2
    have hw0 : DWalk e.prog e.mkEvent 0 s0 f
        (e.mkEvent i0 s0 :: e.mkEvent i1 s1 :: e.mkEvent i2 s2 :: e.mkEvent i3 s3 :: e.mkEvent (.bl ((callImm (e.base + 16#64) cBase).signExtend 64 <<< 2)) s4 :: (evsC ++ evsTail)) :=
      dwalk_flat_step_state hadm.running hf0 rfl rfl hs1_def hw1
    simpa [evsPre, evs03, List.cons_append, List.append_assoc] using hw0
  have hev0 : e.mkEvent i0 s0 = ⟨s0.pc, s0.sp, [⟨true, s0.sp - 32#64, 8⟩, ⟨true, s0.sp - 24#64, 8⟩], none⟩ := by
    rw [hMkEv]; dsimp only [mkEvent]; rw [dataAccesses_stp_pre32]
  have hev1 : e.mkEvent i1 s1 = ⟨s1.pc, s0.sp - 32#64, [], none⟩ := by
    rw [hMkEv]; dsimp only [mkEvent, dataAccesses, i1]; rw [hs1_sp]
  have hev2 : e.mkEvent i2 s2 = ⟨s2.pc, s0.sp - 32#64, [⟨true, s0.sp - 16#64, 8⟩], none⟩ := by
    rw [hMkEv]; dsimp only [mkEvent]; rw [dataAccesses_str_sp16, hs2_sp, bv64_sub32_add16]
  have hev3 : e.mkEvent i3 s3 = ⟨s3.pc, s0.sp - 32#64, [⟨false, addr a.config + 336#64, 8⟩], none⟩ := by
    rw [hMkEv]; dsimp only [mkEvent]
    have hacc : dataAccesses i3 s3 = [⟨false, s3.readReg64 (.gpr 0#5) + 336#64, 8⟩] := rfl
    rw [hacc, hs3_sp, hs3_x0]
  have hev4 : e.mkEvent (.bl ((callImm (e.base + 16#64) cBase).signExtend 64 <<< 2)) s4 =
      ⟨s4.pc, s0.sp - 32#64, [], some cBase⟩ := by
    rw [hMkEv]; dsimp only [mkEvent, dataAccesses]; rw [hs4_sp, hs4_pc, hReach]
  have hPre_acc : evsPre.flatMap Event.accesses =
      [⟨true, s0.sp - 32#64, 8⟩, ⟨true, s0.sp - 24#64, 8⟩,
       ⟨true, s0.sp - 16#64, 8⟩, ⟨false, addr a.config + 336#64, 8⟩] := by
    dsimp only [evsPre, evs03]
    simp only [List.flatMap_cons, hev0, hev1, hev2, hev3, hev4,
      List.cons_append, List.nil_append, List.append_nil, hC_acc]
  have hPre_calls : evsPre.filterMap (fun ev => ev.target.map e.calleeName) = ["lantern_compressed_len"] := by
    have hC_nc : evsC.filterMap (fun ev => ev.target.map e.calleeName) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro ev hev
      rw [(hC_info ev hev).1]; rfl
    dsimp only [evsPre, evs03]
    simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil, hev0, hev1, hev2, hev3, hev4, Option.map_none, Option.map_some, hC_nc, hCName]; rfl
  have hPre_len : evsPre.length = 5 + (if 2 ^ 64 ≤ maxPayloadSizeAt m a.config + 32 then 5 else 6) := by
    simp only [evsPre, evs03, List.length_append, List.length_cons, List.length_nil, hC_len]
  have hPre_low : ∀ ev ∈ evsPre, (s0.sp - ev.low).toNat ≤ 32 := by
    intro ev hev
    simp only [evsPre, evs03, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with (rfl | rfl | rfl | rfl | rfl) | hevC
    · rw [hev0]; simp
    · rw [hev1, bv64_sub32_toNat_diff s0.sp hsp32]; exact Nat.le_refl 32
    · rw [hev2, bv64_sub32_toNat_diff s0.sp hsp32]; exact Nat.le_refl 32
    · rw [hev3, bv64_sub32_toNat_diff s0.sp hsp32]; exact Nat.le_refl 32
    · rw [hev4, bv64_sub32_toNat_diff s0.sp hsp32]; exact Nat.le_refl 32
    · have hlow := (hC_info ev hevC).2
      rw [hlow, hs5_sp, bv64_sub32_toNat_diff s0.sp hsp32]; exact Nat.le_refl 32
  exact ⟨⟨cBase, s1, s2, s3, s4, s5, fc, evsPre, evsC, hProg, hsp32, hsp32_al, hstackIn,
    hfit_cfg, hfit_out, hfc_pc, hfc_sp, hfc_run, hfc_mem, hfc_load, hfc_perm, hfc_lazy,
    hfc_read_x29, hfc_read_x30, hfc_read_out, hfc_mem_nonstack, hfc_saved, hfc_c, hfc_x0,
    hPre_acc, hPre_calls, hPre_len, hPre_low, hw_lift⟩⟩

private def eval_fn_goal (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  ∃ f evs, DWalk e.prog e.mkEvent 0 e.state f evs ∧
    evs.flatMap Event.accesses =
      [⟨true, e.state.sp - 32#64, 8⟩, ⟨true, e.state.sp - 24#64, 8⟩,
       ⟨true, e.state.sp - 16#64, 8⟩, ⟨false, addr a.config + 336#64, 8⟩] ++
      (if framedNat (maxPayloadSizeAt m a.config) < 2 ^ 64 then
        [⟨false, e.state.sp - 16#64, 8⟩, ⟨true, addr a.out, 8⟩,
         ⟨false, e.state.sp - 32#64, 8⟩, ⟨false, e.state.sp - 24#64, 8⟩]
       else
        [⟨false, e.state.sp - 32#64, 8⟩, ⟨false, e.state.sp - 24#64, 8⟩]) ∧
    evs.length =
      5 + (if 2 ^ 64 ≤ maxPayloadSizeAt m a.config + 32 then 5 else 6) +
        (if 2 ^ 64 ≤ boundNat (maxPayloadSizeAt m a.config) then 4
         else if 2 ^ 64 ≤ framedNat (maxPayloadSizeAt m a.config) then 6
         else 11) ∧
    calls e evs = ["lantern_compressed_len"] ∧
    spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) ∧
    Returned e f

/-! ### Shared Overflow Tail (`+0x40` / words 16..18) -/

private structure OvTailState (e : Env) (s : Arm64.State) where
  s1 : Arm64.State
  s2 : Arm64.State
  f  : Arm64.State
  evsTail : List Event
  hwTail : DWalk e.prog e.mkEvent 0 s f evsTail
  hf_pc : f.pc = e.state.readReg64 (argReg 30)
  hf_sp : f.sp = e.state.sp
  hf_mem : f.mem = s.mem
  hf_x0 : f.readReg64 (argReg 0) = 4#64
  hf_saved : ∀ k, (19 ≤ k ∧ k ≤ 28 ∨ k = 18) →
    f.readReg64 (argReg k) = s.readReg64 (argReg k)
  hf_x29 : f.readReg64 (argReg 29) = e.state.readReg64 (argReg 29)
  hev_acc : evsTail.flatMap Event.accesses =
    [⟨false, e.state.sp - 32#64, 8⟩, ⟨false, e.state.sp - 24#64, 8⟩]
  hev_calls : evsTail.filterMap (fun ev => ev.target.map e.calleeName) = []
  hev_len : evsTail.length = 3
  hev_low : ∀ ev ∈ evsTail, (e.state.sp - ev.low).toNat ≤ 32

private theorem eval_tail_ov_at16 (e : Env) (cBase : BitVec 64) (s : Arm64.State)
    (hadm_stackBytes : e.stackBytes = 32)
    (hMkEv : e.mkEvent = mkEvent)
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords e.base cBase))
    (hsp32 : 32 ≤ e.state.sp.toNat)
    (hsp32_al : ((e.state.sp - 32#64) &&& 15#64 == 0#64) = true)
    (hstackIn : ∀ j < 32, stack e (e.state.sp - 32#64 + BitVec.ofNat 64 j))
    (hstackPerm : ∀ p, stack e p → e.state.mem.canRead p 1 = true ∧ e.state.mem.canWrite p 1 = true)
    (hs_run : s.status = .Running)
    (hs_pc : s.pc = e.base + 64#64)
    (hs_sp : s.sp = e.state.sp - 32#64)
    (hs_load : e.prog.CodeLoaded s.mem)
    (hs_perm : ∀ p, s.mem.perm p = e.state.mem.perm p)
    (hs_lazy : ∀ p, e.state.mem.isLazyFree p = false → s.mem.isLazyFree p = false)
    (hs_x29 : s.mem.read64 (e.state.sp - 32#64) = e.state.readReg64 (argReg 29))
    (hs_x30 : s.mem.read64 (e.state.sp - 24#64) = e.state.readReg64 (argReg 30)) :
    Nonempty (OvTailState e s) := by
  have _ := hadm_stackBytes
  have hfetchAt := caller_fetchAt hProg
  -- Step A: mov x0, #4 (idx 16)
  have hf16 : e.prog.fetchMem s.mem s.pc = some i16 := by
    rw [hs_pc]; exact hfetchAt ⟨16, by omega⟩ s.mem hs_load i16 dec16
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = e.prog.evalInst i16 s := ⟨_, rfl⟩
  have hs1_st := step_movz e.prog s 0#5 (by decide) 4#16 0
  rw [← hs1_def] at hs1_st
  obtain ⟨hs1_pc0, hs1_mem, hs1_run0, hs1_sp0, _, hs1_x0, hs1_keep⟩ := hs1_st
  have hs1_pc : s1.pc = e.base + 68#64 := by
    rw [hs1_pc0, hs_pc]; exact bv64_add_add e.base 64#64 4#64 68#64 rfl
  have hs1_sp : s1.sp = e.state.sp - 32#64 := hs1_sp0.trans hs_sp
  have hs1_run : s1.status = .Running := hs1_run0.trans hs_run
  have hs1_load : e.prog.CodeLoaded s1.mem := hs1_mem ▸ hs_load
  -- Step B: ldp x29, x30, [sp], #32 (idx 17)
  have hf17 : e.prog.fetchMem s1.mem s1.pc = some i17 := by
    rw [hs1_pc]; exact hfetchAt ⟨17, by omega⟩ s1.mem hs1_load i17 dec17
  have hs1_cr_a : s1.mem.canRead (e.state.sp - 32#64) 8 = true := by
    rw [hs1_mem]
    exact canRead_of_perm_mono hs_perm hs_lazy _ 8
      (canRead8_of_canRead1 e.state.mem (e.state.sp - 32#64) fun j hj =>
        (hstackPerm _ (hstackIn j (by omega))).1)
  have hs1_cr_b : s1.mem.canRead (e.state.sp - 24#64) 8 = true := by
    rw [hs1_mem]
    exact canRead_of_perm_mono hs_perm hs_lazy _ 8
      (canRead8_of_canRead1 e.state.mem (e.state.sp - 24#64) fun j hj => by
        have ha : e.state.sp - 24#64 + BitVec.ofNat 64 j = e.state.sp - 32#64 + BitVec.ofNat 64 (8 + j) :=
          bv64_sub_add_j e.state.sp 32 24 8 j rfl
        rw [ha]; exact (hstackPerm _ (hstackIn (8 + j) (by omega))).1)
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = e.prog.evalInst i17 s1 := ⟨_, rfl⟩
  have hs2_eq : s2 = (((s1.writeReg64 (.gpr 29#5) (s1.mem.read64 (e.state.sp - 32#64))).writeReg64
      (.gpr 30#5) (s1.mem.read64 (e.state.sp - 24#64))).writeReg64 .sp e.state.sp).advancePC := by
    rw [hs2_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i17, execLdp]
    have hspA : checkAddrSPAligned s1 (.PostIndex .sp 32#64) = true := by
      unfold checkAddrSPAligned AddrMode.baseReg; change s1.spAligned = true
      unfold Arm64.State.spAligned; rw [hs1_sp]; exact hsp32_al
    have hea : evalAddrMode s1 (.PostIndex .sp 32#64) = (e.state.sp - 32#64, some (.sp, e.state.sp)) := by
      dsimp only [evalAddrMode, State.readReg64]; rw [hs1_sp, bv64_sub32_add32]
    simp only [hspA, hea, Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes,
      bv64_sub32_add8, hs1_cr_a, hs1_cr_b, Arm64.Memory.readSized]
    rfl
  have hs2_pc : s2.pc = e.base + 72#64 := by
    rw [hs2_eq]; simp [State.advancePC, State.writeReg64, hs1_pc, BitVec.add_assoc]
  have hs2_sp : s2.sp = e.state.sp := by rw [hs2_eq]; rfl
  have hs2_run : s2.status = .Running := by rw [hs2_eq]; exact hs1_run
  have hs2_mem : s2.mem = s.mem := by rw [hs2_eq]; exact hs1_mem
  have hs2_load : e.prog.CodeLoaded s2.mem := hs2_mem ▸ hs_load
  have hs2_x30 : s2.readReg64 (.gpr 30#5) = e.state.readReg64 (argReg 30) := by
    rw [hs2_eq, readReg64_advancePC]
    change ((s1.writeReg64 (.gpr 29#5) _).writeReg64 (.gpr 30#5) _).readReg64 (.gpr 30#5) = _
    rw [writeReg64_readReg64_same _ 30#5 (by decide), hs1_mem, hs_x30]
  have hs2_x0 : s2.readReg64 (.gpr 0#5) = 4#64 := by
    rw [hs2_eq, readReg64_advancePC]
    change ((s1.writeReg64 (.gpr 29#5) _).writeReg64 (.gpr 30#5) _).readReg64 (.gpr 0#5) = _
    rw [writeReg64_readReg64_diff _ 30#5 0#5 _ (by decide),
      writeReg64_readReg64_diff _ 29#5 0#5 _ (by decide), hs1_x0]
    rfl
  -- Step C: ret x30 (idx 18)
  have hf18 : e.prog.fetchMem s2.mem s2.pc = some i18 := by
    rw [hs2_pc]; exact hfetchAt ⟨18, by omega⟩ s2.mem hs2_load i18 dec18
  obtain ⟨f, hf_def⟩ : ∃ f, f = e.prog.evalInst i18 s2 := ⟨_, rfl⟩
  have hf_st := step_ret e.prog i18 s2 rfl
  rw [← hf_def] at hf_st
  obtain ⟨hf_pc0, hf_mem0, hf_run0, hf_sp0, hf_keep⟩ := hf_st
  have hf_pc : f.pc = e.state.readReg64 (argReg 30) := hf_pc0.trans hs2_x30
  have hf_sp : f.sp = e.state.sp := hf_sp0.trans hs2_sp
  have hf_mem : f.mem = s.mem := hf_mem0.trans hs2_mem
  have hf_run : f.status = .Running := hf_run0.trans hs2_run
  have hf_x0 : f.readReg64 (argReg 0) = 4#64 := by
    change f.readReg64 (.gpr 0#5) = 4#64; rw [hf_keep 0#5, hs2_x0]
  have hf_x29 : f.readReg64 (argReg 29) = e.state.readReg64 (argReg 29) := by
    change f.readReg64 (.gpr 29#5) = _
    rw [hf_keep 29#5, hs2_eq, readReg64_advancePC]
    change ((s1.writeReg64 (.gpr 29#5) _).writeReg64 (.gpr 30#5) _).readReg64 (.gpr 29#5) = _
    rw [writeReg64_readReg64_diff _ 30#5 29#5 _ (by decide),
      writeReg64_readReg64_same _ 29#5 (by decide), hs1_mem, hs_x29]
  have hf_saved : ∀ k, (19 ≤ k ∧ k ≤ 28 ∨ k = 18) →
      f.readReg64 (argReg k) = s.readReg64 (argReg k) := by
    intro k hk
    have hkeq : argReg k = .gpr (BitVec.ofNat 5 k) := rfl
    rw [hkeq]
    have hk_sub : 19 ≤ k ∧ k ≤ 28 ∨ k = 18 := hk
    have hk30 : BitVec.ofNat 5 k ≠ 30#5 := by
      intro h; have := congrArg BitVec.toNat h
      rcases hk_sub with ⟨h1, h2⟩ | hk18; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega; simp [hk18] at this
    have hk29 : BitVec.ofNat 5 k ≠ 29#5 := by
      intro h; have := congrArg BitVec.toNat h
      rcases hk_sub with ⟨h1, h2⟩ | hk18; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega; simp [hk18] at this
    have hk0 : BitVec.ofNat 5 k ≠ 0#5 := by
      intro h; have := congrArg BitVec.toNat h
      rcases hk_sub with ⟨h1, h2⟩ | hk18; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega; simp [hk18] at this
    rw [hf_keep (BitVec.ofNat 5 k), hs2_eq, readReg64_advancePC]
    change ((s1.writeReg64 (.gpr 29#5) _).writeReg64 (.gpr 30#5) _).readReg64 (.gpr (BitVec.ofNat 5 k)) = _
    rw [writeReg64_readReg64_diff _ 30#5 _ _ hk30,
      writeReg64_readReg64_diff _ 29#5 _ _ hk29]
    exact hs1_keep _ hk0
  let evsTail := [e.mkEvent i16 s, e.mkEvent i17 s1, e.mkEvent i18 s2]
  have hwTail : DWalk e.prog e.mkEvent 0 s f evsTail :=
    dwalk_flat_step_state hs_run hf16 rfl rfl hs1_def
      (dwalk_flat_step_state hs1_run hf17 rfl rfl hs2_def
      (hf_def ▸ .last hs2_run hf18 rfl (hf_def ▸ hf_run)))
  have hev16 : e.mkEvent i16 s = ⟨s.pc, e.state.sp - 32#64, [], none⟩ := by
    rw [hMkEv]; dsimp only [mkEvent, dataAccesses, i16]; rw [hs_sp]
  have hev17 : e.mkEvent i17 s1 = ⟨s1.pc, e.state.sp - 32#64,
      [⟨false, e.state.sp - 32#64, 8⟩, ⟨false, e.state.sp - 24#64, 8⟩], none⟩ := by
    rw [hMkEv]; dsimp only [mkEvent]; rw [dataAccesses_ldp17_post32, hs1_sp, bv64_sub32_add8]
  have hev18 : e.mkEvent i18 s2 = ⟨s2.pc, e.state.sp, [], none⟩ := by
    rw [hMkEv]; dsimp only [mkEvent, dataAccesses, i18]; rw [hs2_sp]
  have hev_acc : evsTail.flatMap Event.accesses =
      [⟨false, e.state.sp - 32#64, 8⟩, ⟨false, e.state.sp - 24#64, 8⟩] := by
    dsimp only [evsTail]
    simp only [List.flatMap_cons, List.flatMap_nil, hev16, hev17, hev18,
      List.nil_append, List.append_nil]
  have hev_calls : evsTail.filterMap (fun ev => ev.target.map e.calleeName) = [] := by
    dsimp only [evsTail]; rw [hev16, hev17, hev18]; rfl
  have hev_len : evsTail.length = 3 := rfl
  have hev_low : ∀ ev ∈ evsTail, (e.state.sp - ev.low).toNat ≤ 32 := by
    intro ev hev
    simp only [evsTail, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl
    · rw [hev16, bv64_sub32_toNat_diff e.state.sp hsp32]; exact Nat.le_refl 32
    · rw [hev17, bv64_sub32_toNat_diff e.state.sp hsp32]; exact Nat.le_refl 32
    · rw [hev18]; simp
  exact ⟨⟨s1, s2, f, evsTail, hwTail, hf_pc, hf_sp, hf_mem, hf_x0, hf_saved, hf_x29,
    hev_acc, hev_calls, hev_len, hev_low⟩⟩

/-! ### Branch 1: Callee Overflow (`2^64 ≤ boundNat (maxPayloadSizeAt m a.config)`) -/

private theorem eval_fn_overflow1 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfix : fixEnv e) (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hpre : PreState e m a) (hov : 2 ^ 64 ≤ boundNat (maxPayloadSizeAt m a.config)) :
    eval_fn_goal e m a := by
  rcases hpre with ⟨cBase, s1, s2, s3, s4, s5, fc, evsPre, evsC, hProg, hsp32, hsp32_al, hstackIn,
    hfit_cfg, hfit_out, hfc_pc, hfc_sp, hfc_run, _hfc_mem, hfc_load, hfc_perm, hfc_lazy,
    hfc_read_x29, hfc_read_x30, _hfc_read_out, hfc_mem_nonstack, hfc_saved, hfc_c, _hfc_x0,
    hPre_acc, hPre_calls, hPre_len, hPre_low, hw_lift⟩
  rcases hfix with ⟨_hText, _hEntry, hMkEv⟩
  have hfetchAt := caller_fetchAt hProg
  have hfc_c_t : fc.pstate.c = true := by rw [hfc_c]; exact decide_eq_true hov
  -- Step 5: b.cs +44 (idx 5 -> offset 64 = idx 16)
  have hf5 : e.prog.fetchMem fc.mem fc.pc = some i5 := by
    rw [hfc_pc]; exact hfetchAt ⟨5, by omega⟩ fc.mem hfc_load i5 dec5
  obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = e.prog.evalInst i5 fc := ⟨_, rfl⟩
  have hs6_st := step_bCond_cs_taken e.prog fc 44#64 hfc_c_t
  rw [← hs6_def] at hs6_st
  obtain ⟨hs6_pc0, hs6_mem, hs6_run0, hs6_sp0, hs6_keep⟩ := hs6_st
  have hs6_pc : s6.pc = e.base + 64#64 := by
    rw [hs6_pc0, hfc_pc]; exact bv64_add_add e.base 20#64 44#64 64#64 rfl
  have hs6_sp : s6.sp = e.state.sp - 32#64 := hs6_sp0.trans hfc_sp
  have hs6_run : s6.status = .Running := hs6_run0.trans hfc_run
  have hs6_load : e.prog.CodeLoaded s6.mem := hs6_mem ▸ hfc_load
  have hs6_perm : ∀ p, s6.mem.perm p = e.state.mem.perm p := fun p => hs6_mem ▸ hfc_perm p
  have hs6_lazy : ∀ p, e.state.mem.isLazyFree p = false → s6.mem.isLazyFree p = false :=
    fun p hp => hs6_mem ▸ hfc_lazy p hp
  have hs6_x29 : s6.mem.read64 (e.state.sp - 32#64) = e.state.readReg64 (argReg 29) :=
    hs6_mem ▸ hfc_read_x29
  have hs6_x30 : s6.mem.read64 (e.state.sp - 24#64) = e.state.readReg64 (argReg 30) :=
    hs6_mem ▸ hfc_read_x30
  obtain ⟨⟨s7, s8, f, trOv, hwOv, hf_pc, hf_sp, hf_mem0, hf_x0, hf_saved0, hf_x29,
      hev_ov_acc, hev_ov_calls, hev_ov_len, hev_ov_low⟩⟩ :=
    eval_tail_ov_at16 e cBase s6 hadm.stackBytes hMkEv hProg hsp32 hsp32_al hstackIn hadm.stackPerm
      hs6_run hs6_pc hs6_sp hs6_load hs6_perm hs6_lazy hs6_x29 hs6_x30
  have hf_mem : f.mem = fc.mem := hf_mem0.trans hs6_mem
  have hf_saved : ∀ k, (19 ≤ k ∧ k ≤ 29 ∨ k = 18) →
      f.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk
    by_cases hk29 : k = 29
    · subst hk29; exact hf_x29
    · have hk_sub : 19 ≤ k ∧ k ≤ 28 ∨ k = 18 := by
        rcases hk with ⟨h1, h2⟩ | rfl; exact Or.inl ⟨h1, by omega⟩; exact Or.inr rfl
      have hkeq : argReg k = .gpr (BitVec.ofNat 5 k) := rfl
      rw [hf_saved0 k hk_sub, hkeq, hs6_keep (BitVec.ofNat 5 k)]
      exact hfc_saved k hk_sub
  let evsTail : List Event := e.mkEvent i5 fc :: trOv
  have hwTail : DWalk e.prog e.mkEvent 0 fc f evsTail :=
    dwalk_flat_step_state hfc_run hf5 rfl rfl hs6_def hwOv
  obtain ⟨evs, hevs_def⟩ : ∃ evs, evs = evsPre ++ evsTail := ⟨_, rfl⟩
  have hwalk : DWalk e.prog e.mkEvent 0 e.state f evs := hevs_def ▸ hw_lift f evsTail hwTail
  have hev5 : e.mkEvent i5 fc = ⟨fc.pc, e.state.sp - 32#64, [], none⟩ := by
    rw [hMkEv]; dsimp only [mkEvent, dataAccesses, i5]; rw [hfc_sp]
  have hevs_acc : evs.flatMap Event.accesses =
      [⟨true, e.state.sp - 32#64, 8⟩, ⟨true, e.state.sp - 24#64, 8⟩,
       ⟨true, e.state.sp - 16#64, 8⟩, ⟨false, addr a.config + 336#64, 8⟩] ++
      [⟨false, e.state.sp - 32#64, 8⟩, ⟨false, e.state.sp - 24#64, 8⟩] := by
    rw [hevs_def, List.flatMap_append, hPre_acc]
    dsimp only [evsTail]
    rw [List.flatMap_cons, hev5, List.nil_append, hev_ov_acc]
  have hf_not_lt : ¬ framedNat (maxPayloadSizeAt m a.config) < 2 ^ 64 := by
    unfold framedNat framingOverhead; omega
  have hf_ge : 2 ^ 64 ≤ framedNat (maxPayloadSizeAt m a.config) := by omega
  have hevs_len : evs.length =
      5 + (if 2 ^ 64 ≤ maxPayloadSizeAt m a.config + 32 then 5 else 6) +
        (if 2 ^ 64 ≤ boundNat (maxPayloadSizeAt m a.config) then 4
         else if 2 ^ 64 ≤ framedNat (maxPayloadSizeAt m a.config) then 6
         else 11) := by
    rw [hevs_def, List.length_append, hPre_len]
    simp only [evsTail, List.length_cons, hev_ov_len, hov, ↓reduceIte]
  have hevs_calls : calls e evs = ["lantern_compressed_len"] := by
    rw [hevs_def]; unfold calls; rw [List.filterMap_append, hPre_calls]
    dsimp only [evsTail]; rw [List.filterMap_cons, hev5, Option.map_none, hev_ov_calls]; rfl
  have hreads : ∀ p ∈ (project e f evs).reads, spec.readable m a p := by
    intro p hp
    change p ∈ dataBytes e false evs at hp
    unfold dataBytes at hp; rw [hevs_acc] at hp
    simp only [List.mem_filter, List.mem_flatMap, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with ⟨⟨da, ⟨hda, _hwr⟩, hpa⟩, hfilt⟩
    rcases hda with ((rfl | rfl | rfl | rfl) | (rfl | rfl)) <;>
      first
      | (exfalso; have hf : false = true := _hwr; cases hf)
      | (simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpa
         rcases hpa with ⟨j, hj, rfl⟩
         first
         | (dsimp only [spec, MaxMessageSize.spec, MaxMessageSize.readable, Within, configSize]
            dsimp only [Fits, configSize, maxPayloadSizeOffset] at hfit_cfg
            have htonat : (addr a.config + 336#64 + BitVec.ofNat 64 j).toNat = a.config + 336 + j := by
              simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
              rw [Nat.mod_eq_of_lt (by omega : a.config < 2 ^ 64),
                show (336 : Nat) % 2 ^ 64 = 336 from by decide,
                Nat.mod_eq_of_lt (by omega : a.config + 336 < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : a.config + 336 + j < 2 ^ 64)]
            rw [htonat]; omega)
         | (exfalso; have hstk := hstackIn j (by omega); simp [hstk] at hfilt; done)
         | (exfalso
            have ha : e.state.sp - 24#64 + BitVec.ofNat 64 j = e.state.sp - 32#64 + BitVec.ofNat 64 (8 + j) :=
              bv64_sub_add_j e.state.sp 32 24 8 j rfl
            have hstk : stack e _ := ha ▸ hstackIn (8 + j) (by omega); simp [hstk] at hfilt; done))
  have hwrites : ∀ p ∈ (project e f evs).writes, spec.writable m a p := by
    intro p hp
    change p ∈ dataBytes e true evs at hp
    unfold dataBytes at hp; rw [hevs_acc] at hp
    simp only [List.mem_filter, List.mem_flatMap, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with ⟨⟨da, ⟨hda, _hwr⟩, hpa⟩, hfilt⟩
    rcases hda with ((rfl | rfl | rfl | rfl) | (rfl | rfl)) <;>
      first
      | (exfalso; have hf : false = true := _hwr; cases hf)
      | (simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpa
         rcases hpa with ⟨j, hj, rfl⟩
         first
         | (exfalso; have hstk := hstackIn j (by omega); simp [hstk] at hfilt; done)
         | (exfalso
            have ha : e.state.sp - 24#64 + BitVec.ofNat 64 j = e.state.sp - 32#64 + BitVec.ofNat 64 (8 + j) :=
              bv64_sub_add_j e.state.sp 32 24 8 j rfl
            have hstk : stack e _ := ha ▸ hstackIn (8 + j) (by omega); simp [hstk] at hfilt; done)
         | (exfalso
            have ha : e.state.sp - 16#64 + BitVec.ofNat 64 j = e.state.sp - 32#64 + BitVec.ofNat 64 (16 + j) :=
              bv64_sub_add_j e.state.sp 32 16 16 j rfl
            have hstk : stack e _ := ha ▸ hstackIn (16 + j) (by omega); simp [hstk] at hfilt; done))
  have hstack : (project e f evs).stack ≤ spec.stackBound .arm64 m a := by
    change stackUse e evs ≤ 32
    refine stackUse_le_of_all e evs 32 fun ev hev => ?_
    rw [hevs_def, List.mem_append] at hev
    rcases hev with hp | ht
    · exact hPre_low ev hp
    · simp only [evsTail, List.mem_cons] at ht
      rcases ht with rfl | hov_ev
      · rw [hev5, bv64_sub32_toNat_diff e.state.sp hsp32]; exact Nat.le_refl 32
      · exact hev_ov_low ev hov_ev
  have hsteps : (project e f evs).steps ≤ stepBound m a := by
    change evs.length ≤ stepBound m a
    rw [hevs_len]; unfold stepBound
    by_cases h1 : 2 ^ 64 ≤ maxPayloadSizeAt m a.config + 32 <;> simp [h1, hov]
  have hunch : ∀ p, ¬spec.writable m a p → ¬stack e p → (project e f evs).after p = m p := by
    intro p _ hnstk
    change f.mem.read8 p = m p
    rw [hf_mem]
    exact hfc_mem_nonstack p hnstk
  have hres_out : SameBytes m (project e f evs).after a.out 8 := by
    intro j hj
    have haddr_eq : addr (a.out + j) = addr a.out + BitVec.ofNat 64 j := by
      simpa [addr] using (addr_add_nat a.out j (by unfold Fits at hfit_out; omega)).symm
    have hnstk : ¬stack e (addr (a.out + j)) := by
      intro hst; rw [haddr_eq] at hst
      exact (hadm.stackApart _ hst).2.2 (within_of_add hfit_out hj)
    change f.mem.read8 (addr (a.out + j)) = m (addr (a.out + j))
    rw [hf_mem, hfc_mem_nonstack _ hnstk]
  have hres : spec.result m a (project e f evs).status (project e f evs).after := by
    change spec.result m a (f.readReg64 (argReg 0)).toNat (project e f evs).after
    dsimp only [spec, MaxMessageSize.spec]
    rw [result_overflow hf_ge]
    exact ⟨by rw [hf_x0]; rfl, hres_out⟩
  have hguar : spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) :=
    mk_guarantees .arm64 stepBound (stack e) m a (project e f evs)
      hres hwrites hreads hunch
      (fun c hc => by change c ∈ calls e evs at hc; rw [hevs_calls] at hc; simp at hc; subst hc; decide)
      hstack hsteps rfl
  have hret : Returned e f :=
    ⟨hf_pc, hf_sp, fun k hk1 hk2 => hf_saved k (Or.inl ⟨hk1, hk2⟩), hf_saved 18 (Or.inr rfl)⟩
  refine ⟨f, evs, hwalk, ?_, hevs_len, hevs_calls, hguar, hret⟩
  rw [hevs_acc]; simp [hf_not_lt]

/-! ### Branch 2: Framing Overflow (`boundNat n < 2^64 ∧ 2^64 ≤ framedNat n`) -/

private theorem eval_fn_overflow2 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfix : fixEnv e) (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hpre : PreState e m a)
    (hnot_bov : ¬ 2 ^ 64 ≤ boundNat (maxPayloadSizeAt m a.config))
    (hf_ge : 2 ^ 64 ≤ framedNat (maxPayloadSizeAt m a.config)) :
    eval_fn_goal e m a := by
  rcases hpre with ⟨cBase, s1, s2, s3, s4, s5, fc, evsPre, evsC, hProg, hsp32, hsp32_al, hstackIn,
    hfit_cfg, hfit_out, hfc_pc, hfc_sp, hfc_run, _hfc_mem, hfc_load, hfc_perm, hfc_lazy,
    hfc_read_x29, hfc_read_x30, _hfc_read_out, hfc_mem_nonstack, hfc_saved, hfc_c, hfc_x0,
    hPre_acc, hPre_calls, hPre_len, hPre_low, hw_lift⟩
  rcases hfix with ⟨_hText, _hEntry, hMkEv⟩
  have hfetchAt := caller_fetchAt hProg
  have hlt_bn : boundNat (maxPayloadSizeAt m a.config) < 2 ^ 64 := by omega
  have hfc_c_f : fc.pstate.c = false := by rw [hfc_c]; exact decide_eq_false hnot_bov
  have hfc_x0_val : fc.readReg64 (argReg 0) = BitVec.ofNat 64 (boundNat (maxPayloadSizeAt m a.config)) :=
    hfc_x0 hlt_bn
  -- Step 5: b.cs +44 (not taken -> offset 24 = idx 6)
  have hf5 : e.prog.fetchMem fc.mem fc.pc = some i5 := by
    rw [hfc_pc]; exact hfetchAt ⟨5, by omega⟩ fc.mem hfc_load i5 dec5
  obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = e.prog.evalInst i5 fc := ⟨_, rfl⟩
  have hs6_st := step_bCond_cs_fall e.prog fc 44#64 hfc_c_f
  rw [← hs6_def] at hs6_st
  obtain ⟨hs6_pc0, hs6_mem, hs6_run0, hs6_sp0, hs6_keep⟩ := hs6_st
  have hs6_pc : s6.pc = e.base + 24#64 := by
    rw [hs6_pc0, hfc_pc]; exact bv64_add_add e.base 20#64 4#64 24#64 rfl
  have hs6_sp : s6.sp = e.state.sp - 32#64 := hs6_sp0.trans hfc_sp
  have hs6_run : s6.status = .Running := hs6_run0.trans hfc_run
  have hs6_load : e.prog.CodeLoaded s6.mem := hs6_mem ▸ hfc_load
  have hs6_x0 : s6.readReg64 (.gpr 0#5) = BitVec.ofNat 64 (boundNat (maxPayloadSizeAt m a.config)) := by
    rw [hs6_keep]; exact hfc_x0_val
  -- Step 6: adds x0, x0, #1024 (idx 6 -> offset 28 = idx 7)
  have hf6 : e.prog.fetchMem s6.mem s6.pc = some i6 := by
    rw [hs6_pc]; exact hfetchAt ⟨6, by omega⟩ s6.mem hs6_load i6 dec6
  obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = e.prog.evalInst i6 s6 := ⟨_, rfl⟩
  have hs7_st := step_adds_x0_1024 e.prog s6
  rw [← hs7_def] at hs7_st
  obtain ⟨hs7_pc0, hs7_mem, hs7_run0, hs7_sp0, _hs7_x0, hs7_c0, hs7_keep⟩ := hs7_st
  have hs7_pc : s7.pc = e.base + 28#64 := by
    rw [hs7_pc0, hs6_pc]; exact bv64_add_add e.base 24#64 4#64 28#64 rfl
  have hs7_sp : s7.sp = e.state.sp - 32#64 := hs7_sp0.trans hs6_sp
  have hs7_run : s7.status = .Running := hs7_run0.trans hs6_run
  have hs7_load : e.prog.CodeLoaded s7.mem := hs7_mem ▸ hs6_load
  have hs6_x0_toNat : (s6.readReg64 (.gpr 0#5)).toNat = boundNat (maxPayloadSizeAt m a.config) := by
    rw [hs6_x0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_bn]
  have hs7_c : s7.pstate.c = true := by
    rw [hs7_c0, hs6_x0_toNat]
    exact decide_eq_true (by unfold framedNat framingOverhead at hf_ge; exact hf_ge)
  -- Step 7: b.cs +36 (taken -> offset 64 = idx 16)
  have hf7 : e.prog.fetchMem s7.mem s7.pc = some i7 := by
    rw [hs7_pc]; exact hfetchAt ⟨7, by omega⟩ s7.mem hs7_load i7 dec7
  obtain ⟨s8, hs8_def⟩ : ∃ s8, s8 = e.prog.evalInst i7 s7 := ⟨_, rfl⟩
  have hs8_st := step_bCond_cs_taken e.prog s7 36#64 hs7_c
  rw [← hs8_def] at hs8_st
  obtain ⟨hs8_pc0, hs8_mem, hs8_run0, hs8_sp0, hs8_keep⟩ := hs8_st
  have hs8_pc : s8.pc = e.base + 64#64 := by
    rw [hs8_pc0, hs7_pc]; exact bv64_add_add e.base 28#64 36#64 64#64 rfl
  have hs8_sp : s8.sp = e.state.sp - 32#64 := hs8_sp0.trans hs7_sp
  have hs8_run : s8.status = .Running := hs8_run0.trans hs7_run
  have hs8_load : e.prog.CodeLoaded s8.mem := hs8_mem ▸ hs7_load
  have hs8_perm : ∀ p, s8.mem.perm p = e.state.mem.perm p :=
    fun p => hs8_mem ▸ hs7_mem ▸ hs6_mem ▸ hfc_perm p
  have hs8_lazy : ∀ p, e.state.mem.isLazyFree p = false → s8.mem.isLazyFree p = false :=
    fun p hp => hs8_mem ▸ hs7_mem ▸ hs6_mem ▸ hfc_lazy p hp
  have hs8_x29 : s8.mem.read64 (e.state.sp - 32#64) = e.state.readReg64 (argReg 29) :=
    hs8_mem ▸ hs7_mem ▸ hs6_mem ▸ hfc_read_x29
  have hs8_x30 : s8.mem.read64 (e.state.sp - 24#64) = e.state.readReg64 (argReg 30) :=
    hs8_mem ▸ hs7_mem ▸ hs6_mem ▸ hfc_read_x30
  obtain ⟨⟨s9, s10, f, trOv, hwOv, hf_pc, hf_sp, hf_mem0, hf_x0, hf_saved0, hf_x29,
      hev_ov_acc, hev_ov_calls, hev_ov_len, hev_ov_low⟩⟩ :=
    eval_tail_ov_at16 e cBase s8 hadm.stackBytes hMkEv hProg hsp32 hsp32_al hstackIn hadm.stackPerm
      hs8_run hs8_pc hs8_sp hs8_load hs8_perm hs8_lazy hs8_x29 hs8_x30
  have hf_mem : f.mem = fc.mem := hf_mem0.trans (hs8_mem.trans (hs7_mem.trans hs6_mem))
  have hf_saved : ∀ k, (19 ≤ k ∧ k ≤ 29 ∨ k = 18) →
      f.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk
    by_cases hk29 : k = 29
    · subst hk29; exact hf_x29
    · have hk_sub : 19 ≤ k ∧ k ≤ 28 ∨ k = 18 := by
        rcases hk with ⟨h1, h2⟩ | rfl; exact Or.inl ⟨h1, by omega⟩; exact Or.inr rfl
      have hkeq : argReg k = .gpr (BitVec.ofNat 5 k) := rfl
      have hk0 : BitVec.ofNat 5 k ≠ 0#5 := by
        intro h; have := congrArg BitVec.toNat h
        rcases hk_sub with ⟨h1, h2⟩ | rfl; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega; simp at this
      rw [hf_saved0 k hk_sub, hkeq, hs8_keep _, hs7_keep _ hk0, hs6_keep _]
      exact hfc_saved k hk_sub
  let evsTail : List Event := [e.mkEvent i5 fc, e.mkEvent i6 s6, e.mkEvent i7 s7] ++ trOv
  have hwTail : DWalk e.prog e.mkEvent 0 fc f evsTail :=
    dwalk_flat_step_state hfc_run hf5 rfl rfl hs6_def
      (dwalk_flat_step_state hs6_run hf6 rfl rfl hs7_def
      (dwalk_flat_step_state hs7_run hf7 rfl rfl hs8_def hwOv))
  obtain ⟨evs, hevs_def⟩ : ∃ evs, evs = evsPre ++ evsTail := ⟨_, rfl⟩
  have hwalk : DWalk e.prog e.mkEvent 0 e.state f evs := hevs_def ▸ hw_lift f evsTail hwTail
  have hev5 : e.mkEvent i5 fc = ⟨fc.pc, e.state.sp - 32#64, [], none⟩ := by
    rw [hMkEv]; dsimp only [mkEvent, dataAccesses, i5]; rw [hfc_sp]
  have hev6 : e.mkEvent i6 s6 = ⟨s6.pc, e.state.sp - 32#64, [], none⟩ := by
    rw [hMkEv]; dsimp only [mkEvent, dataAccesses, i6]; rw [hs6_sp]
  have hev7 : e.mkEvent i7 s7 = ⟨s7.pc, e.state.sp - 32#64, [], none⟩ := by
    rw [hMkEv]; dsimp only [mkEvent, dataAccesses, i7]; rw [hs7_sp]
  have hevs_acc : evs.flatMap Event.accesses =
      [⟨true, e.state.sp - 32#64, 8⟩, ⟨true, e.state.sp - 24#64, 8⟩,
       ⟨true, e.state.sp - 16#64, 8⟩, ⟨false, addr a.config + 336#64, 8⟩] ++
      [⟨false, e.state.sp - 32#64, 8⟩, ⟨false, e.state.sp - 24#64, 8⟩] := by
    rw [hevs_def, List.flatMap_append, hPre_acc]
    dsimp only [evsTail]
    rw [List.flatMap_append, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil,
      hev5, hev6, hev7]
    simp only [List.nil_append, List.append_nil]
    rw [hev_ov_acc]
  have hf_not_lt : ¬ framedNat (maxPayloadSizeAt m a.config) < 2 ^ 64 := by omega
  have hevs_len : evs.length =
      5 + (if 2 ^ 64 ≤ maxPayloadSizeAt m a.config + 32 then 5 else 6) +
        (if 2 ^ 64 ≤ boundNat (maxPayloadSizeAt m a.config) then 4
         else if 2 ^ 64 ≤ framedNat (maxPayloadSizeAt m a.config) then 6
         else 11) := by
    rw [hevs_def, List.length_append, hPre_len]
    dsimp only [evsTail]; rw [List.length_append]
    simp only [List.length_cons, List.length_nil, hev_ov_len, hnot_bov, hf_ge, ↓reduceIte]
  have hevs_calls : calls e evs = ["lantern_compressed_len"] := by
    rw [hevs_def]; unfold calls; rw [List.filterMap_append, hPre_calls]
    dsimp only [evsTail]
    rw [List.filterMap_append, List.filterMap_cons, List.filterMap_cons, List.filterMap_cons,
      List.filterMap_nil, hev5, hev6, hev7, hev_ov_calls]
    rfl
  have hreads : ∀ p ∈ (project e f evs).reads, spec.readable m a p := by
    intro p hp
    change p ∈ dataBytes e false evs at hp
    unfold dataBytes at hp; rw [hevs_acc] at hp
    simp only [List.mem_filter, List.mem_flatMap, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with ⟨⟨da, ⟨hda, _hwr⟩, hpa⟩, hfilt⟩
    rcases hda with ((rfl | rfl | rfl | rfl) | (rfl | rfl)) <;>
      first
      | (exfalso; have hf : false = true := _hwr; cases hf)
      | (simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpa
         rcases hpa with ⟨j, hj, rfl⟩
         first
         | (dsimp only [spec, MaxMessageSize.spec, MaxMessageSize.readable, Within, configSize]
            dsimp only [Fits, configSize, maxPayloadSizeOffset] at hfit_cfg
            have htonat : (addr a.config + 336#64 + BitVec.ofNat 64 j).toNat = a.config + 336 + j := by
              simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
              rw [Nat.mod_eq_of_lt (by omega : a.config < 2 ^ 64),
                show (336 : Nat) % 2 ^ 64 = 336 from by decide,
                Nat.mod_eq_of_lt (by omega : a.config + 336 < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : a.config + 336 + j < 2 ^ 64)]
            rw [htonat]; omega)
         | (exfalso; have hstk := hstackIn j (by omega); simp [hstk] at hfilt; done)
         | (exfalso
            have ha : e.state.sp - 24#64 + BitVec.ofNat 64 j = e.state.sp - 32#64 + BitVec.ofNat 64 (8 + j) :=
              bv64_sub_add_j e.state.sp 32 24 8 j rfl
            have hstk : stack e _ := ha ▸ hstackIn (8 + j) (by omega); simp [hstk] at hfilt; done))
  have hwrites : ∀ p ∈ (project e f evs).writes, spec.writable m a p := by
    intro p hp
    change p ∈ dataBytes e true evs at hp
    unfold dataBytes at hp; rw [hevs_acc] at hp
    simp only [List.mem_filter, List.mem_flatMap, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with ⟨⟨da, ⟨hda, _hwr⟩, hpa⟩, hfilt⟩
    rcases hda with ((rfl | rfl | rfl | rfl) | (rfl | rfl)) <;>
      first
      | (exfalso; have hf : false = true := _hwr; cases hf)
      | (simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpa
         rcases hpa with ⟨j, hj, rfl⟩
         first
         | (exfalso; have hstk := hstackIn j (by omega); simp [hstk] at hfilt; done)
         | (exfalso
            have ha : e.state.sp - 24#64 + BitVec.ofNat 64 j = e.state.sp - 32#64 + BitVec.ofNat 64 (8 + j) :=
              bv64_sub_add_j e.state.sp 32 24 8 j rfl
            have hstk : stack e _ := ha ▸ hstackIn (8 + j) (by omega); simp [hstk] at hfilt; done)
         | (exfalso
            have ha : e.state.sp - 16#64 + BitVec.ofNat 64 j = e.state.sp - 32#64 + BitVec.ofNat 64 (16 + j) :=
              bv64_sub_add_j e.state.sp 32 16 16 j rfl
            have hstk : stack e _ := ha ▸ hstackIn (16 + j) (by omega); simp [hstk] at hfilt; done))
  have hstack : (project e f evs).stack ≤ spec.stackBound .arm64 m a := by
    change stackUse e evs ≤ 32
    refine stackUse_le_of_all e evs 32 fun ev hev => ?_
    rw [hevs_def, List.mem_append] at hev
    rcases hev with hp | ht
    · exact hPre_low ev hp
    · simp only [evsTail, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with (rfl | rfl | rfl) | hov_ev
      · rw [hev5, bv64_sub32_toNat_diff e.state.sp hsp32]; exact Nat.le_refl 32
      · rw [hev6, bv64_sub32_toNat_diff e.state.sp hsp32]; exact Nat.le_refl 32
      · rw [hev7, bv64_sub32_toNat_diff e.state.sp hsp32]; exact Nat.le_refl 32
      · exact hev_ov_low ev hov_ev
  have hsteps : (project e f evs).steps ≤ stepBound m a := by
    change evs.length ≤ stepBound m a
    rw [hevs_len]; unfold stepBound
    by_cases h1 : 2 ^ 64 ≤ maxPayloadSizeAt m a.config + 32 <;> simp [h1, hnot_bov, hf_ge]
  have hunch : ∀ p, ¬spec.writable m a p → ¬stack e p → (project e f evs).after p = m p := by
    intro p _ hnstk
    change f.mem.read8 p = m p
    rw [hf_mem]
    exact hfc_mem_nonstack p hnstk
  have hres_out : SameBytes m (project e f evs).after a.out 8 := by
    intro j hj
    have haddr_eq : addr (a.out + j) = addr a.out + BitVec.ofNat 64 j := by
      simpa [addr] using (addr_add_nat a.out j (by unfold Fits at hfit_out; omega)).symm
    have hnstk : ¬stack e (addr (a.out + j)) := by
      intro hst; rw [haddr_eq] at hst
      exact (hadm.stackApart _ hst).2.2 (within_of_add hfit_out hj)
    change f.mem.read8 (addr (a.out + j)) = m (addr (a.out + j))
    rw [hf_mem, hfc_mem_nonstack _ hnstk]
  have hres : spec.result m a (project e f evs).status (project e f evs).after := by
    change spec.result m a (f.readReg64 (argReg 0)).toNat (project e f evs).after
    dsimp only [spec, MaxMessageSize.spec]
    rw [result_overflow hf_ge]
    exact ⟨by rw [hf_x0]; rfl, hres_out⟩
  have hguar : spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) :=
    mk_guarantees .arm64 stepBound (stack e) m a (project e f evs)
      hres hwrites hreads hunch
      (fun c hc => by change c ∈ calls e evs at hc; rw [hevs_calls] at hc; simp at hc; subst hc; decide)
      hstack hsteps rfl
  have hret : Returned e f :=
    ⟨hf_pc, hf_sp, fun k hk1 hk2 => hf_saved k (Or.inl ⟨hk1, hk2⟩), hf_saved 18 (Or.inr rfl)⟩
  refine ⟨f, evs, hwalk, ?_, hevs_len, hevs_calls, hguar, hret⟩
  rw [hevs_acc]; simp [hf_not_lt]

/-! ### Branch 3: Normal Path (`framedNat (maxPayloadSizeAt m a.config) < 2^64`) -/

private theorem eval_fn_ok (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfix : fixEnv e) (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hpre : PreState e m a) (hf_lt : framedNat (maxPayloadSizeAt m a.config) < 2 ^ 64) :
    eval_fn_goal e m a := by
  rcases hpre with ⟨cBase, s1, s2, s3, s4, s5, fc, evsPre, evsC, hProg, hsp32, hsp32_al, hstackIn,
    hfit_cfg, hfit_out, hfc_pc, hfc_sp, hfc_run, _hfc_mem, hfc_load, hfc_perm, hfc_lazy,
    hfc_read_x29, hfc_read_x30, hfc_read_out, hfc_mem_nonstack, hfc_saved, hfc_c, hfc_x0,
    hPre_acc, hPre_calls, hPre_len, hPre_low, hw_lift⟩
  rcases hfix with ⟨hText, _hEntry, hMkEv⟩
  have hfetchAt := caller_fetchAt hProg
  have hnot_bov : ¬ 2 ^ 64 ≤ boundNat (maxPayloadSizeAt m a.config) := by
    unfold framedNat framingOverhead at hf_lt; omega
  have hnot_fov : ¬ 2 ^ 64 ≤ framedNat (maxPayloadSizeAt m a.config) := by omega
  have hlt_bn : boundNat (maxPayloadSizeAt m a.config) < 2 ^ 64 := by omega
  have hfc_c_f : fc.pstate.c = false := by rw [hfc_c]; exact decide_eq_false hnot_bov
  have hfc_x0_val : fc.readReg64 (argReg 0) = BitVec.ofNat 64 (boundNat (maxPayloadSizeAt m a.config)) :=
    hfc_x0 hlt_bn
  -- Step 5: b.cs +44 (not taken -> offset 24 = idx 6)
  have hf5 : e.prog.fetchMem fc.mem fc.pc = some i5 := by
    rw [hfc_pc]; exact hfetchAt ⟨5, by omega⟩ fc.mem hfc_load i5 dec5
  obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = e.prog.evalInst i5 fc := ⟨_, rfl⟩
  have hs6_st := step_bCond_cs_fall e.prog fc 44#64 hfc_c_f
  rw [← hs6_def] at hs6_st
  obtain ⟨hs6_pc0, hs6_mem, hs6_run0, hs6_sp0, hs6_keep⟩ := hs6_st
  have hs6_pc : s6.pc = e.base + 24#64 := by
    rw [hs6_pc0, hfc_pc]; exact bv64_add_add e.base 20#64 4#64 24#64 rfl
  have hs6_sp : s6.sp = e.state.sp - 32#64 := hs6_sp0.trans hfc_sp
  have hs6_run : s6.status = .Running := hs6_run0.trans hfc_run
  have hs6_load : e.prog.CodeLoaded s6.mem := hs6_mem ▸ hfc_load
  have hs6_x0 : s6.readReg64 (.gpr 0#5) = BitVec.ofNat 64 (boundNat (maxPayloadSizeAt m a.config)) := by
    rw [hs6_keep]; exact hfc_x0_val
  -- Step 6: adds x0, x0, #1024 (idx 6 -> offset 28 = idx 7)
  have hf6 : e.prog.fetchMem s6.mem s6.pc = some i6 := by
    rw [hs6_pc]; exact hfetchAt ⟨6, by omega⟩ s6.mem hs6_load i6 dec6
  obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = e.prog.evalInst i6 s6 := ⟨_, rfl⟩
  have hs7_st := step_adds_x0_1024 e.prog s6
  rw [← hs7_def] at hs7_st
  obtain ⟨hs7_pc0, hs7_mem, hs7_run0, hs7_sp0, hs7_x0_0, hs7_c0, hs7_keep⟩ := hs7_st
  have hs7_pc : s7.pc = e.base + 28#64 := by
    rw [hs7_pc0, hs6_pc]; exact bv64_add_add e.base 24#64 4#64 28#64 rfl
  have hs7_sp : s7.sp = e.state.sp - 32#64 := hs7_sp0.trans hs6_sp
  have hs7_run : s7.status = .Running := hs7_run0.trans hs6_run
  have hs7_load : e.prog.CodeLoaded s7.mem := hs7_mem ▸ hs6_load
  have hs6_x0_toNat : (s6.readReg64 (.gpr 0#5)).toNat = boundNat (maxPayloadSizeAt m a.config) := by
    rw [hs6_x0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_bn]
  have hs7_x0 : s7.readReg64 (.gpr 0#5) = BitVec.ofNat 64 (framedNat (maxPayloadSizeAt m a.config)) := by
    rw [hs7_x0_0, hs6_x0]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_bn,
      show (1024#64 : BitVec 64).toNat = 1024 from rfl,
      Nat.mod_eq_of_lt (by unfold framedNat framingOverhead at hf_lt; exact hf_lt),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf_lt]
    rfl
  have hs7_c : s7.pstate.c = false := by
    rw [hs7_c0, hs6_x0_toNat]
    exact decide_eq_false (by unfold framedNat framingOverhead at hf_lt; omega)
  -- Step 7: b.cs +36 (not taken -> offset 32 = idx 8)
  have hf7 : e.prog.fetchMem s7.mem s7.pc = some i7 := by
    rw [hs7_pc]; exact hfetchAt ⟨7, by omega⟩ s7.mem hs7_load i7 dec7
  obtain ⟨s8, hs8_def⟩ : ∃ s8, s8 = e.prog.evalInst i7 s7 := ⟨_, rfl⟩
  have hs8_st := step_bCond_cs_fall e.prog s7 36#64 hs7_c
  rw [← hs8_def] at hs8_st
  obtain ⟨hs8_pc0, hs8_mem, hs8_run0, hs8_sp0, hs8_keep⟩ := hs8_st
  have hs8_pc : s8.pc = e.base + 32#64 := by
    rw [hs8_pc0, hs7_pc]; exact bv64_add_add e.base 28#64 4#64 32#64 rfl
  have hs8_sp : s8.sp = e.state.sp - 32#64 := hs8_sp0.trans hs7_sp
  have hs8_run : s8.status = .Running := hs8_run0.trans hs7_run
  have hs8_load : e.prog.CodeLoaded s8.mem := hs8_mem ▸ hs7_load
  have hs8_x0 : s8.readReg64 (.gpr 0#5) = BitVec.ofNat 64 (framedNat (maxPayloadSizeAt m a.config)) := by
    rw [hs8_keep]; exact hs7_x0
  -- Step 8: movz x9, #16, lsl #16 (idx 8 -> offset 36 = idx 9)
  have hf8 : e.prog.fetchMem s8.mem s8.pc = some i8 := by
    rw [hs8_pc]; exact hfetchAt ⟨8, by omega⟩ s8.mem hs8_load i8 dec8
  obtain ⟨s9, hs9_def⟩ : ∃ s9, s9 = e.prog.evalInst i8 s8 := ⟨_, rfl⟩
  have hs9_st := step_movz e.prog s8 9#5 (by decide) 16#16 16
  rw [← hs9_def] at hs9_st
  obtain ⟨hs9_pc0, hs9_mem, hs9_run0, hs9_sp0, _, hs9_x9_0, hs9_keep⟩ := hs9_st
  have hs9_pc : s9.pc = e.base + 36#64 := by
    rw [hs9_pc0, hs8_pc]; exact bv64_add_add e.base 32#64 4#64 36#64 rfl
  have hs9_sp : s9.sp = e.state.sp - 32#64 := hs9_sp0.trans hs8_sp
  have hs9_run : s9.status = .Running := hs9_run0.trans hs8_run
  have hs9_load : e.prog.CodeLoaded s9.mem := hs9_mem ▸ hs8_load
  have hs9_x9 : s9.readReg64 (.gpr 9#5) = 1048576#64 := by
    rw [hs9_x9_0]; decide
  have hs9_x0 : s9.readReg64 (.gpr 0#5) = BitVec.ofNat 64 (framedNat (maxPayloadSizeAt m a.config)) := by
    rw [hs9_keep _ (by decide), hs8_x0]
  -- Step 9: cmp x0, x9 (idx 9 -> offset 40 = idx 10)
  have hf9 : e.prog.fetchMem s9.mem s9.pc = some i9 := by
    rw [hs9_pc]; exact hfetchAt ⟨9, by omega⟩ s9.mem hs9_load i9 dec9
  obtain ⟨s10, hs10_def⟩ : ∃ s10, s10 = e.prog.evalInst i9 s9 := ⟨_, rfl⟩
  have hs10_st := step_cmp_x0_x9 e.prog s9
  rw [← hs10_def] at hs10_st
  obtain ⟨hs10_pc0, hs10_mem, hs10_run0, hs10_sp0, hs10_c0, hs10_keep⟩ := hs10_st
  have hs10_pc : s10.pc = e.base + 40#64 := by
    rw [hs10_pc0, hs9_pc]; exact bv64_add_add e.base 36#64 4#64 40#64 rfl
  have hs10_sp : s10.sp = e.state.sp - 32#64 := hs10_sp0.trans hs9_sp
  have hs10_run : s10.status = .Running := hs10_run0.trans hs9_run
  have hs10_load : e.prog.CodeLoaded s10.mem := hs10_mem ▸ hs9_load
  have hs10_x0 : s10.readReg64 (.gpr 0#5) = BitVec.ofNat 64 (framedNat (maxPayloadSizeAt m a.config)) := by
    rw [hs10_keep]; exact hs9_x0
  have hs10_x9 : s10.readReg64 (.gpr 9#5) = 1048576#64 := by
    rw [hs10_keep]; exact hs9_x9
  have hs10_c : s10.pstate.c = decide (1048576 ≤ framedNat (maxPayloadSizeAt m a.config)) := by
    rw [hs10_c0, hs9_x9, hs9_x0, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf_lt]
  -- Step 10: csel x0, x0, x9, hs (idx 10 -> offset 44 = idx 11)
  have hf10 : e.prog.fetchMem s10.mem s10.pc = some i10 := by
    rw [hs10_pc]; exact hfetchAt ⟨10, by omega⟩ s10.mem hs10_load i10 dec10
  obtain ⟨s11, hs11_def⟩ : ∃ s11, s11 = e.prog.evalInst i10 s10 := ⟨_, rfl⟩
  have hs11_st := step_csel_hs_x0_x9 e.prog s10
  rw [← hs11_def] at hs11_st
  obtain ⟨hs11_pc0, hs11_mem, hs11_run0, hs11_sp0, hs11_x0_0, hs11_keep⟩ := hs11_st
  have hs11_pc : s11.pc = e.base + 44#64 := by
    rw [hs11_pc0, hs10_pc]; exact bv64_add_add e.base 40#64 4#64 44#64 rfl
  have hs11_sp : s11.sp = e.state.sp - 32#64 := hs11_sp0.trans hs10_sp
  have hs11_run : s11.status = .Running := hs11_run0.trans hs10_run
  have hs11_load : e.prog.CodeLoaded s11.mem := hs11_mem ▸ hs10_load
  have hs11_x0 : s11.readReg64 (.gpr 0#5) = BitVec.ofNat 64 (sizeNat (maxPayloadSizeAt m a.config)) := by
    rw [hs11_x0_0, hs10_c, hs10_x0, hs10_x9]
    unfold sizeNat minMessageSize
    by_cases hle : 1048576 ≤ framedNat (maxPayloadSizeAt m a.config)
    · have hmax : max (framedNat (maxPayloadSizeAt m a.config)) 1048576 =
          framedNat (maxPayloadSizeAt m a.config) := Nat.max_eq_left hle
      have hcond : decide (1048576 ≤ framedNat (maxPayloadSizeAt m a.config)) = true := decide_eq_true hle
      simp only [hcond, ↓reduceIte, hmax]
    · have hmax : max (framedNat (maxPayloadSizeAt m a.config)) 1048576 = 1048576 :=
        Nat.max_eq_right (Nat.le_of_not_ge hle)
      have hcond : decide (1048576 ≤ framedNat (maxPayloadSizeAt m a.config)) = false := decide_eq_false hle
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, hmax]
  -- Step 11: ldr x1, [sp, #16] (idx 11 -> offset 48 = idx 12)
  have hf11 : e.prog.fetchMem s11.mem s11.pc = some i11 := by
    rw [hs11_pc]; exact hfetchAt ⟨11, by omega⟩ s11.mem hs11_load i11 dec11
  have hs11_sp_al : checkAddrSPAligned s11 (.Offset .sp 16#64) = true := by
    unfold checkAddrSPAligned AddrMode.baseReg; change s11.spAligned = true
    unfold Arm64.State.spAligned; rw [hs11_sp]; exact hsp32_al
  have hs11_mem_fc : s11.mem = fc.mem :=
    hs11_mem.trans (hs10_mem.trans (hs9_mem.trans (hs8_mem.trans (hs7_mem.trans hs6_mem))))
  have hs11_cr : s11.mem.canRead (e.state.sp - 16#64) 8 = true := by
    rw [hs11_mem_fc]
    apply canRead_of_perm_mono hfc_perm hfc_lazy
    exact canRead8_of_canRead1 e.state.mem (e.state.sp - 16#64) fun j hj => by
      have ha : e.state.sp - 16#64 + BitVec.ofNat 64 j = e.state.sp - 32#64 + BitVec.ofNat 64 (16 + j) :=
        bv64_sub_add_j e.state.sp 32 16 16 j rfl
      rw [ha]; exact (hadm.stackPerm _ (hstackIn (16 + j) (by omega))).1
  obtain ⟨s12, hs12_def⟩ : ∃ s12, s12 = e.prog.evalInst i11 s11 := ⟨_, rfl⟩
  have hs12_st := step_ldr_sp e.prog s11 1#5 (by decide) 16#64 (e.state.sp - 16#64)
    hs11_sp_al (by rw [hs11_sp, bv64_sub32_add16]) hs11_cr
  rw [← hs12_def] at hs12_st
  obtain ⟨hs12_pc0, hs12_mem, hs12_run0, hs12_sp0, _, hs12_x1_0, hs12_keep⟩ := hs12_st
  have hs12_pc : s12.pc = e.base + 48#64 := by
    rw [hs12_pc0, hs11_pc]; exact bv64_add_add e.base 44#64 4#64 48#64 rfl
  have hs12_sp : s12.sp = e.state.sp - 32#64 := hs12_sp0.trans hs11_sp
  have hs12_run : s12.status = .Running := hs12_run0.trans hs11_run
  have hs12_load : e.prog.CodeLoaded s12.mem := hs12_mem ▸ hs11_load
  have hs12_x1 : s12.readReg64 (.gpr 1#5) = addr a.out := by
    rw [hs12_x1_0, hs11_mem_fc, hfc_read_out]
  have hs12_x0 : s12.readReg64 (.gpr 0#5) = BitVec.ofNat 64 (sizeNat (maxPayloadSizeAt m a.config)) := by
    rw [hs12_keep _ (by decide), hs11_x0]
  -- Step 12: str x0, [x1] (idx 12 -> offset 52 = idx 13)
  have hf12 : e.prog.fetchMem s12.mem s12.pc = some i12 := by
    rw [hs12_pc]; exact hfetchAt ⟨12, by omega⟩ s12.mem hs12_load i12 dec12
  have hs12_cw : s12.mem.canWrite (addr a.out) 8 = true := by
    rw [hs12_mem, hs11_mem_fc, canWrite_of_perm_eq hfc_perm]
    exact canWrite8_of_canWrite1 e.state.mem (addr a.out) fun j hj => by
      have h1 : addr a.out + BitVec.ofNat 64 j = addr (a.out + j) := by
        simpa [addr] using addr_add_nat a.out j (by unfold Fits at hfit_out; omega)
      exact (hadm.writePerm _ (within_of_add hfit_out hj)).2
  obtain ⟨s13, hs13_def⟩ : ∃ s13, s13 = e.prog.evalInst i12 s12 := ⟨_, rfl⟩
  have hs13_st := step_str_off e.prog s12 0#5 1#5 0#64 (addr a.out)
    (BitVec.ofNat 64 (sizeNat (maxPayloadSizeAt m a.config))) (by rw [hs12_x1, BitVec.add_zero]) hs12_x0 hs12_cw
  rw [← hs13_def] at hs13_st
  obtain ⟨hs13_pc0, hs13_mem_eq, hs13_run0, hs13_sp0, hs13_keep⟩ := hs13_st
  have hs13_pc : s13.pc = e.base + 52#64 := by
    rw [hs13_pc0, hs12_pc]; exact bv64_add_add e.base 48#64 4#64 52#64 rfl
  have hs13_sp : s13.sp = e.state.sp - 32#64 := hs13_sp0.trans hs12_sp
  have hs13_run : s13.status = .Running := hs13_run0.trans hs12_run
  have hs13_perm : ∀ p, s13.mem.perm p = e.state.mem.perm p := by
    intro p; rw [hs13_mem_eq, perm_write64, hs12_mem, hs11_mem_fc, hfc_perm]
  have hs13_lazy : ∀ p, e.state.mem.isLazyFree p = false → s13.mem.isLazyFree p = false := by
    intro p hp; rw [hs13_mem_eq]
    exact isLazyFree_write64_false _ _ _ _ (hs12_mem ▸ hs11_mem_fc ▸ hfc_lazy p hp)
  have hs13_mem_outside : ∀ p, ¬Within a.out 8 p → s13.mem.read8 p = fc.mem.read8 p := by
    intro p hnw
    have hne : ∀ k < 8, p ≠ addr a.out + BitVec.ofNat 64 k := by
      intro k hk heq; exact hnw (by rw [heq]; exact within_of_add hfit_out hk)
    rw [hs13_mem_eq, read8_write64_ne_of_forall _ _ _ _ hne, hs12_mem, hs11_mem_fc]
  have hs13_load : e.prog.CodeLoaded s13.mem := by
    refine codeLoaded_of_mem_eq hfc_load (fun i hi => ?_)
      (fun p => by rw [hs13_perm p, hfc_perm p])
      (fun p hp => by
        rw [hs13_mem_eq]; apply isLazyFree_write64_false
        rw [hs12_mem, hs11_mem_fc]; exact hp)
    have hni : ¬Within a.out 8 (e.prog.base + BitVec.ofNat 64 i) := by
      have hb : e.prog.base = e.base := by rw [hProg]; rfl
      have hlen : e.prog.code.length = bytes0.size := by rw [hProg, ofWords_code_length]; rfl
      have htoNat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
        have hpl := hadm.placed; rw [hText] at hpl
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt (by rw [hlen] at hi; omega)]
      intro hw; exact hadm.dataApart _ hw (by unfold image Within; rw [hb, htoNat, hText]; rw [hlen] at hi; omega)
    exact hs13_mem_outside _ hni
  -- Step 13: mov x0, #0 (idx 13 -> offset 56 = idx 14)
  have hf13 : e.prog.fetchMem s13.mem s13.pc = some i13 := by
    rw [hs13_pc]; exact hfetchAt ⟨13, by omega⟩ s13.mem hs13_load i13 dec13
  obtain ⟨s14, hs14_def⟩ : ∃ s14, s14 = e.prog.evalInst i13 s13 := ⟨_, rfl⟩
  have hs14_st := step_movz e.prog s13 0#5 (by decide) 0#16 0
  rw [← hs14_def] at hs14_st
  obtain ⟨hs14_pc0, hs14_mem, hs14_run0, hs14_sp0, _, hs14_x0_0, hs14_keep⟩ := hs14_st
  have hs14_pc : s14.pc = e.base + 56#64 := by
    rw [hs14_pc0, hs13_pc]; exact bv64_add_add e.base 52#64 4#64 56#64 rfl
  have hs14_sp : s14.sp = e.state.sp - 32#64 := hs14_sp0.trans hs13_sp
  have hs14_run : s14.status = .Running := hs14_run0.trans hs13_run
  have hs14_load : e.prog.CodeLoaded s14.mem := hs14_mem ▸ hs13_load
  have hs14_x0 : s14.readReg64 (.gpr 0#5) = 0#64 := by rw [hs14_x0_0]; rfl
  -- Step 14: ldp x29, x30, [sp], #32 (idx 14 -> offset 60 = idx 15)
  have hf14 : e.prog.fetchMem s14.mem s14.pc = some i14 := by
    rw [hs14_pc]; exact hfetchAt ⟨14, by omega⟩ s14.mem hs14_load i14 dec14
  have hs14_cr_a : s14.mem.canRead (e.state.sp - 32#64) 8 = true := by
    rw [hs14_mem]
    exact canRead_of_perm_mono hs13_perm hs13_lazy _ 8
      (canRead8_of_canRead1 e.state.mem (e.state.sp - 32#64) fun j hj =>
        (hadm.stackPerm _ (hstackIn j (by omega))).1)
  have hs14_cr_b : s14.mem.canRead (e.state.sp - 24#64) 8 = true := by
    rw [hs14_mem]
    exact canRead_of_perm_mono hs13_perm hs13_lazy _ 8
      (canRead8_of_canRead1 e.state.mem (e.state.sp - 24#64) fun j hj => by
        have ha : e.state.sp - 24#64 + BitVec.ofNat 64 j = e.state.sp - 32#64 + BitVec.ofNat 64 (8 + j) :=
          bv64_sub_add_j e.state.sp 32 24 8 j rfl
        rw [ha]; exact (hadm.stackPerm _ (hstackIn (8 + j) (by omega))).1)
  obtain ⟨s15, hs15_def⟩ : ∃ s15, s15 = e.prog.evalInst i14 s14 := ⟨_, rfl⟩
  have hs15_eq : s15 = (((s14.writeReg64 (.gpr 29#5) (s14.mem.read64 (e.state.sp - 32#64))).writeReg64
      (.gpr 30#5) (s14.mem.read64 (e.state.sp - 24#64))).writeReg64 .sp e.state.sp).advancePC := by
    rw [hs15_def]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i14, execLdp]
    have hspA : checkAddrSPAligned s14 (.PostIndex .sp 32#64) = true := by
      unfold checkAddrSPAligned AddrMode.baseReg; change s14.spAligned = true
      unfold Arm64.State.spAligned; rw [hs14_sp]; exact hsp32_al
    have hea : evalAddrMode s14 (.PostIndex .sp 32#64) = (e.state.sp - 32#64, some (.sp, e.state.sp)) := by
      dsimp only [evalAddrMode, State.readReg64]; rw [hs14_sp, bv64_sub32_add32]
    simp only [hspA, hea, Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes,
      bv64_sub32_add8, hs14_cr_a, hs14_cr_b, Arm64.Memory.readSized]
    rfl
  have hs15_pc : s15.pc = e.base + 60#64 := by
    rw [hs15_eq]; simp [State.advancePC, State.writeReg64, hs14_pc, BitVec.add_assoc]
  have hs15_sp : s15.sp = e.state.sp := by rw [hs15_eq]; rfl
  have hs15_run : s15.status = .Running := by rw [hs15_eq]; exact hs14_run
  have hs15_mem : s15.mem = s13.mem := by rw [hs15_eq]; exact hs14_mem
  have hs15_load : e.prog.CodeLoaded s15.mem := hs15_mem ▸ hs13_load
  have hs14_read_x29 : s14.mem.read64 (e.state.sp - 32#64) = e.state.readReg64 (argReg 29) := by
    rw [hs14_mem, hs13_mem_eq, read64_write64_disjoint _ _ _ _ (fun j hj k hk heq => by
      exact (hadm.stackApart _ (hstackIn j (by omega))).2.2 (by rw [heq]; exact within_of_add hfit_out hk)),
      hs12_mem, hs11_mem_fc, hfc_read_x29]
  have hs14_read_x30 : s14.mem.read64 (e.state.sp - 24#64) = e.state.readReg64 (argReg 30) := by
    rw [hs14_mem, hs13_mem_eq, read64_write64_disjoint _ _ _ _ (fun j hj k hk heq => by
      have ha : e.state.sp - 24#64 + BitVec.ofNat 64 j = e.state.sp - 32#64 + BitVec.ofNat 64 (8 + j) :=
        bv64_sub_add_j e.state.sp 32 24 8 j rfl
      exact (hadm.stackApart _ (ha ▸ hstackIn (8 + j) (by omega))).2.2 (by rw [heq]; exact within_of_add hfit_out hk)),
      hs12_mem, hs11_mem_fc, hfc_read_x30]
  have hs15_x30 : s15.readReg64 (.gpr 30#5) = e.state.readReg64 (argReg 30) := by
    rw [hs15_eq, readReg64_advancePC]
    change ((s14.writeReg64 (.gpr 29#5) _).writeReg64 (.gpr 30#5) _).readReg64 (.gpr 30#5) = _
    rw [writeReg64_readReg64_same _ 30#5 (by decide), hs14_read_x30]
  have hs15_x0 : s15.readReg64 (.gpr 0#5) = 0#64 := by
    rw [hs15_eq, readReg64_advancePC]
    change ((s14.writeReg64 (.gpr 29#5) _).writeReg64 (.gpr 30#5) _).readReg64 (.gpr 0#5) = _
    rw [writeReg64_readReg64_diff _ 30#5 0#5 _ (by decide),
      writeReg64_readReg64_diff _ 29#5 0#5 _ (by decide), hs14_x0]
  -- Step 15: ret x30 (idx 15)
  have hf15 : e.prog.fetchMem s15.mem s15.pc = some i15 := by
    rw [hs15_pc]; exact hfetchAt ⟨15, by omega⟩ s15.mem hs15_load i15 dec15
  obtain ⟨f, hf_def⟩ : ∃ f, f = e.prog.evalInst i15 s15 := ⟨_, rfl⟩
  have hf_st := step_ret e.prog i15 s15 rfl
  rw [← hf_def] at hf_st
  obtain ⟨hf_pc0, hf_mem0, hf_run0, hf_sp0, hf_keep⟩ := hf_st
  have hf_pc : f.pc = e.state.readReg64 (argReg 30) := hf_pc0.trans hs15_x30
  have hf_sp : f.sp = e.state.sp := hf_sp0.trans hs15_sp
  have hf_mem : f.mem = s13.mem := hf_mem0.trans hs15_mem
  have hf_run : f.status = .Running := hf_run0.trans hs15_run
  have hf_x0 : f.readReg64 (argReg 0) = 0#64 := by
    change f.readReg64 (.gpr 0#5) = 0#64; rw [hf_keep 0#5, hs15_x0]
  have hf_saved : ∀ k, (19 ≤ k ∧ k ≤ 29 ∨ k = 18) → f.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk
    have hk_arg : argReg k = .gpr (BitVec.ofNat 5 k) := rfl
    rw [hk_arg]
    by_cases hk29 : k = 29
    · subst hk29
      rw [hf_keep (BitVec.ofNat 5 29), hs15_eq, show (BitVec.ofNat 5 29 : BitVec 5) = 29#5 from rfl,
        readReg64_advancePC]
      change ((s14.writeReg64 (.gpr 29#5) _).writeReg64 (.gpr 30#5) _).readReg64 (.gpr 29#5) = _
      rw [writeReg64_readReg64_diff _ 30#5 29#5 _ (by decide),
        writeReg64_readReg64_same _ 29#5 (by decide), hs14_read_x29]
      rfl
    · have hk_sub : 19 ≤ k ∧ k ≤ 28 ∨ k = 18 := by
        rcases hk with ⟨h1, h2⟩ | rfl; exact Or.inl ⟨h1, by omega⟩; exact Or.inr rfl

      have hk30 : BitVec.ofNat 5 k ≠ 30#5 := by
        intro h; have := congrArg BitVec.toNat h
        rcases hk_sub with ⟨h1, h2⟩ | hk18; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega; simp [hk18] at this
      have hk29' : BitVec.ofNat 5 k ≠ 29#5 := by
        intro h; have := congrArg BitVec.toNat h
        rcases hk_sub with ⟨h1, h2⟩ | hk18; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega; simp [hk18] at this
      have hk0 : BitVec.ofNat 5 k ≠ 0#5 := by
        intro h; have := congrArg BitVec.toNat h
        rcases hk_sub with ⟨h1, h2⟩ | hk18; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega; simp [hk18] at this
      have hk1 : BitVec.ofNat 5 k ≠ 1#5 := by
        intro h; have := congrArg BitVec.toNat h
        rcases hk_sub with ⟨h1, h2⟩ | hk18; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega; simp [hk18] at this
      have hk9 : BitVec.ofNat 5 k ≠ 9#5 := by
        intro h; have := congrArg BitVec.toNat h
        rcases hk_sub with ⟨h1, h2⟩ | hk18; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega; simp [hk18] at this
      rw [hf_keep (BitVec.ofNat 5 k), hs15_eq, readReg64_advancePC]
      change ((s14.writeReg64 (.gpr 29#5) _).writeReg64 (.gpr 30#5) _).readReg64 (.gpr (BitVec.ofNat 5 k)) = _
      rw [writeReg64_readReg64_diff _ 30#5 _ _ hk30,
        writeReg64_readReg64_diff _ 29#5 _ _ hk29']
      change s14.readReg64 (.gpr (BitVec.ofNat 5 k)) = _
      rw [hs14_keep _ hk0, hs13_keep _, hs12_keep _ hk1, hs11_keep _ hk0,
        hs10_keep _, hs9_keep _ hk9, hs8_keep _, hs7_keep _ hk0, hs6_keep _]
      exact hfc_saved k hk_sub
  -- Assemble DWalk
  let evsTail : List Event :=
    [e.mkEvent i5 fc, e.mkEvent i6 s6, e.mkEvent i7 s7, e.mkEvent i8 s8,
     e.mkEvent i9 s9, e.mkEvent i10 s10, e.mkEvent i11 s11, e.mkEvent i12 s12,
     e.mkEvent i13 s13, e.mkEvent i14 s14, e.mkEvent i15 s15]
  have hwTail : DWalk e.prog e.mkEvent 0 fc f evsTail :=
    dwalk_flat_step_state hfc_run hf5 rfl rfl hs6_def
      (dwalk_flat_step_state hs6_run hf6 rfl rfl hs7_def
      (dwalk_flat_step_state hs7_run hf7 rfl rfl hs8_def
      (dwalk_flat_step_state hs8_run hf8 rfl rfl hs9_def
      (dwalk_flat_step_state hs9_run hf9 rfl rfl hs10_def
      (dwalk_flat_step_state hs10_run hf10 rfl rfl hs11_def
      (dwalk_flat_step_state hs11_run hf11 rfl rfl hs12_def
      (dwalk_flat_step_state hs12_run hf12 rfl rfl hs13_def
      (dwalk_flat_step_state hs13_run hf13 rfl rfl hs14_def
      (dwalk_flat_step_state hs14_run hf14 rfl rfl hs15_def
      (hf_def ▸ .last hs15_run hf15 rfl (hf_def ▸ hf_run)))))))))))
  obtain ⟨evs, hevs_def⟩ : ∃ evs, evs = evsPre ++ evsTail := ⟨_, rfl⟩
  have hwalk : DWalk e.prog e.mkEvent 0 e.state f evs := hevs_def ▸ hw_lift f evsTail hwTail
  have hev5 : e.mkEvent i5 fc = ⟨fc.pc, e.state.sp - 32#64, [], none⟩ := by
    rw [hMkEv]; dsimp only [mkEvent, dataAccesses, i5]; rw [hfc_sp]
  have hev6 : e.mkEvent i6 s6 = ⟨s6.pc, e.state.sp - 32#64, [], none⟩ := by
    rw [hMkEv]; dsimp only [mkEvent, dataAccesses, i6]; rw [hs6_sp]
  have hev7 : e.mkEvent i7 s7 = ⟨s7.pc, e.state.sp - 32#64, [], none⟩ := by
    rw [hMkEv]; dsimp only [mkEvent, dataAccesses, i7]; rw [hs7_sp]
  have hev8 : e.mkEvent i8 s8 = ⟨s8.pc, e.state.sp - 32#64, [], none⟩ := by
    rw [hMkEv]; dsimp only [mkEvent, dataAccesses, i8]; rw [hs8_sp]
  have hev9 : e.mkEvent i9 s9 = ⟨s9.pc, e.state.sp - 32#64, [], none⟩ := by
    rw [hMkEv]; dsimp only [mkEvent, dataAccesses, i9]; rw [hs9_sp]
  have hev10 : e.mkEvent i10 s10 = ⟨s10.pc, e.state.sp - 32#64, [], none⟩ := by
    rw [hMkEv]; dsimp only [mkEvent, dataAccesses, i10]; rw [hs10_sp]
  have hev11 : e.mkEvent i11 s11 = ⟨s11.pc, e.state.sp - 32#64, [⟨false, e.state.sp - 16#64, 8⟩], none⟩ := by
    rw [hMkEv]; dsimp only [mkEvent]
    have hacc : dataAccesses i11 s11 = [⟨false, s11.sp + 16#64, 8⟩] := rfl
    rw [hacc, hs11_sp, bv64_sub32_add16]
  have hev12 : e.mkEvent i12 s12 = ⟨s12.pc, e.state.sp - 32#64, [⟨true, addr a.out, 8⟩], none⟩ := by
    rw [hMkEv]; dsimp only [mkEvent]
    have hacc : dataAccesses i12 s12 = [⟨true, s12.readReg64 (.gpr 1#5) + 0#64, 8⟩] := rfl
    rw [hacc, BitVec.add_zero, hs12_sp, hs12_x1]
  have hev13 : e.mkEvent i13 s13 = ⟨s13.pc, e.state.sp - 32#64, [], none⟩ := by
    rw [hMkEv]; dsimp only [mkEvent, dataAccesses, i13]; rw [hs13_sp]
  have hev14 : e.mkEvent i14 s14 = ⟨s14.pc, e.state.sp - 32#64,
      [⟨false, e.state.sp - 32#64, 8⟩, ⟨false, e.state.sp - 24#64, 8⟩], none⟩ := by
    rw [hMkEv]; dsimp only [mkEvent]; rw [dataAccesses_ldp_post32, hs14_sp, bv64_sub32_add8]
  have hev15 : e.mkEvent i15 s15 = ⟨s15.pc, e.state.sp, [], none⟩ := by
    rw [hMkEv]; dsimp only [mkEvent, dataAccesses, i15]; rw [hs15_sp]
  have hevs_acc : evs.flatMap Event.accesses =
      [⟨true, e.state.sp - 32#64, 8⟩, ⟨true, e.state.sp - 24#64, 8⟩,
       ⟨true, e.state.sp - 16#64, 8⟩, ⟨false, addr a.config + 336#64, 8⟩] ++
      [⟨false, e.state.sp - 16#64, 8⟩, ⟨true, addr a.out, 8⟩,
       ⟨false, e.state.sp - 32#64, 8⟩, ⟨false, e.state.sp - 24#64, 8⟩] := by
    rw [hevs_def, List.flatMap_append, hPre_acc]
    dsimp only [evsTail]
    simp only [List.flatMap_cons, List.flatMap_nil,
      hev5, hev6, hev7, hev8, hev9, hev10, hev11, hev12, hev13, hev14, hev15,
      List.cons_append, List.nil_append, List.append_nil]
  have hevs_len : evs.length =
      5 + (if 2 ^ 64 ≤ maxPayloadSizeAt m a.config + 32 then 5 else 6) +
        (if 2 ^ 64 ≤ boundNat (maxPayloadSizeAt m a.config) then 4
         else if 2 ^ 64 ≤ framedNat (maxPayloadSizeAt m a.config) then 6
         else 11) := by
    rw [hevs_def, List.length_append, hPre_len]
    simp only [hnot_bov, hnot_fov, ↓reduceIte]; rfl
  have hevs_calls : calls e evs = ["lantern_compressed_len"] := by
    rw [hevs_def]; unfold calls; rw [List.filterMap_append, hPre_calls]
    dsimp only [evsTail]
    simp only [List.filterMap_cons, List.filterMap_nil,
      hev5, hev6, hev7, hev8, hev9, hev10, hev11, hev12, hev13, hev14, hev15,
      Option.map_none]
    rfl
  have hreads : ∀ p ∈ (project e f evs).reads, spec.readable m a p := by
    intro p hp
    change p ∈ dataBytes e false evs at hp
    unfold dataBytes at hp; rw [hevs_acc] at hp
    simp only [List.mem_filter, List.mem_flatMap, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with ⟨⟨da, ⟨hda, _hwr⟩, hpa⟩, hfilt⟩
    rcases hda with ((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) <;>
      first
      | (exfalso; have hf : false = true := _hwr; cases hf)
      | (simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpa
         rcases hpa with ⟨j, hj, rfl⟩
         first
         | (dsimp only [spec, MaxMessageSize.spec, MaxMessageSize.readable, Within, configSize]
            dsimp only [Fits, configSize, maxPayloadSizeOffset] at hfit_cfg
            have htonat : (addr a.config + 336#64 + BitVec.ofNat 64 j).toNat = a.config + 336 + j := by
              simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
              rw [Nat.mod_eq_of_lt (by omega : a.config < 2 ^ 64),
                show (336 : Nat) % 2 ^ 64 = 336 from by decide,
                Nat.mod_eq_of_lt (by omega : a.config + 336 < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : a.config + 336 + j < 2 ^ 64)]
            rw [htonat]; omega)
         | (exfalso
            have ha : e.state.sp - 16#64 + BitVec.ofNat 64 j = e.state.sp - 32#64 + BitVec.ofNat 64 (16 + j) :=
              bv64_sub_add_j e.state.sp 32 16 16 j rfl
            have hstk : stack e _ := ha ▸ hstackIn (16 + j) (by omega); simp [hstk] at hfilt; done)
         | (exfalso; have hstk := hstackIn j (by omega); simp [hstk] at hfilt; done)
         | (exfalso
            have ha : e.state.sp - 24#64 + BitVec.ofNat 64 j = e.state.sp - 32#64 + BitVec.ofNat 64 (8 + j) :=
              bv64_sub_add_j e.state.sp 32 24 8 j rfl
            have hstk : stack e _ := ha ▸ hstackIn (8 + j) (by omega); simp [hstk] at hfilt; done))
  have hwrites : ∀ p ∈ (project e f evs).writes, spec.writable m a p := by
    intro p hp
    change p ∈ dataBytes e true evs at hp
    unfold dataBytes at hp; rw [hevs_acc] at hp
    simp only [List.mem_filter, List.mem_flatMap, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with ⟨⟨da, ⟨hda, _hwr⟩, hpa⟩, hfilt⟩
    rcases hda with ((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) <;>
      first
      | (exfalso; have hf : false = true := _hwr; cases hf)
      | (simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpa
         rcases hpa with ⟨j, hj, rfl⟩
         first
         | exact within_of_add hfit_out hj
         | (exfalso; have hstk := hstackIn j (by omega); simp [hstk] at hfilt; done)
         | (exfalso
            have ha : e.state.sp - 24#64 + BitVec.ofNat 64 j = e.state.sp - 32#64 + BitVec.ofNat 64 (8 + j) :=
              bv64_sub_add_j e.state.sp 32 24 8 j rfl
            have hstk : stack e _ := ha ▸ hstackIn (8 + j) (by omega); simp [hstk] at hfilt; done)
         | (exfalso
            have ha : e.state.sp - 16#64 + BitVec.ofNat 64 j = e.state.sp - 32#64 + BitVec.ofNat 64 (16 + j) :=
              bv64_sub_add_j e.state.sp 32 16 16 j rfl
            have hstk : stack e _ := ha ▸ hstackIn (16 + j) (by omega); simp [hstk] at hfilt; done))
  have hstack : (project e f evs).stack ≤ spec.stackBound .arm64 m a := by
    change stackUse e evs ≤ 32
    refine stackUse_le_of_all e evs 32 fun ev hev => ?_
    rw [hevs_def, List.mem_append] at hev
    rcases hev with hp | ht
    · exact hPre_low ev hp
    · simp only [evsTail, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hev5, bv64_sub32_toNat_diff e.state.sp hsp32]; exact Nat.le_refl 32
      · rw [hev6, bv64_sub32_toNat_diff e.state.sp hsp32]; exact Nat.le_refl 32
      · rw [hev7, bv64_sub32_toNat_diff e.state.sp hsp32]; exact Nat.le_refl 32
      · rw [hev8, bv64_sub32_toNat_diff e.state.sp hsp32]; exact Nat.le_refl 32
      · rw [hev9, bv64_sub32_toNat_diff e.state.sp hsp32]; exact Nat.le_refl 32
      · rw [hev10, bv64_sub32_toNat_diff e.state.sp hsp32]; exact Nat.le_refl 32
      · rw [hev11, bv64_sub32_toNat_diff e.state.sp hsp32]; exact Nat.le_refl 32
      · rw [hev12, bv64_sub32_toNat_diff e.state.sp hsp32]; exact Nat.le_refl 32
      · rw [hev13, bv64_sub32_toNat_diff e.state.sp hsp32]; exact Nat.le_refl 32
      · rw [hev14, bv64_sub32_toNat_diff e.state.sp hsp32]; exact Nat.le_refl 32
      · rw [hev15]; simp
  have hsteps : (project e f evs).steps ≤ stepBound m a := by
    change evs.length ≤ stepBound m a
    rw [hevs_len]; unfold stepBound
    by_cases h1 : 2 ^ 64 ≤ maxPayloadSizeAt m a.config + 32 <;> simp [h1, hnot_bov, hnot_fov]
  have hunch : ∀ p, ¬spec.writable m a p → ¬stack e p → (project e f evs).after p = m p := by
    intro p hnw hnstk
    change f.mem.read8 p = m p
    rw [hf_mem, hs13_mem_outside p hnw]
    exact hfc_mem_nonstack p hnstk
  have hsize_lt : sizeNat (maxPayloadSizeAt m a.config) < 2 ^ 64 :=
    Nat.max_lt.mpr ⟨hf_lt, by decide⟩
  have hholds : HoldsU64 (project e f evs).after a.out (sizeNat (maxPayloadSizeAt m a.config)) := by
    refine ⟨hsize_lt, ?_⟩
    change u64At f.mem.read8 a.out = sizeNat (maxPayloadSizeAt m a.config)
    rw [hf_mem, hs13_mem_eq]
    rw [readLE_write64 _ a.out _ hfit_out, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsize_lt]
  have hres : spec.result m a (project e f evs).status (project e f evs).after := by
    change spec.result m a (f.readReg64 (argReg 0)).toNat (project e f evs).after
    dsimp only [spec, MaxMessageSize.spec]
    rw [result_no_overflow hf_lt]
    exact ⟨by rw [hf_x0]; rfl, hholds⟩
  have hguar : spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) :=
    mk_guarantees .arm64 stepBound (stack e) m a (project e f evs)
      hres hwrites hreads hunch
      (fun c hc => by change c ∈ calls e evs at hc; rw [hevs_calls] at hc; simp at hc; subst hc; decide)
      hstack hsteps rfl
  have hret : Returned e f :=
    ⟨hf_pc, hf_sp, fun k hk1 hk2 => hf_saved k (Or.inl ⟨hk1, hk2⟩), hf_saved 18 (Or.inr rfl)⟩
  refine ⟨f, evs, hwalk, ?_, hevs_len, hevs_calls, hguar, hret⟩
  rw [hevs_acc]; simp [hf_lt]

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e) (hcal : HasCallee e)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m) :
    eval_fn_goal e m a := by
  obtain ⟨hpre⟩ := eval_pre e m a hent hfix hcal hadm
  by_cases hov1 : 2 ^ 64 ≤ boundNat (maxPayloadSizeAt m a.config)
  · exact eval_fn_overflow1 e m a hfix hadm hpre hov1
  · by_cases hov2 : 2 ^ 64 ≤ framedNat (maxPayloadSizeAt m a.config)
    · exact eval_fn_overflow2 e m a hfix hadm hpre hov1 hov2
    · exact eval_fn_ok e m a hfix hadm hpre (Nat.lt_of_not_ge hov2)

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨⟨hfix, hadm⟩, hcal⟩
  obtain ⟨f, evs, hwalk, _, _, _, hguar, hret⟩ := eval_fn e m a hent hfix hcal hadm
  refine ⟨⟨f, project e f evs, evs, hwalk, rfl⟩, ?_⟩
  rintro f' run' ⟨evs', hwalk', rfl⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hwalk'
  exact ⟨hguar, hret⟩

open Classical in
theorem publicTrace : spec.PublicTrace machine := by
  intro (e₁ : Env) (e₂ : Env) m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨⟨hfix1, hadm1⟩, hcal1⟩ ⟨⟨hfix2, hadm2⟩, hcal2⟩
    hpub hnonsec hex1 hex2
  obtain ⟨f1', evs1, hwalk1, hacc1, hlen1, hcalls1, _, _⟩ := eval_fn e₁ m₁ a hent1 hfix1 hcal1 hadm1
  obtain ⟨f2', evs2, hwalk2, hacc2, hlen2, hcalls2, _, _⟩ := eval_fn e₂ m₂ a hent2 hfix2 hcal2 hadm2
  rcases hex1 with ⟨evs1', hw1', rfl⟩
  rcases hex2 with ⟨evs2', hw2', rfl⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk1 hw1'
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk2 hw2'
  rcases hpub with ⟨hbase, htext, _, hstackB, _, hsp, _⟩
  have hfit_cfg := hent1.2.2.1
  have hfit_payload : Fits (a.config + maxPayloadSizeOffset) 8 := by
    dsimp only [Fits, configSize, maxPayloadSizeOffset] at hfit_cfg ⊢; omega
  have hn_eq : maxPayloadSizeAt m₁ a.config = maxPayloadSizeAt m₂ a.config := by
    apply u64At_eq_of_agree; intro j hj
    exact hnonsec _ (by
      dsimp only [spec, MaxMessageSize.spec, MaxMessageSize.readable, Within, configSize]
      dsimp only [Fits, configSize, maxPayloadSizeOffset] at hfit_cfg ⊢
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega) id
  have hacc_eq : evs1.flatMap Event.accesses = evs2.flatMap Event.accesses := by
    rw [hacc1, hacc2, hn_eq, hsp]
  have hlen_eq : evs1.length = evs2.length := by
    rw [hlen1, hlen2, hn_eq]
  have hcalls_eq : calls e₁ evs1 = calls e₂ evs2 := by rw [hcalls1, hcalls2]
  have hstk_iff : ∀ p, stack e₁ p ↔ stack e₂ p := fun p => by unfold stack; rw [hstackB, hsp]
  have himg_iff : ∀ p, image e₁ p ↔ image e₂ p := fun p => by unfold image Within; rw [hbase, htext]
  have hr1 : (project e₁ f1' evs1).reads = (project e₂ f2' evs2).reads := by
    unfold project dataBytes
    rw [hacc_eq]; apply List.filter_congr; intro p _
    have h1 : decide (stack e₁ p) = decide (stack e₂ p) :=
      Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact hstk_iff p)
    have h2 : decide (image e₁ p) = decide (image e₂ p) :=
      Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact himg_iff p)
    rw [h1, h2]
  have hw1 : (project e₁ f1' evs1).writes = (project e₂ f2' evs2).writes := by
    unfold project dataBytes
    rw [hacc_eq]; apply List.filter_congr; intro p _
    have h1 : decide (stack e₁ p) = decide (stack e₂ p) :=
      Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact hstk_iff p)
    have h2 : decide (image e₁ p) = decide (image e₂ p) :=
      Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact himg_iff p)
    rw [h1, h2]
  refine ⟨hr1, hw1, hcalls_eq, rfl, hlen_eq⟩

/-! ### Non-Vacuity Witness -/

private def wBase  : BitVec 64 := 0x400000#64
private def wCBase : BitVec 64 := 0x401000#64
private def wSp    : BitVec 64 := 0x500000#64
private def wArgs  : Args := ⟨0x100000, 0x200000⟩
private def wProg  : Arm64.Program := Arm64.Program.ofWords wBase (linkedWords wBase wCBase)
private def wCProg : Arm64.Program := Arm64.Program.ofWords wCBase cWords.toList

private def wMem : Arm64.Memory where
  cells p :=
    if (0x100000 ≤ p.toNat ∧ p.toNat < 0x100000 + configSize) ∨
       (0x200000 ≤ p.toNat ∧ p.toNat < 0x200008) ∨
       (0x500000 - 32 ≤ p.toNat ∧ p.toNat < 0x500000) then
      some (some .rw, 0#8)
    else if wBase.toNat ≤ p.toNat ∧ p.toNat < wBase.toNat + wProg.code.length then
      some (some .rx, wProg.code.getD (p.toNat - wBase.toNat) 0#8)
    else if wCBase.toNat ≤ p.toNat ∧ p.toNat < wCBase.toNat + wCProg.code.length then
      some (some .rx, wCProg.code.getD (p.toNat - wCBase.toNat) 0#8)
    else
      none

private def wRegs : Arm64.RegFile :=
  ((Arm64.RegFile.empty.write 0#5 (addr wArgs.config)).write 1#5 (addr wArgs.out)).write 30#5 0x600000#64

private def wState : Arm64.State :=
  { regs := wRegs, sp := wSp, pc := wBase, mem := wMem, status := .Running }

private def wEnv : Env where
  state := wState
  prog := wProg
  base := wBase
  textBytes := bytes0.size
  calleeName := fun addr => if addr == wCBase then "lantern_compressed_len" else ""
  mkEvent := mkEvent
  stackBytes := 32
  entryOffset := 0

private theorem wCodeLoaded_caller : wProg.CodeLoaded wMem := by
  unfold Arm64.Program.CodeLoaded
  refine ⟨by decide, by simp [wProg, wBase, ofWords_code_length, linkedWords]; decide, fun i hi => ?_⟩
  have hb : wProg.base = wBase := rfl
  have hlen : wProg.code.length = 76 := by simp [wProg, ofWords_code_length, linkedWords]
  have htoNat : (wProg.base + BitVec.ofNat 64 i).toNat = 0x400000 + i := by
    rw [hb, show wBase = 0x400000#64 from rfl]; rw [hlen] at hi; bv_omega
  have hnot_rw : ¬((0x100000 ≤ (wProg.base + BitVec.ofNat 64 i).toNat ∧
        (wProg.base + BitVec.ofNat 64 i).toNat < 0x100000 + configSize) ∨
      (0x200000 ≤ (wProg.base + BitVec.ofNat 64 i).toNat ∧
        (wProg.base + BitVec.ofNat 64 i).toNat < 0x200008) ∨
      (0x500000 - 32 ≤ (wProg.base + BitVec.ofNat 64 i).toNat ∧
        (wProg.base + BitVec.ofNat 64 i).toNat < 0x500000)) := by
    rw [htoNat]; rw [hlen] at hi; unfold configSize; omega
  have hin : wBase.toNat ≤ (wProg.base + BitVec.ofNat 64 i).toNat ∧
      (wProg.base + BitVec.ofNat 64 i).toNat < wBase.toNat + wProg.code.length := by
    rw [htoNat, show wBase.toNat = 0x400000 from rfl]; omega
  have hcell : wMem.cells (wProg.base + BitVec.ofNat 64 i) = some (some .rx, wProg.code[i]) := by
    dsimp only [wMem]
    simp only [hnot_rw, hin, ↓reduceIte]
    rw [htoNat, show wBase.toNat = 0x400000 from rfl, Nat.add_sub_cancel_left]
    simp [List.getD, hi]
  refine ⟨?_, ?_, ?_⟩
  · simp [Arm64.Memory.read8, hcell]
  · simp [Arm64.Memory.perm, hcell]; rfl
  · simp [Arm64.Memory.isLazyFree, hcell]; rfl

private theorem wCodeLoaded_callee : wCProg.CodeLoaded wMem := by
  unfold Arm64.Program.CodeLoaded
  refine ⟨by decide, by simp [wCProg, wCBase, ofWords_code_length]; decide, fun i hi => ?_⟩
  have hb : wCProg.base = wCBase := rfl
  have hlen : wCProg.code.length = 24 := by simp [wCProg, ofWords_code_length]; decide
  have htoNat : (wCProg.base + BitVec.ofNat 64 i).toNat = 0x401000 + i := by
    rw [hb, show wCBase = 0x401000#64 from rfl]; rw [hlen] at hi; bv_omega
  have hnot_rw : ¬((0x100000 ≤ (wCProg.base + BitVec.ofNat 64 i).toNat ∧
        (wCProg.base + BitVec.ofNat 64 i).toNat < 0x100000 + configSize) ∨
      (0x200000 ≤ (wCProg.base + BitVec.ofNat 64 i).toNat ∧
        (wCProg.base + BitVec.ofNat 64 i).toNat < 0x200008) ∨
      (0x500000 - 32 ≤ (wCProg.base + BitVec.ofNat 64 i).toNat ∧
        (wCProg.base + BitVec.ofNat 64 i).toNat < 0x500000)) := by
    rw [htoNat]; rw [hlen] at hi; unfold configSize; omega
  have hnot_caller : ¬(wBase.toNat ≤ (wCProg.base + BitVec.ofNat 64 i).toNat ∧
      (wCProg.base + BitVec.ofNat 64 i).toNat < wBase.toNat + wProg.code.length) := by
    rw [htoNat, show wBase.toNat = 0x400000 from rfl,
      show wProg.code.length = 76 from by simp [wProg, ofWords_code_length, linkedWords]]; omega
  have hin : wCBase.toNat ≤ (wCProg.base + BitVec.ofNat 64 i).toNat ∧
      (wCProg.base + BitVec.ofNat 64 i).toNat < wCBase.toNat + wCProg.code.length := by
    rw [htoNat, show wCBase.toNat = 0x401000 from rfl]; omega
  have hcell : wMem.cells (wCProg.base + BitVec.ofNat 64 i) = some (some .rx, wCProg.code[i]) := by
    dsimp only [wMem]
    simp only [hnot_rw, hnot_caller, hin, ↓reduceIte]
    rw [htoNat, show wCBase.toNat = 0x401000 from rfl, Nat.add_sub_cancel_left]
    simp [List.getD, hi]
  refine ⟨?_, ?_, ?_⟩
  · simp [Arm64.Memory.read8, hcell]
  · simp [Arm64.Memory.perm, hcell]; rfl
  · simp [Arm64.Memory.isLazyFree, hcell]; rfl

private theorem wPerm_rw (p : BitVec 64)
    (h : (0x100000 ≤ p.toNat ∧ p.toNat < 0x100000 + configSize) ∨
         (0x200000 ≤ p.toNat ∧ p.toNat < 0x200008) ∨
         (0x500000 - 32 ≤ p.toNat ∧ p.toNat < 0x500000)) :
    wMem.perm p = some .rw ∧ wMem.isLazyFree p = false := by
  have hcell : wMem.cells p = some (some .rw, 0#8) := by
    dsimp only [wMem]; simp only [h, ↓reduceIte]
  exact ⟨by simp [Arm64.Memory.perm, hcell]; rfl, by simp [Arm64.Memory.isLazyFree, hcell]; rfl⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨wEnv, wMem.read8, wArgs, ?_, ⟨⟨rfl, rfl, rfl⟩, ?_⟩, ?_⟩
  · refine ⟨by decide, by decide, by unfold Fits configSize; decide, by unfold Fits; decide,
      by unfold Apart wArgs configSize; decide⟩
  · refine
      { loaded := wCodeLoaded_caller
        placed := by decide
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := fun i hi => by
          have hi2 : i < 2 := by simp [argsList, MaxMessageSize.argsList] at hi; exact hi
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
            simp [wEnv, wState, wRegs, argReg, wArgs, argsList, MaxMessageSize.argsList, addr,
              Arm64.State.readReg64, RegFile.write, RegFile.read]
        argFit := by decide
        spAligned := by decide
        stackBytes := rfl
        stackRoom := by decide
        stackApart := fun p hp => by
          unfold stack at hp
          change wSp.toNat - 32 ≤ p.toNat ∧ p.toNat < wSp.toNat at hp
          rw [show wSp.toNat = 0x500000 from rfl] at hp
          refine ⟨?_, ?_, ?_⟩
          · intro hc; unfold image Within at hc
            change wBase.toNat ≤ p.toNat ∧ p.toNat < wBase.toNat + bytes0.size at hc
            rw [show wBase.toNat = 0x400000 from rfl, show bytes0.size = 76 from rfl] at hc; omega
          · intro hr; change Within wArgs.config configSize p at hr
            unfold Within wArgs configSize at hr; dsimp only at hr; omega
          · intro hw; change Within wArgs.out 8 p at hw
            unfold Within wArgs at hw; dsimp only at hw; omega
        dataApart := fun p hw hc => by
          change Within wArgs.out 8 p at hw; unfold Within wArgs at hw; dsimp only at hw
          unfold image Within at hc
          change wBase.toNat ≤ p.toNat ∧ p.toNat < wBase.toNat + bytes0.size at hc
          rw [show wBase.toNat = 0x400000 from rfl, show bytes0.size = 76 from rfl] at hc; omega
        stackPerm := fun p hp => by
          unfold stack at hp
          change wSp.toNat - 32 ≤ p.toNat ∧ p.toNat < wSp.toNat at hp
          rw [show wSp.toNat = 0x500000 from rfl] at hp
          have hpm := wPerm_rw p (Or.inr (Or.inr hp))
          simp [wEnv, wState, Arm64.Memory.canRead, Arm64.Memory.canWrite,
            Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, hpm.1, hpm.2]; decide
        readPerm := fun p hp => by
          change Within wArgs.config configSize p at hp
          unfold Within wArgs configSize at hp; dsimp only at hp
          have hpm := wPerm_rw p (Or.inl hp)
          simp [wEnv, wState, Arm64.Memory.canRead, Arm64.Memory.allPerm,
            Arm64.Memory.allNoLazyFree, hpm.1, hpm.2]; decide
        writePerm := fun p hp => by
          change Within wArgs.out 8 p at hp; unfold Within wArgs at hp; dsimp only at hp
          have hpm := wPerm_rw p (Or.inr (Or.inl hp))
          have hcr : wMem.canRead p 1 = true := by
            simp [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, hpm.1, hpm.2]; decide
          have hcw : wMem.canWrite p 1 = true := by
            simp [Arm64.Memory.canWrite, Arm64.Memory.allPerm, hpm.1]; decide
          exact ⟨hcr, hcw⟩ }
  · refine ⟨wCBase, rfl, ?_, by decide, wCodeLoaded_callee, ?_⟩
    · unfold CallReach callImm; decide
    · intro q hq hst
      unfold Within at hq; rw [show wCBase.toNat = 0x401000 from rfl, show cWords.size = 6 from rfl] at hq
      unfold stack at hst; change wSp.toNat - 32 ≤ q.toNat ∧ q.toNat < wSp.toNat at hst
      rw [show wSp.toNat = 0x500000 from rfl] at hst; omega

end Lantern.Proofs.ARM64.lantern_max_message_size

namespace Lantern.ARM64.lantern_max_message_size

abbrev machine : Lantern.Contract.Machine Lantern.Reference.MaxMessageSize.Args :=
  Lantern.Proofs.ARM64.lantern_max_message_size.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.MaxMessageSize.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_max_message_size.stepBound

theorem equal : Lantern.Reference.MaxMessageSize.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_max_message_size.equal

theorem publicTrace : Lantern.Reference.MaxMessageSize.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_max_message_size.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.MaxMessageSize.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_max_message_size.nonVacuity

end Lantern.ARM64.lantern_max_message_size
