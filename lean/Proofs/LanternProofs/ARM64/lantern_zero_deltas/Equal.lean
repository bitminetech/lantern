import LanternReference.Zero
import LanternReference.ZeroDeltas
import LanternModels.ARM64.lantern_zeroImage
import LanternModels.ARM64.lantern_zero_deltasImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers
import LanternProofs.ARM64.lantern_zero.Equal

/-!
ARM64 (`Armv8.0-A`, AAPCS64) formal equivalence, public-trace non-interference,
and non-vacuity proofs for `lantern_zero_deltas` (`phase0..gloas`, 6 words / 24 bytes).

Composes the pre-verified `Lantern.ARM64.lantern_zero` contract across the
tail branch `b lantern_zero` at `+0x14`.
-/
namespace Lantern.Proofs.ARM64.lantern_zero_deltas

open Arm64
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_zero_deltas
open Lantern.Reference
open Lantern.Reference.ZeroDeltas
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.ZeroDeltas.spec
abbrev argsList := Lantern.Reference.ZeroDeltas.argsList

def stepBound : Lantern.Reference.Memory → Args → Nat := fun _ a => 32 * a.n + 10

def mkEvent (inst : Arm64.Instr) (s : Arm64.State) : Event :=
  { pc := s.pc
    low := s.sp
    accesses := dataAccesses inst s
    target := match inst with
      | .bl offset => some (s.pc + offset)
      | .blr rn => some (s.readReg64 rn)
      | _ => none }

def bWord (imm : BitVec 26) : BitVec 32 := 0b000101#6 ++ imm

def linkedWords (base calleeBase : BitVec 64) : List (BitVec 32) :=
  [words0[0], words0[1], words0[2], words0[3], words0[4], bWord (callImm (base + 20#64) calleeBase)]

abbrev zBytes := Lantern.Models.ARM64.lantern_zero.bytes0
abbrev zWords := Lantern.Models.ARM64.lantern_zero.words0

def fixEnv (e : Contract.Env) : Prop :=
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.mkEvent = mkEvent ∧
  ∃ calleeBase : BitVec 64,
    e.prog = Arm64.Program.ofWords e.base (linkedWords e.base calleeBase) ∧
    CallReach (e.base + 20#64) calleeBase ∧
    e.calleeName calleeBase = "lantern_zero" ∧
    (Arm64.Program.ofWords calleeBase zWords.toList).CodeLoaded e.state.mem ∧
    (∀ p, Within calleeBase.toNat zBytes.size p → ¬image e p)

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv

private abbrev i0 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 2#5) 24#16 0
private abbrev i1 : Arm64.Instr := .str .X64 (.gpr 2#5) (.Offset (.gpr 0#5) 8#64)
private abbrev i2 : Arm64.Instr := .str .X64 (.gpr 1#5) (.Offset (.gpr 0#5) 16#64)
private abbrev i3 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 24#12 false
private abbrev i4 : Arm64.Instr := .bitfield .W64 .UBFM (.gpr 1#5) (.gpr 1#5) 61 60

private abbrev z0  : Arm64.Instr := .addSubImm .W64 .SUBS .xzr (.gpr 1#5) 16#12 false
private abbrev z1  : Arm64.Instr := .bCond .CC 20#64
private abbrev z2  : Arm64.Instr := .stp .W64 .xzr .xzr (.PostIndex (.gpr 0#5) 16#64)
private abbrev z3  : Arm64.Instr := .addSubImm .W64 .SUB (.gpr 1#5) (.gpr 1#5) 16#12 false
private abbrev z4  : Arm64.Instr := .addSubImm .W64 .SUBS .xzr (.gpr 1#5) 16#12 false
private abbrev z5  : Arm64.Instr := .bCond .CS 0xfffffffffffffff4#64
private abbrev z6  : Arm64.Instr := .cbz .W64 false (.gpr 1#5) 16#64
private abbrev z7  : Arm64.Instr := .str .B8 .xzr (.PostIndex (.gpr 0#5) 1#64)
private abbrev z8  : Arm64.Instr := .addSubImm .W64 .SUBS (.gpr 1#5) (.gpr 1#5) 1#12 false
private abbrev z9  : Arm64.Instr := .bCond .NE 0xfffffffffffffff8#64
private abbrev z10 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec0 : decode words0[0] = some i0 := by decide
private theorem dec1 : decode words0[1] = some i1 := by decide
private theorem dec2 : decode words0[2] = some i2 := by decide
private theorem dec3 : decode words0[3] = some i3 := by decide
private theorem dec4 : decode words0[4] = some i4 := by decide

private theorem zdec0  : decode zWords[0]  = some z0  := by decide
private theorem zdec1  : decode zWords[1]  = some z1  := by decide
private theorem zdec2  : decode zWords[2]  = some z2  := by decide
private theorem zdec3  : decode zWords[3]  = some z3  := by decide
private theorem zdec4  : decode zWords[4]  = some z4  := by decide
private theorem zdec5  : decode zWords[5]  = some z5  := by decide
private theorem zdec6  : decode zWords[6]  = some z6  := by decide
private theorem zdec7  : decode zWords[7]  = some z7  := by decide
private theorem zdec8  : decode zWords[8]  = some z8  := by decide
private theorem zdec9  : decode zWords[9]  = some z9  := by decide
private theorem zdec10 : decode zWords[10] = some z10 := by decide

private theorem words0_size : words0.size = 6 := by decide
private theorem zWords_size : zWords.size = 11 := by decide

private theorem bWord_top (imm : BitVec 26) :
    bWord imm &&& 0xfc000000#32 = 0x14000000#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [bWord, BitVec.getLsbD_and, BitVec.getLsbD_append]
  have hsplit : k < 26 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 := by omega
  rcases hsplit with hlt | rfl | rfl | rfl | rfl | rfl | rfl
  · have hf : (0xfc000000#32 : BitVec 32).getLsbD k = false := by
      revert hlt; revert k; decide
    have hf2 : (0x14000000#32 : BitVec 32).getLsbD k = false := by
      revert hlt; revert k; decide
    rw [hf, hf2, Bool.and_false]
  · rw [ite_eq_right (fun h => absurd h (by omega))]; decide
  · rw [ite_eq_right (fun h => absurd h (by omega))]; decide
  · rw [ite_eq_right (fun h => absurd h (by omega))]; decide
  · rw [ite_eq_right (fun h => absurd h (by omega))]; decide
  · rw [ite_eq_right (fun h => absurd h (by omega))]; decide
  · rw [ite_eq_right (fun h => absurd h (by omega))]; decide

private theorem bWord_mask_ne (imm : BitVec 26) (mask target : BitVec 32)
    (h : (0x14000000#32 &&& mask) ≠ (target &&& (0xfc000000#32 &&& mask))) :
    (bWord imm &&& mask == target) = false := by
  apply Bool.eq_false_iff.mpr
  intro heq
  have h1 := congrArg (· &&& (0xfc000000#32 &&& mask)) (beq_iff_eq.mp heq)
  have h2 : (bWord imm &&& mask) &&& (0xfc000000#32 &&& mask) = 0x14000000#32 &&& mask := by
    apply BitVec.eq_of_getLsbD_eq; intro k _
    have ht := congrArg (·.getLsbD k) (bWord_top imm)
    simp only [BitVec.getLsbD_and] at ht ⊢
    cases hm : mask.getLsbD k <;> simp_all [Bool.and_comm]
  rw [h2] at h1
  exact h h1

private theorem decode_bWord (imm : BitVec 26) :
    decode (bWord imm) = some (.b ((imm.signExtend 64) <<< 2)) := by
  have hget31 : (bWord imm).getLsbD 31 = false := by
    simp only [bWord, BitVec.getLsbD_append]
    rw [ite_eq_right (fun h => absurd h (by omega))]
    decide
  have hextr : (bWord imm).extractLsb' 0 26 = imm := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [bWord, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hk]
  have htop : (bWord imm &&& 0x7c000000#32 == 0x14000000#32) = true := by
    apply beq_iff_eq.mpr
    have h1 := congrArg (· &&& 0x7c000000#32) (bWord_top imm)
    have h2 : (bWord imm &&& 0xfc000000#32) &&& 0x7c000000#32 = bWord imm &&& 0x7c000000#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [BitVec.getLsbD_and]
      have hmask : ∀ j : Nat, j < 32 →
          ((0xfc000000#32 : BitVec 32).getLsbD j && (0x7c000000#32 : BitVec 32).getLsbD j) =
            (0x7c000000#32 : BitVec 32).getLsbD j := by decide
      rw [Bool.and_assoc, hmask k hk]
    rw [h2] at h1
    exact h1.trans (by decide)
  have h6 := bWord_mask_ne imm 0xffffffff#32 0xd503201f#32 (by decide)
  have h11 := bWord_mask_ne imm 0xffe0001f#32 0xd4000001#32 (by decide)
  have h12 := bWord_mask_ne imm 0xffe0001f#32 0xd4200000#32 (by decide)
  have h13 := bWord_mask_ne imm 0xfffff01f#32 0xd503201f#32 (by decide)
  have h14 : (bWord imm &&& 0xffff0000#32 == 0#32 && bWord imm != 0#32) = false := by
    rw [bWord_mask_ne imm 0xffff0000#32 0#32 (by decide), Bool.false_and]
  have h15 := bWord_mask_ne imm 0xffffffe0#32 0xd50b7420#32 (by decide)
  have h16 := bWord_mask_ne imm 0x1f000000#32 0x10000000#32 (by decide)
  have h17 := bWord_mask_ne imm 0x1f800000#32 0x11000000#32 (by decide)
  have h18 := bWord_mask_ne imm 0x1f800000#32 0x12000000#32 (by decide)
  have h19 := bWord_mask_ne imm 0x1f800000#32 0x12800000#32 (by decide)
  have h20 := bWord_mask_ne imm 0x1f800000#32 0x13000000#32 (by decide)
  have h21 := bWord_mask_ne imm 0x7f800000#32 0x13800000#32 (by decide)
  have h00 : (bWord imm == 0xd503201f#32) = false := by
    apply Bool.eq_false_iff.mpr; intro heq
    have h0' := congrArg (· &&& 0xffffffff#32) (beq_iff_eq.mp heq)
    have : (bWord imm &&& 0xffffffff#32 == 0xd503201f#32) = true := beq_iff_eq.mpr (by simpa using h0')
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

private theorem dwalk_same_fetch_final {p1 p2 : Arm64.Program}
    {mk1 mk2 : Arm64.Instr → Arm64.State → Event}
    (hf : ∀ m pc, p1.fetchMem m pc = p2.fetchMem m pc)
    (he : ∀ i s, p1.evalInst i s = p2.evalInst i s)
    {d : Nat} {s f1 f2 : Arm64.State} {evs1 evs2 : List Event}
    (w1 : DWalk p1 mk1 d s f1 evs1) :
    DWalk p2 mk2 d s f2 evs2 → f1 = f2 := by
  induction w1 generalizing f2 evs2 with
  | last _ hfa hr _ =>
    intro w2
    cases w2 with
    | last _ hfb _ _ =>
      rw [hf] at hfa
      have heq := Option.some.inj (hfa.symm.trans hfb)
      subst heq; exact he _ _
    | step _ hfb hnot _ =>
      rw [hf] at hfa
      have heq := Option.some.inj (hfa.symm.trans hfb)
      subst heq; exact absurd ⟨hr, rfl⟩ hnot
  | step _ hfa hnot _ ih =>
    intro w2
    cases w2 with
    | last _ hfb hr _ =>
      rw [hf] at hfa
      have heq := Option.some.inj (hfa.symm.trans hfb)
      subst heq; exact absurd ⟨hr, rfl⟩ hnot
    | step _ hfb _ hrest2 =>
      rw [hf] at hfa
      have heq := Option.some.inj (hfa.symm.trans hfb)
      subst heq
      rw [← he] at hrest2
      exact ih hrest2

private theorem readLE_eq_of_pointwise (m1 m2 : Lantern.Reference.Memory) (a k : Nat)
    (h : ∀ j < k, m1 (addr (a + j)) = m2 (addr (a + j))) :
    readLE m1 a k = readLE m2 a k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    unfold readLE
    have hb : byteAt m1 a = byteAt m2 a := by
      simpa [byteAt] using h 0 (by omega)
    have htail := ih (a + 1) fun j hj => by
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using h (j + 1) (by omega)
    rw [hb, htail]

private theorem advancePC_sp (s : Arm64.State) : s.advancePC.sp = s.sp := rfl
private theorem advancePC_mem (s : Arm64.State) : s.advancePC.mem = s.mem := rfl
private theorem advancePC_status (s : Arm64.State) : s.advancePC.status = s.status := rfl
private theorem advancePC_readReg64 (s : Arm64.State) (r : Reg) :
    s.advancePC.readReg64 r = s.readReg64 r := rfl
private theorem setPState_sp (s : Arm64.State) (ps : PState) : (s.setPState ps).sp = s.sp := rfl
private theorem setPState_mem (s : Arm64.State) (ps : PState) : (s.setPState ps).mem = s.mem := rfl
private theorem setPState_status (s : Arm64.State) (ps : PState) : (s.setPState ps).status = s.status := rfl
private theorem setPState_readReg64 (s : Arm64.State) (ps : PState) (r : Reg) :
    (s.setPState ps).readReg64 r = s.readReg64 r := rfl
private theorem setPC_sp (s : Arm64.State) (v : BitVec 64) : (s.setPC v).sp = s.sp := rfl
private theorem setPC_mem (s : Arm64.State) (v : BitVec 64) : (s.setPC v).mem = s.mem := rfl
private theorem setPC_status (s : Arm64.State) (v : BitVec 64) : (s.setPC v).status = s.status := rfl
private theorem setPC_readReg64 (s : Arm64.State) (v : BitVec 64) (r : Reg) :
    (s.setPC v).readReg64 r = s.readReg64 r := rfl
private theorem writeReg64_sp (s : Arm64.State) (i : BitVec 5) (v : BitVec 64) :
    (s.writeReg64 (.gpr i) v).sp = s.sp := rfl
private theorem writeReg64_mem (s : Arm64.State) (r : Reg) (v : BitVec 64) :
    (s.writeReg64 r v).mem = s.mem := rfl
private theorem writeReg64_status (s : Arm64.State) (r : Reg) (v : BitVec 64) :
    (s.writeReg64 r v).status = s.status := rfl
private theorem setMem_sp (s : Arm64.State) (m : Arm64.Memory) : (s.setMem m).sp = s.sp := rfl
private theorem setMem_status (s : Arm64.State) (m : Arm64.Memory) : (s.setMem m).status = s.status := rfl
private theorem setMem_readReg64 (s : Arm64.State) (m : Arm64.Memory) (r : Reg) :
    (s.setMem m).readReg64 r = s.readReg64 r := rfl

private theorem bCond_status (prog : Arm64.Program) (c : CondCode) (off : BitVec 64) (s : Arm64.State) :
    (prog.evalInst (.bCond c off) s).status = s.status := by
  simp only [Arm64.Program.evalInst, execInstWithSvc]; split <;> rfl
private theorem bCond_mem (prog : Arm64.Program) (c : CondCode) (off : BitVec 64) (s : Arm64.State) :
    (prog.evalInst (.bCond c off) s).mem = s.mem := by
  simp only [Arm64.Program.evalInst, execInstWithSvc]; split <;> rfl
private theorem bCond_sp (prog : Arm64.Program) (c : CondCode) (off : BitVec 64) (s : Arm64.State) :
    (prog.evalInst (.bCond c off) s).sp = s.sp := by
  simp only [Arm64.Program.evalInst, execInstWithSvc]; split <;> rfl
private theorem bCond_readReg64 (prog : Arm64.Program) (c : CondCode) (off : BitVec 64) (s : Arm64.State) (r : Reg) :
    (prog.evalInst (.bCond c off) s).readReg64 r = s.readReg64 r := by
  simp only [Arm64.Program.evalInst, execInstWithSvc]; split <;> rfl

private theorem adc_sub_carry (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  unfold AddWithCarry64
  simp only [↓reduceIte, BitVec.msb_eq_decide, BitVec.zeroExtend, BitVec.toNat_add,
    BitVec.toNat_setWidth, BitVec.toNat_not, show (1#65).toNat = 1 from rfl]
  have hx := x.isLt
  have hy := y.isLt
  rw [Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 1 - y.toNat < 2 ^ 65),
    Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 65),
    Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 1 - y.toNat + x.toNat < 2 ^ 65),
    Nat.mod_eq_of_lt (by omega : 1 + (2 ^ 64 - 1 - y.toNat + x.toNat) < 2 ^ 65)]
  by_cases hle : y.toNat ≤ x.toNat
  · simp [hle]; omega
  · simp [hle]; omega

private theorem adc_sub_res (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).1 = x - y := by
  unfold AddWithCarry64
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have hy := y.isLt
  simp [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not,
    BitVec.toNat_sub, show (1#65).toNat = 1 from rfl]
  omega

private theorem adc_sub_z (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.z = (x - y == 0#64) := by
  unfold AddWithCarry64
  simp only [↓reduceIte]
  congr 1
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have hy := y.isLt
  simp [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not,
    BitVec.toNat_sub, show (1#65).toNat = 1 from rfl]
  omega

private theorem evalInst_movz (prog : Arm64.Program) (s : Arm64.State) :
    prog.evalInst i0 s = (s.writeReg64 (.gpr 2#5) 24#64).advancePC := by
  simp only [Arm64.Program.evalInst, execInstWithSvc, execMoveWide,
    Arm64.State.writeReg, Arm64.State.writeReg64,
    show (BitVec.zeroExtend 64 (24#16 : BitVec 16) <<< 0 : BitVec 64) = 24#64 from rfl]

private theorem evalInst_str64 (prog : Arm64.Program) (rt : Reg) (off : BitVec 64)
    (s : Arm64.State) (hW : s.mem.canWrite (s.readReg64 (.gpr 0#5) + off) 8 = true) :
    prog.evalInst (.str .X64 rt (.Offset (.gpr 0#5) off)) s =
      (s.setMem (s.mem.write64 (s.readReg64 (.gpr 0#5) + off) (s.readReg64 rt))).advancePC := by
  have hsp : checkAddrSPAligned s (.Offset (.gpr 0#5) off) = true := rfl
  simp [Arm64.Program.evalInst, execInstWithSvc, execStr, evalAddrMode,
    hsp, hW, Arm64.Memory.writeSized]

private theorem adc_add_res (x y : BitVec 64) :
    (AddWithCarry64 x y false).1 = x + y := by
  unfold AddWithCarry64
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have hy := y.isLt
  simp [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add]
  omega

private theorem evalInst_add24 (prog : Arm64.Program) (s : Arm64.State) :
    prog.evalInst i3 s =
      (s.writeReg64 (.gpr 0#5) (s.readReg64 (.gpr 0#5) + 24#64)).advancePC := by
  simp only [Arm64.Program.evalInst, execInstWithSvc, execAddSubImm,
    Arm64.State.readReg, evalAddSub, Bool.false_eq_true, ↓reduceIte,
    show (24#12 : BitVec 12).zeroExtend 64 = 24#64 from rfl,
    adc_add_res, Arm64.State.writeReg, Arm64.State.writeReg64]

private theorem evalInst_lsl3 (prog : Arm64.Program) (s : Arm64.State) :
    prog.evalInst i4 s =
      (s.writeReg64 (.gpr 1#5) ((s.readReg64 (.gpr 1#5)) <<< 3)).advancePC := by
  simp only [Arm64.Program.evalInst, execInstWithSvc, execBitfield, evalBitfield,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64]
  rfl

private theorem evalInst_b (prog : Arm64.Program) (off : BitVec 64) (s : Arm64.State) :
    prog.evalInst (.b off) s = s.setPC (s.pc + off) := rfl

private theorem evalInst_cmp16 (prog : Arm64.Program) (s : Arm64.State) :
    prog.evalInst z0 s =
      (s.setPState (AddWithCarry64 (s.readReg64 (.gpr 1#5)) (~~~16#64) true).2).advancePC := by
  simp only [Arm64.Program.evalInst, execInstWithSvc, execAddSubImm,
    Arm64.State.readReg, evalAddSub, Arm64.State.writeReg, Arm64.State.writeReg64,
    show (16#12 : BitVec 12).zeroExtend 64 = 16#64 from rfl]
  rfl

private theorem evalInst_sub16 (prog : Arm64.Program) (s : Arm64.State) :
    prog.evalInst z3 s =
      (s.writeReg64 (.gpr 1#5) (s.readReg64 (.gpr 1#5) - 16#64)).advancePC := by
  simp only [Arm64.Program.evalInst, execInstWithSvc, execAddSubImm,
    Arm64.State.readReg, evalAddSub, ite_true,
    show (16#12 : BitVec 12).zeroExtend 64 = 16#64 from rfl,
    adc_sub_res, Arm64.State.writeReg, Arm64.State.writeReg64]
  rfl

private theorem evalInst_subs1 (prog : Arm64.Program) (s : Arm64.State) :
    prog.evalInst z8 s =
      ((s.writeReg64 (.gpr 1#5) (s.readReg64 (.gpr 1#5) - 1#64)).setPState
        (AddWithCarry64 (s.readReg64 (.gpr 1#5)) (~~~1#64) true).2).advancePC := by
  simp only [Arm64.Program.evalInst, execInstWithSvc, execAddSubImm,
    Arm64.State.readReg, evalAddSub, ite_true,
    show (1#12 : BitVec 12).zeroExtend 64 = 1#64 from rfl,
    adc_sub_res, Arm64.State.writeReg, Arm64.State.writeReg64]
  rfl

private theorem evalInst_bCond_cc (prog : Arm64.Program) (off : BitVec 64) (s : Arm64.State) :
    prog.evalInst (.bCond .CC off) s =
      if !s.pstate.c then s.setPC (s.pc + off) else s.advancePC := rfl

private theorem evalInst_bCond_cs (prog : Arm64.Program) (off : BitVec 64) (s : Arm64.State) :
    prog.evalInst (.bCond .CS off) s =
      if s.pstate.c then s.setPC (s.pc + off) else s.advancePC := rfl

private theorem evalInst_bCond_ne (prog : Arm64.Program) (off : BitVec 64) (s : Arm64.State) :
    prog.evalInst (.bCond .NE off) s =
      if !s.pstate.z then s.setPC (s.pc + off) else s.advancePC := rfl

private theorem evalInst_cbz64 (prog : Arm64.Program) (rt : Reg) (off : BitVec 64) (s : Arm64.State) :
    prog.evalInst (.cbz .W64 false rt off) s =
      if s.readReg64 rt == 0#64 then s.setPC (s.pc + off) else s.advancePC := by
  simp [Arm64.Program.evalInst, execInstWithSvc, Arm64.State.readReg]

private theorem evalInst_ret (prog : Arm64.Program) (rn : Reg) (s : Arm64.State) :
    prog.evalInst (.ret rn) s = s.setPC (s.readReg64 rn) := rfl

private theorem evalInst_stp_post16 (prog : Arm64.Program) (s : Arm64.State)
    (hW1 : s.mem.canWrite (s.readReg64 (.gpr 0#5)) 8 = true)
    (hW2 : s.mem.canWrite (s.readReg64 (.gpr 0#5) + 8#64) 8 = true) :
    prog.evalInst z2 s =
      ((s.setMem ((s.mem.write64 (s.readReg64 (.gpr 0#5)) 0#64).write64
          (s.readReg64 (.gpr 0#5) + 8#64) 0#64)).writeReg64
        (.gpr 0#5) (s.readReg64 (.gpr 0#5) + 16#64)).advancePC := by
  have hsp : checkAddrSPAligned s (.PostIndex (.gpr 0#5) 16#64) = true := rfl
  have hzr : s.readReg64 .xzr = 0#64 := rfl
  simp [Arm64.Program.evalInst, execInstWithSvc, execStp, hsp, evalAddrMode,
    hW1, hW2, hzr, Arm64.Memory.writeSized]

private theorem evalInst_strb_post1 (prog : Arm64.Program) (s : Arm64.State)
    (hW : s.mem.canWrite (s.readReg64 (.gpr 0#5)) 1 = true) :
    prog.evalInst z7 s =
      ((s.setMem (s.mem.write8 (s.readReg64 (.gpr 0#5)) 0#8)).writeReg64
        (.gpr 0#5) (s.readReg64 (.gpr 0#5) + 1#64)).advancePC := by
  have hsp : checkAddrSPAligned s (.PostIndex (.gpr 0#5) 1#64) = true := rfl
  have hzr : s.readReg64 .xzr = 0#64 := rfl
  simp [Arm64.Program.evalInst, execInstWithSvc, execStr, hsp, evalAddrMode,
    hW, hzr, Arm64.Memory.writeSized]

private theorem dataAccesses_z2 (s : Arm64.State) :
    dataAccesses z2 s = [⟨true, s.readReg64 (.gpr 0#5), 8⟩, ⟨true, s.readReg64 (.gpr 0#5) + 8#64, 8⟩] := by
  simp [dataAccesses, evalAddrMode]

private theorem dataAccesses_z7 (s : Arm64.State) :
    dataAccesses z7 s = [⟨true, s.readReg64 (.gpr 0#5), 1⟩] := by
  simp [dataAccesses, evalAddrMode]

private theorem addr_add_succ (a k : Nat) (_hk : a + k + 1 ≤ 2 ^ 64) :
    addr (a + k) + 1#64 = addr (a + (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem addr_add_8 (a k : Nat) (_hk : a + k + 8 ≤ 2 ^ 64) :
    addr (a + k) + 8#64 = addr (a + (k + 8)) := by
  apply BitVec.eq_of_toNat_eq
  simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem addr_add_16 (a k : Nat) (_hk : a + k + 16 ≤ 2 ^ 64) :
    addr (a + k) + 16#64 = addr (a + (k + 16)) := by
  apply BitVec.eq_of_toNat_eq
  simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem canWrite_write64 (m : Arm64.Memory) (a v : BitVec 64) (p : BitVec 64) :
    (m.write64 a v).canWrite p 1 = m.canWrite p 1 := by
  simp [Arm64.Memory.canWrite, Arm64.Memory.allPerm, perm_write64]

private theorem canWrite_write8 (m : Arm64.Memory) (a : BitVec 64) (v : BitVec 8) (p : BitVec 64) :
    (m.write8 a v).canWrite p 1 = m.canWrite p 1 := by
  simp [Arm64.Memory.canWrite, Arm64.Memory.allPerm, perm_write8]

private theorem codeLoaded_not_canWrite {prog : Arm64.Program} {m : Arm64.Memory}
    (hLoad : prog.CodeLoaded m) (i : Nat) (hi : i < prog.code.length) :
    m.canWrite (prog.base + BitVec.ofNat 64 i) 1 = false := by
  unfold Arm64.Program.CodeLoaded at hLoad
  have hp := (hLoad.2.2 i hi).2.1
  simp [Arm64.Memory.canWrite, Arm64.Memory.allPerm, hp, Perm.rx]

private theorem codeLoaded_write64_within {prog : Arm64.Program} {m : Arm64.Memory}
    (hLoad : prog.CodeLoaded m) {a : Nat} (hFit : Fits a 8)
    (hCanW : ∀ p, Within a 8 p → m.canWrite p 1 = true) :
    prog.CodeLoaded (m.write64 (addr a) v) := by
  have hNotW : ∀ (i : Nat), i < prog.code.length → ¬Within a 8 (prog.base + BitVec.ofNat 64 i) := by
    intro i hi hw
    have h1 := hCanW _ hw
    have h2 := codeLoaded_not_canWrite hLoad i hi
    rw [h1] at h2
    exact Bool.false_ne_true h2.symm
  unfold Arm64.Program.CodeLoaded at hLoad ⊢
  refine ⟨hLoad.1, hLoad.2.1, fun i hi => ?_⟩
  have hc := hLoad.2.2 i hi
  exact ⟨by rw [read8_write64_outside m a hFit v _ (hNotW i hi)]; exact hc.1,
    by rw [perm_write64]; exact hc.2.1,
    isLazyFree_write64_false m (addr a) _ v hc.2.2⟩

private theorem codeLoaded_write8_within {prog : Arm64.Program} {m : Arm64.Memory}
    (hLoad : prog.CodeLoaded m) {a : BitVec 64} (hCanW : m.canWrite a 1 = true) :
    prog.CodeLoaded (m.write8 a v) := by
  have hNotW : ∀ (i : Nat), i < prog.code.length → prog.base + BitVec.ofNat 64 i ≠ a := by
    intro i hi heq
    have h2 := codeLoaded_not_canWrite hLoad i hi
    rw [heq, hCanW] at h2
    exact Bool.false_ne_true h2.symm
  unfold Arm64.Program.CodeLoaded at hLoad ⊢
  refine ⟨hLoad.1, hLoad.2.1, fun i hi => ?_⟩
  have hc := hLoad.2.2 i hi
  exact ⟨by rw [read8_write8_ne m v (hNotW i hi)]; exact hc.1,
    by rw [perm_write8]; exact hc.2.1,
    isLazyFree_write8_false m a _ v hc.2.2⟩

/-! ## Canonical Callee Event Traces (`zeroExpectedEvents`) -/

private def zTailEvents (base sp : BitVec 64) (dst : Nat) : Nat → Nat → List Event
  | _, 0 => [⟨base + 0x28#64, sp, [], none⟩]
  | written, rem + 1 =>
    [⟨base + 0x1c#64, sp, [⟨true, addr (dst + written), 1⟩], none⟩,
     ⟨base + 0x20#64, sp, [], none⟩,
     ⟨base + 0x24#64, sp, [], none⟩] ++ zTailEvents base sp dst (written + 1) rem

private def zCbzEvents (base sp : BitVec 64) (dst written rem : Nat) : List Event :=
  ⟨base + 0x18#64, sp, [], none⟩ ::
    match rem with
    | 0 => [⟨base + 0x28#64, sp, [], none⟩]
    | rem' + 1 =>
      [⟨base + 0x1c#64, sp, [⟨true, addr (dst + written), 1⟩], none⟩,
       ⟨base + 0x20#64, sp, [], none⟩,
       ⟨base + 0x24#64, sp, [], none⟩] ++ zTailEvents base sp dst (written + 1) rem'

private def zWideEvents (base sp : BitVec 64) (dst : Nat) : Nat → Nat → Nat → List Event
  | written, 0, r => zCbzEvents base sp dst written r
  | written, q + 1, r =>
    [⟨base + 0x08#64, sp, [⟨true, addr (dst + written), 8⟩, ⟨true, addr (dst + written) + 8#64, 8⟩], none⟩,
     ⟨base + 0x0c#64, sp, [], none⟩,
     ⟨base + 0x10#64, sp, [], none⟩,
     ⟨base + 0x14#64, sp, [], none⟩] ++ zWideEvents base sp dst (written + 16) q r

private def zeroExpectedEvents (base sp : BitVec 64) (dst n : Nat) : List Event :=
  [⟨base, sp, [], none⟩, ⟨base + 0x04#64, sp, [], none⟩] ++
    if n < 16 then zCbzEvents base sp dst 0 n
    else zWideEvents base sp dst 0 (n / 16) (n % 16)

private theorem zTailEvents_length (base sp : BitVec 64) (dst : Nat) :
    ∀ rem written, (zTailEvents base sp dst written rem).length = 3 * rem + 1
  | 0, _ => rfl
  | rem + 1, written => by
    simp only [zTailEvents, List.length_append, List.length_cons, List.length_nil]
    rw [zTailEvents_length base sp dst rem (written + 1)]; omega

private theorem zCbzEvents_length (base sp : BitVec 64) (dst written : Nat) :
    ∀ rem, (zCbzEvents base sp dst written rem).length = 3 * rem + 2
  | 0 => rfl
  | rem' + 1 => by
    simp only [zCbzEvents, List.length_cons, List.length_append, List.length_nil]
    rw [zTailEvents_length]; omega

private theorem zWideEvents_length (base sp : BitVec 64) (dst : Nat) :
    ∀ q r written, (zWideEvents base sp dst written q r).length = 4 * q + 3 * r + 2
  | 0, r, written => by
    simp only [zWideEvents, Nat.mul_zero, Nat.zero_add]
    exact zCbzEvents_length base sp dst written r
  | q + 1, r, written => by
    simp only [zWideEvents, List.length_append, List.length_cons, List.length_nil]
    rw [zWideEvents_length base sp dst q r (written + 16)]; omega

private theorem zeroExpectedEvents_length (base sp : BitVec 64) (dst n : Nat) :
    (zeroExpectedEvents base sp dst n).length ≤ 4 * n + 4 := by
  unfold zeroExpectedEvents
  by_cases hlt : n < 16
  · simp only [hlt, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]
    rw [zCbzEvents_length]; omega
  · simp only [hlt, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]
    rw [zWideEvents_length]
    have hdiv := Nat.div_add_mod n 16
    omega

private theorem zTailEvents_props (base sp : BitVec 64) (dst n : Nat) (hfit : Fits dst n) :
    ∀ rem written, written + rem = n →
      ∀ ev ∈ zTailEvents base sp dst written rem,
        ev.low = sp ∧ ev.target = none ∧
        ∀ da ∈ ev.accesses, da.write = true ∧ ∀ p ∈ da.addresses, Within dst n p
  | 0, written, _hsum, ev, hev => by
    simp only [zTailEvents, List.mem_cons, List.not_mem_nil, or_false] at hev
    subst hev
    exact ⟨rfl, rfl, fun _ h => by cases h⟩
  | rem + 1, written, hsum, ev, hev => by
    simp only [zTailEvents, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with ((rfl | rfl | rfl) | htail)
    · refine ⟨rfl, rfl, fun da hda => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hda
      subst hda
      refine ⟨rfl, fun p hp => ?_⟩
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨k, hk, rfl⟩
      unfold Within
      have hlt : dst + written < 2 ^ 64 := by unfold Fits at hfit; omega
      simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      omega
    · exact ⟨rfl, rfl, fun _ h => by cases h⟩
    · exact ⟨rfl, rfl, fun _ h => by cases h⟩
    · exact zTailEvents_props base sp dst n hfit rem (written + 1) (by omega) ev htail

private theorem zCbzEvents_props (base sp : BitVec 64) (dst n : Nat) (hfit : Fits dst n)
    (written rem : Nat) (hsum : written + rem = n)
    (ev : Event) (hev : ev ∈ zCbzEvents base sp dst written rem) :
    ev.low = sp ∧ ev.target = none ∧
      ∀ da ∈ ev.accesses, da.write = true ∧ ∀ p ∈ da.addresses, Within dst n p := by
  cases rem with
  | zero =>
    simp only [zCbzEvents, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl <;> exact ⟨rfl, rfl, fun _ h => by cases h⟩
  | succ rem' =>
    simp only [zCbzEvents, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | (rfl | rfl | rfl) | htail
    · exact ⟨rfl, rfl, fun _ h => by cases h⟩
    · refine ⟨rfl, rfl, fun da hda => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hda
      subst hda
      refine ⟨rfl, fun p hp => ?_⟩
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨k, hk, rfl⟩
      unfold Within
      have hlt : dst + written < 2 ^ 64 := by unfold Fits at hfit; omega
      simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      omega
    · exact ⟨rfl, rfl, fun _ h => by cases h⟩
    · exact ⟨rfl, rfl, fun _ h => by cases h⟩
    · exact zTailEvents_props base sp dst n hfit rem' (written + 1) (by omega) ev htail

private theorem zWideEvents_props (base sp : BitVec 64) (dst n : Nat) (hfit : Fits dst n) :
    ∀ q r written, written + (16 * q + r) = n →
      ∀ ev ∈ zWideEvents base sp dst written q r,
        ev.low = sp ∧ ev.target = none ∧
        ∀ da ∈ ev.accesses, da.write = true ∧ ∀ p ∈ da.addresses, Within dst n p
  | 0, r, written, hsum, ev, hev =>
    zCbzEvents_props base sp dst n hfit written r (by omega) ev hev
  | q + 1, r, written, hsum, ev, hev => by
    simp only [zWideEvents, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with ((rfl | rfl | rfl | rfl) | hrest)
    · refine ⟨rfl, rfl, fun da hda => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hda
      rcases hda with rfl | rfl
      · refine ⟨rfl, fun p hp => ?_⟩
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨k, hk, rfl⟩
        unfold Within
        have hlt1 : dst + written < 2 ^ 64 := by unfold Fits at hfit; omega
        have hlt2 : dst + written + k < 2 ^ 64 := by unfold Fits at hfit; omega
        simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
          Nat.mod_eq_of_lt hlt2]
        omega
      · refine ⟨rfl, fun p hp => ?_⟩
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨k, hk, rfl⟩
        unfold Within
        have hlt1 : dst + written < 2 ^ 64 := by unfold Fits at hfit; omega
        have hlt8 : dst + written + 8 < 2 ^ 64 := by unfold Fits at hfit; omega
        have hlt2 : dst + written + 8 + k < 2 ^ 64 := by unfold Fits at hfit; omega
        simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt (by omega : 8 < 2 ^ 64),
          Nat.mod_eq_of_lt hlt8, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
          Nat.mod_eq_of_lt hlt2]
        omega
    · exact ⟨rfl, rfl, fun _ h => by cases h⟩
    · exact ⟨rfl, rfl, fun _ h => by cases h⟩
    · exact ⟨rfl, rfl, fun _ h => by cases h⟩
    · exact zWideEvents_props base sp dst n hfit q r (written + 16) (by omega) ev hrest

private theorem zeroExpectedEvents_props (base sp : BitVec 64) (dst n : Nat) (hfit : Fits dst n) :
    ∀ ev ∈ zeroExpectedEvents base sp dst n,
      ev.low = sp ∧ ev.target = none ∧
      ∀ da ∈ ev.accesses, da.write = true ∧ ∀ p ∈ da.addresses, Within dst n p := by
  intro ev hev
  unfold zeroExpectedEvents at hev
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
  split at hev
  · rcases hev with (rfl | rfl) | hcbz
    · exact ⟨rfl, rfl, fun _ h => by cases h⟩
    · exact ⟨rfl, rfl, fun _ h => by cases h⟩
    · exact zCbzEvents_props base sp dst n hfit 0 n (by omega) ev hcbz
  · rcases hev with (rfl | rfl) | hwide
    · exact ⟨rfl, rfl, fun _ h => by cases h⟩
    · exact ⟨rfl, rfl, fun _ h => by cases h⟩
    · have hdiv := Nat.div_add_mod n 16
      exact zWideEvents_props base sp dst n hfit (n / 16) (n % 16) 0 (by omega) ev hwide

private theorem zTailEvents_accesses (b1 b2 sp : BitVec 64) (dst : Nat) :
    ∀ rem written,
      (zTailEvents b1 sp dst written rem).map Event.accesses =
        (zTailEvents b2 sp dst written rem).map Event.accesses
  | 0, _ => rfl
  | rem + 1, written => by
    simp only [zTailEvents, List.map_append, List.map_cons, List.map_nil]
    rw [zTailEvents_accesses b1 b2 sp dst rem (written + 1)]

private theorem zCbzEvents_accesses (b1 b2 sp : BitVec 64) (dst written : Nat) :
    ∀ rem,
      (zCbzEvents b1 sp dst written rem).map Event.accesses =
        (zCbzEvents b2 sp dst written rem).map Event.accesses
  | 0 => rfl
  | rem' + 1 => by
    simp only [zCbzEvents, List.map_cons, List.map_append, List.map_nil]
    rw [zTailEvents_accesses b1 b2 sp dst rem' (written + 1)]

private theorem zWideEvents_accesses (b1 b2 sp : BitVec 64) (dst : Nat) :
    ∀ q r written,
      (zWideEvents b1 sp dst written q r).map Event.accesses =
        (zWideEvents b2 sp dst written q r).map Event.accesses
  | 0, r, written => zCbzEvents_accesses b1 b2 sp dst written r
  | q + 1, r, written => by
    simp only [zWideEvents, List.map_append, List.map_cons, List.map_nil]
    rw [zWideEvents_accesses b1 b2 sp dst q r (written + 16)]

private theorem zeroExpectedEvents_flatMap_accesses (b1 b2 sp : BitVec 64) (dst n : Nat) :
    (zeroExpectedEvents b1 sp dst n).flatMap Event.accesses =
      (zeroExpectedEvents b2 sp dst n).flatMap Event.accesses := by
  have hm : (zeroExpectedEvents b1 sp dst n).map Event.accesses =
      (zeroExpectedEvents b2 sp dst n).map Event.accesses := by
    unfold zeroExpectedEvents
    split <;> simp only [List.map_append, List.map_cons, List.map_nil]
    · rw [zCbzEvents_accesses]
    · rw [zWideEvents_accesses]
  change (List.map Event.accesses _).flatten = (List.map Event.accesses _).flatten
  rw [hm]

private theorem zeroExpectedEvents_length_eq (b1 b2 sp : BitVec 64) (dst n : Nat) :
    (zeroExpectedEvents b1 sp dst n).length = (zeroExpectedEvents b2 sp dst n).length := by
  unfold zeroExpectedEvents
  split <;> simp only [List.length_append, List.length_cons, List.length_nil]
  · simp [zCbzEvents_length]
  · simp [zWideEvents_length]

/-! ## Callee Execution Trace (`zWalk`) -/

private structure ZLoopInv (calleeBase sp : BitVec 64) (dst n written rem : Nat) (s : Arm64.State) : Prop where
  running : s.status = .Running
  loaded : (Arm64.Program.ofWords calleeBase zWords.toList).CodeLoaded s.mem
  sp_eq : s.sp = sp
  x0 : s.readReg64 (.gpr 0#5) = addr (dst + written)
  x1 : s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 rem
  writePerm : ∀ p, Within dst n p → s.mem.canWrite p 1 = true

private theorem z_fetch (calleeBase : BitVec 64) (prog : Arm64.Program)
    (hfetch : ∀ m pc, prog.fetchMem m pc = (Arm64.Program.ofWords calleeBase zWords.toList).fetchMem m pc)
    (m : Arm64.Memory) (hLoad : (Arm64.Program.ofWords calleeBase zWords.toList).CodeLoaded m)
    (k : Fin zWords.size) :
    prog.fetchMem m (calleeBase + BitVec.ofNat 64 (4 * k.val)) = Arm64.decode zWords[k] := by
  rw [hfetch]
  exact fetch_word_at calleeBase zWords m hLoad k

private theorem zTailLoop (calleeBase sp : BitVec 64) (dst n : Nat) (hfit : Fits dst n) (hlt64 : n < 2 ^ 64)
    (prog : Arm64.Program) (mk : Arm64.Instr → Arm64.State → Event)
    (hfetch : ∀ m pc, prog.fetchMem m pc = (Arm64.Program.ofWords calleeBase zWords.toList).fetchMem m pc)
    (heval : ∀ i s, prog.evalInst i s = (Arm64.Program.ofWords calleeBase zWords.toList).evalInst i s)
    (hmk : ∀ i s, ¬(∃ off, i = .bl off) → ¬(∃ r, i = .blr r) →
      mk i s = ⟨s.pc, s.sp, dataAccesses i s, none⟩) :
    ∀ rem written s, written + rem = n → s.pc = calleeBase + 0x1c#64 → 0 < rem →
      ZLoopInv calleeBase sp dst n written rem s →
      ∃ f, DWalk prog mk 0 s f (zTailEvents calleeBase sp dst written rem) ∧
        f.status = .Running := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ hpos _; omega
  | succ rem ih =>
    intro written s hsum hpc _ hs
    have hf7 : prog.fetchMem s.mem s.pc = some z7 := by
      rw [hpc]
      simpa [zdec7, show 4 * 7 = 0x1c from rfl] using z_fetch calleeBase prog hfetch s.mem hs.loaded ⟨7, by decide⟩
    have hw7 : s.mem.canWrite (s.readReg64 (.gpr 0#5)) 1 = true := by
      rw [hs.x0]
      apply hs.writePerm
      unfold Within
      have hf : dst + written < 2 ^ 64 := by unfold Fits at hfit; omega
      simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf]; omega
    let s1 := prog.evalInst z7 s
    have hs1_eq : s1 = ((s.setMem (s.mem.write8 (s.readReg64 (.gpr 0#5)) 0#8)).writeReg64
        (.gpr 0#5) (s.readReg64 (.gpr 0#5) + 1#64)).advancePC := by
      dsimp only [s1]; rw [heval]; exact evalInst_strb_post1 _ s hw7
    have hs1_run : s1.status = .Running := by rw [hs1_eq, advancePC_status, writeReg64_status, setMem_status]; exact hs.running
    have hs1_sp : s1.sp = sp := by rw [hs1_eq, advancePC_sp, writeReg64_sp, setMem_sp]; exact hs.sp_eq
    have hs1_pc : s1.pc = calleeBase + 0x20#64 := by
      rw [hs1_eq]; change s.pc + 4#64 = _; rw [hpc]; bv_omega
    have hs1_load : (Arm64.Program.ofWords calleeBase zWords.toList).CodeLoaded s1.mem := by
      rw [hs1_eq, advancePC_mem, writeReg64_mem]; dsimp only [Arm64.State.setMem]
      exact codeLoaded_write8_within hs.loaded hw7
    have hs1_wp : ∀ p, Within dst n p → s1.mem.canWrite p 1 = true := by
      intro p hp
      rw [hs1_eq, advancePC_mem, writeReg64_mem]; dsimp only [Arm64.State.setMem]
      rw [canWrite_write8]; exact hs.writePerm p hp
    have hf8 : prog.fetchMem s1.mem s1.pc = some z8 := by
      rw [hs1_pc]
      simpa [zdec8, show 4 * 8 = 0x20 from rfl] using z_fetch calleeBase prog hfetch s1.mem hs1_load ⟨8, by decide⟩
    let s2 := prog.evalInst z8 s1
    have hs1_x1 : s1.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (rem + 1) := by
      rw [hs1_eq, advancePC_readReg64, writeReg64_readReg64_diff _ 0#5 1#5 _ (by decide), setMem_readReg64]
      exact hs.x1
    have hs2_eq : s2 = ((s1.writeReg64 (.gpr 1#5) (s1.readReg64 (.gpr 1#5) - 1#64)).setPState
        (AddWithCarry64 (s1.readReg64 (.gpr 1#5)) (~~~1#64) true).2).advancePC := by
      dsimp only [s2]; rw [heval]; exact evalInst_subs1 _ s1
    have hs2_run : s2.status = .Running := by rw [hs2_eq, advancePC_status, setPState_status, writeReg64_status]; exact hs1_run
    have hs2_sp : s2.sp = sp := by rw [hs2_eq, advancePC_sp, setPState_sp, writeReg64_sp]; exact hs1_sp
    have hs2_pc : s2.pc = calleeBase + 0x24#64 := by
      rw [hs2_eq]; change s1.pc + 4#64 = _; rw [hs1_pc]; bv_omega
    have hs2_mem : s2.mem = s1.mem := by rw [hs2_eq, advancePC_mem, setPState_mem, writeReg64_mem]
    have hs2_load : (Arm64.Program.ofWords calleeBase zWords.toList).CodeLoaded s2.mem := by
      rw [hs2_mem]; exact hs1_load
    have hf9 : prog.fetchMem s2.mem s2.pc = some z9 := by
      rw [hs2_pc]
      simpa [zdec9, show 4 * 9 = 0x24 from rfl] using z_fetch calleeBase prog hfetch s2.mem hs2_load ⟨9, by decide⟩
    let s3 := prog.evalInst z9 s2
    have hs3_def : s3 = prog.evalInst z9 s2 := rfl
    have hev7 : mk z7 s = ⟨calleeBase + 0x1c#64, sp, [⟨true, addr (dst + written), 1⟩], none⟩ := by
      rw [hmk _ _ (by intro ⟨_, h⟩; cases h) (by intro ⟨_, h⟩; cases h)]
      rw [hpc, hs.sp_eq, dataAccesses_z7, hs.x0]
    have hev8 : mk z8 s1 = ⟨calleeBase + 0x20#64, sp, [], none⟩ := by
      rw [hmk _ _ (by intro ⟨_, h⟩; cases h) (by intro ⟨_, h⟩; cases h)]
      rw [hs1_pc, hs1_sp]; rfl
    have hev9 : mk z9 s2 = ⟨calleeBase + 0x24#64, sp, [], none⟩ := by
      rw [hmk _ _ (by intro ⟨_, h⟩; cases h) (by intro ⟨_, h⟩; cases h)]
      rw [hs2_pc, hs2_sp]; rfl
    have hs2_z : s2.pstate.z = decide (rem = 0) := by
      rw [hs2_eq, hs1_x1]
      dsimp only [Arm64.State.advancePC, Arm64.State.setPState]
      rw [adc_sub_z]
      have hsub : BitVec.ofNat 64 (rem + 1) - 1#64 = BitVec.ofNat 64 rem := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rem + 1 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64)]
        omega
      rw [hsub]
      cases rem with
      | zero => rfl
      | succ r' =>
        simp only [decide_eq_false (by omega : ¬(r' + 1 = 0))]
        rw [beq_eq_false_iff_ne]
        intro h0
        have := congrArg BitVec.toNat h0
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r' + 1 < 2 ^ 64)] at this
    cases rem with
    | zero =>
      have hs3_pc : s3.pc = calleeBase + 0x28#64 := by
        rw [hs3_def, heval, evalInst_bCond_ne, hs2_z]
        change s2.advancePC.pc = _
        dsimp only [Arm64.State.advancePC]; change s2.pc + 4#64 = _; rw [hs2_pc]; bv_omega
      have hs3_run : s3.status = .Running := by rw [hs3_def, heval, bCond_status]; exact hs2_run
      have hs3_sp : s3.sp = sp := by rw [hs3_def, heval, bCond_sp]; exact hs2_sp
      have hs3_load : (Arm64.Program.ofWords calleeBase zWords.toList).CodeLoaded s3.mem := by
        rw [hs3_def, heval, bCond_mem]; exact hs2_load
      have hf10 : prog.fetchMem s3.mem s3.pc = some z10 := by
        rw [hs3_pc]
        simpa [zdec10, show 4 * 10 = 0x28 from rfl] using z_fetch calleeBase prog hfetch s3.mem hs3_load ⟨10, by decide⟩
      have hev10 : mk z10 s3 = ⟨calleeBase + 0x28#64, sp, [], none⟩ := by
        rw [hmk _ _ (by intro ⟨_, h⟩; cases h) (by intro ⟨_, h⟩; cases h)]
        rw [hs3_pc, hs3_sp]; rfl
      have hwalk : DWalk prog mk 0 s (prog.evalInst z10 s3)
          ([mk z7 s, mk z8 s1, mk z9 s2, mk z10 s3]) :=
        dwalk_flat_step hs.running hf7 (by simp [isReturn]) (by simp [isCall])
          (dwalk_flat_step hs1_run hf8 (by simp [isReturn]) (by simp [isCall])
            (dwalk_flat_step hs2_run hf9 (by simp [isReturn]) (by simp [isCall])
              (.last hs3_run hf10 (by simp [isReturn])
                (by rw [heval, evalInst_ret, setPC_status]; exact hs3_run))))
      rw [hev7, hev8, hev9, hev10] at hwalk
      refine ⟨prog.evalInst z10 s3, hwalk, ?_⟩
      rw [heval, evalInst_ret, setPC_status]; exact hs3_run
    | succ rem' =>
      have hs3_pc : s3.pc = calleeBase + 0x1c#64 := by
        rw [hs3_def, heval, evalInst_bCond_ne, hs2_z]
        change s2.pc + 0xfffffffffffffff8#64 = _
        rw [hs2_pc]; bv_omega
      have hs3_run : s3.status = .Running := by rw [hs3_def, heval, bCond_status]; exact hs2_run
      have hs3_sp : s3.sp = sp := by rw [hs3_def, heval, bCond_sp]; exact hs2_sp
      have hs3_mem : s3.mem = s1.mem := by rw [hs3_def, heval, bCond_mem, hs2_mem]
      have hs3_load : (Arm64.Program.ofWords calleeBase zWords.toList).CodeLoaded s3.mem := by
        rw [hs3_mem]; exact hs1_load
      have hs3_wp : ∀ p, Within dst n p → s3.mem.canWrite p 1 = true := by
        rw [hs3_mem]; exact hs1_wp
      have hfit1 : dst + written + 1 ≤ 2 ^ 64 := by unfold Fits at hfit; omega
      have hs3_x0 : s3.readReg64 (.gpr 0#5) = addr (dst + (written + 1)) := by
        rw [hs3_def, heval, bCond_readReg64, hs2_eq, advancePC_readReg64, setPState_readReg64,
          writeReg64_readReg64_diff _ 1#5 0#5 _ (by decide),
          hs1_eq, advancePC_readReg64, writeReg64_readReg64_same _ 0#5 (by decide), hs.x0]
        exact addr_add_succ dst written hfit1
      have hs3_x1 : s3.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (rem' + 1) := by
        rw [hs3_def, heval, bCond_readReg64, hs2_eq, advancePC_readReg64, setPState_readReg64,
          writeReg64_readReg64_same _ 1#5 (by decide), hs1_x1]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_sub, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : rem' + 2 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : rem' + 1 < 2 ^ 64)]
        omega
      have hs3_inv : ZLoopInv calleeBase sp dst n (written + 1) (rem' + 1) s3 :=
        ⟨hs3_run, hs3_load, hs3_sp, hs3_x0, hs3_x1, hs3_wp⟩
      obtain ⟨f, hrest, hf_run⟩ :=
        ih (written + 1) s3 (by omega) hs3_pc (by omega) hs3_inv
      have hwalk : DWalk prog mk 0 s f ([mk z7 s, mk z8 s1, mk z9 s2] ++ zTailEvents calleeBase sp dst (written + 1) (rem' + 1)) :=
        dwalk_flat_step hs.running hf7 (by simp [isReturn]) (by simp [isCall])
          (dwalk_flat_step hs1_run hf8 (by simp [isReturn]) (by simp [isCall])
            (dwalk_flat_step hs2_run hf9 (by simp [isReturn]) (by simp [isCall]) hrest))
      rw [hev7, hev8, hev9] at hwalk
      exact ⟨f, by simpa [zTailEvents] using hwalk, hf_run⟩

private theorem zCbzStep (calleeBase sp : BitVec 64) (dst n : Nat) (hfit : Fits dst n) (hlt64 : n < 2 ^ 64)
    (prog : Arm64.Program) (mk : Arm64.Instr → Arm64.State → Event)
    (hfetch : ∀ m pc, prog.fetchMem m pc = (Arm64.Program.ofWords calleeBase zWords.toList).fetchMem m pc)
    (heval : ∀ i s, prog.evalInst i s = (Arm64.Program.ofWords calleeBase zWords.toList).evalInst i s)
    (hmk : ∀ i s, ¬(∃ off, i = .bl off) → ¬(∃ r, i = .blr r) →
      mk i s = ⟨s.pc, s.sp, dataAccesses i s, none⟩)
    (written rem : Nat) (s : Arm64.State) (hsum : written + rem = n)
    (hpc : s.pc = calleeBase + 0x18#64) (hs : ZLoopInv calleeBase sp dst n written rem s) :
    ∃ f, DWalk prog mk 0 s f (zCbzEvents calleeBase sp dst written rem) ∧ f.status = .Running := by
  have hf6 : prog.fetchMem s.mem s.pc = some z6 := by
    rw [hpc]
    simpa [zdec6, show 4 * 6 = 0x18 from rfl] using z_fetch calleeBase prog hfetch s.mem hs.loaded ⟨6, by decide⟩
  have hev6 : mk z6 s = ⟨calleeBase + 0x18#64, sp, [], none⟩ := by
    rw [hmk _ _ (by intro ⟨_, h⟩; cases h) (by intro ⟨_, h⟩; cases h)]
    rw [hpc, hs.sp_eq]; rfl
  cases rem with
  | zero =>
    let s1 := prog.evalInst z6 s
    have hcbz : (s.readReg64 (.gpr 1#5) == 0#64) = true := by rw [hs.x1]; rfl
    have hs1_eq : s1 = s.setPC (s.pc + 16#64) := by
      dsimp only [s1]; rw [heval, evalInst_cbz64, hcbz]; rfl
    have hs1_pc : s1.pc = calleeBase + 0x28#64 := by
      rw [hs1_eq]; change s.pc + 16#64 = _; rw [hpc]; bv_omega
    have hs1_run : s1.status = .Running := by rw [hs1_eq, setPC_status]; exact hs.running
    have hs1_sp : s1.sp = sp := by rw [hs1_eq, setPC_sp]; exact hs.sp_eq
    have hs1_load : (Arm64.Program.ofWords calleeBase zWords.toList).CodeLoaded s1.mem := by
      rw [hs1_eq, setPC_mem]; exact hs.loaded
    have hf10 : prog.fetchMem s1.mem s1.pc = some z10 := by
      rw [hs1_pc]
      simpa [zdec10, show 4 * 10 = 0x28 from rfl] using z_fetch calleeBase prog hfetch s1.mem hs1_load ⟨10, by decide⟩
    have hev10 : mk z10 s1 = ⟨calleeBase + 0x28#64, sp, [], none⟩ := by
      rw [hmk _ _ (by intro ⟨_, h⟩; cases h) (by intro ⟨_, h⟩; cases h)]
      rw [hs1_pc, hs1_sp]; rfl
    have hwalk : DWalk prog mk 0 s (prog.evalInst z10 s1) [mk z6 s, mk z10 s1] :=
      dwalk_flat_step hs.running hf6 (by simp [isReturn]) (by simp [isCall])
        (.last hs1_run hf10 (by simp [isReturn])
          (by rw [heval, evalInst_ret, setPC_status]; exact hs1_run))
    rw [hev6, hev10] at hwalk
    refine ⟨prog.evalInst z10 s1, hwalk, ?_⟩
    rw [heval, evalInst_ret, setPC_status]; exact hs1_run
  | succ rem' =>
    let s1 := prog.evalInst z6 s
    have hcbz : (s.readReg64 (.gpr 1#5) == 0#64) = false := by
      rw [hs.x1, beq_eq_false_iff_ne]
      intro h0
      have := congrArg BitVec.toNat h0
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rem' + 1 < 2 ^ 64)] at this
    have hs1_eq : s1 = s.advancePC := by dsimp only [s1]; rw [heval, evalInst_cbz64, hcbz]; rfl
    have hs1_pc : s1.pc = calleeBase + 0x1c#64 := by rw [hs1_eq]; change s.pc + 4#64 = _; rw [hpc]; bv_omega
    have hs1_inv : ZLoopInv calleeBase sp dst n written (rem' + 1) s1 :=
      ⟨by rw [hs1_eq, advancePC_status]; exact hs.running,
       by rw [hs1_eq, advancePC_mem]; exact hs.loaded,
       by rw [hs1_eq, advancePC_sp]; exact hs.sp_eq,
       by rw [hs1_eq, advancePC_readReg64]; exact hs.x0,
       by rw [hs1_eq, advancePC_readReg64]; exact hs.x1,
       fun p hp => by rw [hs1_eq, advancePC_mem]; exact hs.writePerm p hp⟩
    obtain ⟨f, hrest, hf_run⟩ :=
      zTailLoop calleeBase sp dst n hfit hlt64 prog mk hfetch heval hmk (rem' + 1) written s1 hsum hs1_pc (by omega) hs1_inv
    have hwalk : DWalk prog mk 0 s f (mk z6 s :: zTailEvents calleeBase sp dst written (rem' + 1)) :=
      dwalk_flat_step hs.running hf6 (by simp [isReturn]) (by simp [isCall]) hrest
    rw [hev6] at hwalk
    exact ⟨f, by simpa [zCbzEvents, zTailEvents] using hwalk, hf_run⟩

private theorem zWideLoop (calleeBase sp : BitVec 64) (dst n : Nat) (hfit : Fits dst n) (hlt64 : n < 2 ^ 64)
    (prog : Arm64.Program) (mk : Arm64.Instr → Arm64.State → Event)
    (hfetch : ∀ m pc, prog.fetchMem m pc = (Arm64.Program.ofWords calleeBase zWords.toList).fetchMem m pc)
    (heval : ∀ i s, prog.evalInst i s = (Arm64.Program.ofWords calleeBase zWords.toList).evalInst i s)
    (hmk : ∀ i s, ¬(∃ off, i = .bl off) → ¬(∃ r, i = .blr r) →
      mk i s = ⟨s.pc, s.sp, dataAccesses i s, none⟩) :
    ∀ q r written s, written + (16 * q + r) = n → r < 16 → 0 < q → s.pc = calleeBase + 0x08#64 →
      ZLoopInv calleeBase sp dst n written (16 * q + r) s →
      ∃ f, DWalk prog mk 0 s f (zWideEvents calleeBase sp dst written q r) ∧ f.status = .Running := by
  intro q
  induction q with
  | zero => intro _ _ _ _ _ hq _; omega
  | succ q ih =>
    intro r written s hsum hr16 _ hpc hs
    have hf2 : prog.fetchMem s.mem s.pc = some z2 := by
      rw [hpc]
      simpa [zdec2, show 4 * 2 = 0x08 from rfl] using z_fetch calleeBase prog hfetch s.mem hs.loaded ⟨2, by decide⟩
    have hw1 : s.mem.canWrite (s.readReg64 (.gpr 0#5)) 8 = true := by
      rw [hs.x0]
      apply canWrite8_of_canWrite1
      intro j hj
      have hf : dst + written + j < 2 ^ 64 := by unfold Fits at hfit; omega
      rw [addr_add_nat (dst + written) j hf]
      apply hs.writePerm
      unfold Within; simp [addr, BitVec.toNat_ofNat]; omega
    have hw2 : s.mem.canWrite (s.readReg64 (.gpr 0#5) + 8#64) 8 = true := by
      have hf8 : dst + written + 8 ≤ 2 ^ 64 := by unfold Fits at hfit; omega
      rw [hs.x0, addr_add_8 dst written hf8]
      apply canWrite8_of_canWrite1
      intro j hj
      have hf : dst + (written + 8) + j < 2 ^ 64 := by unfold Fits at hfit; omega
      rw [addr_add_nat (dst + (written + 8)) j hf]
      apply hs.writePerm
      unfold Within; simp [addr, BitVec.toNat_ofNat]; omega
    let s1 := prog.evalInst z2 s
    have hs1_eq : s1 = ((s.setMem ((s.mem.write64 (s.readReg64 (.gpr 0#5)) 0#64).write64
        (s.readReg64 (.gpr 0#5) + 8#64) 0#64)).writeReg64
        (.gpr 0#5) (s.readReg64 (.gpr 0#5) + 16#64)).advancePC := by
      dsimp only [s1]; rw [heval]; exact evalInst_stp_post16 _ s hw1 hw2
    have hs1_run : s1.status = .Running := by rw [hs1_eq, advancePC_status, writeReg64_status, setMem_status]; exact hs.running
    have hs1_sp : s1.sp = sp := by rw [hs1_eq, advancePC_sp, writeReg64_sp, setMem_sp]; exact hs.sp_eq
    have hs1_pc : s1.pc = calleeBase + 0x0c#64 := by rw [hs1_eq]; change s.pc + 4#64 = _; rw [hpc]; bv_omega
    have hs1_load : (Arm64.Program.ofWords calleeBase zWords.toList).CodeLoaded s1.mem := by
      rw [hs1_eq, advancePC_mem, writeReg64_mem]; dsimp only [Arm64.State.setMem]; rw [hs.x0]
      have hfitA : Fits (dst + written) 8 := by unfold Fits at hfit ⊢; omega
      have hfitB : Fits (dst + written + 8) 8 := by unfold Fits at hfit ⊢; omega
      have hcanA : ∀ p, Within (dst + written) 8 p → s.mem.canWrite p 1 = true :=
        fun p hp => hs.writePerm p (by unfold Within at hp ⊢; omega)
      have h1L := codeLoaded_write64_within (v := 0#64) hs.loaded hfitA hcanA
      have hf8 : dst + written + 8 ≤ 2 ^ 64 := by unfold Fits at hfit; omega
      rw [addr_add_8 dst written hf8]
      have hcanB : ∀ p, Within (dst + (written + 8)) 8 p → (s.mem.write64 (addr (dst + written)) 0#64).canWrite p 1 = true :=
        fun p hp => by rw [canWrite_write64]; exact hs.writePerm p (by unfold Within at hp ⊢; omega)
      exact codeLoaded_write64_within (v := 0#64) h1L hfitB hcanB
    have hs1_wp : ∀ p, Within dst n p → s1.mem.canWrite p 1 = true := by
      intro p hp
      rw [hs1_eq, advancePC_mem, writeReg64_mem]; dsimp only [Arm64.State.setMem]
      rw [canWrite_write64, canWrite_write64]; exact hs.writePerm p hp
    have hf3 : prog.fetchMem s1.mem s1.pc = some z3 := by
      rw [hs1_pc]
      simpa [zdec3, show 4 * 3 = 0x0c from rfl] using z_fetch calleeBase prog hfetch s1.mem hs1_load ⟨3, by decide⟩
    let s2 := prog.evalInst z3 s1
    have hs1_x1 : s1.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (16 * (q + 1) + r) := by
      rw [hs1_eq, advancePC_readReg64, writeReg64_readReg64_diff _ 0#5 1#5 _ (by decide), setMem_readReg64]
      exact hs.x1
    have hs2_eq : s2 = (s1.writeReg64 (.gpr 1#5) (s1.readReg64 (.gpr 1#5) - 16#64)).advancePC := by
      dsimp only [s2]; rw [heval]; exact evalInst_sub16 _ s1
    have hs2_run : s2.status = .Running := by rw [hs2_eq, advancePC_status, writeReg64_status]; exact hs1_run
    have hs2_sp : s2.sp = sp := by rw [hs2_eq, advancePC_sp, writeReg64_sp]; exact hs1_sp
    have hs2_pc : s2.pc = calleeBase + 0x10#64 := by rw [hs2_eq]; change s1.pc + 4#64 = _; rw [hs1_pc]; bv_omega
    have hs2_mem : s2.mem = s1.mem := by rw [hs2_eq, advancePC_mem, writeReg64_mem]
    have hs2_load : (Arm64.Program.ofWords calleeBase zWords.toList).CodeLoaded s2.mem := by rw [hs2_mem]; exact hs1_load
    have hs2_x1 : s2.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (16 * q + r) := by
      rw [hs2_eq, advancePC_readReg64, writeReg64_readReg64_same _ 1#5 (by decide), hs1_x1]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_sub, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 16 * (q + 1) + r < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 16 * q + r < 2 ^ 64)]
      omega
    have hf4 : prog.fetchMem s2.mem s2.pc = some z4 := by
      rw [hs2_pc]
      simpa [zdec4, show 4 * 4 = 0x10 from rfl] using z_fetch calleeBase prog hfetch s2.mem hs2_load ⟨4, by decide⟩
    let s3 := prog.evalInst z4 s2
    have hs3_eq : s3 = (s2.setPState (AddWithCarry64 (s2.readReg64 (.gpr 1#5)) (~~~16#64) true).2).advancePC := by
      dsimp only [s3]; rw [heval]; exact evalInst_cmp16 _ s2
    have hs3_run : s3.status = .Running := by rw [hs3_eq, advancePC_status, setPState_status]; exact hs2_run
    have hs3_sp : s3.sp = sp := by rw [hs3_eq, advancePC_sp, setPState_sp]; exact hs2_sp
    have hs3_pc : s3.pc = calleeBase + 0x14#64 := by rw [hs3_eq]; change s2.pc + 4#64 = _; rw [hs2_pc]; bv_omega
    have hs3_mem : s3.mem = s1.mem := by rw [hs3_eq, advancePC_mem, setPState_mem, hs2_mem]
    have hs3_load : (Arm64.Program.ofWords calleeBase zWords.toList).CodeLoaded s3.mem := by rw [hs3_mem]; exact hs1_load
    have hs3_c : s3.pstate.c = decide (16 ≤ 16 * q + r) := by
      rw [hs3_eq]; dsimp only [Arm64.State.advancePC, Arm64.State.setPState]
      rw [adc_sub_carry, hs2_x1]
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * q + r < 2 ^ 64)]
    have hf5 : prog.fetchMem s3.mem s3.pc = some z5 := by
      rw [hs3_pc]
      simpa [zdec5, show 4 * 5 = 0x14 from rfl] using z_fetch calleeBase prog hfetch s3.mem hs3_load ⟨5, by decide⟩
    let s4 := prog.evalInst z5 s3
    have hs4_def : s4 = prog.evalInst z5 s3 := rfl
    have hev2 : mk z2 s = ⟨calleeBase + 0x08#64, sp, [⟨true, addr (dst + written), 8⟩, ⟨true, addr (dst + written) + 8#64, 8⟩], none⟩ := by
      rw [hmk _ _ (by intro ⟨_, h⟩; cases h) (by intro ⟨_, h⟩; cases h)]
      rw [hpc, hs.sp_eq, dataAccesses_z2, hs.x0]
    have hev3 : mk z3 s1 = ⟨calleeBase + 0x0c#64, sp, [], none⟩ := by
      rw [hmk _ _ (by intro ⟨_, h⟩; cases h) (by intro ⟨_, h⟩; cases h)]
      rw [hs1_pc, hs1_sp]; rfl
    have hev4 : mk z4 s2 = ⟨calleeBase + 0x10#64, sp, [], none⟩ := by
      rw [hmk _ _ (by intro ⟨_, h⟩; cases h) (by intro ⟨_, h⟩; cases h)]
      rw [hs2_pc, hs2_sp]; rfl
    have hev5 : mk z5 s3 = ⟨calleeBase + 0x14#64, sp, [], none⟩ := by
      rw [hmk _ _ (by intro ⟨_, h⟩; cases h) (by intro ⟨_, h⟩; cases h)]
      rw [hs3_pc, hs3_sp]; rfl
    have hfit16 : dst + written + 16 ≤ 2 ^ 64 := by unfold Fits at hfit; omega
    have hs4_x0 : s4.readReg64 (.gpr 0#5) = addr (dst + (written + 16)) := by
      rw [hs4_def, heval, bCond_readReg64, hs3_eq, advancePC_readReg64, setPState_readReg64,
        hs2_eq, advancePC_readReg64, writeReg64_readReg64_diff _ 1#5 0#5 _ (by decide),
        hs1_eq, advancePC_readReg64, writeReg64_readReg64_same _ 0#5 (by decide), hs.x0]
      exact addr_add_16 dst written hfit16
    have hs4_x1 : s4.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (16 * q + r) := by
      rw [hs4_def, heval, bCond_readReg64, hs3_eq, advancePC_readReg64, setPState_readReg64, hs2_x1]
    have hs4_run : s4.status = .Running := by rw [hs4_def, heval, bCond_status]; exact hs3_run
    have hs4_sp : s4.sp = sp := by rw [hs4_def, heval, bCond_sp]; exact hs3_sp
    have hs4_mem : s4.mem = s1.mem := by rw [hs4_def, heval, bCond_mem, hs3_mem]
    have hs4_load : (Arm64.Program.ofWords calleeBase zWords.toList).CodeLoaded s4.mem := by
      rw [hs4_mem]; exact hs1_load
    have hs4_wp : ∀ p, Within dst n p → s4.mem.canWrite p 1 = true := by
      rw [hs4_mem]; exact hs1_wp
    have hs4_inv : ZLoopInv calleeBase sp dst n (written + 16) (16 * q + r) s4 :=
      ⟨hs4_run, hs4_load, hs4_sp, hs4_x0, hs4_x1, hs4_wp⟩
    cases q with
    | zero =>
      have hs4_pc : s4.pc = calleeBase + 0x18#64 := by
        rw [hs4_def, heval, evalInst_bCond_cs, hs3_c, decide_eq_false (by omega)]
        change s3.advancePC.pc = _; dsimp only [Arm64.State.advancePC]; change s3.pc + 4#64 = _; rw [hs3_pc]; bv_omega
      obtain ⟨f, hrest, hf_run⟩ :=
        zCbzStep calleeBase sp dst n hfit hlt64 prog mk hfetch heval hmk (written + 16) r s4 (by omega) hs4_pc
          (by simpa using hs4_inv)
      have hwalk : DWalk prog mk 0 s f ([mk z2 s, mk z3 s1, mk z4 s2, mk z5 s3] ++ zCbzEvents calleeBase sp dst (written + 16) r) :=
        dwalk_flat_step hs.running hf2 (by simp [isReturn]) (by simp [isCall])
          (dwalk_flat_step hs1_run hf3 (by simp [isReturn]) (by simp [isCall])
            (dwalk_flat_step hs2_run hf4 (by simp [isReturn]) (by simp [isCall])
              (dwalk_flat_step hs3_run hf5 (by simp [isReturn]) (by simp [isCall]) hrest)))
      rw [hev2, hev3, hev4, hev5] at hwalk
      exact ⟨f, by simpa [zWideEvents] using hwalk, hf_run⟩
    | succ q' =>
      have hs4_pc : s4.pc = calleeBase + 0x08#64 := by
        rw [hs4_def, heval, evalInst_bCond_cs, hs3_c, decide_eq_true (by omega)]
        change s3.pc + 0xfffffffffffffff4#64 = _; rw [hs3_pc]; bv_omega
      obtain ⟨f, hrest, hf_run⟩ :=
        ih r (written + 16) s4 (by omega) hr16 (by omega) hs4_pc hs4_inv
      have hwalk : DWalk prog mk 0 s f ([mk z2 s, mk z3 s1, mk z4 s2, mk z5 s3] ++ zWideEvents calleeBase sp dst (written + 16) (q' + 1) r) :=
        dwalk_flat_step hs.running hf2 (by simp [isReturn]) (by simp [isCall])
          (dwalk_flat_step hs1_run hf3 (by simp [isReturn]) (by simp [isCall])
            (dwalk_flat_step hs2_run hf4 (by simp [isReturn]) (by simp [isCall])
              (dwalk_flat_step hs3_run hf5 (by simp [isReturn]) (by simp [isCall]) hrest)))
      rw [hev2, hev3, hev4, hev5] at hwalk
      exact ⟨f, by simpa [zWideEvents] using hwalk, hf_run⟩

private theorem zWalk (calleeBase sp : BitVec 64) (dst n : Nat) (hfit : Fits dst n) (hlt64 : n < 2 ^ 64)
    (prog : Arm64.Program) (mk : Arm64.Instr → Arm64.State → Event)
    (hfetch : ∀ m pc, prog.fetchMem m pc = (Arm64.Program.ofWords calleeBase zWords.toList).fetchMem m pc)
    (heval : ∀ i s, prog.evalInst i s = (Arm64.Program.ofWords calleeBase zWords.toList).evalInst i s)
    (hmk : ∀ i s, ¬(∃ off, i = .bl off) → ¬(∃ r, i = .blr r) →
      mk i s = ⟨s.pc, s.sp, dataAccesses i s, none⟩)
    (s : Arm64.State) (hpc : s.pc = calleeBase)
    (hs : ZLoopInv calleeBase sp dst n 0 n s) :
    ∃ f, DWalk prog mk 0 s f (zeroExpectedEvents calleeBase sp dst n) := by
  have hf0 : prog.fetchMem s.mem s.pc = some z0 := by
    rw [hpc]
    simpa [zdec0] using z_fetch calleeBase prog hfetch s.mem hs.loaded ⟨0, by decide⟩
  let s1 := prog.evalInst z0 s
  have hs1_eq : s1 = (s.setPState (AddWithCarry64 (s.readReg64 (.gpr 1#5)) (~~~16#64) true).2).advancePC := by
    dsimp only [s1]; rw [heval]; exact evalInst_cmp16 _ s
  have hs1_run : s1.status = .Running := by rw [hs1_eq, advancePC_status, setPState_status]; exact hs.running
  have hs1_sp : s1.sp = sp := by rw [hs1_eq, advancePC_sp, setPState_sp]; exact hs.sp_eq
  have hs1_pc : s1.pc = calleeBase + 0x04#64 := by rw [hs1_eq]; change s.pc + 4#64 = _; rw [hpc]
  have hs1_load : (Arm64.Program.ofWords calleeBase zWords.toList).CodeLoaded s1.mem := by
    rw [hs1_eq, advancePC_mem, setPState_mem]; exact hs.loaded
  have hs1_c : s1.pstate.c = decide (16 ≤ n) := by
    rw [hs1_eq]; dsimp only [Arm64.State.advancePC, Arm64.State.setPState]
    rw [adc_sub_carry, hs.x1]
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  have hf1 : prog.fetchMem s1.mem s1.pc = some z1 := by
    rw [hs1_pc]
    simpa [zdec1, show 4 * 1 = 0x04 from rfl] using z_fetch calleeBase prog hfetch s1.mem hs1_load ⟨1, by decide⟩
  let s2 := prog.evalInst z1 s1
  have hs2_def : s2 = prog.evalInst z1 s1 := rfl
  have hev0 : mk z0 s = ⟨calleeBase, sp, [], none⟩ := by
    rw [hmk _ _ (by intro ⟨_, h⟩; cases h) (by intro ⟨_, h⟩; cases h)]
    rw [hpc, hs.sp_eq]; rfl
  have hev1 : mk z1 s1 = ⟨calleeBase + 0x04#64, sp, [], none⟩ := by
    rw [hmk _ _ (by intro ⟨_, h⟩; cases h) (by intro ⟨_, h⟩; cases h)]
    rw [hs1_pc, hs1_sp]; rfl
  have hs2_inv : ZLoopInv calleeBase sp dst n 0 n s2 :=
    ⟨by rw [hs2_def, heval, bCond_status]; exact hs1_run,
     by rw [hs2_def, heval, bCond_mem, hs1_eq, advancePC_mem, setPState_mem]; exact hs.loaded,
     by rw [hs2_def, heval, bCond_sp]; exact hs1_sp,
     by rw [hs2_def, heval, bCond_readReg64, hs1_eq, advancePC_readReg64, setPState_readReg64]; exact hs.x0,
     by rw [hs2_def, heval, bCond_readReg64, hs1_eq, advancePC_readReg64, setPState_readReg64]; exact hs.x1,
     fun p hp => by rw [hs2_def, heval, bCond_mem, hs1_eq, advancePC_mem, setPState_mem]; exact hs.writePerm p hp⟩
  by_cases hlt16 : n < 16
  · have hs2_pc : s2.pc = calleeBase + 0x18#64 := by
      rw [hs2_def, heval, evalInst_bCond_cc, hs1_c, decide_eq_false (by omega)]
      change s1.pc + 20#64 = _; rw [hs1_pc]; bv_omega
    obtain ⟨f, hrest, _⟩ :=
      zCbzStep calleeBase sp dst n hfit hlt64 prog mk hfetch heval hmk 0 n s2 (by omega) hs2_pc hs2_inv
    have hwalk : DWalk prog mk 0 s f ([mk z0 s, mk z1 s1] ++ zCbzEvents calleeBase sp dst 0 n) :=
      dwalk_flat_step hs.running hf0 (by simp [isReturn]) (by simp [isCall])
        (dwalk_flat_step hs1_run hf1 (by simp [isReturn]) (by simp [isCall]) hrest)
    rw [hev0, hev1] at hwalk
    exact ⟨f, by simpa [zeroExpectedEvents, hlt16] using hwalk⟩
  · have hs2_pc : s2.pc = calleeBase + 0x08#64 := by
      rw [hs2_def, heval, evalInst_bCond_cc, hs1_c, decide_eq_true (by omega)]
      change s1.advancePC.pc = _; dsimp only [Arm64.State.advancePC]; change s1.pc + 4#64 = _; rw [hs1_pc]; bv_omega
    have hdiv : 16 * (n / 16) + n % 16 = n := Nat.div_add_mod n 16
    have hs2_inv' : ZLoopInv calleeBase sp dst n 0 (16 * (n / 16) + n % 16) s2 := by
      simpa [hdiv] using hs2_inv
    obtain ⟨f, hrest, _⟩ :=
      zWideLoop calleeBase sp dst n hfit hlt64 prog mk hfetch heval hmk (n / 16) (n % 16) 0 s2
        (by omega) (Nat.mod_lt _ (by decide)) (Nat.div_pos (by omega) (by decide)) hs2_pc hs2_inv'
    have hwalk : DWalk prog mk 0 s f ([mk z0 s, mk z1 s1] ++ zWideEvents calleeBase sp dst 0 (n / 16) (n % 16)) :=
      dwalk_flat_step hs.running hf0 (by simp [isReturn]) (by simp [isCall])
        (dwalk_flat_step hs1_run hf1 (by simp [isReturn]) (by simp [isCall]) hrest)
    rw [hev0, hev1] at hwalk
    exact ⟨f, by simpa [zeroExpectedEvents, hlt16] using hwalk⟩

/-! ## Prefix Execution & Callee Composition (`eval_fn`) -/

private def prefixEvents (base sp : BitVec 64) (list : Nat) : List Event :=
  [⟨base, sp, [], none⟩,
   ⟨base + 4#64, sp, [⟨true, addr list + 8#64, 8⟩], none⟩,
   ⟨base + 8#64, sp, [⟨true, addr list + 16#64, 8⟩], none⟩,
   ⟨base + 12#64, sp, [], none⟩,
   ⟨base + 16#64, sp, [], none⟩,
   ⟨base + 20#64, sp, [], none⟩]

private theorem prefixEvents_length (base sp : BitVec 64) (list : Nat) :
    (prefixEvents base sp list).length = 6 := rfl

private theorem prefixEvents_flatMap_accesses (b1 b2 sp : BitVec 64) (list : Nat) :
    (prefixEvents b1 sp list).flatMap Event.accesses =
      (prefixEvents b2 sp list).flatMap Event.accesses := rfl

private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ (f : Arm64.State) (calleeBase : BitVec 64),
      DWalk e.prog e.mkEvent 0 e.state f
        (prefixEvents e.base e.state.sp a.list ++
          zeroExpectedEvents calleeBase e.state.sp (a.list + 24) (8 * a.n)) ∧
      ZeroDeltas.spec.Guarantees .arm64 stepBound (stack e) m a
        (project e f (prefixEvents e.base e.state.sp a.list ++
          zeroExpectedEvents calleeBase e.state.sp (a.list + 24) (8 * a.n))) ∧
      Returned e f := by
  rcases hfix with ⟨hText, hEntOff, hMkEv, calleeBase, hProg, hReach, _hName, hCalleeLoad, _hCalleeDisj⟩
  have hfitList : Fits a.list (24 + 8 * a.n) := hent.2.2
  have hlt24 : a.list + 24 < 2 ^ 64 := hent.2.1
  have hx0_0 : e.state.readReg64 (.gpr 0#5) = addr a.list := by
    simpa [argsList, ZeroDeltas.argsList, argReg] using hadm.argRegs 0 (by simp [argsList, ZeroDeltas.argsList])
  have hx1_0 : e.state.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.n := by
    simpa [argsList, ZeroDeltas.argsList, argReg] using hadm.argRegs 1 (by simp [argsList, ZeroDeltas.argsList])
  have hpc0 : e.state.pc = e.base := by
    rw [hadm.pc, hEntOff, BitVec.add_zero]
  let linkedArr : Array (BitVec 32) :=
    #[words0[0], words0[1], words0[2], words0[3], words0[4], bWord (callImm (e.base + 20#64) calleeBase)]
  have hprog_arr : e.prog = Arm64.Program.ofWords e.base linkedArr.toList := hProg
  have hload_arr : (Arm64.Program.ofWords e.base linkedArr.toList).CodeLoaded e.state.mem :=
    hprog_arr ▸ hadm.loaded
  have hfetch0 : e.prog.fetchMem e.state.mem e.state.pc = some i0 := by
    rw [hprog_arr, hpc0]
    have h := fetch_word_at e.base linkedArr e.state.mem hload_arr ⟨0, by simp [linkedArr]⟩
    simpa [linkedArr, dec0] using h
  -- Step 0: mov x2, #24
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = e.prog.evalInst i0 e.state := ⟨_, rfl⟩
  have hs1_eq : s1 = (e.state.writeReg64 (.gpr 2#5) 24#64).advancePC := by
    rw [hs1_def]; exact evalInst_movz e.prog e.state
  have hs1_run : s1.status = .Running := by rw [hs1_eq, advancePC_status, writeReg64_status]; exact hadm.running
  have hs1_sp : s1.sp = e.state.sp := by rw [hs1_eq, advancePC_sp, writeReg64_sp]
  have hs1_pc : s1.pc = e.base + 4#64 := by rw [hs1_eq]; change e.state.pc + 4#64 = _; rw [hpc0]
  have hs1_mem : s1.mem = e.state.mem := by rw [hs1_eq, advancePC_mem, writeReg64_mem]
  have hs1_x0 : s1.readReg64 (.gpr 0#5) = addr a.list := by
    rw [hs1_eq, advancePC_readReg64, writeReg64_readReg64_diff _ 2#5 0#5 _ (by decide), hx0_0]
  have hs1_x1 : s1.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.n := by
    rw [hs1_eq, advancePC_readReg64, writeReg64_readReg64_diff _ 2#5 1#5 _ (by decide), hx1_0]
  have hs1_x2 : s1.readReg64 (.gpr 2#5) = 24#64 := by
    rw [hs1_eq, advancePC_readReg64, writeReg64_readReg64_same _ 2#5 (by decide)]
  have hs1_load : (Arm64.Program.ofWords e.base linkedArr.toList).CodeLoaded s1.mem := by
    rw [hs1_mem]; exact hload_arr
  have hfetch1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [hprog_arr, hs1_pc]
    have h := fetch_word_at e.base linkedArr s1.mem hs1_load ⟨1, by simp [linkedArr]⟩
    simpa [linkedArr, dec1] using h
  -- Step 1: str x2, [x0, #8]
  have hW8 : s1.mem.canWrite (s1.readReg64 (.gpr 0#5) + 8#64) 8 = true := by
    rw [hs1_mem, hs1_x0]
    have ha8 : addr a.list + 8#64 = addr (a.list + 8) := by
      simpa using addr_add_8 a.list 0 (by unfold Fits at hfitList; omega)
    rw [ha8]
    apply canWrite8_of_canWrite1
    intro j hj
    have hfitj : a.list + 8 + j < 2 ^ 64 := by unfold Fits at hfitList; omega
    rw [addr_add_nat (a.list + 8) j hfitj]
    refine (hadm.writePerm _ ?_).2
    change Within (a.list + 8) (16 + 8 * a.n) _; unfold Within
    simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfitj]; omega
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  have hs2_eq : s2 = (s1.setMem (s1.mem.write64 (s1.readReg64 (.gpr 0#5) + 8#64)
      (s1.readReg64 (.gpr 2#5)))).advancePC := by
    rw [hs2_def]; exact evalInst_str64 e.prog (.gpr 2#5) 8#64 s1 hW8
  have hs2_run : s2.status = .Running := by rw [hs2_eq, advancePC_status, setMem_status]; exact hs1_run
  have hs2_sp : s2.sp = e.state.sp := by rw [hs2_eq, advancePC_sp, setMem_sp]; exact hs1_sp
  have hs2_pc : s2.pc = e.base + 8#64 := by rw [hs2_eq]; change s1.pc + 4#64 = _; rw [hs1_pc]; bv_omega
  have hs2_mem : s2.mem = e.state.mem.write64 (addr (a.list + 8)) 24#64 := by
    rw [hs2_eq, advancePC_mem]; dsimp only [Arm64.State.setMem]
    rw [hs1_mem, hs1_x0, hs1_x2]
    have ha8 : addr a.list + 8#64 = addr (a.list + 8) := by
      simpa using addr_add_8 a.list 0 (by unfold Fits at hfitList; omega)
    rw [ha8]
  have hs2_load_caller : (Arm64.Program.ofWords e.base linkedArr.toList).CodeLoaded s2.mem := by
    rw [hs2_mem]
    refine codeLoaded_write64_within hload_arr (by unfold Fits at hfitList ⊢; omega) fun p hp => ?_
    refine (hadm.writePerm p ?_).2
    change Within (a.list + 8) (16 + 8 * a.n) p; unfold Within at hp ⊢; omega
  have hs2_load_callee : (Arm64.Program.ofWords calleeBase zWords.toList).CodeLoaded s2.mem := by
    rw [hs2_mem]
    refine codeLoaded_write64_within hCalleeLoad (by unfold Fits at hfitList ⊢; omega) fun p hp => ?_
    refine (hadm.writePerm p ?_).2
    change Within (a.list + 8) (16 + 8 * a.n) p; unfold Within at hp ⊢; omega
  have hs2_x0 : s2.readReg64 (.gpr 0#5) = addr a.list := by
    rw [hs2_eq, advancePC_readReg64, setMem_readReg64, hs1_x0]
  have hs2_x1 : s2.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.n := by
    rw [hs2_eq, advancePC_readReg64, setMem_readReg64, hs1_x1]
  have hfetch2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    rw [hprog_arr, hs2_pc]
    have h := fetch_word_at e.base linkedArr s2.mem hs2_load_caller ⟨2, by simp [linkedArr]⟩
    simpa [linkedArr, dec2] using h
  -- Step 2: str x1, [x0, #16]
  have hW16 : s2.mem.canWrite (s2.readReg64 (.gpr 0#5) + 16#64) 8 = true := by
    rw [hs2_mem, hs2_x0]
    have ha16 : addr a.list + 16#64 = addr (a.list + 16) := by
      simpa using addr_add_16 a.list 0 (by unfold Fits at hfitList; omega)
    rw [ha16]
    apply canWrite8_of_canWrite1
    intro j hj
    have hfitj : a.list + 16 + j < 2 ^ 64 := by unfold Fits at hfitList; omega
    rw [addr_add_nat (a.list + 16) j hfitj, canWrite_write64]
    refine (hadm.writePerm _ ?_).2
    change Within (a.list + 8) (16 + 8 * a.n) _; unfold Within
    simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfitj]; omega
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
  have hs3_eq : s3 = (s2.setMem (s2.mem.write64 (s2.readReg64 (.gpr 0#5) + 16#64)
      (s2.readReg64 (.gpr 1#5)))).advancePC := by
    rw [hs3_def]; exact evalInst_str64 e.prog (.gpr 1#5) 16#64 s2 hW16
  have hs3_run : s3.status = .Running := by rw [hs3_eq, advancePC_status, setMem_status]; exact hs2_run
  have hs3_sp : s3.sp = e.state.sp := by rw [hs3_eq, advancePC_sp, setMem_sp]; exact hs2_sp
  have hs3_pc : s3.pc = e.base + 12#64 := by rw [hs3_eq]; change s2.pc + 4#64 = _; rw [hs2_pc]; bv_omega
  have hs3_mem : s3.mem = s2.mem.write64 (addr (a.list + 16)) (BitVec.ofNat 64 a.n) := by
    rw [hs3_eq, advancePC_mem]; dsimp only [Arm64.State.setMem]; rw [hs2_x0, hs2_x1]
    have ha16 : addr a.list + 16#64 = addr (a.list + 16) := by
      simpa using addr_add_16 a.list 0 (by unfold Fits at hfitList; omega)
    rw [ha16]
  have hs3_load_caller : (Arm64.Program.ofWords e.base linkedArr.toList).CodeLoaded s3.mem := by
    rw [hs3_mem]
    refine codeLoaded_write64_within hs2_load_caller (by unfold Fits at hfitList ⊢; omega) fun p hp => ?_
    rw [hs2_mem, canWrite_write64]
    refine (hadm.writePerm p ?_).2
    change Within (a.list + 8) (16 + 8 * a.n) p; unfold Within at hp ⊢; omega
  have hs3_load_callee : (Arm64.Program.ofWords calleeBase zWords.toList).CodeLoaded s3.mem := by
    rw [hs3_mem]
    refine codeLoaded_write64_within hs2_load_callee (by unfold Fits at hfitList ⊢; omega) fun p hp => ?_
    rw [hs2_mem, canWrite_write64]
    refine (hadm.writePerm p ?_).2
    change Within (a.list + 8) (16 + 8 * a.n) p; unfold Within at hp ⊢; omega
  have hs3_x0 : s3.readReg64 (.gpr 0#5) = addr a.list := by
    rw [hs3_eq, advancePC_readReg64, setMem_readReg64, hs2_x0]
  have hs3_x1 : s3.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.n := by
    rw [hs3_eq, advancePC_readReg64, setMem_readReg64, hs2_x1]
  have hfetch3 : e.prog.fetchMem s3.mem s3.pc = some i3 := by
    rw [hprog_arr, hs3_pc]
    have h := fetch_word_at e.base linkedArr s3.mem hs3_load_caller ⟨3, by simp [linkedArr]⟩
    simpa [linkedArr, dec3] using h
  -- Step 3: add x0, x0, #24
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = e.prog.evalInst i3 s3 := ⟨_, rfl⟩
  have hs4_eq : s4 = (s3.writeReg64 (.gpr 0#5) (s3.readReg64 (.gpr 0#5) + 24#64)).advancePC := by
    rw [hs4_def]; exact evalInst_add24 e.prog s3
  have hs4_run : s4.status = .Running := by rw [hs4_eq, advancePC_status, writeReg64_status]; exact hs3_run
  have hs4_sp : s4.sp = e.state.sp := by rw [hs4_eq, advancePC_sp, writeReg64_sp]; exact hs3_sp
  have hs4_pc : s4.pc = e.base + 16#64 := by rw [hs4_eq]; change s3.pc + 4#64 = _; rw [hs3_pc]; bv_omega
  have hs4_mem : s4.mem = s3.mem := by rw [hs4_eq, advancePC_mem, writeReg64_mem]
  have hs4_x0 : s4.readReg64 (.gpr 0#5) = addr (a.list + 24) := by
    rw [hs4_eq, advancePC_readReg64, writeReg64_readReg64_same _ 0#5 (by decide), hs3_x0]
    exact addr_add_nat a.list 24 hlt24
  have hs4_x1 : s4.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.n := by
    rw [hs4_eq, advancePC_readReg64, writeReg64_readReg64_diff _ 0#5 1#5 _ (by decide), hs3_x1]
  have hs4_load_caller : (Arm64.Program.ofWords e.base linkedArr.toList).CodeLoaded s4.mem := by
    rw [hs4_mem]; exact hs3_load_caller
  have hfetch4 : e.prog.fetchMem s4.mem s4.pc = some i4 := by
    rw [hprog_arr, hs4_pc]
    have h := fetch_word_at e.base linkedArr s4.mem hs4_load_caller ⟨4, by simp [linkedArr]⟩
    simpa [linkedArr, dec4] using h
  -- Step 4: lsl x1, x1, #3
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = e.prog.evalInst i4 s4 := ⟨_, rfl⟩
  have hs5_eq : s5 = (s4.writeReg64 (.gpr 1#5) ((s4.readReg64 (.gpr 1#5)) <<< 3)).advancePC := by
    rw [hs5_def]; exact evalInst_lsl3 e.prog s4
  have hs5_run : s5.status = .Running := by rw [hs5_eq, advancePC_status, writeReg64_status]; exact hs4_run
  have hs5_sp : s5.sp = e.state.sp := by rw [hs5_eq, advancePC_sp, writeReg64_sp]; exact hs4_sp
  have hs5_pc : s5.pc = e.base + 20#64 := by rw [hs5_eq]; change s4.pc + 4#64 = _; rw [hs4_pc]; bv_omega
  have hs5_mem : s5.mem = s3.mem := by rw [hs5_eq, advancePC_mem, writeReg64_mem, hs4_mem]
  have hs5_x0 : s5.readReg64 (.gpr 0#5) = addr (a.list + 24) := by
    rw [hs5_eq, advancePC_readReg64, writeReg64_readReg64_diff _ 1#5 0#5 _ (by decide), hs4_x0]
  have hs5_x1 : s5.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (8 * a.n) := by
    rw [hs5_eq, advancePC_readReg64, writeReg64_readReg64_same _ 1#5 (by decide), hs4_x1]
    apply BitVec.eq_of_toNat_eq
    have hn64 : a.n < 2 ^ 64 := by unfold Fits at hfitList; omega
    have h8n64 : 8 * a.n < 2 ^ 64 := by unfold Fits at hfitList; omega
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64,
      Nat.shiftLeft_eq, show (2 ^ 3 : Nat) = 8 from rfl, Nat.mul_comm a.n 8,
      Nat.mod_eq_of_lt h8n64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h8n64]
  have hs5_load_caller : (Arm64.Program.ofWords e.base linkedArr.toList).CodeLoaded s5.mem := by
    rw [hs5_mem]; exact hs3_load_caller
  let imm26 := callImm (e.base + 20#64) calleeBase
  let i5 : Arm64.Instr := .b ((imm26.signExtend 64) <<< 2)
  have hfetch5 : e.prog.fetchMem s5.mem s5.pc = some i5 := by
    rw [hprog_arr, hs5_pc]
    have h := fetch_word_at e.base linkedArr s5.mem hs5_load_caller ⟨5, by simp [linkedArr]⟩
    simpa [linkedArr, decode_bWord, i5, imm26] using h
  -- Step 5: b calleeBase
  obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = e.prog.evalInst i5 s5 := ⟨_, rfl⟩
  have hs6_eq : s6 = s5.setPC (s5.pc + ((imm26.signExtend 64) <<< 2)) := by
    rw [hs6_def]; exact evalInst_b e.prog _ s5
  have hs6_pc : s6.pc = calleeBase := by
    rw [hs6_eq]; dsimp only [Arm64.State.setPC]; rw [hs5_pc]
    have hr : ((imm26.signExtend 64) <<< 2) = calleeBase - (e.base + 20#64) := hReach
    rw [hr]; bv_omega
  have hs6_run : s6.status = .Running := by rw [hs6_eq, setPC_status]; exact hs5_run
  have hs6_sp : s6.sp = e.state.sp := by rw [hs6_eq, setPC_sp]; exact hs5_sp
  have hs6_mem : s6.mem = s3.mem := by rw [hs6_eq, setPC_mem, hs5_mem]
  have hs6_load_callee : (Arm64.Program.ofWords calleeBase zWords.toList).CodeLoaded s6.mem := by
    rw [hs6_mem]; exact hs3_load_callee
  have hs6_x0 : s6.readReg64 (.gpr 0#5) = addr (a.list + 24) := by
    rw [hs6_eq, setPC_readReg64, hs5_x0]
  have hs6_x1 : s6.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (8 * a.n) := by
    rw [hs6_eq, setPC_readReg64, hs5_x1]
  have hs6_other : ∀ r, r ≠ .gpr 0#5 → r ≠ .gpr 1#5 → r ≠ .gpr 2#5 → s6.readReg64 r = e.state.readReg64 r := by
    intro r hr0 hr1 hr2
    cases r with
    | gpr idx =>
      have h0i : idx ≠ 0#5 := fun h => hr0 (congrArg Reg.gpr h)
      have h1i : idx ≠ 1#5 := fun h => hr1 (congrArg Reg.gpr h)
      have h2i : idx ≠ 2#5 := fun h => hr2 (congrArg Reg.gpr h)
      rw [hs6_eq, setPC_readReg64, hs5_eq, advancePC_readReg64,
        writeReg64_readReg64_diff _ 1#5 idx _ h1i,
        hs4_eq, advancePC_readReg64, writeReg64_readReg64_diff _ 0#5 idx _ h0i,
        hs3_eq, advancePC_readReg64, setMem_readReg64,
        hs2_eq, advancePC_readReg64, setMem_readReg64,
        hs1_eq, advancePC_readReg64, writeReg64_readReg64_diff _ 2#5 idx _ h2i]
    | sp => exact hs6_sp
    | xzr => rfl
  -- Callee contract instantiation
  let cArgs : Lantern.Reference.Zero.Args := ⟨a.list + 24, 8 * a.n⟩
  let eC : Contract.Env :=
    { state := s6
      prog := Arm64.Program.ofWords calleeBase zWords.toList
      base := calleeBase
      textBytes := 4 * zWords.size
      calleeName := e.calleeName
      mkEvent := Lantern.ARM64.lantern_zero.mkEv
      stackBytes := 0
      entryOffset := 0 }
  have hcEnt : Lantern.Reference.Zero.spec.entry s6.mem.read8 cArgs :=
    zeroEntry_of_entry (m := m) hent
  have hs6_wp : ∀ p, Within (a.list + 24) (8 * a.n) p → s6.mem.canRead p 1 = true ∧ s6.mem.canWrite p 1 = true := by
    intro p hp
    have hw : spec.writable m a p := by
      change Within (a.list + 8) (16 + 8 * a.n) p; unfold Within at hp ⊢; omega
    have hperm := hadm.writePerm p hw
    rw [hs6_mem, hs3_mem, hs2_mem]
    refine ⟨?_, ?_⟩
    · have hpr := hperm.1
      simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
        Bool.and_eq_true, Bool.and_true, Bool.not_eq_true'] at hpr
      simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
        Bool.and_eq_true, Bool.and_true, Bool.not_eq_true', perm_write64]
      refine ⟨hpr.1, ?_⟩
      exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hpr.2)
    · rw [canWrite_write64, canWrite_write64]; exact hperm.2
  have hs6_load_placed : calleeBase.toNat + 4 * zWords.size ≤ 2 ^ 64 := by
    have hload_unfold := hs6_load_callee
    unfold Arm64.Program.CodeLoaded at hload_unfold
    have hcl : (Arm64.Program.ofWords calleeBase zWords.toList).code.length = 4 * zWords.size := by
      rw [ofWords_code_length, Array.length_toList]
    change (Arm64.Program.ofWords calleeBase zWords.toList).base.toNat + 4 * zWords.size ≤ 2 ^ 64
    rw [← hcl]; exact hload_unfold.2.1
  have hcAdm : Lantern.ARM64.lantern_zero.machine.admissible eC s6.mem.read8 cArgs := by
    refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_⟩
    refine
      { loaded := hs6_load_callee
        placed := hs6_load_placed
        running := hs6_run
        pc := by simpa [eC] using hs6_pc
        memory := fun _ => rfl
        argCount := by simp [Lantern.Reference.Zero.argsList]
        argRegs := fun i hi => by
          match i with
          | 0 => simpa [eC, cArgs, Lantern.Reference.Zero.argsList, argReg] using hs6_x0
          | 1 => simpa [eC, cArgs, Lantern.Reference.Zero.argsList, argReg] using hs6_x1
          | _ + 2 => change _ < 2 at hi; omega
        argFit := fun x hx => by
          simp only [cArgs, Lantern.Reference.Zero.argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> unfold Fits at hfitList <;> omega
        spAligned := by rw [hs6_sp]; exact hadm.spAligned
        stackBytes := rfl
        stackRoom := by change 0 ≤ eC.state.sp.toNat; omega
        stackApart := fun p hp => by
          change eC.state.sp.toNat - 0 ≤ p.toNat ∧ p.toNat < eC.state.sp.toNat at hp
          omega
        dataApart := fun p hp hc => by
          change Within calleeBase.toNat (4 * zWords.size) p at hc
          unfold Within at hc
          have hw1 := (hs6_wp p hp).2
          have hcl : (Arm64.Program.ofWords calleeBase zWords.toList).code.length = 4 * zWords.size := by
            rw [ofWords_code_length, Array.length_toList]
          have hbase_lt := hs6_load_placed
          let idx := p.toNat - calleeBase.toNat
          have hidx_lt : idx < (Arm64.Program.ofWords calleeBase zWords.toList).code.length := by
            rw [hcl]; omega
          have hp_eq : calleeBase + BitVec.ofNat 64 idx = p := by
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : calleeBase.toNat + idx < 2 ^ 64)]
            omega
          have hnw := codeLoaded_not_canWrite hs6_load_callee idx hidx_lt
          change s6.mem.canWrite ((Arm64.Program.ofWords calleeBase zWords.toList).base + BitVec.ofNat 64 idx) 1 = false at hnw
          have hbase_eq : (Arm64.Program.ofWords calleeBase zWords.toList).base = calleeBase := rfl
          rw [hbase_eq, hp_eq, hw1] at hnw
          exact Bool.false_ne_true hnw.symm
        stackPerm := fun p hp => by
          change eC.state.sp.toNat - 0 ≤ p.toNat ∧ p.toNat < eC.state.sp.toNat at hp
          omega
        readPerm := fun _ h => False.elim h
        writePerm := fun p hp => hs6_wp p hp }
  obtain ⟨⟨fc, runC, evsC, hwalkC, rfl⟩, hForallC⟩ :=
    Lantern.ARM64.lantern_zero.equal eC s6.mem.read8 cArgs hcEnt hcAdm
  obtain ⟨hGC, hRetC⟩ := hForallC fc (project eC fc evsC) ⟨evsC, hwalkC, rfl⟩
  -- Explicit walk on both `e.prog` and `eC.prog`
  have hfitC : Fits (a.list + 24) (8 * a.n) := by unfold Fits at hfitList ⊢; omega
  have hlt8n : 8 * a.n < 2 ^ 64 := by unfold Fits at hfitList; omega
  have hzInv : ZLoopInv calleeBase e.state.sp (a.list + 24) (8 * a.n) 0 (8 * a.n) s6 :=
    ⟨hs6_run, hs6_load_callee, hs6_sp, hs6_x0, hs6_x1, fun p hp => (hs6_wp p hp).2⟩
  obtain ⟨f', hwalkC_exp⟩ :=
    zWalk calleeBase e.state.sp (a.list + 24) (8 * a.n) hfitC hlt8n eC.prog Lantern.ARM64.lantern_zero.mkEv
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) s6 hs6_pc hzInv
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalkC hwalkC_exp
  obtain ⟨f'', hwalk_callee⟩ :=
    zWalk calleeBase e.state.sp (a.list + 24) (8 * a.n) hfitC hlt8n e.prog e.mkEvent
      (fun m pc => by rw [hprog_arr]; exact fetchMem_ofWords_eq e.base calleeBase linkedArr.toList zWords.toList m pc)
      (fun _ _ => by rw [hprog_arr]; rfl)
      (fun i s hnbl hnblr => by
        rw [hMkEv]; simp only [mkEvent]
        cases i with
        | bl off => exact absurd ⟨off, rfl⟩ hnbl
        | blr rn => exact absurd ⟨rn, rfl⟩ hnblr
        | _ => rfl)
      s6 hs6_pc hzInv
  have hf_eq : f'' = fc :=
    dwalk_same_fetch_final
      (fun m pc => by rw [hprog_arr]; exact fetchMem_ofWords_eq e.base calleeBase linkedArr.toList zWords.toList m pc)
      (fun _ _ => by rw [hprog_arr]; rfl) hwalk_callee hwalkC_exp
  have hwalk_callee_fc : DWalk e.prog e.mkEvent 0 s6 fc
      (zeroExpectedEvents calleeBase e.state.sp (a.list + 24) (8 * a.n)) := hf_eq ▸ hwalk_callee
  let preEvs := prefixEvents e.base e.state.sp a.list
  let postEvs := zeroExpectedEvents calleeBase e.state.sp (a.list + 24) (8 * a.n)
  have hev0 : e.mkEvent i0 e.state = ⟨e.base, e.state.sp, [], none⟩ := by
    rw [hMkEv]; simp [mkEvent, hpc0, dataAccesses]
  have hev1 : e.mkEvent i1 s1 = ⟨e.base + 4#64, e.state.sp, [⟨true, addr a.list + 8#64, 8⟩], none⟩ := by
    rw [hMkEv]; simp [mkEvent, hs1_pc, hs1_sp, hs1_x0, dataAccesses, evalAddrMode]
  have hev2 : e.mkEvent i2 s2 = ⟨e.base + 8#64, e.state.sp, [⟨true, addr a.list + 16#64, 8⟩], none⟩ := by
    rw [hMkEv]; simp [mkEvent, hs2_pc, hs2_sp, hs2_x0, dataAccesses, evalAddrMode]
  have hev3 : e.mkEvent i3 s3 = ⟨e.base + 12#64, e.state.sp, [], none⟩ := by
    rw [hMkEv]; simp [mkEvent, hs3_pc, hs3_sp, dataAccesses]
  have hev4 : e.mkEvent i4 s4 = ⟨e.base + 16#64, e.state.sp, [], none⟩ := by
    rw [hMkEv]; simp [mkEvent, hs4_pc, hs4_sp, dataAccesses]
  have hev5 : e.mkEvent i5 s5 = ⟨e.base + 20#64, e.state.sp, [], none⟩ := by
    rw [hMkEv]; simp [mkEvent, hs5_pc, hs5_sp, dataAccesses, i5]
  have hw5 : DWalk e.prog e.mkEvent 0 s5 fc (e.mkEvent i5 s5 :: postEvs) :=
    dwalk_flat_step hs5_run hfetch5 (by simp [isReturn]) (by simp [isCall])
      (by rw [← hs6_def]; exact hwalk_callee_fc)
  have hw4 : DWalk e.prog e.mkEvent 0 s4 fc (e.mkEvent i4 s4 :: e.mkEvent i5 s5 :: postEvs) :=
    dwalk_flat_step hs4_run hfetch4 (by simp [isReturn]) (by simp [isCall])
      (by rw [← hs5_def]; exact hw5)
  have hw3 : DWalk e.prog e.mkEvent 0 s3 fc (e.mkEvent i3 s3 :: e.mkEvent i4 s4 :: e.mkEvent i5 s5 :: postEvs) :=
    dwalk_flat_step hs3_run hfetch3 (by simp [isReturn]) (by simp [isCall])
      (by rw [← hs4_def]; exact hw4)
  have hw2 : DWalk e.prog e.mkEvent 0 s2 fc
      (e.mkEvent i2 s2 :: e.mkEvent i3 s3 :: e.mkEvent i4 s4 :: e.mkEvent i5 s5 :: postEvs) :=
    dwalk_flat_step hs2_run hfetch2 (by simp [isReturn]) (by simp [isCall])
      (by rw [← hs3_def]; exact hw3)
  have hw1 : DWalk e.prog e.mkEvent 0 s1 fc
      (e.mkEvent i1 s1 :: e.mkEvent i2 s2 :: e.mkEvent i3 s3 :: e.mkEvent i4 s4 :: e.mkEvent i5 s5 :: postEvs) :=
    dwalk_flat_step hs1_run hfetch1 (by simp [isReturn]) (by simp [isCall])
      (by rw [← hs2_def]; exact hw2)
  have hwalk_full : DWalk e.prog e.mkEvent 0 e.state fc (preEvs ++ postEvs) := by
    have hw := dwalk_flat_step hadm.running hfetch0 (by simp [isReturn]) (by simp [isCall])
      (by rw [← hs1_def]; exact hw1)
    rw [hev0, hev1, hev2, hev3, hev4, hev5] at hw
    exact hw
  -- Post-memory properties
  have hdisj816 : ∀ j < 8, ¬Within (a.list + 16) 8 (addr (a.list + 8 + j)) := by
    intro j hj hw; unfold Within at hw
    have hf : a.list + 8 + j < 2 ^ 64 := by unfold Fits at hfitList; omega
    simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf] at hw; omega
  have hs3_off : listOffset s3.mem.read8 a.list = 24 := by
    change readLE s3.mem.read8 (a.list + 8) 8 = 24
    have hpt : ∀ j < 8, s3.mem.read8 (addr (a.list + 8 + j)) =
        s2.mem.read8 (addr (a.list + 8 + j)) := fun j hj => by
      rw [hs3_mem]
      exact read8_write64_outside s2.mem (a.list + 16) (by unfold Fits at hfitList ⊢; omega)
        (BitVec.ofNat 64 a.n) _ (hdisj816 j hj)
    have hreq : readLE s3.mem.read8 (a.list + 8) 8 = readLE s2.mem.read8 (a.list + 8) 8 :=
      readLE_eq_of_pointwise s3.mem.read8 s2.mem.read8 (a.list + 8) 8 hpt
    rw [hreq, hs2_mem]
    change u64At (e.state.mem.write64 (addr (a.list + 8)) 24#64).read8 (a.list + 8) = 24
    rw [readLE_write64 e.state.mem (a.list + 8) 24#64 (by unfold Fits at hfitList ⊢; omega)]
    decide
  have hs3_cnt : listCount s3.mem.read8 a.list = a.n := by
    change u64At s3.mem.read8 (a.list + 16) = a.n
    rw [hs3_mem, readLE_write64 s2.mem (a.list + 16) (BitVec.ofNat 64 a.n) (by unfold Fits at hfitList ⊢; omega)]
    have hn64 : a.n < 2 ^ 64 := by unfold Fits at hfitList; omega
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  have hfc_hdr : ∀ i < 16, fc.mem.read8 (addr (a.list + 8 + i)) = s6.mem.read8 (addr (a.list + 8 + i)) := by
    intro i hi
    have hnw : ¬Lantern.Reference.Zero.writable s6.mem.read8 cArgs (addr (a.list + 8 + i)) := by
      change ¬Within (a.list + 24) (8 * a.n) (addr (a.list + 8 + i))
      unfold Within
      have hf : a.list + 8 + i < 2 ^ 64 := by unfold Fits at hfitList; omega
      simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf]; omega
    have hnst : ¬Contract.stack eC (addr (a.list + 8 + i)) := by
      intro hst; change eC.state.sp.toNat - 0 ≤ _ ∧ _ < eC.state.sp.toNat at hst; omega
    exact hGC.unchanged _ hnw (fun h => h) hnst
  have hfc_off : listOffset fc.mem.read8 a.list = 24 := by
    change readLE fc.mem.read8 (a.list + 8) 8 = 24
    rw [← hs3_off, ← hs6_mem]
    exact readLE_eq_of_pointwise fc.mem.read8 s6.mem.read8 (a.list + 8) 8 fun j hj => hfc_hdr j (by omega)
  have hfc_cnt : listCount fc.mem.read8 a.list = a.n := by
    change readLE fc.mem.read8 (a.list + 16) 8 = a.n
    rw [← hs3_cnt, ← hs6_mem]
    exact readLE_eq_of_pointwise fc.mem.read8 s6.mem.read8 (a.list + 16) 8 fun j hj => by
      rw [show a.list + 16 + j = a.list + 8 + (8 + j) by omega]
      exact hfc_hdr (8 + j) (by omega)
  have hfc_zero : Lantern.Reference.Zero.ZeroBytes fc.mem.read8 (a.list + 24) (8 * a.n) := hGC.result
  have hUnch : ∀ p, ¬spec.writable m a p → ¬stack e p → fc.mem.read8 p = m p := by
    intro p hnw _hnst
    have hnwC : ¬Lantern.Reference.Zero.writable s6.mem.read8 cArgs p := by
      intro hw; apply hnw
      change Within (a.list + 8) (16 + 8 * a.n) p
      unfold Lantern.Reference.Zero.writable at hw
      dsimp only [cArgs] at hw
      unfold Within at hw ⊢; omega
    have hnstC : ¬Contract.stack eC p := by
      intro hst; change eC.state.sp.toNat - 0 ≤ p.toNat ∧ p.toNat < eC.state.sp.toNat at hst; omega
    have h1 := hGC.unchanged p hnwC (fun h => h) hnstC
    dsimp only [project] at h1
    rw [h1, hs6_mem, hs3_mem, hs2_mem]
    have hnw16 : ¬Within (a.list + 16) 8 p := by
      intro hw; apply hnw; change Within (a.list + 8) (16 + 8 * a.n) p; unfold Within at hw ⊢; omega
    have hnw8 : ¬Within (a.list + 8) 8 p := by
      intro hw; apply hnw; change Within (a.list + 8) (16 + 8 * a.n) p; unfold Within at hw ⊢; omega
    rw [read8_write64_outside _ (a.list + 16) (by unfold Fits at hfitList ⊢; omega) _ p hnw16]
    rw [read8_write64_outside _ (a.list + 8) (by unfold Fits at hfitList ⊢; omega) _ p hnw8]
    exact hadm.memory p
  -- Returned
  have hret : Returned e fc := by
    rcases hRetC with ⟨hpcC, hspC, hpresC, hx18C⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hpcC]; change s6.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5)
      exact hs6_other (.gpr 30#5) (by decide) (by decide) (by decide)
    · rw [hspC, hs6_sp]
    · intro k hk1 hk2
      rw [hpresC k hk1 hk2]
      exact hs6_other (argReg k)
        (fun h => by have := congrArg (fun r => match r with | .gpr i => i.toNat | .xzr => 31 | .sp => 32) h; simp [argReg, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega)
        (fun h => by have := congrArg (fun r => match r with | .gpr i => i.toNat | .xzr => 31 | .sp => 32) h; simp [argReg, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega)
        (fun h => by have := congrArg (fun r => match r with | .gpr i => i.toNat | .xzr => 31 | .sp => 32) h; simp [argReg, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega)
    · rw [hx18C]
      exact hs6_other (argReg 18) (by decide) (by decide) (by decide)
  -- Trace effects
  have hpostProps := zeroExpectedEvents_props calleeBase e.state.sp (a.list + 24) (8 * a.n) hfitC
  have hreads_nil : (project e fc (preEvs ++ postEvs)).reads = [] := by
    change dataBytes e false (preEvs ++ postEvs) = []
    unfold dataBytes
    have hempty : (((preEvs ++ postEvs).flatMap Event.accesses).filter (fun a => a.write == false)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro da hda
      rw [List.mem_flatMap] at hda
      obtain ⟨ev, hev, hda_ev⟩ := hda
      simp only [List.mem_append] at hev
      rcases hev with hpre | hpost
      · simp only [preEvs, prefixEvents, List.mem_cons, List.not_mem_nil, or_false] at hpre
        rcases hpre with rfl | rfl | rfl | rfl | rfl | rfl
        · cases hda_ev
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hda_ev; subst hda_ev; simp
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hda_ev; subst hda_ev; simp
        · cases hda_ev
        · cases hda_ev
        · cases hda_ev
      · have hw := (hpostProps ev hpost).2.2 da hda_ev
        simp [hw.1]
    rw [hempty]; rfl
  have hwrites_ok : ∀ p ∈ (project e fc (preEvs ++ postEvs)).writes,
      spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    change p ∈ dataBytes e true (preEvs ++ postEvs) at hp
    unfold dataBytes at hp
    simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true'] at hp
    obtain ⟨⟨da, ⟨⟨ev, hev, hda_ev⟩, _⟩, hda_addr⟩, _⟩ := hp
    refine Or.inl ?_
    simp only [List.mem_append] at hev
    rcases hev with hpre | hpost
    · simp only [preEvs, prefixEvents, List.mem_cons, List.not_mem_nil, or_false] at hpre
      rcases hpre with rfl | rfl | rfl | rfl | rfl | rfl
      · cases hda_ev
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hda_ev; subst hda_ev
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hda_addr
        rcases hda_addr with ⟨k, hk, rfl⟩
        have ha8 : addr a.list + 8#64 = addr (a.list + 8) := by
          simpa using addr_add_8 a.list 0 (by unfold Fits at hfitList; omega)
        rw [ha8, addr_add_nat (a.list + 8) k (by unfold Fits at hfitList; omega)]
        change Within (a.list + 8) (16 + 8 * a.n) _; unfold Within
        simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitList; omega : a.list + 8 + k < 2 ^ 64)]
        omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hda_ev; subst hda_ev
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hda_addr
        rcases hda_addr with ⟨k, hk, rfl⟩
        have ha16 : addr a.list + 16#64 = addr (a.list + 16) := by
          simpa using addr_add_16 a.list 0 (by unfold Fits at hfitList; omega)
        rw [ha16, addr_add_nat (a.list + 16) k (by unfold Fits at hfitList; omega)]
        change Within (a.list + 8) (16 + 8 * a.n) _; unfold Within
        simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitList; omega : a.list + 16 + k < 2 ^ 64)]
        omega
      · cases hda_ev
      · cases hda_ev
      · cases hda_ev
    · have hw := ((hpostProps ev hpost).2.2 da hda_ev).2 p hda_addr
      change Within (a.list + 8) (16 + 8 * a.n) p; unfold Within at hw ⊢; omega
  have hcalls_nil : (project e fc (preEvs ++ postEvs)).calls = [] := by
    apply calls_eq_nil_of_all
    intro ev hev
    simp only [List.mem_append] at hev
    rcases hev with hpre | hpost
    · simp only [preEvs, prefixEvents, List.mem_cons, List.not_mem_nil, or_false] at hpre
      rcases hpre with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · exact (hpostProps ev hpost).2.1
  have hstack_zero : (project e fc (preEvs ++ postEvs)).stack = 0 := by
    apply stackUse_eq_zero_of_sp
    intro ev hev
    simp only [List.mem_append] at hev
    rcases hev with hpre | hpost
    · simp only [preEvs, prefixEvents, List.mem_cons, List.not_mem_nil, or_false] at hpre
      rcases hpre with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · exact (hpostProps ev hpost).1
  have hsteps_le : (project e fc (preEvs ++ postEvs)).steps ≤ stepBound m a := by
    change (preEvs ++ postEvs).length ≤ 32 * a.n + 10
    rw [List.length_append, prefixEvents_length]
    dsimp only [postEvs]
    have hlen := zeroExpectedEvents_length calleeBase e.state.sp (a.list + 24) (8 * a.n)
    omega
  refine ⟨fc, calleeBase, hwalk_full, ?_, hret⟩
  refine
    { result := ⟨hfc_off, hfc_cnt, hfc_zero⟩
      writes := hwrites_ok
      reads := fun p hp => by rw [hreads_nil] at hp; cases hp
      unchanged := fun p hnw _ hnst => hUnch p hnw hnst
      rollback := fun _ _ hst => by cases hst
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by rw [hcalls_nil] at hc; cases hc
      stack := by rw [hstack_zero]; exact Nat.zero_le _
      steps := hsteps_le
      effects := rfl }

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm⟩
  obtain ⟨f, calleeBase, hwalk, hguar, hret⟩ := eval_fn e m a hent hfix hadm
  refine ⟨⟨f, project e f (prefixEvents e.base e.state.sp a.list ++
      zeroExpectedEvents calleeBase e.state.sp (a.list + 24) (8 * a.n)),
    prefixEvents e.base e.state.sp a.list ++
      zeroExpectedEvents calleeBase e.state.sp (a.list + 24) (8 * a.n),
    hwalk, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hw', hproj⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hw'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1⟩ ⟨hfix2, hadm2⟩ hpub _hnonsec hex1 hex2
  change Contract.Env at e₁ e₂
  obtain ⟨f1', cb1, hw1, _⟩ := eval_fn e₁ m₁ a hent1 hfix1 hadm1
  obtain ⟨f2', cb2, hw2, _⟩ := eval_fn e₂ m₂ a hent2 hfix2 hadm2
  rcases hex1 with ⟨evs1, hwalk1, hp1⟩
  rcases hex2 with ⟨evs2, hwalk2, hp2⟩
  obtain ⟨_, rfl⟩ := DWalk.unique hw1 hwalk1
  obtain ⟨_, rfl⟩ := DWalk.unique hw2 hwalk2
  obtain ⟨hbase, htext, _, hstk, _, hsp, _⟩ := hpub
  have hfitC : Fits (a.list + 24) (8 * a.n) := by have := hent1.2.2; unfold Fits at this ⊢; omega
  have hevs_acc :
      (prefixEvents e₁.base e₁.state.sp a.list ++
          zeroExpectedEvents cb1 e₁.state.sp (a.list + 24) (8 * a.n)).flatMap Event.accesses =
        (prefixEvents e₂.base e₂.state.sp a.list ++
          zeroExpectedEvents cb2 e₂.state.sp (a.list + 24) (8 * a.n)).flatMap Event.accesses := by
    rw [List.flatMap_append, List.flatMap_append,
      prefixEvents_flatMap_accesses e₁.base e₂.base e₁.state.sp a.list, hsp,
      zeroExpectedEvents_flatMap_accesses cb1 cb2 e₂.state.sp (a.list + 24) (8 * a.n)]
  have hdb_eq : ∀ b,
      dataBytes e₁ b (prefixEvents e₁.base e₁.state.sp a.list ++
        zeroExpectedEvents cb1 e₁.state.sp (a.list + 24) (8 * a.n)) =
      dataBytes e₂ b (prefixEvents e₂.base e₂.state.sp a.list ++
        zeroExpectedEvents cb2 e₂.state.sp (a.list + 24) (8 * a.n)) := by
    intro b
    unfold dataBytes
    rw [hevs_acc]
    exact List.filter_congr fun p _ => by
      have hstk_eq : stack e₁ p ↔ stack e₂ p := by
        unfold stack; rw [hsp, hstk]
      have himg_eq : image e₁ p ↔ image e₂ p := by
        unfold image; rw [hbase, htext]
      have hdec_s : decide (stack e₁ p) = decide (stack e₂ p) := decide_eq_decide.mpr hstk_eq
      have hdec_i : decide (image e₁ p) = decide (image e₂ p) := decide_eq_decide.mpr himg_eq
      rw [hdec_s, hdec_i]
  have hc1 := zeroExpectedEvents_props cb1 e₁.state.sp (a.list + 24) (8 * a.n) hfitC
  have hc2 := zeroExpectedEvents_props cb2 e₂.state.sp (a.list + 24) (8 * a.n) hfitC
  have hcalls1 : calls e₁ (prefixEvents e₁.base e₁.state.sp a.list ++
      zeroExpectedEvents cb1 e₁.state.sp (a.list + 24) (8 * a.n)) = [] := by
    apply calls_eq_nil_of_all
    intro ev hev; simp only [List.mem_append] at hev
    rcases hev with h | h
    · simp only [prefixEvents, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · exact (hc1 ev h).2.1
  have hcalls2 : calls e₂ (prefixEvents e₂.base e₂.state.sp a.list ++
      zeroExpectedEvents cb2 e₂.state.sp (a.list + 24) (8 * a.n)) = [] := by
    apply calls_eq_nil_of_all
    intro ev hev; simp only [List.mem_append] at hev
    rcases hev with h | h
    · simp only [prefixEvents, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · exact (hc2 ev h).2.1
  rw [hp1, hp2]
  refine ⟨hdb_eq false, hdb_eq true, hcalls1.trans hcalls2.symm, rfl, ?_⟩
  change (prefixEvents e₁.base e₁.state.sp a.list ++
      zeroExpectedEvents cb1 e₁.state.sp (a.list + 24) (8 * a.n)).length =
    (prefixEvents e₂.base e₂.state.sp a.list ++
      zeroExpectedEvents cb2 e₂.state.sp (a.list + 24) (8 * a.n)).length
  rw [List.length_append, List.length_append, prefixEvents_length, prefixEvents_length,
    hsp, zeroExpectedEvents_length_eq]

section Witness

private def wBase : BitVec 64 := 0x1000#64
private def wCalleeBase : BitVec 64 := 0x2000#64
private def wSp : BitVec 64 := 0x400000#64
private def wArgs : Args := ⟨0x200000, 1⟩
private def wProg : Arm64.Program := Arm64.Program.ofWords wBase (linkedWords wBase wCalleeBase)
private def wCalleeProg : Arm64.Program := Arm64.Program.ofWords wCalleeBase zWords.toList

private def wMem : Arm64.Memory :=
  { cells := fun p =>
      if Within (wArgs.list + 8) (16 + 8 * wArgs.n) p then some (some Perm.rw, 0#8)
      else if Within wCalleeBase.toNat zBytes.size p then
        (mkCodeMem wCalleeBase wCalleeProg).cells p
      else (mkCodeMem wBase wProg).cells p }

private def wState : Arm64.State :=
  let s0 : Arm64.State := default
  let s1 := s0.writeReg64 (argReg 0) (addr wArgs.list)
  let s2 := s1.writeReg64 (argReg 1) (BitVec.ofNat 64 wArgs.n)
  let s3 := s2.writeReg64 (argReg 30) 0x5000#64
  let s4 := s3.writeReg64 .sp wSp
  { s4 with pc := wBase, mem := wMem, status := .Running }

private def wEnv : Contract.Env where
  state := wState
  prog := wProg
  base := wBase
  textBytes := bytes0.size
  calleeName := fun p => if p = wCalleeBase then "lantern_zero" else ""
  mkEvent := mkEvent
  stackBytes := 0
  entryOffset := 0

private theorem wProg_loaded : wProg.CodeLoaded wMem := by
  let linkedArr : Array (BitVec 32) :=
    #[words0[0], words0[1], words0[2], words0[3], words0[4], bWord (callImm (wBase + 20#64) wCalleeBase)]
  have hbaseLoad := mkCodeMem_codeLoaded wBase linkedArr (by decide) (by decide)
  have heqProg : Arm64.Program.ofWords wBase linkedArr.toList = wProg := rfl
  rw [heqProg] at hbaseLoad
  unfold Arm64.Program.CodeLoaded at hbaseLoad ⊢
  refine ⟨hbaseLoad.1, hbaseLoad.2.1, fun i hi => ?_⟩
  have hc := hbaseLoad.2.2 i hi
  have hcl : wProg.code.length = 24 := by
    dsimp only [wProg, linkedWords]; rw [ofWords_code_length]; decide
  rw [hcl] at hi
  have hpn : (wProg.base + BitVec.ofNat 64 i).toNat = 0x1000 + i := by
    change (wBase + BitVec.ofNat 64 i).toNat = 0x1000 + i
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, wBase]
    rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt (by decide : 0x1000 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 0x1000 + i < 2 ^ 64)]
  have h1 : ¬Within (wArgs.list + 8) (16 + 8 * wArgs.n) (wProg.base + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [hpn]; omega
  have h2 : ¬Within wCalleeBase.toNat zBytes.size (wProg.base + BitVec.ofNat 64 i) := by
    unfold Within; dsimp only [wCalleeBase]; rw [hpn]; change ¬(0x2000 ≤ 0x1000 + i ∧ 0x1000 + i < 0x2000 + 44); omega
  simp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree,
    wMem, h1, h2, ite_false] at hc ⊢
  exact hc

private theorem wCallee_loaded : wCalleeProg.CodeLoaded wMem := by
  have hcm := mkCodeMem_codeLoaded wCalleeBase zWords (by decide) (by decide)
  have heq : Arm64.Program.ofWords wCalleeBase zWords.toList = wCalleeProg := rfl
  rw [heq] at hcm
  unfold Arm64.Program.CodeLoaded at hcm ⊢
  refine ⟨hcm.1, hcm.2.1, fun i hi => ?_⟩
  have hc := hcm.2.2 i hi
  have hcl : wCalleeProg.code.length = 44 := by
    dsimp only [wCalleeProg]; rw [ofWords_code_length, Array.length_toList, zWords_size]
  rw [hcl] at hi
  have hpn : (wCalleeProg.base + BitVec.ofNat 64 i).toNat = 0x2000 + i := by
    change (wCalleeBase + BitVec.ofNat 64 i).toNat = 0x2000 + i
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, wCalleeBase]
    rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt (by decide : 0x2000 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 0x2000 + i < 2 ^ 64)]
  have h1 : ¬Within (wArgs.list + 8) (16 + 8 * wArgs.n) (wCalleeProg.base + BitVec.ofNat 64 i) := by
    unfold Within wArgs; dsimp only; rw [hpn]; omega
  have h2 : Within wCalleeBase.toNat zBytes.size (wCalleeProg.base + BitVec.ofNat 64 i) := by
    unfold Within; dsimp only [wCalleeBase]; rw [hpn]; change 0x2000 ≤ 0x2000 + i ∧ 0x2000 + i < 0x2000 + 44; omega
  simp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree,
    wMem, h1, h2, ite_false, ite_true] at hc ⊢
  exact hc

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨wEnv, wMem.read8, wArgs, ⟨by decide, by decide, by unfold Fits wArgs; decide⟩, ?_, ?_⟩
  · refine ⟨rfl, rfl, rfl, wCalleeBase, rfl, by unfold CallReach callImm; decide, by decide, wCallee_loaded, fun p hp => ?_⟩
    unfold image Within at hp ⊢
    change 0x2000 ≤ p.toNat ∧ p.toNat < 0x2000 + 44 at hp
    change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 24)
    omega
  · refine
      { loaded := wProg_loaded
        placed := by decide
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := fun i hi => by
          match i with
          | 0 => decide +revert
          | 1 => decide +revert
          | _ + 2 => have hlen : (argsList wArgs).length = 2 := rfl; omega
        argFit := fun x hx => by
          unfold argsList ZeroDeltas.argsList at hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> decide
        spAligned := by decide
        stackBytes := rfl
        stackRoom := by decide
        stackApart := fun p hp => by
          change wSp.toNat - 0 ≤ p.toNat ∧ p.toNat < wSp.toNat at hp; omega
        dataApart := fun p hw hc => by
          change Within (wArgs.list + 8) (16 + 8 * wArgs.n) p at hw
          unfold Within wArgs at hw; dsimp only at hw
          unfold image Within at hc
          change (wBase).toNat ≤ p.toNat ∧ p.toNat < (wBase).toNat + 24 at hc
          rw [show wBase.toNat = 0x1000 from rfl] at hc; omega
        stackPerm := fun p hp => by
          change wSp.toNat - 0 ≤ p.toNat ∧ p.toNat < wSp.toNat at hp; omega
        readPerm := fun _ h => False.elim h
        writePerm := fun p hp => by
          change Within (wArgs.list + 8) (16 + 8 * wArgs.n) p at hp
          have hmemRw : wMem.perm p = some Perm.rw ∧ wMem.isLazyFree p = false := by
            simp only [Arm64.Memory.perm, Arm64.Memory.isLazyFree, wMem, hp, ite_true]
            exact ⟨rfl, rfl⟩
          simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
            Arm64.Memory.allNoLazyFree, wEnv, wState, hmemRw.1, hmemRw.2]
          exact ⟨rfl, rfl⟩ }

end Witness

end Lantern.Proofs.ARM64.lantern_zero_deltas

namespace Lantern.ARM64.lantern_zero_deltas

abbrev machine : Lantern.Contract.Machine Lantern.Reference.ZeroDeltas.Args :=
  Lantern.Proofs.ARM64.lantern_zero_deltas.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.ZeroDeltas.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_zero_deltas.stepBound

theorem equal : Lantern.Reference.ZeroDeltas.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_zero_deltas.equal

theorem publicTrace : Lantern.Reference.ZeroDeltas.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_zero_deltas.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.ZeroDeltas.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_zero_deltas.nonVacuity

end Lantern.ARM64.lantern_zero_deltas
