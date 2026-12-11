import LanternReference.GetSetBitCount
import LanternModels.ARM64.lantern_get_set_bit_countImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
ARM64 (`Armv8.0-A`, AAPCS64) formal equivalence, public-trace non-interference,
and non-vacuity proofs for `lantern_get_set_bit_count` (`phase0`..`gloas` ×
`mainnet`/`minimal`, 16 words / 64 bytes).
-/
namespace Lantern.ARM64.lantern_get_set_bit_count

open Arm64
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_get_set_bit_count
open Lantern.Reference
open Lantern.Reference.GetSetBitCount
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.GetSetBitCount.spec

def argsList (a : Args) : List Nat := GetSetBitCount.argsList a

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  10 * u64At m a.length + 8

def callTarget (_i : Arm64.Instr) (_s : Arm64.State) : Option (BitVec 64) := none

def mkEv (i : Arm64.Instr) (s : Arm64.State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, callTarget i s⟩

-- 0x00: 0xf9400021#32  ldr x1, [x1]
private abbrev i0  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.gpr 1#5) 0#64)
-- 0x04: 0xd2800003#32  mov x3, #0
private abbrev i1  : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 3#5) 0#16 0
-- 0x08: 0xd2800004#32  mov x4, #0
private abbrev i2  : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 4#5) 0#16 0
-- 0x0c: 0xeb01009f#32  cmp x4, x1
private abbrev i3  : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 4#5) (.gpr 1#5) .LSL 0
-- 0x10: 0x54000122#32  b.hs +36 (0x34 = word 13)
private abbrev i4  : Arm64.Instr := .bCond .CS 36#64
-- 0x14: 0xd343fc85#32  lsr x5, x4, #3
private abbrev i5  : Arm64.Instr := .bitfield .W64 .UBFM (.gpr 5#5) (.gpr 4#5) 3 63
-- 0x18: 0x38656805#32  ldrb w5, [x0, x5]
private abbrev i6  : Arm64.Instr := .ldr .W32 .B8 false (.gpr 5#5) (.RegOffset (.gpr 0#5) (.gpr 5#5) .UXTX 0)
-- 0x1c: 0x92400886#32  and x6, x4, #7
private abbrev i7  : Arm64.Instr := .logicalImm .W64 .AND (.gpr 6#5) (.gpr 4#5) 7#64
-- 0x20: 0x1ac624a5#32  lsr w5, w5, w6
private abbrev i8  : Arm64.Instr := .dataProc2 .W32 .LSRV (.gpr 5#5) (.gpr 5#5) (.gpr 6#5)
-- 0x24: 0x924000a5#32  and x5, x5, #1
private abbrev i9  : Arm64.Instr := .logicalImm .W64 .AND (.gpr 5#5) (.gpr 5#5) 1#64
-- 0x28: 0x8b050063#32  add x3, x3, x5
private abbrev i10 : Arm64.Instr := .addSubShift .W64 .ADD (.gpr 3#5) (.gpr 3#5) (.gpr 5#5) .LSL 0
-- 0x2c: 0x91000484#32  add x4, x4, #1
private abbrev i11 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 4#5) (.gpr 4#5) 1#12 false
-- 0x30: 0x17fffff7#32  b -36 (0x0c = word 3)
private abbrev i12 : Arm64.Instr := .b 0xffffffffffffffdc#64
-- 0x34: 0xf9000043#32  str x3, [x2]
private abbrev i13 : Arm64.Instr := .str .X64 (.gpr 3#5) (.Offset (.gpr 2#5) 0#64)
-- 0x38: 0xd2800000#32  mov x0, #0
private abbrev i14 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
-- 0x3c: 0xd65f03c0#32  ret
private abbrev i15 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec0  : Arm64.decode words0[0]  = some i0  := by decide
private theorem dec1  : Arm64.decode words0[1]  = some i1  := by decide
private theorem dec2  : Arm64.decode words0[2]  = some i2  := by decide
private theorem dec3  : Arm64.decode words0[3]  = some i3  := by decide
private theorem dec4  : Arm64.decode words0[4]  = some i4  := by decide
private theorem dec5  : Arm64.decode words0[5]  = some i5  := by decide
private theorem dec6  : Arm64.decode words0[6]  = some i6  := by decide
private theorem dec7  : Arm64.decode words0[7]  = some i7  := by decide
private theorem dec8  : Arm64.decode words0[8]  = some i8  := by decide
private theorem dec9  : Arm64.decode words0[9]  = some i9  := by decide
private theorem dec10 : Arm64.decode words0[10] = some i10 := by decide
private theorem dec11 : Arm64.decode words0[11] = some i11 := by decide
private theorem dec12 : Arm64.decode words0[12] = some i12 := by decide
private theorem dec13 : Arm64.decode words0[13] = some i13 := by decide
private theorem dec14 : Arm64.decode words0[14] = some i14 := by decide
private theorem dec15 : Arm64.decode words0[15] = some i15 := by decide

def HasImage (e : Env) : Prop :=
  e.prog = Arm64.Program.ofWords e.base words0.toList ∧
  e.textBytes = 4 * words0.size ∧
  e.mkEvent = mkEv ∧
  e.entryOffset = 0

def fixEnv (e : Env) : Prop :=
  HasImage e

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv

private theorem words0_size : words0.size = 16 := by decide

/-! ## Helpers -/

private theorem fetchAt (e : Env) (m : Arm64.Memory) (idx : Nat) (hIdx : idx < 16)
    (hProg : e.prog = Arm64.Program.ofWords e.base words0.toList)
    (hLoad : (Arm64.Program.ofWords e.base words0.toList).CodeLoaded m) :
    e.prog.fetchMem m (e.base + BitVec.ofNat 64 (4 * idx)) = Arm64.decode words0[idx] := by
  rw [hProg]
  rw [← words0_size] at hIdx
  exact fetch_word_at e.base words0 m hLoad ⟨idx, hIdx⟩

private theorem dwalk_cons {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s s1 f : Arm64.State} {i : Arm64.Instr} {evs : List Event}
    (hrun : s.status = .Running) (hfetch : prog.fetchMem s.mem s.pc = some i)
    (hinner : ¬(isReturn i = true ∧ 0 = 0))
    (hdepth : depthAfter i 0 = 0)
    (hs1 : s1 = prog.evalInst i s)
    (hrest : DWalk prog mkEv 0 s1 f evs) :
    DWalk prog mkEv 0 s f (mkEv i s :: evs) := by
  subst hs1
  exact .step hrun hfetch hinner (by rw [hdepth]; exact hrest)

private theorem evalInst_movz0 (prog : Arm64.Program) (rd : Reg) (s : Arm64.State) :
    prog.evalInst (.moveWide .W64 .MOVZ rd 0#16 0) s =
      (s.writeReg64 rd 0#64).advancePC := by
  simp only [Arm64.Program.evalInst, execInstWithSvc, execMoveWide,
    Arm64.State.writeReg, Arm64.State.writeReg64]
  rfl

private theorem evalInst_subs_xzr_lsl0 (prog : Arm64.Program) (rn rm : Reg) (s : Arm64.State) :
    prog.evalInst (.addSubShift .W64 .SUBS .xzr rn rm .LSL 0) s =
      (s.setPState (AddWithCarry64 (s.readReg64 rn) (~~~(s.readReg64 rm)) true).2).advancePC := by
  simp only [Arm64.Program.evalInst, execInstWithSvc, execAddSubShift,
    Arm64.State.readReg, evalAddSub, Arm64.State.writeReg, Arm64.State.writeReg64]
  have hsh : shiftVal .W64 (s.readReg64 rm) .LSL 0 = s.readReg64 rm := by
    simp [shiftVal, shift64]
  rw [hsh]
  rfl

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

private theorem evalInst_bCond_cs (prog : Arm64.Program) (off : BitVec 64) (s : Arm64.State) :
    prog.evalInst (.bCond .CS off) s =
      if s.pstate.c then s.setPC (s.pc + off) else s.advancePC := rfl

private theorem evalInst_ubfm64_3_63 (prog : Arm64.Program) (rd rn : Reg) (s : Arm64.State) :
    prog.evalInst (.bitfield .W64 .UBFM rd rn 3 63) s =
      (s.writeReg64 rd (s.readReg64 rn >>> 3)).advancePC := by
  simp only [Arm64.Program.evalInst, execInstWithSvc, execBitfield,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64]
  rfl

private theorem evalInst_logical_and64 (prog : Arm64.Program) (rd rn : Reg) (imm : BitVec 64)
    (s : Arm64.State) :
    prog.evalInst (.logicalImm .W64 .AND rd rn imm) s =
      (s.writeReg64 rd (s.readReg64 rn &&& imm)).advancePC := by
  simp only [Arm64.Program.evalInst, execInstWithSvc, execLogicalImm,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64]
  rfl

private theorem evalInst_add64_lsl0 (prog : Arm64.Program) (rd rn rm : Reg) (s : Arm64.State) :
    prog.evalInst (.addSubShift .W64 .ADD rd rn rm .LSL 0) s =
      (s.writeReg64 rd (s.readReg64 rn + s.readReg64 rm)).advancePC := by
  simp only [Arm64.Program.evalInst, execInstWithSvc, execAddSubShift,
    Arm64.State.readReg, evalAddSub, Arm64.State.writeReg, Arm64.State.writeReg64]
  have hsh : shiftVal .W64 (s.readReg64 rm) .LSL 0 = s.readReg64 rm := by
    simp [shiftVal, shift64]
  rw [hsh]
  simp only [Bool.false_eq_true, ite_false, addWithCarry64_false_res]

private theorem evalInst_add64_imm1 (prog : Arm64.Program) (rd rn : Reg) (s : Arm64.State) :
    prog.evalInst (.addSubImm .W64 .ADD rd rn 1#12 false) s =
      (s.writeReg64 rd (s.readReg64 rn + 1#64)).advancePC := by
  simp only [Arm64.Program.evalInst, execInstWithSvc, execAddSubImm,
    Arm64.State.readReg, evalAddSub, Bool.false_eq_true, ite_false,
    Arm64.State.writeReg, Arm64.State.writeReg64, addWithCarry64_false_res,
    show (1#12 : BitVec 12).zeroExtend 64 = 1#64 from rfl]

private theorem evalInst_b (prog : Arm64.Program) (off : BitVec 64) (s : Arm64.State) :
    prog.evalInst (.b off) s = s.setPC (s.pc + off) := rfl

private theorem evalInst_ret (prog : Arm64.Program) (rn : Reg) (s : Arm64.State) :
    prog.evalInst (.ret rn) s = s.setPC (s.readReg64 rn) := rfl

private theorem setPC_status (s : Arm64.State) (v : BitVec 64) : (s.setPC v).status = s.status := rfl
private theorem setPC_pc (s : Arm64.State) (v : BitVec 64) : (s.setPC v).pc = v := rfl
private theorem setPC_mem (s : Arm64.State) (v : BitVec 64) : (s.setPC v).mem = s.mem := rfl
private theorem setPC_sp (s : Arm64.State) (v : BitVec 64) : (s.setPC v).sp = s.sp := rfl
private theorem setPC_readReg64 (s : Arm64.State) (v : BitVec 64) (r : Reg) :
    (s.setPC v).readReg64 r = s.readReg64 r := rfl

private theorem evalAddrMode_regOffset_uxtx0 (s : Arm64.State) (rn rm : Reg) :
    evalAddrMode s (.RegOffset rn rm .UXTX 0) = (s.readReg64 rn + s.readReg64 rm, none) := by
  simp [evalAddrMode, extendVal]

private theorem ushiftRight3_ofNat {k : Nat} (hk : k < 2 ^ 64) :
    (BitVec.ofNat 64 k) >>> 3 = BitVec.ofNat 64 (k / 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega : k / 8 < 2 ^ 64)]

private theorem and7_ofNat {k : Nat} (hk : k < 2 ^ 64) :
    BitVec.ofNat 64 k &&& 7#64 = BitVec.ofNat 64 (k % 8) := by
  have hmod8 : k % 8 < 8 := Nat.mod_lt k (by decide)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk,
    show (7#64 : BitVec 64).toNat = 7 from rfl,
    show k &&& 7 = k % 8 by rw [show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod],
    Nat.mod_eq_of_lt (by omega : k % 8 < 2 ^ 64)]

private theorem bit_val_eq (b : BitVec 8) (j : Nat) (hj : j < 8) :
    (((shift32 (((b.zeroExtend 64).truncate 32).zeroExtend 64 |>.truncate 32) .LSR j).zeroExtend 64) &&& 1#64) =
      BitVec.ofNat 64 (b.getLsbD j).toNat := by
  have hb : b.toNat < 256 := b.isLt
  have h1 : (((b.zeroExtend 64).truncate 32).zeroExtend 64 |>.truncate 32).toNat = b.toNat := by
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32)]
  have h2 : (shift32 (((b.zeroExtend 64).truncate 32).zeroExtend 64 |>.truncate 32) .LSR j).toNat =
      b.toNat >>> j := by
    simp only [shift32, BitVec.toNat_ushiftRight, h1, Nat.mod_eq_of_lt (by omega : j < 32)]
  have hlt : (b.toNat >>> j) < 256 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb
  have h3 : (((shift32 (((b.zeroExtend 64).truncate 32).zeroExtend 64 |>.truncate 32) .LSR j).zeroExtend 64) &&& 1#64).toNat =
      (b.getLsbD j).toNat := by
    simp only [BitVec.toNat_and, BitVec.zeroExtend, BitVec.toNat_setWidth, h2,
      show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod,
      BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (by rw [Nat.shiftRight_eq_div_pow] at hlt; omega : b.toNat / 2 ^ j < 2 ^ 64)]
    have hm2 : (b.toNat / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases hodd : (b.toNat / 2 ^ j) % 2 = 1
    · simp [hodd]
    · have hz : (b.toNat / 2 ^ j) % 2 = 0 := by omega
      simp [hz]
  apply BitVec.eq_of_toNat_eq
  rw [h3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by cases b.getLsbD j <;> decide)]

private theorem codeLoaded_write64 (e : Env) (m : Arm64.Memory) (a : Args)
    (hText : e.textBytes = 4 * words0.size)
    (hApart : ∀ p, Within a.out 8 p → ¬image e p)
    (hFitOut : Fits a.out 8) (v : BitVec 64)
    (hLoad : (Arm64.Program.ofWords e.base words0.toList).CodeLoaded m) :
    (Arm64.Program.ofWords e.base words0.toList).CodeLoaded (m.write64 (addr a.out) v) := by
  unfold Arm64.Program.CodeLoaded at hLoad ⊢
  refine ⟨hLoad.1, hLoad.2.1, fun i hi => ?_⟩
  have hc := hLoad.2.2 i hi
  have hNotW : ¬Within a.out 8 (e.base + BitVec.ofNat 64 i) := by
    intro hw
    apply hApart _ hw
    change Within e.base.toNat e.textBytes (e.base + BitVec.ofNat 64 i)
    have hcl : (Arm64.Program.ofWords e.base words0.toList).code.length = 64 := by
      rw [ofWords_code_length, Array.length_toList, words0_size]
    have hb : (Arm64.Program.ofWords e.base words0.toList).base = e.base := rfl
    rw [hcl] at hi
    have hfit : e.base.toNat + 64 ≤ 2 ^ 64 := by simpa [hcl, hb] using hLoad.2.1
    simp only [Within, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : e.base.toNat + i < 2 ^ 64), hText, words0_size]
    omega
  have hb0 : (Arm64.Program.ofWords e.base words0.toList).base = e.base := rfl
  rw [hb0] at hc ⊢
  exact ⟨by rw [read8_write64_outside _ _ hFitOut _ _ hNotW]; exact hc.1,
    by rw [perm_write64]; exact hc.2.1,
    isLazyFree_write64_false _ _ _ _ hc.2.2⟩

private theorem readLE_zero_of (m : Lantern.Reference.Memory) (base : Nat) :
    ∀ w, (∀ j < w, m (addr (base + j)) = 0#8) → readLE m base w = 0
  | 0, _ => rfl
  | w + 1, h => by
    unfold readLE
    have h0 : byteAt m base = 0 := by
      have hm0 := h 0 (Nat.zero_lt_succ w)
      rw [Nat.add_zero] at hm0
      change (⟨m (addr base)⟩ : UInt8) = 0
      rw [hm0]; rfl
    have hrest : readLE m (base + 1) w = 0 :=
      readLE_zero_of m (base + 1) w fun j hj => by
        rw [Nat.add_assoc]; exact h (1 + j) (by omega)
    rw [h0, hrest]; rfl

private theorem u64At_eq_u64At_of_eq (m₁ m₂ : Lantern.Reference.Memory) (base : Nat)
    (h : ∀ j < 8, m₁ (addr (base + j)) = m₂ (addr (base + j))) :
    u64At m₁ base = u64At m₂ base := by
  unfold u64At
  have hrec : ∀ w off, off + w ≤ 8 → readLE m₁ (base + off) w = readLE m₂ (base + off) w := by
    intro w
    induction w with
    | zero => intro _ _; rfl
    | succ w ih =>
      intro off hoff
      unfold readLE
      have hb : byteAt m₁ (base + off) = byteAt m₂ (base + off) := by
        unfold byteAt; rw [h off (by omega)]
      rw [hb, Nat.add_assoc, ih (off + 1) (by omega)]
  exact hrec 8 0 (by omega)

/-! ## Loop Access Specification -/

private def loopAccesses (a : Args) : Nat → Nat → List DataAccess
  | _, 0 => []
  | k, rem + 1 => [⟨false, addr (a.bits + k / 8), 1⟩] ++ loopAccesses a (k + 1) rem

private theorem loopAccesses_within (a : Args) (n : Nat) (hfit : Fits a.bits (byteLen n)) :
    ∀ rem k, k + rem = n → ∀ acc ∈ loopAccesses a k rem,
      acc.write = false ∧ ∀ p ∈ acc.addresses, Within a.bits (byteLen n) p
  | 0, _, _, acc, hacc => by simp [loopAccesses] at hacc
  | rem + 1, k, hsum, acc, hacc => by
    simp only [loopAccesses, List.cons_append, List.nil_append, List.mem_cons] at hacc
    rcases hacc with rfl | hrec
    · refine ⟨rfl, fun p hp => ?_⟩
      simp only [DataAccess.addresses, List.range_one, List.map_cons, List.map_nil,
        List.mem_singleton] at hp
      subst hp
      have hdiv : k / 8 < byteLen n := bit_lt_byteLen (by omega)
      have hfitk : a.bits + k / 8 < 2 ^ 64 := by unfold Fits at hfit; omega
      have hto : (addr (a.bits + k / 8) + 0#64).toNat = a.bits + k / 8 := by
        simp only [Lantern.Reference.addr,
          BitVec.add_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfitk]
      exact ⟨by rw [hto]; omega, by rw [hto]; omega⟩
    · exact loopAccesses_within a n hfit rem (k + 1) (by omega) acc hrec

/-! ## Loop Invariant & Execution -/

private structure LoopState (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (k : Nat) (s : Arm64.State) : Prop where
  running : s.status = .Running
  pc : s.pc = e.base + BitVec.ofNat 64 (4 * 3)
  mem : s.mem = e.state.mem
  x0 : s.readReg64 (.gpr 0#5) = addr a.bits
  x1 : s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (u64At m a.length)
  x2 : s.readReg64 (.gpr 2#5) = addr a.out
  x3 : s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (setBitCount m a.bits k)
  x4 : s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 k
  sp : s.sp = e.state.sp
  x18 : s.readReg64 (.gpr 18#5) = e.state.readReg64 (.gpr 18#5)
  callee : ∀ r, 19 ≤ r → r ≤ 29 → s.readReg64 (argReg r) = e.state.readReg64 (argReg r)
  x30 : s.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5)

private theorem run_loop (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hProg : e.prog = Arm64.Program.ofWords e.base words0.toList)
    (hLoad : (Arm64.Program.ofWords e.base words0.toList).CodeLoaded e.state.mem)
    (hText : e.textBytes = 4 * words0.size)
    (hMkEv : e.mkEvent = mkEv)
    (hMem : ∀ p, e.state.mem.read8 p = m p)
    (hOutWrite : e.state.mem.canWrite (addr a.out) 8 = true)
    (hReadBits : ∀ j < byteLen (u64At m a.length), e.state.mem.canRead (addr (a.bits + j)) 1 = true)
    (hApart : ∀ p, Within a.out 8 p → ¬image e p)
    (hent : spec.entry m a) :
    ∀ rem k s, k + rem = u64At m a.length → LoopState e m a k s →
      ∃ f evs, DWalk e.prog e.mkEvent 0 s f evs ∧
        f.pc = ret e ∧
        f.sp = e.state.sp ∧
        f.readReg64 (argReg 0) = 0#64 ∧
        (∀ r, 19 ≤ r → r ≤ 29 → f.readReg64 (argReg r) = e.state.readReg64 (argReg r)) ∧
        f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
        f.mem = e.state.mem.write64 (addr a.out)
          (BitVec.ofNat 64 (setBitCount m a.bits (u64At m a.length))) ∧
        evs.length = 10 * rem + 5 ∧
        evs.flatMap Event.accesses = loopAccesses a k rem ++ [⟨true, addr a.out, 8⟩] ∧
        (∀ ev ∈ evs, ev.target = none) ∧
        (∀ ev ∈ evs, ev.low = e.state.sp)
  | 0, k, s, hsum, hs => by
    have hk_eq : k = u64At m a.length := by omega
    have hn63 : u64At m a.length < 2 ^ 63 := hent.2.2.1
    have hk64 : k < 2 ^ 64 := by omega
    have hn64 : u64At m a.length < 2 ^ 64 := by omega
    have hFitOut : Fits a.out 8 := hent.2.2.2.2.2.1
    -- i3: cmp x4, x1
    have hf3 : e.prog.fetchMem s.mem s.pc = some i3 := by
      rw [hs.pc, hs.mem, ← dec3]; exact fetchAt e e.state.mem 3 (by decide) hProg hLoad
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst i3 s := ⟨_, rfl⟩
    have hs1_eq : s1 =
        (s.setPState (AddWithCarry64 (s.readReg64 (.gpr 4#5)) (~~~(s.readReg64 (.gpr 1#5))) true).2).advancePC :=
      hs1.trans (evalInst_subs_xzr_lsl0 e.prog (.gpr 4#5) (.gpr 1#5) s)
    have hs1_c : s1.pstate.c = true := by
      rw [hs1_eq]
      change (AddWithCarry64 (s.readReg64 (.gpr 4#5)) (~~~(s.readReg64 (.gpr 1#5))) true).2.c = true
      rw [adc_sub_carry, hs.x4, hs.x1, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt hn64, hk_eq]
      simp
    have hs1_run : s1.status = .Running := by rw [hs1_eq]; exact hs.running
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 4) := by
      rw [hs1_eq]; change s.pc + 4#64 = _; rw [hs.pc, BitVec.add_assoc]; rfl
    have hs1_mem : s1.mem = e.state.mem := by rw [hs1_eq]; exact hs.mem
    have hs1_sp : s1.sp = e.state.sp := by rw [hs1_eq]; exact hs.sp
    -- i4: b.hs +36 (taken -> 0x34 = word 13)
    have hf4 : e.prog.fetchMem s1.mem s1.pc = some i4 := by
      rw [hs1_pc, hs1_mem, ← dec4]; exact fetchAt e e.state.mem 4 (by decide) hProg hLoad
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst i4 s1 := ⟨_, rfl⟩
    have hs2_eq : s2 = s1.setPC (s1.pc + 36#64) := by
      rw [hs2, evalInst_bCond_cs, hs1_c]; rfl
    have hs2_run : s2.status = .Running := by rw [hs2_eq]; exact hs1_run
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 13) := by
      rw [hs2_eq]; change s1.pc + 36#64 = _; rw [hs1_pc, BitVec.add_assoc]; rfl
    have hs2_mem : s2.mem = e.state.mem := by rw [hs2_eq]; exact hs1_mem
    have hs2_sp : s2.sp = e.state.sp := by rw [hs2_eq]; exact hs1_sp
    have hs2_x2 : s2.readReg64 (.gpr 2#5) = addr a.out := by
      rw [hs2_eq, hs1_eq]; change s.readReg64 (.gpr 2#5) = _; exact hs.x2
    have hs2_x3 : s2.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (setBitCount m a.bits (u64At m a.length)) := by
      rw [hs2_eq, hs1_eq]; change s.readReg64 (.gpr 3#5) = _; rw [hs.x3, hk_eq]
    -- i13: str x3, [x2]
    have hf13 : e.prog.fetchMem s2.mem s2.pc = some i13 := by
      rw [hs2_pc, hs2_mem, ← dec13]; exact fetchAt e e.state.mem 13 (by decide) hProg hLoad
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst i13 s2 := ⟨_, rfl⟩
    have hsp_align2 : checkAddrSPAligned s2 (.Offset (.gpr 2#5) 0#64) = true := rfl
    have hs3_eq : s3 =
        { s2 with
          mem := e.state.mem.write64 (addr a.out) (BitVec.ofNat 64 (setBitCount m a.bits (u64At m a.length)))
          pc := e.base + BitVec.ofNat 64 (4 * 14) } := by
      rw [hs3]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
      simp only [execStr, hsp_align2, Bool.not_true, Bool.false_eq_true, ite_false,
        evalAddrMode, hs2_x2, BitVec.add_zero, hs2_x3, hs2_mem, MemWidth.bytes, hOutWrite,
        Arm64.Memory.writeSized, Arm64.State.setMem, Arm64.State.advancePC, hs2_pc, BitVec.add_assoc]
      rfl
    have hs3_run : s3.status = .Running := by rw [hs3_eq]; exact hs2_run
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 14) := by rw [hs3_eq]
    have hs3_mem : s3.mem = e.state.mem.write64 (addr a.out)
        (BitVec.ofNat 64 (setBitCount m a.bits (u64At m a.length))) := by rw [hs3_eq]
    have hs3_sp : s3.sp = e.state.sp := by rw [hs3_eq]; exact hs2_sp
    have hLoad3 : (Arm64.Program.ofWords e.base words0.toList).CodeLoaded s3.mem := by
      rw [hs3_mem]
      exact codeLoaded_write64 e e.state.mem a hText hApart hFitOut _ hLoad
    -- i14: mov x0, #0
    have hf14 : e.prog.fetchMem s3.mem s3.pc = some i14 := by
      rw [hs3_pc, ← dec14]; exact fetchAt e s3.mem 14 (by decide) hProg hLoad3
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst i14 s3 := ⟨_, rfl⟩
    have hs4_eq : s4 = (s3.writeReg64 (.gpr 0#5) 0#64).advancePC :=
      hs4.trans (evalInst_movz0 e.prog (.gpr 0#5) s3)
    have hs4_run : s4.status = .Running := by rw [hs4_eq]; exact hs3_run
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 15) := by
      rw [hs4_eq]; change s3.pc + 4#64 = _; rw [hs3_pc, BitVec.add_assoc]; rfl
    have hs4_mem : s4.mem = s3.mem := by rw [hs4_eq]; rfl
    have hs4_sp : s4.sp = e.state.sp := by rw [hs4_eq]; exact hs3_sp
    have hs4_x0 : s4.readReg64 (argReg 0) = 0#64 := by
      rw [hs4_eq]; change (s3.writeReg64 (.gpr 0#5) 0#64).readReg64 (.gpr 0#5) = _
      exact writeReg64_readReg64_same s3 0#5 (by decide) 0#64
    have hs4_x30 : s4.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
      rw [hs4_eq]; change (s3.writeReg64 (.gpr 0#5) 0#64).readReg64 (.gpr 30#5) = _
      rw [writeReg64_readReg64_diff s3 0#5 30#5 _ (by decide), hs3_eq, hs2_eq, hs1_eq]
      change s.readReg64 (.gpr 30#5) = _
      exact hs.x30
    -- i15: ret
    have hf15 : e.prog.fetchMem s4.mem s4.pc = some i15 := by
      rw [hs4_pc, hs4_mem, ← dec15]; exact fetchAt e s3.mem 15 (by decide) hProg hLoad3
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst i15 s4 := ⟨_, rfl⟩
    have hs5_eq : s5 = s4.setPC (s4.readReg64 (.gpr 30#5)) := hs5.trans (evalInst_ret e.prog (.gpr 30#5) s4)
    have hs5_alive : (e.prog.evalInst i15 s4).status = .Running := by
      rw [← hs5, hs5_eq]; exact hs4_run
    have hwalk : DWalk e.prog e.mkEvent 0 s s5
        [e.mkEvent i3 s, e.mkEvent i4 s1, e.mkEvent i13 s2, e.mkEvent i14 s3, e.mkEvent i15 s4] :=
      dwalk_cons hs.running hf3 (by decide) rfl hs1
        (dwalk_cons hs1_run hf4 (by decide) rfl hs2
          (dwalk_cons hs2_run hf13 (by decide) rfl hs3
            (dwalk_cons hs3_run hf14 (by decide) rfl hs4
              (hs5 ▸ DWalk.last hs4_run hf15 rfl hs5_alive))))
    refine ⟨s5, [e.mkEvent i3 s, e.mkEvent i4 s1, e.mkEvent i13 s2, e.mkEvent i14 s3, e.mkEvent i15 s4],
      hwalk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs5_eq]; exact hs4_x30
    · rw [hs5_eq]; exact hs4_sp
    · rw [hs5_eq]; exact hs4_x0
    · intro r hr1 hr2
      have hne0 : BitVec.ofNat 5 r ≠ 0#5 := by
        intro heq
        have hto : (BitVec.ofNat 5 r).toNat = 0 := by rw [heq]; rfl
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hto
        omega
      rw [hs5_eq]; change s4.readReg64 (.gpr (BitVec.ofNat 5 r)) = _
      rw [hs4_eq]; change (s3.writeReg64 (.gpr 0#5) 0#64).readReg64 (.gpr (BitVec.ofNat 5 r)) = _
      rw [writeReg64_readReg64_diff s3 0#5 (BitVec.ofNat 5 r) _ hne0, hs3_eq, hs2_eq, hs1_eq]
      change s.readReg64 (.gpr (BitVec.ofNat 5 r)) = _
      exact hs.callee r hr1 hr2
    · rw [hs5_eq]; change s4.readReg64 (.gpr 18#5) = _
      rw [hs4_eq]; change (s3.writeReg64 (.gpr 0#5) 0#64).readReg64 (.gpr 18#5) = _
      rw [writeReg64_readReg64_diff s3 0#5 18#5 _ (by decide), hs3_eq, hs2_eq, hs1_eq]
      change s.readReg64 (.gpr 18#5) = _
      exact hs.x18
    · rw [hs5_eq]; change s4.mem = _; rw [hs4_mem, hs3_mem]
    · simp
    · simp only [loopAccesses, List.nil_append, List.flatMap_cons, List.flatMap_nil, hMkEv, mkEv]
      have ha3 : dataAccesses i3 s = [] := rfl
      have ha4 : dataAccesses i4 s1 = [] := rfl
      have ha13 : dataAccesses i13 s2 = [⟨true, addr a.out, 8⟩] := by
        simp [dataAccesses, evalAddrMode, hs2_x2, MemWidth.bytes]
      have ha14 : dataAccesses i14 s3 = [] := rfl
      have ha15 : dataAccesses i15 s4 = [] := rfl
      rw [ha3, ha4, ha13, ha14, ha15]
      simp
    · intro ev hev
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl <;> rw [hMkEv] <;> rfl
    · intro ev hev
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl <;> rw [hMkEv, mkEv]
      · exact hs.sp
      · exact hs1_sp
      · exact hs2_sp
      · exact hs3_sp
      · exact hs4_sp
  | rem + 1, k, s, hsum, hs => by
    have hn63 : u64At m a.length < 2 ^ 63 := hent.2.2.1
    have hn64 : u64At m a.length < 2 ^ 64 := by omega
    have hklt : k < u64At m a.length := by omega
    have hk64 : k < 2 ^ 64 := by omega
    have hdiv : k / 8 < byteLen (u64At m a.length) := bit_lt_byteLen hklt
    have hfitBits : Fits a.bits (byteLen (u64At m a.length)) := hent.2.2.2.1
    have hbits_fit : a.bits + k / 8 < 2 ^ 64 := by unfold Fits at hfitBits; omega
    -- i3: cmp x4, x1
    have hf3 : e.prog.fetchMem s.mem s.pc = some i3 := by
      rw [hs.pc, hs.mem, ← dec3]; exact fetchAt e e.state.mem 3 (by decide) hProg hLoad
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst i3 s := ⟨_, rfl⟩
    have hs1_eq : s1 =
        (s.setPState (AddWithCarry64 (s.readReg64 (.gpr 4#5)) (~~~(s.readReg64 (.gpr 1#5))) true).2).advancePC :=
      hs1.trans (evalInst_subs_xzr_lsl0 e.prog (.gpr 4#5) (.gpr 1#5) s)
    have hs1_c : s1.pstate.c = false := by
      rw [hs1_eq]
      change (AddWithCarry64 (s.readReg64 (.gpr 4#5)) (~~~(s.readReg64 (.gpr 1#5))) true).2.c = false
      rw [adc_sub_carry, hs.x4, hs.x1, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt hn64]
      exact decide_eq_false (by omega)
    have hs1_run : s1.status = .Running := by rw [hs1_eq]; exact hs.running
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 4) := by
      rw [hs1_eq]; change s.pc + 4#64 = _; rw [hs.pc, BitVec.add_assoc]; rfl
    have hs1_mem : s1.mem = e.state.mem := by rw [hs1_eq]; exact hs.mem
    have hs1_sp : s1.sp = e.state.sp := by rw [hs1_eq]; exact hs.sp
    -- i4: b.hs +36 (not taken)
    have hf4 : e.prog.fetchMem s1.mem s1.pc = some i4 := by
      rw [hs1_pc, hs1_mem, ← dec4]; exact fetchAt e e.state.mem 4 (by decide) hProg hLoad
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst i4 s1 := ⟨_, rfl⟩
    have hs2_eq : s2 = s1.advancePC := by
      rw [hs2, evalInst_bCond_cs, hs1_c]; rfl
    have hs2_run : s2.status = .Running := by rw [hs2_eq]; exact hs1_run
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 5) := by
      rw [hs2_eq]; change s1.pc + 4#64 = _; rw [hs1_pc, BitVec.add_assoc]; rfl
    have hs2_mem : s2.mem = e.state.mem := by rw [hs2_eq]; exact hs1_mem
    have hs2_sp : s2.sp = e.state.sp := by rw [hs2_eq]; exact hs1_sp
    have hs2_x4 : s2.readReg64 (.gpr 4#5) = BitVec.ofNat 64 k := by
      rw [hs2_eq, hs1_eq]; change s.readReg64 (.gpr 4#5) = _; exact hs.x4
    -- i5: lsr x5, x4, #3
    have hf5 : e.prog.fetchMem s2.mem s2.pc = some i5 := by
      rw [hs2_pc, hs2_mem, ← dec5]; exact fetchAt e e.state.mem 5 (by decide) hProg hLoad
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst i5 s2 := ⟨_, rfl⟩
    have hs3_eq : s3 = (s2.writeReg64 (.gpr 5#5) (BitVec.ofNat 64 (k / 8))).advancePC := by
      rw [hs3, evalInst_ubfm64_3_63, hs2_x4, ushiftRight3_ofNat hk64]
    have hs3_run : s3.status = .Running := by rw [hs3_eq]; exact hs2_run
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 6) := by
      rw [hs3_eq]; change s2.pc + 4#64 = _; rw [hs2_pc, BitVec.add_assoc]; rfl
    have hs3_mem : s3.mem = e.state.mem := by rw [hs3_eq]; exact hs2_mem
    have hs3_sp : s3.sp = e.state.sp := by rw [hs3_eq]; exact hs2_sp
    have hs3_x0 : s3.readReg64 (.gpr 0#5) = addr a.bits := by
      rw [hs3_eq]; change (s2.writeReg64 (.gpr 5#5) _).readReg64 (.gpr 0#5) = _
      rw [writeReg64_readReg64_diff s2 5#5 0#5 _ (by decide), hs2_eq, hs1_eq]
      change s.readReg64 (.gpr 0#5) = _; exact hs.x0
    have hs3_x5 : s3.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (k / 8) := by
      rw [hs3_eq]; change (s2.writeReg64 (.gpr 5#5) _).readReg64 (.gpr 5#5) = _
      exact writeReg64_readReg64_same s2 5#5 (by decide) _
    -- i6: ldrb w5, [x0, x5]
    have hf6 : e.prog.fetchMem s3.mem s3.pc = some i6 := by
      rw [hs3_pc, hs3_mem, ← dec6]; exact fetchAt e e.state.mem 6 (by decide) hProg hLoad
    have haddr6 : (evalAddrMode s3 (.RegOffset (.gpr 0#5) (.gpr 5#5) .UXTX 0)).1 =
        addr (a.bits + k / 8) := by
      rw [evalAddrMode_regOffset_uxtx0, hs3_x0, hs3_x5]
      exact addr_add_nat a.bits (k / 8) hbits_fit
    have hread6 : s3.mem.canRead (addr (a.bits + k / 8)) 1 = true := by
      rw [hs3_mem]; exact hReadBits (k / 8) hdiv
    let byteVal : BitVec 8 := m (addr (a.bits + k / 8))
    have hreadSized6 : s3.mem.readSized .B8 false (addr (a.bits + k / 8)) = byteVal.zeroExtend 64 := by
      simp [Arm64.Memory.readSized, hs3_mem, hMem (addr (a.bits + k / 8)), byteVal]
    have hsp_align3 : checkAddrSPAligned s3 (.RegOffset (.gpr 0#5) (.gpr 5#5) .UXTX 0) = true := rfl
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst i6 s3 := ⟨_, rfl⟩
    have hs4_eq : s4 =
        (s3.writeReg64 (.gpr 5#5) ((byteVal.zeroExtend 64).truncate 32 |>.zeroExtend 64)).advancePC := by
      rw [hs4]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
      simp only [execLdr, hsp_align3, Bool.not_true, Bool.false_eq_true, ite_false,
        evalAddrMode_regOffset_uxtx0, hs3_x0, hs3_x5, addr_add_nat a.bits (k / 8) hbits_fit,
        MemWidth.bytes, hread6, hreadSized6, Arm64.State.writeReg, Arm64.State.advancePC]
    have hs4_run : s4.status = .Running := by rw [hs4_eq]; exact hs3_run
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 7) := by
      rw [hs4_eq]; change s3.pc + 4#64 = _; rw [hs3_pc, BitVec.add_assoc]; rfl
    have hs4_mem : s4.mem = e.state.mem := by rw [hs4_eq]; exact hs3_mem
    have hs4_sp : s4.sp = e.state.sp := by rw [hs4_eq]; exact hs3_sp
    have hs4_x4 : s4.readReg64 (.gpr 4#5) = BitVec.ofNat 64 k := by
      rw [hs4_eq]; change (s3.writeReg64 (.gpr 5#5) _).readReg64 (.gpr 4#5) = _
      rw [writeReg64_readReg64_diff s3 5#5 4#5 _ (by decide), hs3_eq]
      change (s2.writeReg64 (.gpr 5#5) _).readReg64 (.gpr 4#5) = _
      rw [writeReg64_readReg64_diff s2 5#5 4#5 _ (by decide), hs2_x4]
    -- i7: and x6, x4, #7
    have hf7 : e.prog.fetchMem s4.mem s4.pc = some i7 := by
      rw [hs4_pc, hs4_mem, ← dec7]; exact fetchAt e e.state.mem 7 (by decide) hProg hLoad
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst i7 s4 := ⟨_, rfl⟩
    have hs5_eq : s5 = (s4.writeReg64 (.gpr 6#5) (BitVec.ofNat 64 (k % 8))).advancePC := by
      rw [hs5, evalInst_logical_and64, hs4_x4, and7_ofNat hk64]
    have hs5_run : s5.status = .Running := by rw [hs5_eq]; exact hs4_run
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 8) := by
      rw [hs5_eq]; change s4.pc + 4#64 = _; rw [hs4_pc, BitVec.add_assoc]; rfl
    have hs5_mem : s5.mem = e.state.mem := by rw [hs5_eq]; exact hs4_mem
    have hs5_sp : s5.sp = e.state.sp := by rw [hs5_eq]; exact hs4_sp
    -- i8: lsr w5, w5, w6
    have hf8 : e.prog.fetchMem s5.mem s5.pc = some i8 := by
      rw [hs5_pc, hs5_mem, ← dec8]; exact fetchAt e e.state.mem 8 (by decide) hProg hLoad
    obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst i8 s5 := ⟨_, rfl⟩
    have hs5_w5 : s5.readReg .W32 (.gpr 5#5) = ((byteVal.zeroExtend 64).truncate 32).zeroExtend 64 := by
      rw [Arm64.State.readReg, Arm64.State.readReg32, hs5_eq]
      change (((s4.writeReg64 (.gpr 6#5) _).readReg64 (.gpr 5#5)).truncate 32).zeroExtend 64 = _
      rw [writeReg64_readReg64_diff s4 6#5 5#5 _ (by decide), hs4_eq]
      change (((s3.writeReg64 (.gpr 5#5) _).readReg64 (.gpr 5#5)).truncate 32).zeroExtend 64 = _
      rw [writeReg64_readReg64_same s3 5#5 (by decide) _]
      simp [BitVec.truncate, BitVec.zeroExtend]
    have hs5_w6 : s5.readReg .W32 (.gpr 6#5) = BitVec.ofNat 64 (k % 8) := by
      rw [Arm64.State.readReg, Arm64.State.readReg32, hs5_eq]
      change (((s4.writeReg64 (.gpr 6#5) _).readReg64 (.gpr 6#5)).truncate 32).zeroExtend 64 = _
      rw [writeReg64_readReg64_same s4 6#5 (by decide) _]
      have hmod8 : k % 8 < 8 := Nat.mod_lt k (by decide)
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : k % 8 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : k % 8 < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : k % 8 < 2 ^ 64)]
    have hkmod32 : ((BitVec.ofNat 64 (k % 8)).truncate 32).toNat = k % 8 := by
      have hmod8 : k % 8 < 8 := Nat.mod_lt k (by decide)
      simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : k % 8 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : k % 8 < 2 ^ 32)]
    let shifted32 : BitVec 64 :=
      (shift32 (((byteVal.zeroExtend 64).truncate 32).zeroExtend 64 |>.truncate 32) .LSR (k % 8)).zeroExtend 64
    have hs6_eq : s6 =
        (s5.writeReg64 (.gpr 5#5) ((shifted32.truncate 32).zeroExtend 64)).advancePC := by
      rw [hs6]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
      simp only [execDataProc2, hs5_w5, hs5_w6, hkmod32, Arm64.State.writeReg]
      rfl
    have hs6_run : s6.status = .Running := by rw [hs6_eq]; exact hs5_run
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 9) := by
      rw [hs6_eq]; change s5.pc + 4#64 = _; rw [hs5_pc, BitVec.add_assoc]; rfl
    have hs6_mem : s6.mem = e.state.mem := by rw [hs6_eq]; exact hs5_mem
    have hs6_sp : s6.sp = e.state.sp := by rw [hs6_eq]; exact hs5_sp
    have hs6_x5 : s6.readReg64 (.gpr 5#5) = shifted32 := by
      rw [hs6_eq]; change (s5.writeReg64 (.gpr 5#5) _).readReg64 (.gpr 5#5) = _
      rw [writeReg64_readReg64_same s5 5#5 (by decide) _]
      apply BitVec.eq_of_toNat_eq
      simp [shifted32, BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
    -- i9: and x5, x5, #1
    have hf9 : e.prog.fetchMem s6.mem s6.pc = some i9 := by
      rw [hs6_pc, hs6_mem, ← dec9]; exact fetchAt e e.state.mem 9 (by decide) hProg hLoad
    obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst i9 s6 := ⟨_, rfl⟩
    have hbit_eq : (shifted32 &&& 1#64) =
        BitVec.ofNat 64 ((m (addr (a.bits + k / 8))).getLsbD (k % 8)).toNat := by
      dsimp only [shifted32]
      exact bit_val_eq byteVal (k % 8) (Nat.mod_lt _ (by decide))
    have hs7_eq : s7 =
        (s6.writeReg64 (.gpr 5#5)
          (BitVec.ofNat 64 ((m (addr (a.bits + k / 8))).getLsbD (k % 8)).toNat)).advancePC := by
      rw [hs7, evalInst_logical_and64, hs6_x5, hbit_eq]
    have hs7_run : s7.status = .Running := by rw [hs7_eq]; exact hs6_run
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 10) := by
      rw [hs7_eq]; change s6.pc + 4#64 = _; rw [hs6_pc, BitVec.add_assoc]; rfl
    have hs7_mem : s7.mem = e.state.mem := by rw [hs7_eq]; exact hs6_mem
    have hs7_sp : s7.sp = e.state.sp := by rw [hs7_eq]; exact hs6_sp
    have hs7_x5 : s7.readReg64 (.gpr 5#5) =
        BitVec.ofNat 64 ((m (addr (a.bits + k / 8))).getLsbD (k % 8)).toNat := by
      rw [hs7_eq]; change (s6.writeReg64 (.gpr 5#5) _).readReg64 (.gpr 5#5) = _
      exact writeReg64_readReg64_same s6 5#5 (by decide) _
    have hs7_x3 : s7.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (setBitCount m a.bits k) := by
      rw [hs7_eq]; change (s6.writeReg64 (.gpr 5#5) _).readReg64 (.gpr 3#5) = _
      rw [writeReg64_readReg64_diff s6 5#5 3#5 _ (by decide), hs6_eq]
      change (s5.writeReg64 (.gpr 5#5) _).readReg64 (.gpr 3#5) = _
      rw [writeReg64_readReg64_diff s5 5#5 3#5 _ (by decide), hs5_eq]
      change (s4.writeReg64 (.gpr 6#5) _).readReg64 (.gpr 3#5) = _
      rw [writeReg64_readReg64_diff s4 6#5 3#5 _ (by decide), hs4_eq]
      change (s3.writeReg64 (.gpr 5#5) _).readReg64 (.gpr 3#5) = _
      rw [writeReg64_readReg64_diff s3 5#5 3#5 _ (by decide), hs3_eq]
      change (s2.writeReg64 (.gpr 5#5) _).readReg64 (.gpr 3#5) = _
      rw [writeReg64_readReg64_diff s2 5#5 3#5 _ (by decide), hs2_eq, hs1_eq]
      change s.readReg64 (.gpr 3#5) = _
      exact hs.x3
    -- i10: add x3, x3, x5
    have hf10 : e.prog.fetchMem s7.mem s7.pc = some i10 := by
      rw [hs7_pc, hs7_mem, ← dec10]; exact fetchAt e e.state.mem 10 (by decide) hProg hLoad
    obtain ⟨s8, hs8⟩ : ∃ s8, s8 = e.prog.evalInst i10 s7 := ⟨_, rfl⟩
    have hsum_bv : BitVec.ofNat 64 (setBitCount m a.bits k) +
          BitVec.ofNat 64 ((m (addr (a.bits + k / 8))).getLsbD (k % 8)).toNat =
        BitVec.ofNat 64 (setBitCount m a.bits (k + 1)) := by
      rw [setBitCount_succ]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hs8_eq : s8 = (s7.writeReg64 (.gpr 3#5) (BitVec.ofNat 64 (setBitCount m a.bits (k + 1)))).advancePC := by
      rw [hs8, evalInst_add64_lsl0, hs7_x3, hs7_x5, hsum_bv]
    have hs8_run : s8.status = .Running := by rw [hs8_eq]; exact hs7_run
    have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 11) := by
      rw [hs8_eq]; change s7.pc + 4#64 = _; rw [hs7_pc, BitVec.add_assoc]; rfl
    have hs8_mem : s8.mem = e.state.mem := by rw [hs8_eq]; exact hs7_mem
    have hs8_sp : s8.sp = e.state.sp := by rw [hs8_eq]; exact hs7_sp
    have hs8_x4 : s8.readReg64 (.gpr 4#5) = BitVec.ofNat 64 k := by
      rw [hs8_eq]; change (s7.writeReg64 (.gpr 3#5) _).readReg64 (.gpr 4#5) = _
      rw [writeReg64_readReg64_diff s7 3#5 4#5 _ (by decide), hs7_eq]
      change (s6.writeReg64 (.gpr 5#5) _).readReg64 (.gpr 4#5) = _
      rw [writeReg64_readReg64_diff s6 5#5 4#5 _ (by decide), hs6_eq]
      change (s5.writeReg64 (.gpr 5#5) _).readReg64 (.gpr 4#5) = _
      rw [writeReg64_readReg64_diff s5 5#5 4#5 _ (by decide), hs5_eq]
      change (s4.writeReg64 (.gpr 6#5) _).readReg64 (.gpr 4#5) = _
      rw [writeReg64_readReg64_diff s4 6#5 4#5 _ (by decide), hs4_x4]
    -- i11: add x4, x4, #1
    have hf11 : e.prog.fetchMem s8.mem s8.pc = some i11 := by
      rw [hs8_pc, hs8_mem, ← dec11]; exact fetchAt e e.state.mem 11 (by decide) hProg hLoad
    obtain ⟨s9, hs9⟩ : ∃ s9, s9 = e.prog.evalInst i11 s8 := ⟨_, rfl⟩
    have hadd1 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hs9_eq : s9 = (s8.writeReg64 (.gpr 4#5) (BitVec.ofNat 64 (k + 1))).advancePC := by
      rw [hs9, evalInst_add64_imm1, hs8_x4, hadd1]
    have hs9_run : s9.status = .Running := by rw [hs9_eq]; exact hs8_run
    have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (4 * 12) := by
      rw [hs9_eq]; change s8.pc + 4#64 = _; rw [hs8_pc, BitVec.add_assoc]; rfl
    have hs9_mem : s9.mem = e.state.mem := by rw [hs9_eq]; exact hs8_mem
    have hs9_sp : s9.sp = e.state.sp := by rw [hs9_eq]; exact hs8_sp
    -- i12: b -36 (0x0c = word 3)
    have hf12 : e.prog.fetchMem s9.mem s9.pc = some i12 := by
      rw [hs9_pc, hs9_mem, ← dec12]; exact fetchAt e e.state.mem 12 (by decide) hProg hLoad
    obtain ⟨s10, hs10⟩ : ∃ s10, s10 = e.prog.evalInst i12 s9 := ⟨_, rfl⟩
    have hs10_eq : s10 = s9.setPC (s9.pc + 0xffffffffffffffdc#64) :=
      hs10.trans (evalInst_b e.prog 0xffffffffffffffdc#64 s9)
    have hloop_next : LoopState e m a (k + 1) s10 :=
      { running := by rw [hs10_eq, setPC_status]; exact hs9_run
        pc := by rw [hs10_eq, setPC_pc, hs9_pc, BitVec.add_assoc]; rfl
        mem := by rw [hs10_eq, setPC_mem]; exact hs9_mem
        x0 := by
          rw [hs10_eq, setPC_readReg64]
          rw [hs9_eq]; change (s8.writeReg64 (.gpr 4#5) _).readReg64 (.gpr 0#5) = _
          rw [writeReg64_readReg64_diff s8 4#5 0#5 _ (by decide), hs8_eq]
          change (s7.writeReg64 (.gpr 3#5) _).readReg64 (.gpr 0#5) = _
          rw [writeReg64_readReg64_diff s7 3#5 0#5 _ (by decide), hs7_eq]
          change (s6.writeReg64 (.gpr 5#5) _).readReg64 (.gpr 0#5) = _
          rw [writeReg64_readReg64_diff s6 5#5 0#5 _ (by decide), hs6_eq]
          change (s5.writeReg64 (.gpr 5#5) _).readReg64 (.gpr 0#5) = _
          rw [writeReg64_readReg64_diff s5 5#5 0#5 _ (by decide), hs5_eq]
          change (s4.writeReg64 (.gpr 6#5) _).readReg64 (.gpr 0#5) = _
          rw [writeReg64_readReg64_diff s4 6#5 0#5 _ (by decide), hs4_eq]
          change (s3.writeReg64 (.gpr 5#5) _).readReg64 (.gpr 0#5) = _
          rw [writeReg64_readReg64_diff s3 5#5 0#5 _ (by decide), hs3_x0]
        x1 := by
          rw [hs10_eq, setPC_readReg64]
          rw [hs9_eq]; change (s8.writeReg64 (.gpr 4#5) _).readReg64 (.gpr 1#5) = _
          rw [writeReg64_readReg64_diff s8 4#5 1#5 _ (by decide), hs8_eq]
          change (s7.writeReg64 (.gpr 3#5) _).readReg64 (.gpr 1#5) = _
          rw [writeReg64_readReg64_diff s7 3#5 1#5 _ (by decide), hs7_eq]
          change (s6.writeReg64 (.gpr 5#5) _).readReg64 (.gpr 1#5) = _
          rw [writeReg64_readReg64_diff s6 5#5 1#5 _ (by decide), hs6_eq]
          change (s5.writeReg64 (.gpr 5#5) _).readReg64 (.gpr 1#5) = _
          rw [writeReg64_readReg64_diff s5 5#5 1#5 _ (by decide), hs5_eq]
          change (s4.writeReg64 (.gpr 6#5) _).readReg64 (.gpr 1#5) = _
          rw [writeReg64_readReg64_diff s4 6#5 1#5 _ (by decide), hs4_eq]
          change (s3.writeReg64 (.gpr 5#5) _).readReg64 (.gpr 1#5) = _
          rw [writeReg64_readReg64_diff s3 5#5 1#5 _ (by decide), hs3_eq]
          change (s2.writeReg64 (.gpr 5#5) _).readReg64 (.gpr 1#5) = _
          rw [writeReg64_readReg64_diff s2 5#5 1#5 _ (by decide), hs2_eq, hs1_eq]
          change s.readReg64 (.gpr 1#5) = _; exact hs.x1
        x2 := by
          rw [hs10_eq, setPC_readReg64]
          rw [hs9_eq]; change (s8.writeReg64 (.gpr 4#5) _).readReg64 (.gpr 2#5) = _
          rw [writeReg64_readReg64_diff s8 4#5 2#5 _ (by decide), hs8_eq]
          change (s7.writeReg64 (.gpr 3#5) _).readReg64 (.gpr 2#5) = _
          rw [writeReg64_readReg64_diff s7 3#5 2#5 _ (by decide), hs7_eq]
          change (s6.writeReg64 (.gpr 5#5) _).readReg64 (.gpr 2#5) = _
          rw [writeReg64_readReg64_diff s6 5#5 2#5 _ (by decide), hs6_eq]
          change (s5.writeReg64 (.gpr 5#5) _).readReg64 (.gpr 2#5) = _
          rw [writeReg64_readReg64_diff s5 5#5 2#5 _ (by decide), hs5_eq]
          change (s4.writeReg64 (.gpr 6#5) _).readReg64 (.gpr 2#5) = _
          rw [writeReg64_readReg64_diff s4 6#5 2#5 _ (by decide), hs4_eq]
          change (s3.writeReg64 (.gpr 5#5) _).readReg64 (.gpr 2#5) = _
          rw [writeReg64_readReg64_diff s3 5#5 2#5 _ (by decide), hs3_eq]
          change (s2.writeReg64 (.gpr 5#5) _).readReg64 (.gpr 2#5) = _
          rw [writeReg64_readReg64_diff s2 5#5 2#5 _ (by decide), hs2_eq, hs1_eq]
          change s.readReg64 (.gpr 2#5) = _; exact hs.x2
        x3 := by
          rw [hs10_eq, setPC_readReg64]
          rw [hs9_eq]; change (s8.writeReg64 (.gpr 4#5) _).readReg64 (.gpr 3#5) = _
          rw [writeReg64_readReg64_diff s8 4#5 3#5 _ (by decide), hs8_eq]
          change (s7.writeReg64 (.gpr 3#5) _).readReg64 (.gpr 3#5) = _
          exact writeReg64_readReg64_same s7 3#5 (by decide) _
        x4 := by
          rw [hs10_eq, setPC_readReg64]
          rw [hs9_eq]; change (s8.writeReg64 (.gpr 4#5) _).readReg64 (.gpr 4#5) = _
          exact writeReg64_readReg64_same s8 4#5 (by decide) _
        sp := by rw [hs10_eq, setPC_sp]; exact hs9_sp
        x18 := by
          rw [hs10_eq, setPC_readReg64]
          rw [hs9_eq]; change (s8.writeReg64 (.gpr 4#5) _).readReg64 (.gpr 18#5) = _
          rw [writeReg64_readReg64_diff s8 4#5 18#5 _ (by decide), hs8_eq]
          change (s7.writeReg64 (.gpr 3#5) _).readReg64 (.gpr 18#5) = _
          rw [writeReg64_readReg64_diff s7 3#5 18#5 _ (by decide), hs7_eq]
          change (s6.writeReg64 (.gpr 5#5) _).readReg64 (.gpr 18#5) = _
          rw [writeReg64_readReg64_diff s6 5#5 18#5 _ (by decide), hs6_eq]
          change (s5.writeReg64 (.gpr 5#5) _).readReg64 (.gpr 18#5) = _
          rw [writeReg64_readReg64_diff s5 5#5 18#5 _ (by decide), hs5_eq]
          change (s4.writeReg64 (.gpr 6#5) _).readReg64 (.gpr 18#5) = _
          rw [writeReg64_readReg64_diff s4 6#5 18#5 _ (by decide), hs4_eq]
          change (s3.writeReg64 (.gpr 5#5) _).readReg64 (.gpr 18#5) = _
          rw [writeReg64_readReg64_diff s3 5#5 18#5 _ (by decide), hs3_eq]
          change (s2.writeReg64 (.gpr 5#5) _).readReg64 (.gpr 18#5) = _
          rw [writeReg64_readReg64_diff s2 5#5 18#5 _ (by decide), hs2_eq, hs1_eq]
          change s.readReg64 (.gpr 18#5) = _; exact hs.x18
        callee := fun r hr1 hr2 => by
          have hne : ∀ idx : BitVec 5, idx.toNat ≤ 6 → BitVec.ofNat 5 r ≠ idx := by
            intro idx hidx heq
            have hto : (BitVec.ofNat 5 r).toNat = idx.toNat := by rw [heq]
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hto
            omega
          rw [hs10_eq, setPC_readReg64]
          rw [hs9_eq]; change (s8.writeReg64 (.gpr 4#5) _).readReg64 (.gpr (BitVec.ofNat 5 r)) = _
          rw [writeReg64_readReg64_diff s8 4#5 _ _ (hne 4#5 (by decide)), hs8_eq]
          change (s7.writeReg64 (.gpr 3#5) _).readReg64 (.gpr (BitVec.ofNat 5 r)) = _
          rw [writeReg64_readReg64_diff s7 3#5 _ _ (hne 3#5 (by decide)), hs7_eq]
          change (s6.writeReg64 (.gpr 5#5) _).readReg64 (.gpr (BitVec.ofNat 5 r)) = _
          rw [writeReg64_readReg64_diff s6 5#5 _ _ (hne 5#5 (by decide)), hs6_eq]
          change (s5.writeReg64 (.gpr 5#5) _).readReg64 (.gpr (BitVec.ofNat 5 r)) = _
          rw [writeReg64_readReg64_diff s5 5#5 _ _ (hne 5#5 (by decide)), hs5_eq]
          change (s4.writeReg64 (.gpr 6#5) _).readReg64 (.gpr (BitVec.ofNat 5 r)) = _
          rw [writeReg64_readReg64_diff s4 6#5 _ _ (hne 6#5 (by decide)), hs4_eq]
          change (s3.writeReg64 (.gpr 5#5) _).readReg64 (.gpr (BitVec.ofNat 5 r)) = _
          rw [writeReg64_readReg64_diff s3 5#5 _ _ (hne 5#5 (by decide)), hs3_eq]
          change (s2.writeReg64 (.gpr 5#5) _).readReg64 (.gpr (BitVec.ofNat 5 r)) = _
          rw [writeReg64_readReg64_diff s2 5#5 _ _ (hne 5#5 (by decide)), hs2_eq, hs1_eq]
          change s.readReg64 (.gpr (BitVec.ofNat 5 r)) = _
          exact hs.callee r hr1 hr2
        x30 := by
          rw [hs10_eq, setPC_readReg64]
          rw [hs9_eq]; change (s8.writeReg64 (.gpr 4#5) _).readReg64 (.gpr 30#5) = _
          rw [writeReg64_readReg64_diff s8 4#5 30#5 _ (by decide), hs8_eq]
          change (s7.writeReg64 (.gpr 3#5) _).readReg64 (.gpr 30#5) = _
          rw [writeReg64_readReg64_diff s7 3#5 30#5 _ (by decide), hs7_eq]
          change (s6.writeReg64 (.gpr 5#5) _).readReg64 (.gpr 30#5) = _
          rw [writeReg64_readReg64_diff s6 5#5 30#5 _ (by decide), hs6_eq]
          change (s5.writeReg64 (.gpr 5#5) _).readReg64 (.gpr 30#5) = _
          rw [writeReg64_readReg64_diff s5 5#5 30#5 _ (by decide), hs5_eq]
          change (s4.writeReg64 (.gpr 6#5) _).readReg64 (.gpr 30#5) = _
          rw [writeReg64_readReg64_diff s4 6#5 30#5 _ (by decide), hs4_eq]
          change (s3.writeReg64 (.gpr 5#5) _).readReg64 (.gpr 30#5) = _
          rw [writeReg64_readReg64_diff s3 5#5 30#5 _ (by decide), hs3_eq]
          change (s2.writeReg64 (.gpr 5#5) _).readReg64 (.gpr 30#5) = _
          rw [writeReg64_readReg64_diff s2 5#5 30#5 _ (by decide), hs2_eq, hs1_eq]
          change s.readReg64 (.gpr 30#5) = _; exact hs.x30 }
    obtain ⟨f, evs_tail, hwalk_tail, hpc_f, hsp_f, hx0_f, hcal_f, hx18_f, hmem_f, hlen_tail,
      hacc_tail, htg_tail, hlow_tail⟩ :=
      run_loop e m a hProg hLoad hText hMkEv hMem hOutWrite hReadBits hApart hent
        rem (k + 1) s10 (by omega) hloop_next
    let iterEvs : List Event :=
      [e.mkEvent i3 s, e.mkEvent i4 s1, e.mkEvent i5 s2, e.mkEvent i6 s3, e.mkEvent i7 s4,
       e.mkEvent i8 s5, e.mkEvent i9 s6, e.mkEvent i10 s7, e.mkEvent i11 s8, e.mkEvent i12 s9]
    have hwalk : DWalk e.prog e.mkEvent 0 s f (iterEvs ++ evs_tail) :=
      dwalk_cons hs.running hf3 (by decide) rfl hs1
        (dwalk_cons hs1_run hf4 (by decide) rfl hs2
          (dwalk_cons hs2_run hf5 (by decide) rfl hs3
            (dwalk_cons hs3_run hf6 (by decide) rfl hs4
              (dwalk_cons hs4_run hf7 (by decide) rfl hs5
                (dwalk_cons hs5_run hf8 (by decide) rfl hs6
                  (dwalk_cons hs6_run hf9 (by decide) rfl hs7
                    (dwalk_cons hs7_run hf10 (by decide) rfl hs8
                      (dwalk_cons hs8_run hf11 (by decide) rfl hs9
                        (dwalk_cons hs9_run hf12 (by decide) rfl hs10 hwalk_tail)))))))))
    refine ⟨f, iterEvs ++ evs_tail, hwalk, hpc_f, hsp_f, hx0_f, hcal_f, hx18_f, hmem_f, ?_, ?_, ?_, ?_⟩
    · rw [List.length_append, hlen_tail]; change 10 + (10 * rem + 5) = 10 * (rem + 1) + 5; omega
    · rw [List.flatMap_append, hacc_tail]
      have hiter_acc : iterEvs.flatMap Event.accesses = [⟨false, addr (a.bits + k / 8), 1⟩] := by
        dsimp only [iterEvs]
        simp only [List.flatMap_cons, List.flatMap_nil, hMkEv, mkEv]
        have ha3 : dataAccesses i3 s = [] := rfl
        have ha4 : dataAccesses i4 s1 = [] := rfl
        have ha5 : dataAccesses i5 s2 = [] := rfl
        have ha6 : dataAccesses i6 s3 = [⟨false, addr (a.bits + k / 8), 1⟩] := by
          simp [dataAccesses, haddr6, MemWidth.bytes]
        have ha7 : dataAccesses i7 s4 = [] := rfl
        have ha8 : dataAccesses i8 s5 = [] := rfl
        have ha9 : dataAccesses i9 s6 = [] := rfl
        have ha10 : dataAccesses i10 s7 = [] := rfl
        have ha11 : dataAccesses i11 s8 = [] := rfl
        have ha12 : dataAccesses i12 s9 = [] := rfl
        rw [ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12]
        simp
      rw [hiter_acc]
      simp [loopAccesses]
    · intro ev hev
      rw [List.mem_append] at hev
      rcases hev with hhead | htail
      · dsimp only [iterEvs] at hhead
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hhead
        rcases hhead with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rw [hMkEv] <;> rfl
      · exact htg_tail ev htail
    · intro ev hev
      rw [List.mem_append] at hev
      rcases hev with hhead | htail
      · dsimp only [iterEvs] at hhead
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hhead
        rcases hhead with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rw [hMkEv, mkEv]
        · exact hs.sp
        · exact hs1_sp
        · exact hs2_sp
        · exact hs3_sp
        · exact hs4_sp
        · exact hs5_sp
        · exact hs6_sp
        · exact hs7_sp
        · exact hs8_sp
        · exact hs9_sp
      · exact hlow_tail ev htail

/-! ## Function Evaluation -/

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m) :
    ∃ f evs, DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) ∧
      Returned e f ∧
      (project e f evs).reads =
        ((([⟨false, addr a.length, 8⟩] ++ loopAccesses a 0 (u64At m a.length)) : List DataAccess).flatMap
          DataAccess.addresses).filter
            (fun p => !(decide (stack e p)) && !(decide (image e p))) ∧
      (project e f evs).writes =
        ((List.range 8).map fun j => addr a.out + BitVec.ofNat 64 j).filter
          (fun p => !(decide (stack e p)) && !(decide (image e p))) ∧
      (project e f evs).calls = [] ∧
      (project e f evs).steps = stepBound m a := by
  rcases hfix with ⟨hProg, hText, hMkEv, hOff⟩
  have hfitLen : Fits a.length 8 := hent.2.1
  have hfitBits : Fits a.bits (byteLen (u64At m a.length)) := hent.2.2.2.1
  have hfitOut : Fits a.out 8 := hent.2.2.2.2.2.1
  have hLoad0 : (Arm64.Program.ofWords e.base words0.toList).CodeLoaded e.state.mem := hProg ▸ hadm.loaded
  have hPc0 : e.state.pc = e.base + BitVec.ofNat 64 (4 * 0) := by rw [hadm.pc, hOff]
  have hX0 : e.state.readReg64 (.gpr 0#5) = addr a.bits := by
    simpa [argsList, GetSetBitCount.argsList, argReg] using
      hadm.argRegs 0 (by simp [argsList, GetSetBitCount.argsList])
  have hX1 : e.state.readReg64 (.gpr 1#5) = addr a.length := by
    simpa [argsList, GetSetBitCount.argsList, argReg] using
      hadm.argRegs 1 (by simp [argsList, GetSetBitCount.argsList])
  have hX2 : e.state.readReg64 (.gpr 2#5) = addr a.out := by
    simpa [argsList, GetSetBitCount.argsList, argReg] using
      hadm.argRegs 2 (by simp [argsList, GetSetBitCount.argsList])
  have hLenRead8 : e.state.mem.canRead (addr a.length) 8 = true := by
    apply canRead8_of_canRead1
    intro j hj
    apply hadm.readPerm
    right
    simpa using addr_within_sub hfitLen (off := 0) (by decide) hj
  have hReadBits : ∀ j < byteLen (u64At m a.length), e.state.mem.canRead (addr (a.bits + j)) 1 = true := by
    intro j hj
    apply hadm.readPerm
    left
    have hfitj : a.bits + j < 2 ^ 64 := by unfold Fits at hfitBits; omega
    have hto : (addr (a.bits + j)).toNat = a.bits + j := by
      simp only [Lantern.Reference.addr,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfitj]
    exact ⟨by rw [hto]; omega, by rw [hto]; omega⟩
  have hOutWrite8 : e.state.mem.canWrite (addr a.out) 8 = true := by
    apply canWrite8_of_canWrite1
    intro j hj
    refine (hadm.writePerm _ ?_).2
    change Within a.out 8 (addr a.out + BitVec.ofNat 64 j)
    simpa using addr_within_sub hfitOut (off := 0) (by decide) hj
  -- Step 0: ldr x1, [x1]
  have hf0 : e.prog.fetchMem e.state.mem e.state.pc = some i0 := by
    rw [hPc0, ← dec0]; exact fetchAt e e.state.mem 0 (by decide) hProg hLoad0
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst i0 e.state := ⟨_, rfl⟩
  have hRead64 : e.state.mem.readSized .X64 false (addr a.length) = BitVec.ofNat 64 (u64At m a.length) := by
    simp only [Arm64.Memory.readSized]
    apply BitVec.eq_of_toNat_eq
    have hlt64 : u64At m a.length < 2 ^ 64 := by
      rw [← read64_toNat_eq_u64At e.state.mem m hadm.memory a.length]
      exact (e.state.mem.read64 (addr a.length)).isLt
    rw [read64_toNat_eq_u64At e.state.mem m hadm.memory a.length,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  have hsp_align0 : checkAddrSPAligned e.state (.Offset (.gpr 1#5) 0#64) = true := rfl
  have hs1_eq : s1 =
      (e.state.writeReg64 (.gpr 1#5) (BitVec.ofNat 64 (u64At m a.length))).advancePC := by
    rw [hs1]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [execLdr, hsp_align0, Bool.not_true, Bool.false_eq_true, ite_false,
      evalAddrMode, hX1, BitVec.add_zero, MemWidth.bytes, hLenRead8, hRead64,
      Arm64.State.writeReg]
  have hs1_run : s1.status = .Running := by rw [hs1_eq]; exact hadm.running
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by
    rw [hs1_eq]; change e.state.pc + 4#64 = _; rw [hPc0, BitVec.add_assoc]; rfl
  have hs1_mem : s1.mem = e.state.mem := by rw [hs1_eq]; rfl
  have hs1_sp : s1.sp = e.state.sp := by rw [hs1_eq]; rfl
  -- Step 1: mov x3, #0
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [hs1_pc, hs1_mem, ← dec1]; exact fetchAt e e.state.mem 1 (by decide) hProg hLoad0
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  have hs2_eq : s2 = (s1.writeReg64 (.gpr 3#5) 0#64).advancePC :=
    hs2.trans (evalInst_movz0 e.prog (.gpr 3#5) s1)
  have hs2_run : s2.status = .Running := by rw [hs2_eq]; exact hs1_run
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by
    rw [hs2_eq]; change s1.pc + 4#64 = _; rw [hs1_pc, BitVec.add_assoc]; rfl
  have hs2_mem : s2.mem = e.state.mem := by rw [hs2_eq]; exact hs1_mem
  have hs2_sp : s2.sp = e.state.sp := by rw [hs2_eq]; exact hs1_sp
  -- Step 2: mov x4, #0
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    rw [hs2_pc, hs2_mem, ← dec2]; exact fetchAt e e.state.mem 2 (by decide) hProg hLoad0
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
  have hs3_eq : s3 = (s2.writeReg64 (.gpr 4#5) 0#64).advancePC :=
    hs3.trans (evalInst_movz0 e.prog (.gpr 4#5) s2)
  have hs3_loop : LoopState e m a 0 s3 :=
    { running := by rw [hs3_eq]; exact hs2_run
      pc := by rw [hs3_eq]; change s2.pc + 4#64 = _; rw [hs2_pc, BitVec.add_assoc]; rfl
      mem := by rw [hs3_eq]; exact hs2_mem
      x0 := by
        rw [hs3_eq]; change (s2.writeReg64 (.gpr 4#5) 0#64).readReg64 (.gpr 0#5) = _
        rw [writeReg64_readReg64_diff s2 4#5 0#5 _ (by decide), hs2_eq]
        change (s1.writeReg64 (.gpr 3#5) 0#64).readReg64 (.gpr 0#5) = _
        rw [writeReg64_readReg64_diff s1 3#5 0#5 _ (by decide), hs1_eq]
        change (e.state.writeReg64 (.gpr 1#5) _).readReg64 (.gpr 0#5) = _
        rw [writeReg64_readReg64_diff e.state 1#5 0#5 _ (by decide), hX0]
      x1 := by
        rw [hs3_eq]; change (s2.writeReg64 (.gpr 4#5) 0#64).readReg64 (.gpr 1#5) = _
        rw [writeReg64_readReg64_diff s2 4#5 1#5 _ (by decide), hs2_eq]
        change (s1.writeReg64 (.gpr 3#5) 0#64).readReg64 (.gpr 1#5) = _
        rw [writeReg64_readReg64_diff s1 3#5 1#5 _ (by decide), hs1_eq]
        change (e.state.writeReg64 (.gpr 1#5) _).readReg64 (.gpr 1#5) = _
        exact writeReg64_readReg64_same e.state 1#5 (by decide) _
      x2 := by
        rw [hs3_eq]; change (s2.writeReg64 (.gpr 4#5) 0#64).readReg64 (.gpr 2#5) = _
        rw [writeReg64_readReg64_diff s2 4#5 2#5 _ (by decide), hs2_eq]
        change (s1.writeReg64 (.gpr 3#5) 0#64).readReg64 (.gpr 2#5) = _
        rw [writeReg64_readReg64_diff s1 3#5 2#5 _ (by decide), hs1_eq]
        change (e.state.writeReg64 (.gpr 1#5) _).readReg64 (.gpr 2#5) = _
        rw [writeReg64_readReg64_diff e.state 1#5 2#5 _ (by decide), hX2]
      x3 := by
        rw [hs3_eq]; change (s2.writeReg64 (.gpr 4#5) 0#64).readReg64 (.gpr 3#5) = _
        rw [writeReg64_readReg64_diff s2 4#5 3#5 _ (by decide), hs2_eq]
        change (s1.writeReg64 (.gpr 3#5) 0#64).readReg64 (.gpr 3#5) = _
        rw [writeReg64_readReg64_same s1 3#5 (by decide) _, setBitCount_zero]
      x4 := by
        rw [hs3_eq]; change (s2.writeReg64 (.gpr 4#5) 0#64).readReg64 (.gpr 4#5) = _
        exact writeReg64_readReg64_same s2 4#5 (by decide) _
      sp := by rw [hs3_eq]; exact hs2_sp
      x18 := by
        rw [hs3_eq]; change (s2.writeReg64 (.gpr 4#5) 0#64).readReg64 (.gpr 18#5) = _
        rw [writeReg64_readReg64_diff s2 4#5 18#5 _ (by decide), hs2_eq]
        change (s1.writeReg64 (.gpr 3#5) 0#64).readReg64 (.gpr 18#5) = _
        rw [writeReg64_readReg64_diff s1 3#5 18#5 _ (by decide), hs1_eq]
        change (e.state.writeReg64 (.gpr 1#5) _).readReg64 (.gpr 18#5) = _
        exact writeReg64_readReg64_diff e.state 1#5 18#5 _ (by decide)
      callee := fun r hr1 hr2 => by
        have hne : ∀ idx : BitVec 5, idx.toNat ≤ 4 → BitVec.ofNat 5 r ≠ idx := by
          intro idx hidx heq
          have hto : (BitVec.ofNat 5 r).toNat = idx.toNat := by rw [heq]
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hto
          omega
        rw [hs3_eq]; change (s2.writeReg64 (.gpr 4#5) 0#64).readReg64 (.gpr (BitVec.ofNat 5 r)) = _
        rw [writeReg64_readReg64_diff s2 4#5 _ _ (hne 4#5 (by decide)), hs2_eq]
        change (s1.writeReg64 (.gpr 3#5) 0#64).readReg64 (.gpr (BitVec.ofNat 5 r)) = _
        rw [writeReg64_readReg64_diff s1 3#5 _ _ (hne 3#5 (by decide)), hs1_eq]
        change (e.state.writeReg64 (.gpr 1#5) _).readReg64 (.gpr (BitVec.ofNat 5 r)) = _
        exact writeReg64_readReg64_diff e.state 1#5 _ _ (hne 1#5 (by decide))
      x30 := by
        rw [hs3_eq]; change (s2.writeReg64 (.gpr 4#5) 0#64).readReg64 (.gpr 30#5) = _
        rw [writeReg64_readReg64_diff s2 4#5 30#5 _ (by decide), hs2_eq]
        change (s1.writeReg64 (.gpr 3#5) 0#64).readReg64 (.gpr 30#5) = _
        rw [writeReg64_readReg64_diff s1 3#5 30#5 _ (by decide), hs1_eq]
        change (e.state.writeReg64 (.gpr 1#5) _).readReg64 (.gpr 30#5) = _
        exact writeReg64_readReg64_diff e.state 1#5 30#5 _ (by decide) }
  have hApart : ∀ p, Within a.out 8 p → ¬image e p := fun p hw => hadm.dataApart p hw
  obtain ⟨f, evs_loop, hwalk_loop, hpc_f, hsp_f, hx0_f, hcal_f, hx18_f, hmem_f, hlen_loop,
    hacc_loop, htg_loop, hlow_loop⟩ :=
    run_loop e m a hProg hLoad0 hText hMkEv hadm.memory hOutWrite8 hReadBits hApart hent
      (u64At m a.length) 0 s3 (Nat.zero_add _) hs3_loop
  let evs : List Event := [e.mkEvent i0 e.state, e.mkEvent i1 s1, e.mkEvent i2 s2] ++ evs_loop
  have hwalk : DWalk e.prog e.mkEvent 0 e.state f evs :=
    dwalk_cons hadm.running hf0 (by decide) rfl hs1
      (dwalk_cons hs1_run hf1 (by decide) rfl hs2
        (dwalk_cons hs2_run hf2 (by decide) rfl hs3 hwalk_loop))
  have hacc_all : evs.flatMap Event.accesses =
      [(⟨false, addr a.length, 8⟩ : DataAccess)] ++ loopAccesses a 0 (u64At m a.length) ++
        [(⟨true, addr a.out, 8⟩ : DataAccess)] := by
    dsimp only [evs]
    rw [List.flatMap_append, hacc_loop]
    simp only [List.flatMap_cons, List.flatMap_nil, hMkEv, mkEv]
    have ha0 : dataAccesses i0 e.state = [⟨false, addr a.length, 8⟩] := by
      simp [dataAccesses, evalAddrMode, hX1, MemWidth.bytes]
    have ha1 : dataAccesses i1 s1 = [] := rfl
    have ha2 : dataAccesses i2 s2 = [] := rfl
    rw [ha0, ha1, ha2]
    simp
  have hreads_eq : (project e f evs).reads =
      ((([(⟨false, addr a.length, 8⟩ : DataAccess)] ++ loopAccesses a 0 (u64At m a.length))).flatMap
        DataAccess.addresses).filter
          (fun p => !(decide (stack e p)) && !(decide (image e p))) := by
    dsimp only [project, dataBytes]
    rw [hacc_all]
    have hfilt : ((([(⟨false, addr a.length, 8⟩ : DataAccess)] ++ loopAccesses a 0 (u64At m a.length) ++
        [(⟨true, addr a.out, 8⟩ : DataAccess)]).filter fun x => x.write == false)) =
        [⟨false, addr a.length, 8⟩] ++ loopAccesses a 0 (u64At m a.length) := by
      rw [List.filter_append, List.filter_append]
      have h1 : (([(⟨false, addr a.length, 8⟩ : DataAccess)].filter fun x => x.write == false)) =
          [⟨false, addr a.length, 8⟩] := rfl
      have h2 : ((loopAccesses a 0 (u64At m a.length)).filter fun x => x.write == false) =
          loopAccesses a 0 (u64At m a.length) := by
        rw [List.filter_eq_self]
        intro acc hacc
        rw [(loopAccesses_within a (u64At m a.length) hfitBits (u64At m a.length) 0
          (Nat.zero_add _) acc hacc).1]
        rfl
      have h3 : (([(⟨true, addr a.out, 8⟩ : DataAccess)].filter fun x => x.write == false)) = [] := rfl
      rw [h1, h2, h3, List.append_nil]
    rw [hfilt]
  have hwrites_eq : (project e f evs).writes =
      ((List.range 8).map fun j => addr a.out + BitVec.ofNat 64 j).filter
        (fun p => !(decide (stack e p)) && !(decide (image e p))) := by
    dsimp only [project, dataBytes]
    rw [hacc_all]
    have hfilt : ((([(⟨false, addr a.length, 8⟩ : DataAccess)] ++ loopAccesses a 0 (u64At m a.length) ++
        [(⟨true, addr a.out, 8⟩ : DataAccess)]).filter fun x => x.write == true)) =
        [⟨true, addr a.out, 8⟩] := by
      rw [List.filter_append, List.filter_append]
      have h1 : (([(⟨false, addr a.length, 8⟩ : DataAccess)].filter fun x => x.write == true)) = [] := rfl
      have h2 : ((loopAccesses a 0 (u64At m a.length)).filter fun x => x.write == true) = [] := by
        rw [List.filter_eq_nil_iff]
        intro acc hacc
        rw [(loopAccesses_within a (u64At m a.length) hfitBits (u64At m a.length) 0
          (Nat.zero_add _) acc hacc).1]
        decide
      have h3 : (([(⟨true, addr a.out, 8⟩ : DataAccess)].filter fun x => x.write == true)) =
          [⟨true, addr a.out, 8⟩] := rfl
      rw [h1, h2, h3]; rfl
    rw [hfilt]
    simp [DataAccess.addresses]
  have hcalls_nil : (project e f evs).calls = [] := by
    dsimp only [project]
    apply calls_eq_nil_of_all
    intro ev hev
    dsimp only [evs] at hev
    rw [List.mem_append] at hev
    rcases hev with hhead | htail
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hhead
      rcases hhead with rfl | rfl | rfl <;> rw [hMkEv] <;> rfl
    · exact htg_loop ev htail
  have hsteps_eq : (project e f evs).steps = stepBound m a := by
    dsimp only [project, stepBound, evs]
    rw [List.length_append, hlen_loop]
    change 3 + (10 * u64At m a.length + 5) = 10 * u64At m a.length + 8
    omega
  have hcnt_lt64 : setBitCount m a.bits (u64At m a.length) < 2 ^ 64 := by
    have hle := setBitCount_le m a.bits (u64At m a.length)
    have hn63 := hent.2.2.1
    omega
  refine ⟨f, evs, hwalk, ?_, ⟨hpc_f, hsp_f, hcal_f, hx18_f⟩, hreads_eq, hwrites_eq, hcalls_nil, hsteps_eq⟩
  refine
    { result := ?_
      writes := ?_
      reads := ?_
      unchanged := ?_
      rollback := ?_
      noFailedEffects := ?_
      calls := ?_
      stack := ?_
      steps := ?_
      effects := ?_ }
  · refine ⟨by dsimp only [project]; rw [hx0_f]; rfl, hcnt_lt64, ?_⟩
    dsimp only [project]
    rw [hmem_f, readLE_write64 e.state.mem a.out _ hfitOut, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hcnt_lt64]
  · intro p hp
    rw [hwrites_eq, List.mem_filter] at hp
    rcases hp with ⟨hp', _⟩
    simp only [List.mem_map, List.mem_range] at hp'
    rcases hp' with ⟨j, hj, rfl⟩
    exact Or.inl (by change Within a.out 8 _; simpa using addr_within_sub hfitOut (off := 0) (by decide) hj)
  · intro p hp
    rw [hreads_eq, List.mem_filter] at hp
    rcases hp with ⟨hp', _⟩
    simp only [List.mem_flatMap, List.mem_append, List.mem_singleton] at hp'
    rcases hp' with ⟨acc, rfl | hloop, hpa⟩
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpa
      rcases hpa with ⟨j, hj, rfl⟩
      exact Or.inl (Or.inr (by simpa using addr_within_sub hfitLen (off := 0) (by decide) hj))
    · exact Or.inl (Or.inl ((loopAccesses_within a (u64At m a.length) hfitBits
        (u64At m a.length) 0 (Nat.zero_add _) acc hloop).2 p hpa))
  · intro p hnw _ _
    dsimp only [project]
    rw [hmem_f, read8_write64_outside e.state.mem a.out hfitOut _ p hnw, hadm.memory p]
  · intro _ p hp; exact False.elim hp
  · intro _; rfl
  · intro c hc; rw [hcalls_nil] at hc; exact absurd hc List.not_mem_nil
  · dsimp only [project]
    rw [stackUse_eq_zero_of_sp]
    · exact Nat.zero_le _
    · intro ev hev
      dsimp only [evs] at hev
      rw [List.mem_append] at hev
      rcases hev with hhead | htail
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hhead
        rcases hhead with rfl | rfl | rfl
        · rw [hMkEv]; rfl
        · rw [hMkEv, mkEv]; exact hs1_sp
        · rw [hMkEv, mkEv]; exact hs2_sp
      · exact hlow_loop ev htail
  · rw [hsteps_eq]
  · rfl

/-! ## Top-Level Verification Theorems -/

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm⟩
  obtain ⟨f, evs, hwalk, hguar, hret, _, _, _, _⟩ := eval_fn e m a hent hfix hadm
  refine ⟨⟨f, project e f evs, evs, hwalk, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hw', hproj⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hw'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1⟩ ⟨hfix2, hadm2⟩ hpub hnonsec hex1 hex2
  obtain ⟨f1', evs1', hw1', _, _, hrd1, hwr1, hcalls1, hsteps1⟩ := eval_fn e₁ m₁ a hent1 hfix1 hadm1
  obtain ⟨f2', evs2', hw2', _, _, hrd2, hwr2, hcalls2, hsteps2⟩ := eval_fn e₂ m₂ a hent2 hfix2 hadm2
  rcases hex1 with ⟨evs1, hw1, hr1⟩
  rcases hex2 with ⟨evs2, hw2, hr2⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw1' hw1
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw2' hw2
  rw [hr1, hr2]
  have hn_eq : u64At m₁ a.length = u64At m₂ a.length := by
    apply u64At_eq_u64At_of_eq m₁ m₂ a.length
    intro j hj
    have hw : Within a.length 8 (addr (a.length + j)) := by
      have hfit := hent1.2.1
      have hto : (addr (a.length + j)).toNat = a.length + j := by
        unfold Fits at hfit
        simp only [Lantern.Reference.addr,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.length + j < 2 ^ 64)]
      exact ⟨by rw [hto]; omega, by rw [hto]; omega⟩
    exact hnonsec (addr (a.length + j)) (Or.inr hw) (fun h => h)
  rcases hpub with ⟨hbase, htext, _, hstkBytes, _, hsp, _⟩
  have hstk_eq : ∀ p, stack e₁ p ↔ stack e₂ p := fun p => by simp [stack, hsp, hstkBytes]
  have himg_eq : ∀ p, image e₁ p ↔ image e₂ p := fun p => by simp [image, hbase, htext]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hrd1, hrd2, hn_eq]
    apply List.filter_congr
    intro p _
    congr 1
    · exact congrArg (fun b => !b) (decide_eq_decide.mpr (hstk_eq p))
    · exact congrArg (fun b => !b) (decide_eq_decide.mpr (himg_eq p))
  · rw [hwr1, hwr2]
    apply List.filter_congr
    intro p _
    congr 1
    · exact congrArg (fun b => !b) (decide_eq_decide.mpr (hstk_eq p))
    · exact congrArg (fun b => !b) (decide_eq_decide.mpr (himg_eq p))
  · rw [hcalls1, hcalls2]
  · rfl
  · rw [hsteps1, hsteps2, stepBound, stepBound, hn_eq]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let base : BitVec 64 := 0x400000#64
  let sp : BitVec 64 := 0x300000#64
  let a : Args := ⟨0x100000, 0x101000, 0x200000⟩
  let prog := Arm64.Program.ofWords base words0.toList
  let codeMem := mkCodeMem base prog
  let mem : Arm64.Memory :=
    { cells := fun p =>
        if (0x100000 ≤ p.toNat ∧ p.toNat < 0x100001) ∨
           (0x101000 ≤ p.toNat ∧ p.toNat < 0x101008) ∨
           (0x200000 ≤ p.toNat ∧ p.toNat < 0x200008) then
          some (some Perm.rw, 0#8)
        else
          codeMem.cells p }
  have hcode : prog.CodeLoaded mem := by
    have hcm : prog.CodeLoaded codeMem := mkCodeMem_codeLoaded base words0 (by decide) (by decide)
    unfold Arm64.Program.CodeLoaded at hcm ⊢
    refine ⟨hcm.1, hcm.2.1, fun i hi => ?_⟩
    have hc := hcm.2.2 i hi
    have hcl : prog.code.length = 64 := by
      dsimp only [prog]; rw [ofWords_code_length, Array.length_toList, words0_size]
    rw [hcl] at hi
    have hnot : ¬((0x100000 ≤ (prog.base + BitVec.ofNat 64 i).toNat ∧
        (prog.base + BitVec.ofNat 64 i).toNat < 0x100001) ∨
        (0x101000 ≤ (prog.base + BitVec.ofNat 64 i).toNat ∧
        (prog.base + BitVec.ofNat 64 i).toNat < 0x101008) ∨
        (0x200000 ≤ (prog.base + BitVec.ofNat 64 i).toNat ∧
        (prog.base + BitVec.ofNat 64 i).toNat < 0x200008)) := by
      have hpn : (prog.base + BitVec.ofNat 64 i).toNat = 0x400000 + i := by
        change (base + BitVec.ofNat 64 i).toNat = 0x400000 + i
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, base]
        rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt (by decide : 0x400000 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 0x400000 + i < 2 ^ 64)]
      rw [hpn]; omega
    simp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree,
      mem, hnot, ite_false] at hc ⊢
    exact hc
  let st : Arm64.State :=
    { pc := base
      sp := sp
      regs := (((RegFile.empty.write 0#5 (addr a.bits)).write 1#5 (addr a.length)).write 2#5 (addr a.out))
      mem := mem
      status := .Running }
  let e : Env :=
    { state := st
      prog := prog
      base := base
      textBytes := 4 * words0.size
      calleeName := fun _ => ""
      mkEvent := mkEv
      stackBytes := 0
      entryOffset := 0 }
  have hlen0 : u64At mem.read8 a.length = 0 := by
    apply readLE_zero_of mem.read8 a.length 8
    intro j hj
    have hpn : (addr (a.length + j)).toNat = 0x101000 + j := by
      dsimp [a, Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hin : 0x101000 ≤ (addr (a.length + j)).toNat ∧ (addr (a.length + j)).toNat < 0x101008 := by
      rw [hpn]; omega
    change (match mem.cells (addr (a.length + j)) with | some (_, b) => b | none => 0#8) = 0#8
    have hcell : mem.cells (addr (a.length + j)) = some (some Perm.rw, 0#8) := by
      dsimp only [mem]; split; · rfl
      · next h => exact absurd (Or.inr (Or.inl hin)) h
    rw [hcell]
  refine ⟨e, mem.read8, a,
    ⟨by decide, by unfold Fits; decide, by rw [hlen0]; decide,
     by rw [hlen0]; unfold byteLen Fits; decide,
     by decide, by unfold Fits; decide,
     by rw [hlen0]; unfold Apart byteLen; dsimp [a]; omega,
     by unfold Apart; dsimp [a]; omega⟩,
    ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  refine
    { loaded := hcode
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
        | n + 3 => simp [argsList, GetSetBitCount.argsList] at hi
      argFit := fun x hx => by
        unfold argsList GetSetBitCount.argsList at hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> decide
      spAligned := by decide
      stackBytes := rfl
      stackRoom := by decide
      stackApart := fun p hp => by
        simp only [stack, e, st, sp] at hp
        have hsp0 : (0x300000#64 : BitVec 64).toNat = 0x300000 := rfl
        rw [hsp0] at hp; omega
      dataApart := fun p ⟨h1, h2⟩ => by
        simp only [image, Within, e, base] at *
        have hb : (0x400000#64 : BitVec 64).toNat = 0x400000 := rfl
        rw [hb]; dsimp [a] at h1 h2; omega
      stackPerm := fun p hp => by
        simp only [stack, e, st, sp] at hp
        have hsp0 : (0x300000#64 : BitVec 64).toNat = 0x300000 := rfl
        rw [hsp0] at hp; omega
      readPerm := fun p hp => by
        dsimp only [spec, GetSetBitCount.spec, readable] at hp
        rw [hlen0] at hp
        have hrange : (0x100000 ≤ p.toNat ∧ p.toNat < 0x100001) ∨
            (0x101000 ≤ p.toNat ∧ p.toNat < 0x101008) := by
          rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; dsimp only [a, byteLen] at h1 h2; omega
          · right; dsimp only [a] at h1 h2; exact ⟨h1, h2⟩
        have hm : mem.perm p = some Perm.rw ∧ mem.isLazyFree p = false := by
          rcases hrange with h1 | h2
          · simp [Arm64.Memory.perm, Arm64.Memory.isLazyFree, mem, h1]; exact ⟨rfl, rfl⟩
          · simp [Arm64.Memory.perm, Arm64.Memory.isLazyFree, mem, h2]; exact ⟨rfl, rfl⟩
        simp [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
          e, st, hm.1, hm.2, Perm.rw]
      writePerm := fun p hp => by
        obtain ⟨h1, h2⟩ := hp
        have hrange : 0x200000 ≤ p.toNat ∧ p.toNat < 0x200008 := by dsimp only [a] at h1 h2; exact ⟨h1, h2⟩
        have hm : mem.perm p = some Perm.rw ∧ mem.isLazyFree p = false := by
          simp [Arm64.Memory.perm, Arm64.Memory.isLazyFree, mem, hrange]; exact ⟨rfl, rfl⟩
        simp [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
          Arm64.Memory.allNoLazyFree, e, st, hm.1, hm.2, Perm.rw] }

end Lantern.ARM64.lantern_get_set_bit_count
