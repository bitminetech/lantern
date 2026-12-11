import LanternReference.GetCommitteeIndices
import LanternModels.ARM64.lantern_get_committee_indicesImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
ARM64 (`Armv8.0-A`, AAPCS64) formal verification (`equal`, `publicTrace`, `nonVacuity`) for
`lantern_get_committee_indices` (`fork` object, 80 bytes = 20 words, presets `mainnet` and
`minimal`, forks `electra`..`gloas`, all 3 OSes `linux`/`windows`/`macos`).
-/
namespace Lantern.Proofs.ARM64.lantern_get_committee_indices

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_get_committee_indices
open Lantern.Reference
open Lantern.Reference.GetCommitteeIndices
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.GetCommitteeIndices.spec

def argsList (a : Args) : List Nat :=
  Lantern.Reference.GetCommitteeIndices.argsList a

def presetWords : Preset → Array (BitVec 32)
  | .mainnet => words0
  | .minimal => words1

def presetTextBytes : Preset → Nat := fun _ => 80

private theorem presetWords_size (p : Preset) : (presetWords p).size = 20 := by
  cases p <;> decide

private theorem relocs_empty : relocations0 = [] ∧ relocations1 = [] := ⟨rfl, rfl⟩

/-! ### Decoded Machine Instructions -/

private def w0  : BitVec 32 := 0xd2800302#32
private def w1  : BitVec 32 := 0xf9000422#32
private def w2  : BitVec 32 := 0x91006022#32
private def w3  : BitVec 32 := 0xd2800003#32
private def wm4 : BitVec 32 := 0xf101007f#32
private def wn4 : BitVec 32 := 0xf100107f#32
private def w5  : BitVec 32 := 0x54000122#32
private def w6  : BitVec 32 := 0xd343fc64#32
private def w7  : BitVec 32 := 0x38646804#32
private def w8  : BitVec 32 := 0x92400865#32
private def w9  : BitVec 32 := 0x1ac52484#32
private def w10 : BitVec 32 := 0x36000044#32
private def w11 : BitVec 32 := 0xf8008443#32
private def w12 : BitVec 32 := 0x91000463#32
private def w13 : BitVec 32 := 0x17fffff7#32
private def w14 : BitVec 32 := 0x91006023#32
private def w15 : BitVec 32 := 0xcb030042#32
private def w16 : BitVec 32 := 0xd343fc42#32
private def w17 : BitVec 32 := 0xf9000822#32
private def w18 : BitVec 32 := 0xd2800000#32
private def w19 : BitVec 32 := 0xd65f03c0#32

private def i0  : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 2#5) 0x0018#16 0
private def i1  : Arm64.Instr := .str .X64 (.gpr 2#5) (.Offset (.gpr 1#5) 8#64)
private def i2  : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 2#5) (.gpr 1#5) 0x018#12 false
private def i3  : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 3#5) 0#16 0
private def im4 : Arm64.Instr := .addSubImm .W64 .SUBS .xzr (.gpr 3#5) 0x040#12 false
private def in4 : Arm64.Instr := .addSubImm .W64 .SUBS .xzr (.gpr 3#5) 0x004#12 false
private def i4 (p : Preset) : Arm64.Instr := match p with | .mainnet => im4 | .minimal => in4
private def i5  : Arm64.Instr := .bCond .CS 0x24#64
private def i6  : Arm64.Instr := .bitfield .W64 .UBFM (.gpr 4#5) (.gpr 3#5) 3 63
private def i7  : Arm64.Instr := .ldr .W32 .B8 false (.gpr 4#5) (.RegOffset (.gpr 0#5) (.gpr 4#5) .UXTX 0)
private def i8  : Arm64.Instr := .logicalImm .W64 .AND (.gpr 5#5) (.gpr 3#5) 7#64
private def i9  : Arm64.Instr := .dataProc2 .W32 .LSRV (.gpr 4#5) (.gpr 4#5) (.gpr 5#5)
private def i10 : Arm64.Instr := .tbz .W32 false (.gpr 4#5) 0 8#64
private def i11 : Arm64.Instr := .str .X64 (.gpr 3#5) (.PostIndex (.gpr 2#5) 8#64)
private def i12 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 3#5) (.gpr 3#5) 1#12 false
private def i13 : Arm64.Instr := .b 0xffffffffffffffdc#64
private def i14 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 3#5) (.gpr 1#5) 0x018#12 false
private def i15 : Arm64.Instr := .addSubShift .W64 .SUB (.gpr 2#5) (.gpr 2#5) (.gpr 3#5) .LSL 0
private def i16 : Arm64.Instr := .bitfield .W64 .UBFM (.gpr 2#5) (.gpr 2#5) 3 63
private def i17 : Arm64.Instr := .str .X64 (.gpr 2#5) (.Offset (.gpr 1#5) 0x10#64)
private def i18 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def i19 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec0  : Arm64.decode w0  = some i0  := by decide
private theorem dec1  : Arm64.decode w1  = some i1  := by decide
private theorem dec2  : Arm64.decode w2  = some i2  := by decide
private theorem dec3  : Arm64.decode w3  = some i3  := by decide
private theorem decm4 : Arm64.decode wm4 = some im4 := by decide
private theorem decn4 : Arm64.decode wn4 = some in4 := by decide
private theorem dec5  : Arm64.decode w5  = some i5  := by decide
private theorem dec6  : Arm64.decode w6  = some i6  := by decide
private theorem dec7  : Arm64.decode w7  = some i7  := by decide
private theorem dec8  : Arm64.decode w8  = some i8  := by decide
private theorem dec9  : Arm64.decode w9  = some i9  := by decide
private theorem dec10 : Arm64.decode w10 = some i10 := by decide
private theorem dec11 : Arm64.decode w11 = some i11 := by decide
private theorem dec12 : Arm64.decode w12 = some i12 := by decide
private theorem dec13 : Arm64.decode w13 = some i13 := by decide
private theorem dec14 : Arm64.decode w14 = some i14 := by decide
private theorem dec15 : Arm64.decode w15 = some i15 := by decide
private theorem dec16 : Arm64.decode w16 = some i16 := by decide
private theorem dec17 : Arm64.decode w17 = some i17 := by decide
private theorem dec18 : Arm64.decode w18 = some i18 := by decide
private theorem dec19 : Arm64.decode w19 = some i19 := by decide

private theorem word_at (p : Preset) (k : Nat) (hk : k < 20) :
    (presetWords p)[k]'(by rw [presetWords_size]; exact hk) =
      match k with
      | 0 => w0 | 1 => w1 | 2 => w2 | 3 => w3
      | 4 => match p with | .mainnet => wm4 | .minimal => wn4
      | 5 => w5 | 6 => w6 | 7 => w7 | 8 => w8 | 9 => w9
      | 10 => w10 | 11 => w11 | 12 => w12 | 13 => w13 | 14 => w14
      | 15 => w15 | 16 => w16 | 17 => w17 | 18 => w18 | _ => w19 := by
  cases p <;>
    rcases (by omega :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨
      k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
      k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨
      k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem dec4 (p : Preset) :
    Arm64.decode ((presetWords p)[4]'(by rw [presetWords_size]; omega)) = some (i4 p) := by
  cases p <;> first | exact decm4 | exact decn4

/-! ### Contract Machine & Step Bound -/

def mkEv (inst : Arm64.Instr) (s : Arm64.State) : Event :=
  { pc := s.pc
    low := s.sp
    accesses := dataAccesses inst s
    target := match inst with
      | .bl offset => some (s.pc + offset)
      | .blr rn => some (s.readReg64 rn)
      | _ => none }

def HasImage (e : Env) (p : Preset) : Prop :=
  e.prog = Arm64.Program.ofWords e.base (presetWords p).toList ∧
  e.textBytes = presetTextBytes p ∧
  e.mkEvent = mkEv ∧
  e.entryOffset = 0

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.ARM64.Contract.machine spec argsList (fun _ => True)
  { base with
    admissible := fun e m a =>
      HasImage e a.preset ∧
      Admissible (argsList a) (spec.stackBound .arm64 m a)
        (spec.readable m a) (spec.writable m a) e m }

def stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat :=
  12 + 10 * maxCommitteesPerSlot a.preset

/-! ### Bit, Memory & Arithmetic Helpers -/

private theorem regFile_read_write_ne (rf : RegFile) {i j : BitVec 5} (v : BitVec 64) (h : i ≠ j) :
    (rf.write j v).read i = rf.read i := by
  simp [RegFile.read, RegFile.write, h]

private theorem regFile_read_write_same (rf : RegFile) (i : BitVec 5) (v : BitVec 64) :
    (rf.write i v).read i = v := by
  simp [RegFile.read, RegFile.write]

private theorem maxCommittees_le_64 (p : Preset) : maxCommitteesPerSlot p ≤ 64 := by
  rw [maxCommitteesPerSlot_eq]; cases p <;> decide

private theorem idx_div_8_lt (p : Preset) (idx : Nat) (h : idx < maxCommitteesPerSlot p) :
    idx / 8 < committeeBitsBytes p := by
  cases hpr : p <;> simp [maxCommitteesPerSlot_eq, committeeBitsBytes_eq, hpr] at h ⊢ <;> omega

private theorem readLE_eq_of_agree (m1 m2 : Lantern.Reference.Memory) (a n : Nat)
    (h : ∀ k < n, m1 (addr (a + k)) = m2 (addr (a + k))) :
    readLE m1 a n = readLE m2 a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    unfold readLE byteAt
    have h0 := h 0 (by omega)
    simp only [Nat.add_zero] at h0
    have hrest := ih (a + 1) (fun k hk => by
      have h1 := h (k + 1) (by omega)
      rwa [show a + (k + 1) = a + 1 + k by omega] at h1)
    rw [h0, hrest]

private theorem codeLoaded_write64_outside {prog : Arm64.Program} {base : BitVec 64} {mem : Arm64.Memory}
    (hcl : prog.CodeLoaded mem) (hbase : prog.base = base) (hlen : prog.code.length = 80)
    (a : Nat) (v : BitVec 64) (hfit : Fits a 8)
    (hapart : ∀ p, Within a 8 p → ¬Within base.toNat 80 p) :
    prog.CodeLoaded (mem.write64 (addr a) v) := by
  unfold Arm64.Program.CodeLoaded at hcl ⊢
  rcases hcl with ⟨hb, hn, hbytes⟩
  refine ⟨hb, hn, fun i hi => ?_⟩
  have hnot : ¬Within a 8 (prog.base + BitVec.ofNat 64 i) := by
    intro hw
    apply hapart _ hw
    unfold Within
    have hlen_lt : prog.base.toNat + i < 2 ^ 64 := by omega
    rw [← hbase, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt hlen_lt]
    rw [hlen] at hi
    exact ⟨Nat.le_add_right _ _, by omega⟩
  obtain ⟨hr, hp, hl⟩ := hbytes i hi
  exact ⟨by rw [read8_write64_outside mem a hfit v _ hnot, hr],
    by rw [perm_write64, hp],
    isLazyFree_write64_false _ _ _ _ hl⟩

private theorem canWrite8_of_within (m : Arm64.Memory) (a : Nat)
    (h : ∀ p, Within a 8 p → m.canRead p 1 = true ∧ m.canWrite p 1 = true)
    (hfit : Fits a 8) :
    m.canWrite (addr a) 8 = true := by
  apply canWrite8_of_canWrite1
  intro j hj
  exact (h _ (addr_within_sub hfit (off := 0) (by omega) hj)).2

private theorem canWrite_perm_write64 (m : Arm64.Memory) (a : Nat) (v : BitVec 64) (p : BitVec 64) :
    (m.canRead p 1 = true → (m.write64 (addr a) v).canRead p 1 = true) ∧
    (m.canWrite p 1 = true → (m.write64 (addr a) v).canWrite p 1 = true) := by
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
    Arm64.Memory.allNoLazyFree, perm_write64, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true']
  exact ⟨fun ⟨hp, hl⟩ => ⟨hp, isLazyFree_write64_false _ _ _ _ hl⟩, fun hw => hw⟩

private theorem readLE_lt_pow (m : Lantern.Reference.Memory) (a n : Nat) :
    readLE m a n < 2 ^ (8 * n) := by
  induction n generalizing a with
  | zero => simp [readLE]
  | succ n ih =>
    unfold readLE byteAt
    have hb : ({ toBitVec := m (addr a) } : UInt8).toNat < 256 := UInt8.toNat_lt _
    have hr := ih (a + 1)
    rw [show 8 * (n + 1) = 8 + 8 * n by omega, Nat.pow_add]
    omega

private theorem readReg64_advancePC (s : Arm64.State) (r : Arm64.Reg) :
    s.advancePC.readReg64 r = s.readReg64 r := rfl

private theorem calls_append (e : Contract.Env) (l1 l2 : List Event) :
    calls e (l1 ++ l2) = calls e l1 ++ calls e l2 := by
  simp [calls, List.filterMap_append]

private theorem stackUse_append (e : Contract.Env) (l1 l2 : List Event)
    (h1 : stackUse e l1 = 0) : stackUse e (l1 ++ l2) = stackUse e l2 := by
  simp only [stackUse, List.map_append, List.foldl_append]
  change (List.map (fun ev => (e.state.sp - ev.low).toNat) l2).foldl max (stackUse e l1) = _
  rw [h1]

private theorem cmp_cs_flag (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  unfold AddWithCarry64
  dsimp only
  change (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).msb = decide (y.toNat ≤ x.toNat)
  rw [BitVec.msb_eq_decide]
  have hx := x.isLt
  have hy := y.isLt
  have hnot : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := by rw [BitVec.toNat_not]
  have hy65 : ((~~~y).setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat := by
    rw [BitVec.toNat_setWidth, hnot, Nat.mod_eq_of_lt (by omega)]
  have hx65 : (x.setWidth 65).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hsum : (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).toNat =
      1 + (2 ^ 64 - 1 - y.toNat + x.toNat) := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hy65, hx65, show (1#65 : BitVec 65).toNat = 1 from rfl]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hsum]
  by_cases hle : y.toNat ≤ x.toNat
  · simp [hle]; omega
  · simp [hle]; omega

private theorem evalBitfield_ubfm_3_63 (dst src : BitVec 64) :
    evalBitfield .W64 .UBFM dst src 3 63 = src >>> 3 := by
  simp only [evalBitfield]
  have h : (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM) = true := rfl
  rw [h]
  simp only [Bool.true_and, beq_self_eq_true, ↓reduceIte]

private theorem extendVal_uxtx_0 (v : BitVec 64) :
    extendVal .W64 v .UXTX 0 = v := by
  simp [extendVal]

private theorem lsrv_bit_0 (b : BitVec 8) (shift : Nat) (hs : shift < 8) :
    ((shift32 ((b.zeroExtend 64).truncate 32) .LSR ((BitVec.ofNat 64 shift).truncate 32).toNat).zeroExtend 64).getLsbD 0 =
      b.getLsbD shift := by
  simp only [shift32, BitVec.truncate, BitVec.zeroExtend]
  have hmod : (BitVec.setWidth 32 (BitVec.ofNat 64 shift)).toNat % 32 = shift := by
    simp [BitVec.toNat_ofNat]; omega
  rw [hmod]
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, Nat.add_zero,
    show 0 < 64 by decide, decide_true, Bool.true_and]
  have hs32 : decide (shift < 32) = true := decide_eq_true (by omega)
  have hs64 : decide (shift < 64) = true := decide_eq_true (by omega)
  rw [hs32, hs64]
  rfl

private theorem bv64_and_7_eq (idx : Nat) (_hidx : idx < 64) :
    BitVec.ofNat 64 idx &&& 7#64 = BitVec.ofNat 64 (idx % 8) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hk, decide_true, Bool.true_and]
  have hk3 : k < 3 ∨ 3 ≤ k := by omega
  rcases hk3 with hk3 | hk3
  · have h7 : (7 : Nat).testBit k = true := by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> decide
    have hmod : (idx % 8).testBit k = idx.testBit k := by
      rw [show (8 : Nat) = 2 ^ 3 by decide, Nat.testBit_mod_two_pow, decide_eq_true hk3, Bool.true_and]
    rw [h7, Bool.and_true, hmod]
  · have h7 : (7 : Nat).testBit k = false := by
      have : 7 < 2 ^ k := Nat.lt_of_lt_of_le (by decide : 7 < 2 ^ 3) (Nat.pow_le_pow_right (by decide) hk3)
      exact Nat.testBit_lt_two_pow this
    have hmod : (idx % 8).testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt idx (by decide : 8 > 0))
        (Nat.pow_le_pow_right (by decide : 0 < 2) hk3))
    rw [h7, Bool.and_false, hmod]

private theorem sub_offset_u64 (base len : Nat) (_hlen : 8 * len < 2 ^ 64) :
    BitVec.ofNat 64 (base + 8 * len) - BitVec.ofNat 64 base = BitVec.ofNat 64 (8 * len) := by
  rw [BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]

private theorem sub65_eq_sub64 (x y : BitVec 64) :
    BitVec.truncate 64 (1#65 + ((~~~x).setWidth 65 + y.setWidth 65)) = y - x := by
  bv_omega

private theorem dwalk_step_nc {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s f : Arm64.State} {i : Arm64.Instr} {evs : List Event}
    (hrun : s.status = .Running) (hf : prog.fetchMem s.mem s.pc = some i)
    (hnc : isCall i = false) (hnr : isReturn i = false)
    (rest : DWalk prog mkEv 0 (prog.evalInst i s) f evs) :
    DWalk prog mkEv 0 s f (mkEv i s :: evs) := by
  have hd : depthAfter i 0 = 0 := by simp [depthAfter, hnc, hnr]
  exact .step hrun hf (fun h => by simp [hnr] at h) (by rw [hd]; exact rest)

private theorem readReg32_gpr (s : Arm64.State) (r : BitVec 5) (hr : r ≠ 31#5) :
    s.readReg32 (.gpr r) = (s.readReg64 (.gpr r)).truncate 32 := by
  simp [Arm64.State.readReg32, Arm64.State.readReg64, hr]

private theorem readReg64_setPC (s : Arm64.State) (pc : BitVec 64) (r : Arm64.Reg) :
    (s.setPC pc).readReg64 r = s.readReg64 r := rfl

private theorem readReg64_setMem (s : Arm64.State) (mem : Arm64.Memory) (r : Arm64.Reg) :
    (s.setMem mem).readReg64 r = s.readReg64 r := rfl

private theorem fetch_at (e : Env) (p : Preset) (mem : Arm64.Memory)
    (himg : e.prog = Arm64.Program.ofWords e.base (presetWords p).toList)
    (hload : e.prog.CodeLoaded mem) (k : Nat) (hk : k < 20) :
    e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * k)) =
      Arm64.decode ((presetWords p)[k]'(by rw [presetWords_size]; exact hk)) := by
  rw [himg]
  exact fetch_word_at e.base (presetWords p) mem (himg ▸ hload) ⟨k, by rw [presetWords_size]; exact hk⟩

private theorem pc_step (base : BitVec 64) (k : Nat) :
    base + BitVec.ofNat 64 (4 * k) + 4#64 = base + BitVec.ofNat 64 (4 * (k + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 1

private theorem readReg64_gpr_ne {s : Arm64.State} {i j : BitVec 5} (hi : i ≠ 31#5) (hj : j ≠ 31#5)
    (hne : i ≠ j) (v : BitVec 64) :
    (s.writeReg64 (.gpr j) v).readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  simp [Arm64.State.readReg64, Arm64.State.writeReg64, hi, hj, regFile_read_write_ne _ _ hne]

/-! ### Expected Trace Accesses & Public Filter -/

private def loopAccesses (a : Args) (m : Lantern.Reference.Memory) :
    Nat → Nat → Nat → List DataAccess
  | _, 0, _ => []
  | idx, rem + 1, cursor =>
    let accR : DataAccess := ⟨false, addr (a.committeeBits + idx / 8), 1⟩
    if bitAt m a.committeeBits idx then
      accR :: ⟨true, addr (a.out + 24 + 8 * cursor), 8⟩ ::
        loopAccesses a m (idx + 1) rem (cursor + 1)
    else
      accR :: loopAccesses a m (idx + 1) rem cursor

private def fullAccesses (a : Args) (m : Lantern.Reference.Memory) : List DataAccess :=
  [⟨true, addr (a.out + 8), 8⟩] ++
  loopAccesses a m 0 (maxCommitteesPerSlot a.preset) 0 ++
  [⟨true, addr (a.out + 16), 8⟩]

private theorem loopAccesses_writes_subset (a : Args) (m : Lantern.Reference.Memory) :
    ∀ idx rem cursor acc,
      idx + rem ≤ maxCommitteesPerSlot a.preset →
      cursor ≤ idx →
      Fits a.out (outMinBytes a.preset) →
      acc ∈ loopAccesses a m idx rem cursor → acc.write = true →
      ∀ p ∈ DataAccess.addresses acc, spec.writable m a p := by
  intro idx rem
  induction rem generalizing idx with
  | zero => intro cursor acc _ _ _ ha; simp [loopAccesses] at ha
  | succ rem ih =>
    intro cursor acc hsum hcur hout_fit ha hw p hp
    simp only [loopAccesses] at ha
    by_cases hb : bitAt m a.committeeBits idx
    · simp only [hb, ↓reduceIte, List.mem_cons] at ha
      rcases ha with rfl | rfl | hrest
      · simp at hw
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        dsimp only [spec, Lantern.Reference.GetCommitteeIndices.spec, writable]
        unfold Within addr
        unfold Fits at hout_fit
        have hlt1 : a.out + 24 + 8 * cursor < 2 ^ 64 := by
          cases hpr : a.preset <;> simp only [outMinBytes_eq, maxCommitteesPerSlot_eq, hpr] at hsum hout_fit ⊢ <;> omega
        have hlt2 : a.out + 24 + 8 * cursor + j < 2 ^ 64 := by
          cases hpr : a.preset <;> simp only [outMinBytes_eq, maxCommitteesPerSlot_eq, hpr] at hsum hout_fit ⊢ <;> omega
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
          Nat.mod_eq_of_lt hlt2]
        cases hpr : a.preset <;> simp only [outMinBytes_eq, maxCommitteesPerSlot_eq, hpr] at hsum hout_fit ⊢ <;> omega
      · exact ih (idx + 1) (cursor + 1) acc (by omega) (by omega) hout_fit hrest hw p hp
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at ha
      rcases ha with rfl | hrest
      · simp at hw
      · exact ih (idx + 1) cursor acc (by omega) (by omega) hout_fit hrest hw p hp

private theorem loopAccesses_reads_subset (a : Args) (m : Lantern.Reference.Memory) :
    ∀ idx rem cursor acc,
      idx + rem ≤ maxCommitteesPerSlot a.preset →
      Fits a.committeeBits (committeeBitsBytes a.preset) →
      acc ∈ loopAccesses a m idx rem cursor → acc.write = false →
      ∀ p ∈ DataAccess.addresses acc, spec.readable m a p := by
  intro idx rem
  induction rem generalizing idx with
  | zero => intro cursor acc _ _ ha; simp [loopAccesses] at ha
  | succ rem ih =>
    intro cursor acc hsum hcb_fit ha hw p hp
    simp only [loopAccesses] at ha
    have hdiv : idx / 8 < committeeBitsBytes a.preset := idx_div_8_lt a.preset idx (by omega)
    by_cases hb : bitAt m a.committeeBits idx
    · simp only [hb, ↓reduceIte, List.mem_cons] at ha
      rcases ha with rfl | rfl | hrest
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        have hj0 : j = 0 := by omega
        subst hj0
        dsimp only [spec, Lantern.Reference.GetCommitteeIndices.spec, readable]
        unfold Within addr
        have hlt : a.committeeBits + idx / 8 < 2 ^ 64 := by unfold Fits at hcb_fit; omega
        rw [BitVec.add_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        exact ⟨Nat.le_add_right _ _, by omega⟩
      · simp at hw
      · exact ih (idx + 1) (cursor + 1) acc (by omega) hcb_fit hrest hw p hp
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at ha
      rcases ha with rfl | hrest
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        have hj0 : j = 0 := by omega
        subst hj0
        dsimp only [spec, Lantern.Reference.GetCommitteeIndices.spec, readable]
        unfold Within addr
        have hlt : a.committeeBits + idx / 8 < 2 ^ 64 := by unfold Fits at hcb_fit; omega
        rw [BitVec.add_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        exact ⟨Nat.le_add_right _ _, by omega⟩
      · exact ih (idx + 1) cursor acc (by omega) hcb_fit hrest hw p hp

private theorem loopAccesses_eq_of_bits_eq (a : Args) (m1 m2 : Lantern.Reference.Memory) :
    ∀ idx rem cursor,
      idx + rem ≤ maxCommitteesPerSlot a.preset →
      (∀ i < maxCommitteesPerSlot a.preset, bitAt m1 a.committeeBits i = bitAt m2 a.committeeBits i) →
      loopAccesses a m1 idx rem cursor = loopAccesses a m2 idx rem cursor := by
  intro idx rem
  induction rem generalizing idx with
  | zero => intro _ _ _; rfl
  | succ rem ih =>
    intro cursor hsum hbits
    have hidx : bitAt m1 a.committeeBits idx = bitAt m2 a.committeeBits idx := hbits idx (by omega)
    simp only [loopAccesses, hidx]
    split
    · rw [ih (idx + 1) (cursor + 1) (by omega) hbits]
    · rw [ih (idx + 1) cursor (by omega) hbits]

private def pubFilter (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !(decide (Lantern.Proofs.ARM64.Contract.stack e p)) &&
    !(decide (Lantern.Proofs.ARM64.Contract.image e p))

private theorem pubFilter_eq {e₁ e₂ : Env} (hpub : SamePublic e₁ e₂) :
    pubFilter e₁ = pubFilter e₂ := by
  rcases hpub with ⟨hbase, htb, _, hsb, _, hsp, _⟩
  funext p
  simp [pubFilter, Lantern.Proofs.ARM64.Contract.stack, Lantern.Proofs.ARM64.Contract.image,
    Within, hbase, htb, hsb, hsp]

/-! ### Epilogue: Word 14..19 -> RET -/

private theorem eval_epilogue (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (himg : e.prog = Arm64.Program.ofWords e.base (presetWords a.preset).toList)
    (htb : e.textBytes = 80) (hmk : e.mkEvent = mkEv)
    (hentry : spec.entry m a)
    (hdataApart : ∀ p, spec.writable m a p → ¬image e p)
    (s : Arm64.State)
    (hrun : s.status = .Running)
    (hlod : e.prog.CodeLoaded s.mem)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * 14))
    (hsp : s.sp = e.state.sp)
    (hx1 : s.readReg64 (.gpr 1#5) = addr a.out)
    (hx2 : s.readReg64 (.gpr 2#5) = addr (a.out + 24 + 8 * (collectIndices m a.committeeBits 0 (maxCommitteesPerSlot a.preset)).length))
    (hsaved : ∀ k, 19 ≤ k → k ≤ 29 → s.readReg64 (argReg k) = e.state.readReg64 (argReg k))
    (hx18 : s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hx30 : s.readReg64 (.gpr 30#5) = ret e)
    (hcanW_off16 : s.mem.canWrite (addr (a.out + 16)) 8 = true) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 s f evs ∧
      evs.length = 6 ∧
      evs.flatMap Event.accesses = [⟨true, addr (a.out + 16), 8⟩] ∧
      calls e evs = [] ∧
      stackUse e evs = 0 ∧
      f.mem = s.mem.write64 (addr (a.out + 16))
        (BitVec.ofNat 64 (collectIndices m a.committeeBits 0 (maxCommitteesPerSlot a.preset)).length) ∧
      f.status = .Running ∧
      f.pc = ret e ∧
      f.sp = e.state.sp ∧
      (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      f.readReg64 (argReg 0) = 0#64 := by
  let cols := collectIndices m a.committeeBits 0 (maxCommitteesPerSlot a.preset)
  have hcols_le : cols.length ≤ maxCommitteesPerSlot a.preset :=
    collectIndices_length_le m a.committeeBits 0 (maxCommitteesPerSlot a.preset)
  have hcols_lt64 : cols.length ≤ 64 := Nat.le_trans hcols_le (maxCommittees_le_64 a.preset)
  obtain ⟨_, _, hout_fit, _⟩ := hentry
  have hlen8_lt : 8 * cols.length < 2 ^ 64 := by omega
  have hfit16 : Fits (a.out + 16) 8 := by
    unfold Fits at hout_fit ⊢
    cases hpr : a.preset <;> simp only [outMinBytes_eq, hpr] at hout_fit <;> omega
  have hadd24 : addr a.out + 0x18#64 = addr (a.out + 24) := by
    unfold Fits at hout_fit
    exact addr_add_nat a.out 24 (by cases hpr : a.preset <;> simp [outMinBytes_eq, hpr] at hout_fit <;> omega)
  have hadd16 : addr a.out + 0x10#64 = addr (a.out + 16) := by
    unfold Fits at hout_fit
    exact addr_add_nat a.out 16 (by cases hpr : a.preset <;> simp [outMinBytes_eq, hpr] at hout_fit <;> omega)
  have hwithin16 : ∀ p, Within (a.out + 16) 8 p → spec.writable m a p := by
    intro p hp; dsimp only [spec, Lantern.Reference.GetCommitteeIndices.spec, writable]; unfold Within at hp ⊢
    cases hpr : a.preset <;> simp [outMinBytes_eq, hpr] at * <;> omega
  have hlen_code : e.prog.code.length = 80 := by
    rw [himg]; simpa [Array.length_toList, presetWords_size] using ofWords_code_length e.base (presetWords a.preset).toList
  -- Step 14: add x3, x1, #0x18
  have hf14 : e.prog.fetchMem s.mem s.pc = some i14 := by
    rw [hpc, fetch_at e a.preset s.mem himg hlod 14 (by omega), word_at a.preset 14 (by omega)]; exact dec14
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst i14 s := ⟨_, rfl⟩
  have hs1_def : s1 = (s.writeReg64 (.gpr 3#5) (addr (a.out + 24))).advancePC := by
    rw [hs1]; dsimp only [Arm64.Program.evalInst, i14]
    simp [Arm64.execInstWithSvc, execAddSubImm, evalAddSub, Arm64.State.readReg,
      addWithCarry64_false_res, hx1, hadd24, Arm64.State.writeReg, Arm64.State.writeReg64,
      show (3#5 == 31#5) = false from rfl]
  have hs1_run : s1.status = .Running := by rw [hs1_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hrun]
  have hs1_mem : s1.mem = s.mem := by rw [hs1_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64]
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 15) := by
    rw [hs1_def, Arm64.State.advancePC, Arm64.State.writeReg64]; dsimp only; rw [hpc]; exact pc_step e.base 14
  have hs1_sp : s1.sp = e.state.sp := by rw [hs1_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hsp]
  have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr a.out := by
    rw [hs1_def, readReg64_advancePC, readReg64_gpr_ne (by decide) (by decide) (by decide), hx1]
  have hs1_x2 : s1.readReg64 (.gpr 2#5) = addr (a.out + 24 + 8 * cols.length) := by
    rw [hs1_def, readReg64_advancePC, readReg64_gpr_ne (by decide) (by decide) (by decide)]; exact hx2
  have hs1_x3 : s1.readReg64 (.gpr 3#5) = addr (a.out + 24) := by
    rw [hs1_def, readReg64_advancePC]; exact writeReg64_readReg64_same s 3#5 (by decide) _
  -- Step 15: sub x2, x2, x3
  have hf15 : e.prog.fetchMem s1.mem s1.pc = some i15 := by
    rw [hs1_mem, hs1_pc, fetch_at e a.preset s.mem himg hlod 15 (by omega), word_at a.preset 15 (by omega)]; exact dec15
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst i15 s1 := ⟨_, rfl⟩
  have hs2_def : s2 = (s1.writeReg64 (.gpr 2#5) (BitVec.ofNat 64 (8 * cols.length))).advancePC := by
    rw [hs2]; dsimp only [Arm64.Program.evalInst, i15]
    simp only [Arm64.execInstWithSvc, execAddSubShift, evalAddSub, Arm64.State.readReg,
      shiftVal, shift64, hs1_x2, hs1_x3, AddWithCarry64]
    have hsub : addr (a.out + 24 + 8 * cols.length) - addr (a.out + 24) = BitVec.ofNat 64 (8 * cols.length) :=
      sub_offset_u64 (a.out + 24) cols.length hlen8_lt
    have hsub' : BitVec.truncate 64 (1#65 + ((~~~addr (a.out + 24)).setWidth 65 + (addr (a.out + 24 + 8 * cols.length)).setWidth 65)) =
        BitVec.ofNat 64 (8 * cols.length) := by
      rw [sub65_eq_sub64, hsub]
    simp [Arm64.State.writeReg, Arm64.State.writeReg64, show (2#5 == 31#5) = false from rfl, hsub']
  have hs2_run : s2.status = .Running := by rw [hs2_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs1_run]
  have hs2_mem : s2.mem = s.mem := by rw [hs2_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs1_mem]
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 16) := by
    rw [hs2_def, Arm64.State.advancePC, Arm64.State.writeReg64]; dsimp only; rw [hs1_pc]; exact pc_step e.base 15
  have hs2_sp : s2.sp = e.state.sp := by rw [hs2_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs1_sp]
  have hs2_x1 : s2.readReg64 (.gpr 1#5) = addr a.out := by
    rw [hs2_def, readReg64_advancePC, readReg64_gpr_ne (by decide) (by decide) (by decide), hs1_x1]
  have hs2_x2 : s2.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (8 * cols.length) := by
    rw [hs2_def, readReg64_advancePC]; exact writeReg64_readReg64_same s1 2#5 (by decide) _
  -- Step 16: lsr x2, x2, #3
  have hf16 : e.prog.fetchMem s2.mem s2.pc = some i16 := by
    rw [hs2_mem, hs2_pc, fetch_at e a.preset s.mem himg hlod 16 (by omega), word_at a.preset 16 (by omega)]; exact dec16
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst i16 s2 := ⟨_, rfl⟩
  have hshr3 : BitVec.ofNat 64 (8 * cols.length) >>> 3 = BitVec.ofNat 64 cols.length := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 8 * cols.length < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : cols.length < 2 ^ 64),
      Nat.shiftRight_eq_div_pow]
  have hs3_def : s3 = (s2.writeReg64 (.gpr 2#5) (BitVec.ofNat 64 cols.length)).advancePC := by
    rw [hs3]; dsimp only [Arm64.Program.evalInst, i16]
    simp [Arm64.execInstWithSvc, execBitfield, Arm64.State.readReg, hs2_x2,
      evalBitfield_ubfm_3_63, hshr3, Arm64.State.writeReg, Arm64.State.writeReg64,
      show (2#5 == 31#5) = false from rfl]
  have hs3_run : s3.status = .Running := by rw [hs3_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs2_run]
  have hs3_mem : s3.mem = s.mem := by rw [hs3_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs2_mem]
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 17) := by
    rw [hs3_def, Arm64.State.advancePC, Arm64.State.writeReg64]; dsimp only; rw [hs2_pc]; exact pc_step e.base 16
  have hs3_sp : s3.sp = e.state.sp := by rw [hs3_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs2_sp]
  have hs3_x1 : s3.readReg64 (.gpr 1#5) = addr a.out := by
    rw [hs3_def, readReg64_advancePC, readReg64_gpr_ne (by decide) (by decide) (by decide), hs2_x1]
  have hs3_x2 : s3.readReg64 (.gpr 2#5) = BitVec.ofNat 64 cols.length := by
    rw [hs3_def, readReg64_advancePC]; exact writeReg64_readReg64_same s2 2#5 (by decide) _
  -- Step 17: str x2, [x1, #0x10]
  have hf17 : e.prog.fetchMem s3.mem s3.pc = some i17 := by
    rw [hs3_mem, hs3_pc, fetch_at e a.preset s.mem himg hlod 17 (by omega), word_at a.preset 17 (by omega)]; exact dec17
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst i17 s3 := ⟨_, rfl⟩
  have hs4_def : s4 = (s3.setMem (s3.mem.write64 (addr (a.out + 16)) (BitVec.ofNat 64 cols.length))).advancePC := by
    rw [hs4]; dsimp only [Arm64.Program.evalInst, i17]
    simp [Arm64.execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned, Arm64.AddrMode.baseReg,
      evalAddrMode, hs3_x1, hadd16, hs3_x2, hs3_mem, hcanW_off16, Arm64.Memory.writeSized, MemWidth.bytes]
  have hs4_run : s4.status = .Running := by rw [hs4_def]; simp [Arm64.State.advancePC, Arm64.State.setMem, hs3_run]
  have hs4_mem : s4.mem = s.mem.write64 (addr (a.out + 16)) (BitVec.ofNat 64 cols.length) := by
    rw [hs4_def]; simp [Arm64.State.advancePC, Arm64.State.setMem, hs3_mem]
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 18) := by
    rw [hs4_def, Arm64.State.advancePC, Arm64.State.setMem]; dsimp only; rw [hs3_pc]; exact pc_step e.base 17
  have hs4_sp : s4.sp = e.state.sp := by rw [hs4_def]; simp [Arm64.State.advancePC, Arm64.State.setMem, hs3_sp]
  have hs4_loaded : e.prog.CodeLoaded s4.mem := by
    rw [hs4_mem]
    exact codeLoaded_write64_outside hlod (congrArg Arm64.Program.base himg) hlen_code (a.out + 16) (BitVec.ofNat 64 cols.length)
      hfit16 (fun p hp => by have := hdataApart p (hwithin16 p hp); unfold image at this; rw [htb] at this; exact this)
  -- Step 18: mov x0, #0
  have hf18 : e.prog.fetchMem s4.mem s4.pc = some i18 := by
    rw [hs4_pc, fetch_at e a.preset s4.mem himg hs4_loaded 18 (by omega), word_at a.preset 18 (by omega)]; exact dec18
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst i18 s4 := ⟨_, rfl⟩
  have hs5_def : s5 = (s4.writeReg64 (.gpr 0#5) 0#64).advancePC := by
    rw [hs5]; dsimp only [Arm64.Program.evalInst, i18]
    simp [Arm64.execInstWithSvc, execMoveWide, Arm64.State.writeReg, Arm64.State.writeReg64,
      show (0#5 == 31#5) = false from rfl]
  have hs5_run : s5.status = .Running := by rw [hs5_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs4_run]
  have hs5_mem : s5.mem = s4.mem := by rw [hs5_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64]
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 19) := by
    rw [hs5_def, Arm64.State.advancePC, Arm64.State.writeReg64]; dsimp only; rw [hs4_pc]; exact pc_step e.base 18
  have hs5_sp : s5.sp = e.state.sp := by rw [hs5_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs4_sp]
  have hs5_x0 : s5.readReg64 (argReg 0) = 0#64 := by
    rw [hs5_def, readReg64_advancePC]; exact writeReg64_readReg64_same s4 0#5 (by decide) _
  have hs5_other : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 2#5 → j ≠ 3#5 → j ≠ 31#5 →
      s5.readReg64 (.gpr j) = s.readReg64 (.gpr j) := by
    intro j hj0 hj2 hj3 hj31
    rw [hs5_def, readReg64_advancePC, readReg64_gpr_ne hj31 (by decide) hj0]
    rw [hs4_def, readReg64_advancePC, readReg64_setMem]
    rw [hs3_def, readReg64_advancePC, readReg64_gpr_ne hj31 (by decide) hj2]
    rw [hs2_def, readReg64_advancePC, readReg64_gpr_ne hj31 (by decide) hj2]
    rw [hs1_def, readReg64_advancePC, readReg64_gpr_ne hj31 (by decide) hj3]
  -- Step 19: ret x30
  have hf19 : e.prog.fetchMem s5.mem s5.pc = some i19 := by
    rw [hs5_mem, hs5_pc, fetch_at e a.preset s4.mem himg hs4_loaded 19 (by omega), word_at a.preset 19 (by omega)]; exact dec19
  obtain ⟨f, hf⟩ : ∃ f, f = e.prog.evalInst i19 s5 := ⟨_, rfl⟩
  have hf_def : f = s5.setPC (ret e) := by
    rw [hf]; dsimp only [Arm64.Program.evalInst, i19]
    have hx30' : s5.readReg64 (.gpr 30#5) = ret e := by
      rw [hs5_other 30#5 (by decide) (by decide) (by decide) (by decide)]; exact hx30
    simp [Arm64.execInstWithSvc, hx30']
  have hf_run : f.status = .Running := by rw [hf_def]; simp [Arm64.State.setPC, hs5_run]
  have hf_mem : f.mem = s.mem.write64 (addr (a.out + 16)) (BitVec.ofNat 64 cols.length) := by
    rw [hf_def]; simp [Arm64.State.setPC, hs5_mem, hs4_mem]
  have hf_pc : f.pc = ret e := by rw [hf_def]; rfl
  have hf_sp : f.sp = e.state.sp := by rw [hf_def]; simp [Arm64.State.setPC, hs5_sp]
  have hf_x0 : f.readReg64 (argReg 0) = 0#64 := by rw [hf_def]; exact hs5_x0
  have hf_saved : ∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk1 hk2
    have h0 : BitVec.ofNat 5 k ≠ 0#5 := by intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    have h2 : BitVec.ofNat 5 k ≠ 2#5 := by intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    have h3 : BitVec.ofNat 5 k ≠ 3#5 := by intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    have h31 : BitVec.ofNat 5 k ≠ 31#5 := by intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    rw [hf_def]; dsimp only [Arm64.State.setPC, Arm64.State.readReg64, argReg]
    exact (hs5_other _ h0 h2 h3 h31).trans (hsaved k hk1 hk2)
  have hf_x18 : f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
    rw [hf_def]; dsimp only [Arm64.State.setPC, Arm64.State.readReg64, argReg]
    exact (hs5_other 18#5 (by decide) (by decide) (by decide) (by decide)).trans hx18
  have hwalk : DWalk e.prog e.mkEvent 0 s f
      [e.mkEvent i14 s, e.mkEvent i15 s1, e.mkEvent i16 s2, e.mkEvent i17 s3, e.mkEvent i18 s4, e.mkEvent i19 s5] :=
    dwalk_step_nc hrun hf14 (by decide) (by decide)
      (hs1 ▸ dwalk_step_nc hs1_run hf15 (by decide) (by decide)
        (hs2 ▸ dwalk_step_nc hs2_run hf16 (by decide) (by decide)
          (hs3 ▸ dwalk_step_nc hs3_run hf17 (by decide) (by decide)
            (hs4 ▸ dwalk_step_nc hs4_run hf18 (by decide) (by decide)
              (hs5 ▸ hf ▸ .last hs5_run hf19 (by decide) (by rw [← hf]; exact hf_run))))))
  refine ⟨f, _, hwalk, rfl, ?_, ?_, ?_, hf_mem, hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0⟩
  · simp [hmk, mkEv, dataAccesses, evalAddrMode, i14, i15, i16, i17, i18, i19, hs3_x1, hadd16, MemWidth.bytes]
  · apply calls_eq_nil_of_all
    intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hmk, mkEv, i14, i15, i16, i17, i18, i19]
  · apply stackUse_eq_zero_of_sp
    intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hmk, mkEv, hsp, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp]

/-! ### Loop: Word 4..13 -> Epilogue -> RET -/

private theorem eval_loop (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (himg : e.prog = Arm64.Program.ofWords e.base (presetWords a.preset).toList)
    (htb : e.textBytes = 80) (hmk : e.mkEvent = mkEv)
    (hentry : spec.entry m a)
    (hdataApart : ∀ p, spec.writable m a p → ¬image e p) :
    ∀ (rem idx cursor : Nat) (s : Arm64.State),
      idx + rem = maxCommitteesPerSlot a.preset →
      cursor = (collectIndices m a.committeeBits 0 idx).length →
      cursor ≤ idx →
      s.status = .Running →
      e.prog.CodeLoaded s.mem →
      s.pc = e.base + BitVec.ofNat 64 (4 * 4) →
      s.sp = e.state.sp →
      s.readReg64 (.gpr 0#5) = addr a.committeeBits →
      s.readReg64 (.gpr 1#5) = addr a.out →
      s.readReg64 (.gpr 2#5) = addr (a.out + 24 + 8 * cursor) →
      s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 idx →
      (∀ j < committeeBitsBytes a.preset, s.mem.read8 (addr (a.committeeBits + j)) = m (addr (a.committeeBits + j))) →
      (∀ p, spec.writable m a p → s.mem.canRead p 1 = true ∧ s.mem.canWrite p 1 = true) →
      (∀ p, spec.readable m a p → s.mem.canRead p 1 = true) →
      (∀ k, 19 ≤ k → k ≤ 29 → s.readReg64 (argReg k) = e.state.readReg64 (argReg k)) →
      s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) →
      s.readReg64 (.gpr 30#5) = ret e →
      ∃ f evs,
        DWalk e.prog e.mkEvent 0 s f evs ∧
        evs.length = 8 + 9 * rem + (collectIndices m a.committeeBits idx rem).length ∧
        evs.flatMap Event.accesses =
          loopAccesses a m idx rem cursor ++ [⟨true, addr (a.out + 16), 8⟩] ∧
        calls e evs = [] ∧
        stackUse e evs = 0 ∧
        f.status = .Running ∧
        f.pc = ret e ∧
        f.sp = e.state.sp ∧
        (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
        f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
        f.readReg64 (argReg 0) = 0#64 ∧
        u64At (fun p => f.mem.read8 p) (a.out + 16) =
          (collectIndices m a.committeeBits 0 (maxCommitteesPerSlot a.preset)).length ∧
        (∀ i : Fin (collectIndices m a.committeeBits idx rem).length,
          u64At (fun p => f.mem.read8 p) (a.out + 24 + 8 * (cursor + i.val)) =
            (collectIndices m a.committeeBits idx rem)[i]) ∧
        (∀ p, ¬Within (a.out + 24 + 8 * cursor) (8 * (collectIndices m a.committeeBits idx rem).length) p →
          ¬Within (a.out + 16) 8 p → f.mem.read8 p = s.mem.read8 p) := by
  intro rem
  induction rem with
  | zero =>
    intro idx cursor s hsum hcur_len hcur hrun hlod hpc hsp hx0 hx1 hx2 hx3 hcb hwr_p hrd_p hsaved hx18 hx30
    have hidx_eq : idx = maxCommitteesPerSlot a.preset := by omega
    have hcur_eq : cursor = (collectIndices m a.committeeBits 0 (maxCommitteesPerSlot a.preset)).length := by
      rw [hcur_len, hidx_eq]
    have hmax_le := maxCommittees_le_64 a.preset
    have hidx_le64 : idx ≤ 64 := by omega
    have hout_al := hentry.1
    have hcb_fit := hentry.2.1
    have hout_fit := hentry.2.2.1
    have hapart := hentry.2.2.2
    have hfit16 : Fits (a.out + 16) 8 := by
      unfold Fits at hout_fit ⊢
      cases hpr : a.preset <;> simp only [outMinBytes_eq, hpr] at hout_fit <;> omega
    have hwithin16 : ∀ p, Within (a.out + 16) 8 p → spec.writable m a p := by
      intro p hp; dsimp only [spec, Lantern.Reference.GetCommitteeIndices.spec, writable]; unfold Within at hp ⊢
      cases hpr : a.preset <;> simp [outMinBytes_eq, hpr] at * <;> omega
    -- Step 4: cmp x3, #N
    have hf4 : e.prog.fetchMem s.mem s.pc = some (i4 a.preset) := by
      rw [hpc, fetch_at e a.preset s.mem himg hlod 4 (by omega)]; exact dec4 a.preset
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst (i4 a.preset) s := ⟨_, rfl⟩
    have hs1_def : s1 = (s.setPState (AddWithCarry64 (BitVec.ofNat 64 idx)
        (~~~(BitVec.ofNat 64 (maxCommitteesPerSlot a.preset))) true).2).advancePC := by
      rw [hs1]; dsimp only [Arm64.Program.evalInst]
      cases hpr : a.preset
      · simp [i4, im4, Arm64.execInstWithSvc, execAddSubImm, evalAddSub, Arm64.State.readReg,
          hx3, Arm64.State.writeReg, Arm64.State.writeReg64, maxCommitteesPerSlot_eq]
      · simp [i4, in4, Arm64.execInstWithSvc, execAddSubImm, evalAddSub, Arm64.State.readReg,
          hx3, Arm64.State.writeReg, Arm64.State.writeReg64, maxCommitteesPerSlot_eq]
    have hs1_run : s1.status = .Running := by rw [hs1_def]; simp [Arm64.State.advancePC, Arm64.State.setPState, hrun]
    have hs1_mem : s1.mem = s.mem := by rw [hs1_def]; simp [Arm64.State.advancePC, Arm64.State.setPState]
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 5) := by
      rw [hs1_def, Arm64.State.advancePC, Arm64.State.setPState]; dsimp only; rw [hpc]; exact pc_step e.base 4
    have hs1_sp : s1.sp = e.state.sp := by rw [hs1_def]; simp [Arm64.State.advancePC, Arm64.State.setPState, hsp]
    have hs1_cs : ConditionHolds .CS s1.pstate = true := by
      rw [hs1_def]; simp only [Arm64.State.advancePC, Arm64.State.setPState, ConditionHolds, cmp_cs_flag]
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : maxCommitteesPerSlot a.preset < 2 ^ 64), hidx_eq]
    have hs1_reg : ∀ r, s1.readReg64 r = s.readReg64 r := fun r => by
      rw [hs1_def]; simp [Arm64.State.advancePC, Arm64.State.setPState, Arm64.State.readReg64]
    -- Step 5: b.cs +0x24 -> word 14
    have hf5 : e.prog.fetchMem s1.mem s1.pc = some i5 := by
      rw [hs1_mem, hs1_pc, fetch_at e a.preset s.mem himg hlod 5 (by omega), word_at a.preset 5 (by omega)]; exact dec5
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst i5 s1 := ⟨_, rfl⟩
    have hs2_def : s2 = s1.setPC (e.base + BitVec.ofNat 64 (4 * 14)) := by
      rw [hs2]; dsimp only [Arm64.Program.evalInst, i5]
      simp only [Arm64.execInstWithSvc, hs1_cs, ↓reduceIte, hs1_pc]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs2_run : s2.status = .Running := by rw [hs2_def]; simp [Arm64.State.setPC, hs1_run]
    have hs2_mem : s2.mem = s.mem := by rw [hs2_def]; simp [Arm64.State.setPC, hs1_mem]
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 14) := by rw [hs2_def]; rfl
    have hs2_sp : s2.sp = e.state.sp := by rw [hs2_def]; simp [Arm64.State.setPC, hs1_sp]
    have hs2_reg : ∀ r, s2.readReg64 r = s.readReg64 r := fun r => by
      rw [hs2_def]; simp only [Arm64.State.setPC, Arm64.State.readReg64]; exact hs1_reg r
    have hcanW16 : s2.mem.canWrite (addr (a.out + 16)) 8 = true := by
      rw [hs2_mem]; exact canWrite8_of_within s.mem (a.out + 16) (fun p hp => hwr_p p (hwithin16 p hp)) hfit16
    obtain ⟨f, evs_ep, hwalk_ep, hlen_ep, hacc_ep, hcalls_ep, hstk_ep, hf_mem, hf_run, hf_pc, hf_sp,
      hf_saved, hf_x18, hf_x0⟩ :=
      eval_epilogue e m a himg htb hmk hentry hdataApart s2 hs2_run (hs2_mem ▸ hlod) hs2_pc hs2_sp
        (by rw [hs2_reg, hx1]) (by rw [hs2_reg, hx2, hcur_eq])
        (fun k hk1 hk2 => by rw [hs2_reg]; exact hsaved k hk1 hk2) (by rw [hs2_reg]; exact hx18)
        (by rw [hs2_reg]; exact hx30) hcanW16
    have hwalk : DWalk e.prog e.mkEvent 0 s f ([e.mkEvent (i4 a.preset) s, e.mkEvent i5 s1] ++ evs_ep) :=
      dwalk_step_nc hrun hf4 (by cases a.preset <;> decide) (by cases a.preset <;> decide)
        (hs1 ▸ dwalk_step_nc hs1_run hf5 (by decide) (by decide) (hs2 ▸ hwalk_ep))
    have hcols_le : (collectIndices m a.committeeBits 0 (maxCommitteesPerSlot a.preset)).length ≤ 64 :=
      Nat.le_trans (collectIndices_length_le _ _ _ _) hmax_le
    refine ⟨f, _, hwalk, by simp [hlen_ep, collectIndices], ?_, ?_, ?_, hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0, ?_, ?_, ?_⟩
    · simp only [hmk, mkEv, dataAccesses, i4, im4, in4, i5, loopAccesses, List.nil_append]
      cases a.preset <;> simpa using hacc_ep
    · rw [calls_append, hcalls_ep]
      have hcalls_pre : calls e [e.mkEvent (i4 a.preset) s, e.mkEvent i5 s1] = [] := by
        apply calls_eq_nil_of_all; intro ev hev
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl <;> cases a.preset <;> simp [hmk, mkEv, i4, im4, in4, i5]
      rw [hcalls_pre, List.nil_append]
    · rw [stackUse_append e [e.mkEvent (i4 a.preset) s, e.mkEvent i5 s1] evs_ep (by
        apply stackUse_eq_zero_of_sp; intro ev hev
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl <;> simp [hmk, mkEv, hsp, hs1_sp]), hstk_ep]
    · rw [hf_mem, hs2_mem, readLE_write64 _ _ _ hfit16, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · intro i; simp [collectIndices] at i; exact i.elim0
    · intro p _ hnw16
      rw [hf_mem, hs2_mem, read8_write64_outside s.mem (a.out + 16) hfit16 _ p hnw16]
  | succ rem ih =>
    intro idx cursor s hsum hcur_len hcur hrun hlod hpc hsp hx0 hx1 hx2 hx3 hcb hwr_p hrd_p hsaved hx18 hx30
    have hmax_le := maxCommittees_le_64 a.preset
    have hidx_lt_max : idx < maxCommitteesPerSlot a.preset := by omega
    have hcur_lt_max : cursor < maxCommitteesPerSlot a.preset := by omega
    have hidx_lt64 : idx < 64 := by omega
    have hidx_lt : idx < 2 ^ 64 := by omega
    have hmax_lt : maxCommitteesPerSlot a.preset < 2 ^ 64 := by omega
    have hout_al := hentry.1
    have hcb_fit := hentry.2.1
    have hout_fit := hentry.2.2.1
    have hapart := hentry.2.2.2
    have hlen_code : e.prog.code.length = 80 := by
      rw [himg]; simpa [Array.length_toList, presetWords_size] using ofWords_code_length e.base (presetWords a.preset).toList
    -- Step 4: cmp x3, #N
    have hf4 : e.prog.fetchMem s.mem s.pc = some (i4 a.preset) := by
      rw [hpc, fetch_at e a.preset s.mem himg hlod 4 (by omega)]; exact dec4 a.preset
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst (i4 a.preset) s := ⟨_, rfl⟩
    have hs1_def : s1 = (s.setPState (AddWithCarry64 (BitVec.ofNat 64 idx)
        (~~~(BitVec.ofNat 64 (maxCommitteesPerSlot a.preset))) true).2).advancePC := by
      rw [hs1]; dsimp only [Arm64.Program.evalInst]
      cases hpr : a.preset
      · simp [i4, im4, Arm64.execInstWithSvc, execAddSubImm, evalAddSub, Arm64.State.readReg,
          hx3, Arm64.State.writeReg, Arm64.State.writeReg64, maxCommitteesPerSlot_eq]
      · simp [i4, in4, Arm64.execInstWithSvc, execAddSubImm, evalAddSub, Arm64.State.readReg,
          hx3, Arm64.State.writeReg, Arm64.State.writeReg64, maxCommitteesPerSlot_eq]
    have hs1_run : s1.status = .Running := by rw [hs1_def]; simp [Arm64.State.advancePC, Arm64.State.setPState, hrun]
    have hs1_mem : s1.mem = s.mem := by rw [hs1_def]; simp [Arm64.State.advancePC, Arm64.State.setPState]
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 5) := by
      rw [hs1_def, Arm64.State.advancePC, Arm64.State.setPState]; dsimp only; rw [hpc]; exact pc_step e.base 4
    have hs1_sp : s1.sp = e.state.sp := by rw [hs1_def]; simp [Arm64.State.advancePC, Arm64.State.setPState, hsp]
    have hs1_cs : ConditionHolds .CS s1.pstate = false := by
      rw [hs1_def]; simp only [Arm64.State.advancePC, Arm64.State.setPState, ConditionHolds, cmp_cs_flag]
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hidx_lt, Nat.mod_eq_of_lt hmax_lt, Nat.not_le_of_lt hidx_lt_max]
    have hs1_reg : ∀ r, s1.readReg64 r = s.readReg64 r := fun r => by
      rw [hs1_def]; simp [Arm64.State.advancePC, Arm64.State.setPState, Arm64.State.readReg64]
    -- Step 5: b.cs +0x24 (NOT taken -> word 6)
    have hf5 : e.prog.fetchMem s1.mem s1.pc = some i5 := by
      rw [hs1_mem, hs1_pc, fetch_at e a.preset s.mem himg hlod 5 (by omega), word_at a.preset 5 (by omega)]; exact dec5
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst i5 s1 := ⟨_, rfl⟩
    have hs2_def : s2 = s1.advancePC := by
      rw [hs2]; dsimp only [Arm64.Program.evalInst, i5]
      simp [Arm64.execInstWithSvc, hs1_cs]
    have hs2_run : s2.status = .Running := by rw [hs2_def]; simp [Arm64.State.advancePC, hs1_run]
    have hs2_mem : s2.mem = s.mem := by rw [hs2_def]; simp [Arm64.State.advancePC, hs1_mem]
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 6) := by
      rw [hs2_def, Arm64.State.advancePC]; dsimp only; rw [hs1_pc]; exact pc_step e.base 5
    have hs2_sp : s2.sp = e.state.sp := by rw [hs2_def]; simp [Arm64.State.advancePC, hs1_sp]
    have hs2_reg : ∀ r, s2.readReg64 r = s.readReg64 r := fun r => by
      rw [hs2_def]; simp only [Arm64.State.advancePC, Arm64.State.readReg64]; exact hs1_reg r
    -- Step 6: lsr x4, x3, #3
    have hf6 : e.prog.fetchMem s2.mem s2.pc = some i6 := by
      rw [hs2_mem, hs2_pc, fetch_at e a.preset s.mem himg hlod 6 (by omega), word_at a.preset 6 (by omega)]; exact dec6
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst i6 s2 := ⟨_, rfl⟩
    have hidx_shr3 : BitVec.ofNat 64 idx >>> 3 = BitVec.ofNat 64 (idx / 8) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hidx_lt,
        Nat.mod_eq_of_lt (by omega : idx / 8 < 2 ^ 64), Nat.shiftRight_eq_div_pow]
    have hs3_def : s3 = (s2.writeReg64 (.gpr 4#5) (BitVec.ofNat 64 (idx / 8))).advancePC := by
      rw [hs3]; dsimp only [Arm64.Program.evalInst, i6]
      simp [Arm64.execInstWithSvc, execBitfield, Arm64.State.readReg, hs2_reg, hx3,
        evalBitfield_ubfm_3_63, hidx_shr3, Arm64.State.writeReg, Arm64.State.writeReg64,
        show (4#5 == 31#5) = false from rfl]
    have hs3_run : s3.status = .Running := by rw [hs3_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs2_run]
    have hs3_mem : s3.mem = s.mem := by rw [hs3_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs2_mem]
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 7) := by
      rw [hs3_def, Arm64.State.advancePC, Arm64.State.writeReg64]; dsimp only; rw [hs2_pc]; exact pc_step e.base 6
    have hs3_sp : s3.sp = e.state.sp := by rw [hs3_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs2_sp]
    have hs3_x4 : s3.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (idx / 8) := by
      rw [hs3_def, readReg64_advancePC]; exact writeReg64_readReg64_same s2 4#5 (by decide) _
    have hs3_ne4 : ∀ j : BitVec 5, j ≠ 4#5 → j ≠ 31#5 → s3.readReg64 (.gpr j) = s.readReg64 (.gpr j) := by
      intro j hj4 hj31
      rw [hs3_def, readReg64_advancePC, readReg64_gpr_ne hj31 (by decide) hj4, hs2_reg]
    -- Step 7: ldrb w4, [x0, x4]
    have hf7 : e.prog.fetchMem s3.mem s3.pc = some i7 := by
      rw [hs3_mem, hs3_pc, fetch_at e a.preset s.mem himg hlod 7 (by omega), word_at a.preset 7 (by omega)]; exact dec7
    have hdiv_lt : idx / 8 < committeeBitsBytes a.preset := idx_div_8_lt a.preset idx hidx_lt_max
    have hea7 : addr a.committeeBits + BitVec.ofNat 64 (idx / 8) = addr (a.committeeBits + idx / 8) := by
      unfold Fits at hcb_fit; exact addr_add_nat a.committeeBits (idx / 8) (by omega)
    have hreadable_cb : spec.readable m a (addr (a.committeeBits + idx / 8)) := by
      dsimp only [spec, Lantern.Reference.GetCommitteeIndices.spec, readable]; unfold Within addr
      have hlt : a.committeeBits + idx / 8 < 2 ^ 64 := by unfold Fits at hcb_fit; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact ⟨Nat.le_add_right _ _, by omega⟩
    have hcanR7 : s3.mem.canRead (addr (a.committeeBits + idx / 8)) 1 = true := by
      rw [hs3_mem]; exact hrd_p _ hreadable_cb
    have hbyte7 : s3.mem.read8 (addr (a.committeeBits + idx / 8)) = m (addr (a.committeeBits + idx / 8)) := by
      rw [hs3_mem]; exact hcb (idx / 8) hdiv_lt
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst i7 s3 := ⟨_, rfl⟩
    have hs4_def : s4 = (s3.writeReg64 (.gpr 4#5) ((m (addr (a.committeeBits + idx / 8))).zeroExtend 64)).advancePC := by
      rw [hs4]; dsimp only [Arm64.Program.evalInst, i7]
      have hx0_3 : s3.readReg64 (.gpr 0#5) = addr a.committeeBits := by
        rw [hs3_ne4 0#5 (by decide) (by decide), hx0]
      simp only [Arm64.execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned, Arm64.AddrMode.baseReg,
        evalAddrMode, hx0_3, hs3_x4, extendVal_uxtx_0, hea7, MemWidth.bytes, hcanR7,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, Arm64.Memory.readSized, hbyte7,
        Arm64.State.writeReg, BitVec.truncate, BitVec.zeroExtend]
      simp [Arm64.State.writeReg64, show (4#5 == 31#5) = false from rfl]
    have hs4_run : s4.status = .Running := by rw [hs4_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs3_run]
    have hs4_mem : s4.mem = s.mem := by rw [hs4_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs3_mem]
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 8) := by
      rw [hs4_def, Arm64.State.advancePC, Arm64.State.writeReg64]; dsimp only; rw [hs3_pc]; exact pc_step e.base 7
    have hs4_sp : s4.sp = e.state.sp := by rw [hs4_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs3_sp]
    have hs4_x4 : s4.readReg64 (.gpr 4#5) = (m (addr (a.committeeBits + idx / 8))).zeroExtend 64 := by
      rw [hs4_def, readReg64_advancePC]; exact writeReg64_readReg64_same s3 4#5 (by decide) _
    have hs4_ne4 : ∀ j : BitVec 5, j ≠ 4#5 → j ≠ 31#5 → s4.readReg64 (.gpr j) = s.readReg64 (.gpr j) := by
      intro j hj4 hj31
      rw [hs4_def, readReg64_advancePC, readReg64_gpr_ne hj31 (by decide) hj4, hs3_ne4 j hj4 hj31]
    -- Step 8: and x5, x3, #7
    have hf8 : e.prog.fetchMem s4.mem s4.pc = some i8 := by
      rw [hs4_mem, hs4_pc, fetch_at e a.preset s.mem himg hlod 8 (by omega), word_at a.preset 8 (by omega)]; exact dec8
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst i8 s4 := ⟨_, rfl⟩
    have hs5_def : s5 = (s4.writeReg64 (.gpr 5#5) (BitVec.ofNat 64 (idx % 8))).advancePC := by
      rw [hs5]; dsimp only [Arm64.Program.evalInst, i8]
      have hx3_4 : s4.readReg64 (.gpr 3#5) = BitVec.ofNat 64 idx := by
        rw [hs4_ne4 3#5 (by decide) (by decide), hx3]
      simp [Arm64.execInstWithSvc, execLogicalImm, evalLogical, Arm64.State.readReg,
        hx3_4, bv64_and_7_eq idx hidx_lt64, Arm64.State.writeReg, Arm64.State.writeReg64,
        show (5#5 == 31#5) = false from rfl]
    have hs5_run : s5.status = .Running := by rw [hs5_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs4_run]
    have hs5_mem : s5.mem = s.mem := by rw [hs5_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs4_mem]
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 9) := by
      rw [hs5_def, Arm64.State.advancePC, Arm64.State.writeReg64]; dsimp only; rw [hs4_pc]; exact pc_step e.base 8
    have hs5_sp : s5.sp = e.state.sp := by rw [hs5_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs4_sp]
    have hs5_x5 : s5.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (idx % 8) := by
      rw [hs5_def, readReg64_advancePC]; exact writeReg64_readReg64_same s4 5#5 (by decide) _
    have hs5_x4 : s5.readReg64 (.gpr 4#5) = (m (addr (a.committeeBits + idx / 8))).zeroExtend 64 := by
      rw [hs5_def, readReg64_advancePC, readReg64_gpr_ne (by decide) (by decide) (by decide), hs4_x4]
    have hs5_ne45 : ∀ j : BitVec 5, j ≠ 4#5 → j ≠ 5#5 → j ≠ 31#5 → s5.readReg64 (.gpr j) = s.readReg64 (.gpr j) := by
      intro j hj4 hj5 hj31
      rw [hs5_def, readReg64_advancePC, readReg64_gpr_ne hj31 (by decide) hj5, hs4_ne4 j hj4 hj31]
    -- Step 9: lsr w4, w4, w5
    have hf9 : e.prog.fetchMem s5.mem s5.pc = some i9 := by
      rw [hs5_mem, hs5_pc, fetch_at e a.preset s.mem himg hlod 9 (by omega), word_at a.preset 9 (by omega)]; exact dec9
    obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst i9 s5 := ⟨_, rfl⟩
    let shiftedByte : BitVec 64 :=
      (shift32 (((m (addr (a.committeeBits + idx / 8))).zeroExtend 64).truncate 32) .LSR
        ((BitVec.ofNat 64 (idx % 8)).truncate 32).toNat).zeroExtend 64
    have hbit_lsb : shiftedByte.getLsbD 0 = bitAt m a.committeeBits idx :=
      lsrv_bit_0 (m (addr (a.committeeBits + idx / 8))) (idx % 8) (Nat.mod_lt _ (by decide))
    have hs6_def : s6 = (s5.writeReg64 (.gpr 4#5) shiftedByte).advancePC := by
      rw [hs6]; dsimp only [Arm64.Program.evalInst, i9]
      have hval :
          BitVec.setWidth 64
            (BitVec.setWidth 32
              (BitVec.setWidth 64
                (shift32
                  (BitVec.setWidth 32
                    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (m (addr (a.committeeBits + idx / 8)))))))
                  .LSR
                  (BitVec.setWidth 32
                    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (idx % 8))))).toNat))) =
          shiftedByte := by
        dsimp only [shiftedByte, BitVec.truncate, BitVec.zeroExtend]
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        simp [hk]
      simp only [Arm64.execInstWithSvc, execDataProc2, Arm64.State.readReg,
        readReg32_gpr s5 4#5 (by decide), readReg32_gpr s5 5#5 (by decide), hs5_x4, hs5_x5,
        Arm64.State.writeReg, Arm64.State.writeReg64, show (4#5 == 31#5) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, BitVec.truncate, BitVec.zeroExtend,
        Arm64.State.advancePC]
      rw [hval]
    have hs6_run : s6.status = .Running := by rw [hs6_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs5_run]
    have hs6_mem : s6.mem = s.mem := by rw [hs6_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs5_mem]
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 10) := by
      rw [hs6_def, Arm64.State.advancePC, Arm64.State.writeReg64]; dsimp only; rw [hs5_pc]; exact pc_step e.base 9
    have hs6_sp : s6.sp = e.state.sp := by rw [hs6_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs5_sp]
    have hs6_x4 : s6.readReg64 (.gpr 4#5) = shiftedByte := by
      rw [hs6_def, readReg64_advancePC]; exact writeReg64_readReg64_same s5 4#5 (by decide) _
    have hs6_ne45 : ∀ j : BitVec 5, j ≠ 4#5 → j ≠ 5#5 → j ≠ 31#5 → s6.readReg64 (.gpr j) = s.readReg64 (.gpr j) := by
      intro j hj4 hj5 hj31
      rw [hs6_def, readReg64_advancePC, readReg64_gpr_ne hj31 (by decide) hj4, hs5_ne45 j hj4 hj5 hj31]
    -- Step 10: tbz w4, #0, +8
    have hf10 : e.prog.fetchMem s6.mem s6.pc = some i10 := by
      rw [hs6_mem, hs6_pc, fetch_at e a.preset s.mem himg hlod 10 (by omega), word_at a.preset 10 (by omega)]; exact dec10
    obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst i10 s6 := ⟨_, rfl⟩
    by_cases hbit : bitAt m a.committeeBits idx = true
    · -- Bit IS set: tbz NOT taken -> 11 (str [x2], #8), 12 (add x3, x3, #1), 13 (b word 4)
      have hs6_bit : (s6.readReg64 (.gpr 4#5))[0] = true := by
        change (s6.readReg64 (.gpr 4#5)).getLsbD 0 = true
        rw [hs6_x4, hbit_lsb, hbit]
      have hs7_def : s7 = s6.advancePC := by
        rw [hs7]; dsimp only [Arm64.Program.evalInst, i10]
        simp [Arm64.execInstWithSvc, hs6_bit]
      have hs7_run : s7.status = .Running := by rw [hs7_def]; simp [Arm64.State.advancePC, hs6_run]
      have hs7_mem : s7.mem = s.mem := by rw [hs7_def]; simp [Arm64.State.advancePC, hs6_mem]
      have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 11) := by
        rw [hs7_def, Arm64.State.advancePC]; dsimp only; rw [hs6_pc]; exact pc_step e.base 10
      have hs7_sp : s7.sp = e.state.sp := by rw [hs7_def]; simp [Arm64.State.advancePC, hs6_sp]
      have hs7_ne45 : ∀ j : BitVec 5, j ≠ 4#5 → j ≠ 5#5 → j ≠ 31#5 → s7.readReg64 (.gpr j) = s.readReg64 (.gpr j) := by
        intro j hj4 hj5 hj31
        rw [hs7_def]; simp only [Arm64.State.advancePC, Arm64.State.readReg64]; exact hs6_ne45 j hj4 hj5 hj31
      -- Step 11: str x3, [x2], #8
      have hfit_slot : Fits (a.out + 24 + 8 * cursor) 8 := by
        unfold Fits at hout_fit ⊢
        cases hpr : a.preset <;> simp only [outMinBytes_eq, maxCommitteesPerSlot_eq, hpr] at hout_fit hcur_lt_max <;> omega
      have hwithin_slot : ∀ p, Within (a.out + 24 + 8 * cursor) 8 p → spec.writable m a p := by
        intro p hp; dsimp only [spec, Lantern.Reference.GetCommitteeIndices.spec, writable]; unfold Within at hp ⊢
        cases hpr : a.preset <;> simp only [outMinBytes_eq, maxCommitteesPerSlot_eq, hpr] at hcur_lt_max ⊢ <;> omega
      have hcanW11 : s7.mem.canWrite (addr (a.out + 24 + 8 * cursor)) 8 = true := by
        rw [hs7_mem]; exact canWrite8_of_within s.mem (a.out + 24 + 8 * cursor) (fun p hp => hwr_p p (hwithin_slot p hp)) hfit_slot
      have hadd_slot8 : addr (a.out + 24 + 8 * cursor) + 8#64 = addr (a.out + 24 + 8 * (cursor + 1)) := by
        simp only [addr, ← BitVec.ofNat_add]
        congr 1
      have hx2_7 : s7.readReg64 (.gpr 2#5) = addr (a.out + 24 + 8 * cursor) := by
        rw [hs7_ne45 2#5 (by decide) (by decide) (by decide), hx2]
      have hx3_7 : s7.readReg64 (.gpr 3#5) = BitVec.ofNat 64 idx := by
        rw [hs7_ne45 3#5 (by decide) (by decide) (by decide), hx3]
      have hf11 : e.prog.fetchMem s7.mem s7.pc = some i11 := by
        rw [hs7_mem, hs7_pc, fetch_at e a.preset s.mem himg hlod 11 (by omega), word_at a.preset 11 (by omega)]; exact dec11
      obtain ⟨s8, hs8⟩ : ∃ s8, s8 = e.prog.evalInst i11 s7 := ⟨_, rfl⟩
      have hs8_def : s8 = ((s7.setMem (s7.mem.write64 (addr (a.out + 24 + 8 * cursor)) (BitVec.ofNat 64 idx))).writeReg64
          (.gpr 2#5) (addr (a.out + 24 + 8 * (cursor + 1)))).advancePC := by
        rw [hs8]; dsimp only [Arm64.Program.evalInst, i11]
        simp [Arm64.execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned, Arm64.AddrMode.baseReg,
          evalAddrMode, hx2_7, hx3_7, hcanW11, hadd_slot8, Arm64.Memory.writeSized, MemWidth.bytes]
      have hs8_run : s8.status = .Running := by
        rw [hs8_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, Arm64.State.setMem, hs7_run]
      have hs8_mem : s8.mem = s.mem.write64 (addr (a.out + 24 + 8 * cursor)) (BitVec.ofNat 64 idx) := by
        rw [hs8_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, Arm64.State.setMem, hs7_mem]
      have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 12) := by
        rw [hs8_def, Arm64.State.advancePC, Arm64.State.writeReg64, Arm64.State.setMem]
        dsimp only; rw [hs7_pc]; exact pc_step e.base 11
      have hs8_sp : s8.sp = e.state.sp := by
        rw [hs8_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, Arm64.State.setMem, hs7_sp]
      have hs8_loaded : e.prog.CodeLoaded s8.mem := by
        rw [hs8_mem]
        exact codeLoaded_write64_outside hlod (congrArg Arm64.Program.base himg) hlen_code (a.out + 24 + 8 * cursor) (BitVec.ofNat 64 idx)
          hfit_slot (fun p hp => by have := hdataApart p (hwithin_slot p hp); unfold image at this; rw [htb] at this; exact this)
      have hs8_x2 : s8.readReg64 (.gpr 2#5) = addr (a.out + 24 + 8 * (cursor + 1)) := by
        rw [hs8_def, Arm64.State.advancePC]
        exact writeReg64_readReg64_same _ 2#5 (by decide) _
      have hs8_ne2 : ∀ j : BitVec 5, j ≠ 2#5 → j ≠ 4#5 → j ≠ 5#5 → j ≠ 31#5 →
          s8.readReg64 (.gpr j) = s.readReg64 (.gpr j) := by
        intro j hj2 hj4 hj5 hj31
        rw [hs8_def, readReg64_advancePC, readReg64_gpr_ne hj31 (by decide) hj2]
        simp only [Arm64.State.setMem, Arm64.State.readReg64]
        exact hs7_ne45 j hj4 hj5 hj31
      -- Step 12: add x3, x3, #1
      have hf12 : e.prog.fetchMem s8.mem s8.pc = some i12 := by
        rw [hs8_pc, fetch_at e a.preset s8.mem himg hs8_loaded 12 (by omega), word_at a.preset 12 (by omega)]; exact dec12
      obtain ⟨s9, hs9⟩ : ∃ s9, s9 = e.prog.evalInst i12 s8 := ⟨_, rfl⟩
      have hx3_8 : s8.readReg64 (.gpr 3#5) = BitVec.ofNat 64 idx := by
        rw [hs8_ne2 3#5 (by decide) (by decide) (by decide) (by decide), hx3]
      have hs9_def : s9 = (s8.writeReg64 (.gpr 3#5) (BitVec.ofNat 64 (idx + 1))).advancePC := by
        rw [hs9]; dsimp only [Arm64.Program.evalInst, i12]
        simp [Arm64.execInstWithSvc, execAddSubImm, evalAddSub, Arm64.State.readReg,
          addWithCarry64_false_res, hx3_8, ← BitVec.ofNat_add, Arm64.State.writeReg,
          Arm64.State.writeReg64, show (3#5 == 31#5) = false from rfl]
      have hs9_run : s9.status = .Running := by rw [hs9_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs8_run]
      have hs9_mem : s9.mem = s8.mem := by rw [hs9_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64]
      have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (4 * 13) := by
        rw [hs9_def, Arm64.State.advancePC, Arm64.State.writeReg64]; dsimp only; rw [hs8_pc]; exact pc_step e.base 12
      have hs9_sp : s9.sp = e.state.sp := by rw [hs9_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs8_sp]
      -- Step 13: b word 4
      have hf13 : e.prog.fetchMem s9.mem s9.pc = some i13 := by
        rw [hs9_mem, hs9_pc, fetch_at e a.preset s8.mem himg hs8_loaded 13 (by omega), word_at a.preset 13 (by omega)]; exact dec13
      obtain ⟨s10, hs10⟩ : ∃ s10, s10 = e.prog.evalInst i13 s9 := ⟨_, rfl⟩
      have hs10_def : s10 = s9.setPC (e.base + BitVec.ofNat 64 (4 * 4)) := by
        rw [hs10]; dsimp only [Arm64.Program.evalInst, i13]
        simp only [Arm64.execInstWithSvc, hs9_pc]
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
      have hs10_run : s10.status = .Running := by rw [hs10_def]; simp [Arm64.State.setPC, hs9_run]
      have hs10_mem : s10.mem = s8.mem := by rw [hs10_def]; simp [Arm64.State.setPC, hs9_mem]
      have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (4 * 4) := by rw [hs10_def]; rfl
      have hs10_sp : s10.sp = e.state.sp := by rw [hs10_def]; simp [Arm64.State.setPC, hs9_sp]
      have hs10_x0 : s10.readReg64 (.gpr 0#5) = addr a.committeeBits := by
        rw [hs10_def, readReg64_setPC]
        rw [hs9_def, readReg64_advancePC, readReg64_gpr_ne (by decide) (by decide) (by decide)]
        rw [hs8_ne2 0#5 (by decide) (by decide) (by decide) (by decide), hx0]
      have hs10_x1 : s10.readReg64 (.gpr 1#5) = addr a.out := by
        rw [hs10_def, readReg64_setPC]
        rw [hs9_def, readReg64_advancePC, readReg64_gpr_ne (by decide) (by decide) (by decide)]
        rw [hs8_ne2 1#5 (by decide) (by decide) (by decide) (by decide), hx1]
      have hs10_x2 : s10.readReg64 (.gpr 2#5) = addr (a.out + 24 + 8 * (cursor + 1)) := by
        rw [hs10_def, readReg64_setPC]
        rw [hs9_def, readReg64_advancePC, readReg64_gpr_ne (by decide) (by decide) (by decide), hs8_x2]
      have hs10_x3 : s10.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (idx + 1) := by
        rw [hs10_def, readReg64_setPC]
        rw [hs9_def, readReg64_advancePC]; exact writeReg64_readReg64_same s8 3#5 (by decide) _
      have hs10_cb : ∀ j < committeeBitsBytes a.preset,
          s10.mem.read8 (addr (a.committeeBits + j)) = m (addr (a.committeeBits + j)) := by
        intro j hj
        rw [hs10_mem, hs8_mem]
        have hnw : ¬Within (a.out + 24 + 8 * cursor) 8 (addr (a.committeeBits + j)) := by
          intro hw
          have hwr := hwithin_slot _ hw
          dsimp only [spec, Lantern.Reference.GetCommitteeIndices.spec, writable] at hwr
          unfold Within at hwr
          unfold Fits at hcb_fit hout_fit
          have haddr : (addr (a.committeeBits + j)).toNat = a.committeeBits + j := by
            unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          rw [haddr] at hwr
          rcases hapart with hlt | hlt <;> omega
        rw [read8_write64_outside s.mem (a.out + 24 + 8 * cursor) hfit_slot _ _ hnw]
        exact hcb j hj
      have hs10_wr : ∀ p, spec.writable m a p → s10.mem.canRead p 1 = true ∧ s10.mem.canWrite p 1 = true := by
        intro p hp; rw [hs10_mem, hs8_mem]
        exact ⟨(canWrite_perm_write64 s.mem _ _ p).1 (hwr_p p hp).1,
               (canWrite_perm_write64 s.mem _ _ p).2 (hwr_p p hp).2⟩
      have hs10_rd : ∀ p, spec.readable m a p → s10.mem.canRead p 1 = true := by
        intro p hp; rw [hs10_mem, hs8_mem]; exact (canWrite_perm_write64 s.mem _ _ p).1 (hrd_p p hp)
      have hs10_saved : ∀ k, 19 ≤ k → k ≤ 29 → s10.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
        intro k hk1 hk2
        have h2 : BitVec.ofNat 5 k ≠ 2#5 := by intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
        have h3 : BitVec.ofNat 5 k ≠ 3#5 := by intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
        have h4 : BitVec.ofNat 5 k ≠ 4#5 := by intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
        have h5 : BitVec.ofNat 5 k ≠ 5#5 := by intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
        have h31 : BitVec.ofNat 5 k ≠ 31#5 := by intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
        rw [hs10_def, readReg64_setPC]
        rw [hs9_def, readReg64_advancePC]; dsimp only [argReg]
        rw [readReg64_gpr_ne h31 (by decide) h3, hs8_ne2 _ h2 h4 h5 h31]
        exact hsaved k hk1 hk2
      have hs10_x18 : s10.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
        rw [hs10_def, readReg64_setPC]
        rw [hs9_def, readReg64_advancePC]; dsimp only [argReg]
        rw [readReg64_gpr_ne (by decide) (by decide) (by decide), hs8_ne2 18#5 (by decide) (by decide) (by decide) (by decide)]
        exact hx18
      have hs10_x30 : s10.readReg64 (.gpr 30#5) = ret e := by
        rw [hs10_def, readReg64_setPC]
        rw [hs9_def, readReg64_advancePC, readReg64_gpr_ne (by decide) (by decide) (by decide),
          hs8_ne2 30#5 (by decide) (by decide) (by decide) (by decide)]
        exact hx30
      have hcur_next : cursor + 1 = (collectIndices m a.committeeBits 0 (idx + 1)).length := by
        rw [collectIndices_append m a.committeeBits 0 idx 1, List.length_append, ← hcur_len]
        simp [collectIndices, Nat.zero_add, hbit]
      obtain ⟨f, evs_tail, hwalk_tail, hlen_tail, hacc_tail, hcalls_tail, hstk_tail, hf_run, hf_pc, hf_sp,
        hf_saved, hf_x18, hf_x0, hf_cnt, hf_entries, hf_out⟩ :=
        ih (idx + 1) (cursor + 1) s10 (by omega) hcur_next (by omega) hs10_run (hs10_mem ▸ hs8_loaded)
          hs10_pc hs10_sp hs10_x0 hs10_x1 hs10_x2 hs10_x3 hs10_cb hs10_wr hs10_rd hs10_saved hs10_x18 hs10_x30
      let pre : List Event :=
        [e.mkEvent (i4 a.preset) s, e.mkEvent i5 s1, e.mkEvent i6 s2, e.mkEvent i7 s3, e.mkEvent i8 s4,
         e.mkEvent i9 s5, e.mkEvent i10 s6, e.mkEvent i11 s7, e.mkEvent i12 s8, e.mkEvent i13 s9]
      have hwalk : DWalk e.prog e.mkEvent 0 s f (pre ++ evs_tail) :=
        dwalk_step_nc hrun hf4 (by cases a.preset <;> decide) (by cases a.preset <;> decide)
          (hs1 ▸ dwalk_step_nc hs1_run hf5 (by decide) (by decide)
            (hs2 ▸ dwalk_step_nc hs2_run hf6 (by decide) (by decide)
              (hs3 ▸ dwalk_step_nc hs3_run hf7 (by decide) (by decide)
                (hs4 ▸ dwalk_step_nc hs4_run hf8 (by decide) (by decide)
                  (hs5 ▸ dwalk_step_nc hs5_run hf9 (by decide) (by decide)
                    (hs6 ▸ dwalk_step_nc hs6_run hf10 (by decide) (by decide)
                      (hs7 ▸ dwalk_step_nc hs7_run hf11 (by decide) (by decide)
                        (hs8 ▸ dwalk_step_nc hs8_run hf12 (by decide) (by decide)
                          (hs9 ▸ dwalk_step_nc hs9_run hf13 (by decide) (by decide)
                            (hs10 ▸ hwalk_tail))))))))))
      have hcol : collectIndices m a.committeeBits idx (rem + 1) =
          idx :: collectIndices m a.committeeBits (idx + 1) rem := by simp [collectIndices, hbit]
      refine ⟨f, pre ++ evs_tail, hwalk, by rw [hcol, List.length_cons]; simp only [pre, List.length_append, List.length_cons, List.length_nil]; omega,
        ?_, ?_, ?_, hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0, hf_cnt, ?_, ?_⟩
      · simp only [List.flatMap_append, hacc_tail, pre, List.flatMap_cons, List.flatMap_nil,
          hmk, mkEv, dataAccesses, evalAddrMode, i4, im4, in4, i5, i6, i7, i8, i9, i10, i11, i12, i13,
          hx2_7, hs3_x4, extendVal_uxtx_0, hea7, show s3.readReg64 (.gpr 0#5) = addr a.committeeBits by rw [hs3_ne4 0#5 (by decide) (by decide), hx0],
          MemWidth.bytes, loopAccesses, hbit, ↓reduceIte]
        cases a.preset <;> simp [List.cons_append, List.nil_append]
      · rw [calls_append, hcalls_tail]
        have hcalls_pre : calls e pre = [] := by
          apply calls_eq_nil_of_all; intro ev hev
          simp only [pre, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            cases a.preset <;> simp [hmk, mkEv, i4, im4, in4, i5, i6, i7, i8, i9, i10, i11, i12, i13]
        rw [hcalls_pre, List.nil_append]
      · rw [stackUse_append e pre evs_tail (by
          apply stackUse_eq_zero_of_sp; intro ev hev
          simp only [pre, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [hmk, mkEv, hsp, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp, hs7_sp, hs8_sp, hs9_sp]),
          hstk_tail]
      · intro i
        have helem : ∀ {L1 L2 : List Nat} (h : L1 = L2) (k : Fin L1.length),
            L1[k] = L2[k.val]'(h ▸ k.isLt) := by intro L1 L2 h k; subst h; rfl
        rw [helem hcol i]
        rcases i with ⟨ival, hilt⟩
        cases ival with
        | zero =>
          simp only [List.getElem_cons_zero, Nat.add_zero]
          have hag : ∀ k < 8, f.mem.read8 (addr (a.out + 24 + 8 * cursor + k)) =
              s8.mem.read8 (addr (a.out + 24 + 8 * cursor + k)) := by
            intro k hk
            have hnw_tail : ¬Within (a.out + 24 + 8 * (cursor + 1))
                (8 * (collectIndices m a.committeeBits (idx + 1) rem).length)
                (addr (a.out + 24 + 8 * cursor + k)) := by
              intro hw; unfold Within addr at hw
              have hlt1 : a.out + 24 + 8 * cursor + k < 2 ^ 64 := by unfold Fits at hfit_slot; omega
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1] at hw; omega
            have hnw_16 : ¬Within (a.out + 16) 8 (addr (a.out + 24 + 8 * cursor + k)) := by
              intro hw; unfold Within addr at hw
              have hlt1 : a.out + 24 + 8 * cursor + k < 2 ^ 64 := by unfold Fits at hfit_slot; omega
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1] at hw; omega
            rw [hf_out _ hnw_tail hnw_16, hs10_mem]
          have hle_eq : u64At (fun p => f.mem.read8 p) (a.out + 24 + 8 * cursor) =
              u64At (fun p => s8.mem.read8 p) (a.out + 24 + 8 * cursor) := by
            unfold u64At; exact readLE_eq_of_agree _ _ _ 8 hag
          rw [hle_eq, hs8_mem, readLE_write64 _ _ _ hfit_slot, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hidx_lt]
        | succ j =>
          have hj' : j < (collectIndices m a.committeeBits (idx + 1) rem).length := by
            simpa [hcol, List.length_cons] using hilt
          have h := hf_entries ⟨j, hj'⟩
          simpa [Nat.add_assoc, show cursor + (j + 1) = (cursor + 1) + j by omega] using h
      · intro p hp hnw16
        rw [hcol, List.length_cons] at hp
        have hnw_tail : ¬Within (a.out + 24 + 8 * (cursor + 1))
            (8 * (collectIndices m a.committeeBits (idx + 1) rem).length) p := by
          intro hw; apply hp; unfold Within at hw ⊢; omega
        have hnw_slot : ¬Within (a.out + 24 + 8 * cursor) 8 p := by
          intro hw; apply hp; unfold Within at hw ⊢; omega
        rw [hf_out p hnw_tail hnw16, hs10_mem, hs8_mem,
          read8_write64_outside s.mem (a.out + 24 + 8 * cursor) hfit_slot _ p hnw_slot]
    · -- Bit is NOT set: tbz TAKEN -> 12 (add x3, x3, #1), 13 (b word 4)
      have hbit_f : bitAt m a.committeeBits idx = false := Bool.eq_false_iff.mpr hbit
      have hs6_bit : (s6.readReg64 (.gpr 4#5))[0] = false := by
        change (s6.readReg64 (.gpr 4#5)).getLsbD 0 = false
        rw [hs6_x4, hbit_lsb, hbit_f]
      have hs7_def : s7 = s6.setPC (e.base + BitVec.ofNat 64 (4 * 12)) := by
        rw [hs7]; dsimp only [Arm64.Program.evalInst, i10]
        simp [Arm64.execInstWithSvc, hs6_bit, hs6_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs7_run : s7.status = .Running := by rw [hs7_def]; simp [Arm64.State.setPC, hs6_run]
      have hs7_mem : s7.mem = s.mem := by rw [hs7_def]; simp [Arm64.State.setPC, hs6_mem]
      have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 12) := by rw [hs7_def]; rfl
      have hs7_sp : s7.sp = e.state.sp := by rw [hs7_def]; simp [Arm64.State.setPC, hs6_sp]
      have hs7_ne45 : ∀ j : BitVec 5, j ≠ 4#5 → j ≠ 5#5 → j ≠ 31#5 → s7.readReg64 (.gpr j) = s.readReg64 (.gpr j) := by
        intro j hj4 hj5 hj31
        rw [hs7_def]; simp only [Arm64.State.setPC, Arm64.State.readReg64]; exact hs6_ne45 j hj4 hj5 hj31
      -- Step 12: add x3, x3, #1
      have hf12 : e.prog.fetchMem s7.mem s7.pc = some i12 := by
        rw [hs7_mem, hs7_pc, fetch_at e a.preset s.mem himg hlod 12 (by omega), word_at a.preset 12 (by omega)]; exact dec12
      obtain ⟨s8, hs8⟩ : ∃ s8, s8 = e.prog.evalInst i12 s7 := ⟨_, rfl⟩
      have hx3_7 : s7.readReg64 (.gpr 3#5) = BitVec.ofNat 64 idx := by
        rw [hs7_ne45 3#5 (by decide) (by decide) (by decide), hx3]
      have hs8_def : s8 = (s7.writeReg64 (.gpr 3#5) (BitVec.ofNat 64 (idx + 1))).advancePC := by
        rw [hs8]; dsimp only [Arm64.Program.evalInst, i12]
        simp [Arm64.execInstWithSvc, execAddSubImm, evalAddSub, Arm64.State.readReg,
          addWithCarry64_false_res, hx3_7, ← BitVec.ofNat_add, Arm64.State.writeReg,
          Arm64.State.writeReg64, show (3#5 == 31#5) = false from rfl]
      have hs8_run : s8.status = .Running := by rw [hs8_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs7_run]
      have hs8_mem : s8.mem = s.mem := by rw [hs8_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs7_mem]
      have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 13) := by
        rw [hs8_def, Arm64.State.advancePC, Arm64.State.writeReg64]; dsimp only; rw [hs7_pc]; exact pc_step e.base 12
      have hs8_sp : s8.sp = e.state.sp := by rw [hs8_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs7_sp]
      -- Step 13: b word 4
      have hf13 : e.prog.fetchMem s8.mem s8.pc = some i13 := by
        rw [hs8_mem, hs8_pc, fetch_at e a.preset s.mem himg hlod 13 (by omega), word_at a.preset 13 (by omega)]; exact dec13
      obtain ⟨s9, hs9⟩ : ∃ s9, s9 = e.prog.evalInst i13 s8 := ⟨_, rfl⟩
      have hs9_def : s9 = s8.setPC (e.base + BitVec.ofNat 64 (4 * 4)) := by
        rw [hs9]; dsimp only [Arm64.Program.evalInst, i13]
        simp only [Arm64.execInstWithSvc, hs8_pc]
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
      have hs9_run : s9.status = .Running := by rw [hs9_def]; simp [Arm64.State.setPC, hs8_run]
      have hs9_mem : s9.mem = s.mem := by rw [hs9_def]; simp [Arm64.State.setPC, hs8_mem]
      have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (4 * 4) := by rw [hs9_def]; rfl
      have hs9_sp : s9.sp = e.state.sp := by rw [hs9_def]; simp [Arm64.State.setPC, hs8_sp]
      have hs9_x0 : s9.readReg64 (.gpr 0#5) = addr a.committeeBits := by
        rw [hs9_def, readReg64_setPC]
        rw [hs8_def, readReg64_advancePC, readReg64_gpr_ne (by decide) (by decide) (by decide)]
        rw [hs7_ne45 0#5 (by decide) (by decide) (by decide), hx0]
      have hs9_x1 : s9.readReg64 (.gpr 1#5) = addr a.out := by
        rw [hs9_def, readReg64_setPC]
        rw [hs8_def, readReg64_advancePC, readReg64_gpr_ne (by decide) (by decide) (by decide)]
        rw [hs7_ne45 1#5 (by decide) (by decide) (by decide), hx1]
      have hs9_x2 : s9.readReg64 (.gpr 2#5) = addr (a.out + 24 + 8 * cursor) := by
        rw [hs9_def, readReg64_setPC]
        rw [hs8_def, readReg64_advancePC, readReg64_gpr_ne (by decide) (by decide) (by decide)]
        rw [hs7_ne45 2#5 (by decide) (by decide) (by decide), hx2]
      have hs9_x3 : s9.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (idx + 1) := by
        rw [hs9_def, readReg64_setPC]
        rw [hs8_def, readReg64_advancePC]; exact writeReg64_readReg64_same s7 3#5 (by decide) _
      have hs9_saved : ∀ k, 19 ≤ k → k ≤ 29 → s9.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
        intro k hk1 hk2
        have h3 : BitVec.ofNat 5 k ≠ 3#5 := by intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
        have h4 : BitVec.ofNat 5 k ≠ 4#5 := by intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
        have h5 : BitVec.ofNat 5 k ≠ 5#5 := by intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
        have h31 : BitVec.ofNat 5 k ≠ 31#5 := by intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
        rw [hs9_def, readReg64_setPC]
        rw [hs8_def, readReg64_advancePC]; dsimp only [argReg]
        rw [readReg64_gpr_ne h31 (by decide) h3, hs7_ne45 _ h4 h5 h31]
        exact hsaved k hk1 hk2
      have hs9_x18 : s9.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
        rw [hs9_def, readReg64_setPC]
        rw [hs8_def, readReg64_advancePC]; dsimp only [argReg]
        rw [readReg64_gpr_ne (by decide) (by decide) (by decide), hs7_ne45 18#5 (by decide) (by decide) (by decide)]
        exact hx18
      have hs9_x30 : s9.readReg64 (.gpr 30#5) = ret e := by
        rw [hs9_def, readReg64_setPC]
        rw [hs8_def, readReg64_advancePC, readReg64_gpr_ne (by decide) (by decide) (by decide),
          hs7_ne45 30#5 (by decide) (by decide) (by decide)]
        exact hx30
      have hcur_next : cursor = (collectIndices m a.committeeBits 0 (idx + 1)).length := by
        rw [collectIndices_append m a.committeeBits 0 idx 1, List.length_append, ← hcur_len]
        simp [collectIndices, Nat.zero_add, hbit_f]
      obtain ⟨f, evs_tail, hwalk_tail, hlen_tail, hacc_tail, hcalls_tail, hstk_tail, hf_run, hf_pc, hf_sp,
        hf_saved, hf_x18, hf_x0, hf_cnt, hf_entries, hf_out⟩ :=
        ih (idx + 1) cursor s9 (by omega) hcur_next (by omega) hs9_run (hs9_mem ▸ hlod)
          hs9_pc hs9_sp hs9_x0 hs9_x1 hs9_x2 hs9_x3 (fun j hj => by rw [hs9_mem]; exact hcb j hj)
          (fun p hp => by rw [hs9_mem]; exact hwr_p p hp) (fun p hp => by rw [hs9_mem]; exact hrd_p p hp)
          hs9_saved hs9_x18 hs9_x30
      let pre : List Event :=
        [e.mkEvent (i4 a.preset) s, e.mkEvent i5 s1, e.mkEvent i6 s2, e.mkEvent i7 s3, e.mkEvent i8 s4,
         e.mkEvent i9 s5, e.mkEvent i10 s6, e.mkEvent i12 s7, e.mkEvent i13 s8]
      have hwalk : DWalk e.prog e.mkEvent 0 s f (pre ++ evs_tail) :=
        dwalk_step_nc hrun hf4 (by cases a.preset <;> decide) (by cases a.preset <;> decide)
          (hs1 ▸ dwalk_step_nc hs1_run hf5 (by decide) (by decide)
            (hs2 ▸ dwalk_step_nc hs2_run hf6 (by decide) (by decide)
              (hs3 ▸ dwalk_step_nc hs3_run hf7 (by decide) (by decide)
                (hs4 ▸ dwalk_step_nc hs4_run hf8 (by decide) (by decide)
                  (hs5 ▸ dwalk_step_nc hs5_run hf9 (by decide) (by decide)
                    (hs6 ▸ dwalk_step_nc hs6_run hf10 (by decide) (by decide)
                      (hs7 ▸ dwalk_step_nc hs7_run hf12 (by decide) (by decide)
                        (hs8 ▸ dwalk_step_nc hs8_run hf13 (by decide) (by decide)
                          (hs9 ▸ hwalk_tail)))))))))
      have hcol : collectIndices m a.committeeBits idx (rem + 1) =
          collectIndices m a.committeeBits (idx + 1) rem := by simp [collectIndices, hbit_f]
      refine ⟨f, pre ++ evs_tail, hwalk, by rw [hcol]; simp only [pre, List.length_append, List.length_cons, List.length_nil]; omega,
        ?_, ?_, ?_, hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0, hf_cnt, ?_, ?_⟩
      · simp only [List.flatMap_append, hacc_tail, pre, List.flatMap_cons, List.flatMap_nil,
          hmk, mkEv, dataAccesses, evalAddrMode, i4, im4, in4, i5, i6, i7, i8, i9, i10, i12, i13,
          hs3_x4, extendVal_uxtx_0, hea7, show s3.readReg64 (.gpr 0#5) = addr a.committeeBits by rw [hs3_ne4 0#5 (by decide) (by decide), hx0],
          MemWidth.bytes, loopAccesses, hbit_f, Bool.false_eq_true, ↓reduceIte]
        cases a.preset <;> simp [List.cons_append, List.nil_append]
      · rw [calls_append, hcalls_tail]
        have hcalls_pre : calls e pre = [] := by
          apply calls_eq_nil_of_all; intro ev hev
          simp only [pre, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            cases a.preset <;> simp [hmk, mkEv, i4, im4, in4, i5, i6, i7, i8, i9, i10, i12, i13]
        rw [hcalls_pre, List.nil_append]
      · rw [stackUse_append e pre evs_tail (by
          apply stackUse_eq_zero_of_sp; intro ev hev
          simp only [pre, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [hmk, mkEv, hsp, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp, hs7_sp, hs8_sp]),
          hstk_tail]
      · intro i
        have helem : ∀ {L1 L2 : List Nat} (h : L1 = L2) (k : Fin L1.length),
            L1[k] = L2[k.val]'(h ▸ k.isLt) := by intro L1 L2 h k; subst h; rfl
        rw [helem hcol i]
        exact hf_entries ⟨i.val, hcol ▸ i.isLt⟩
      · intro p hp hnw16; rw [hcol] at hp; rw [hf_out p hp hnw16, hs9_mem]

/-! ### Full Function Execution (`eval_fn`) -/

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hadm : machine.admissible e m a) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      evs.flatMap Event.accesses = fullAccesses a m ∧
      calls e evs = [] ∧
      evs.length = 12 + 9 * maxCommitteesPerSlot a.preset +
        (collectIndices m a.committeeBits 0 (maxCommitteesPerSlot a.preset)).length ∧
      spec.Guarantees .arm64 stepBound (Lantern.Proofs.ARM64.Contract.stack e) m a
        (Lantern.Proofs.ARM64.Contract.project e f evs) ∧
      f.status = .Running ∧
      f.pc = ret e ∧
      f.sp = e.state.sp ∧
      (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
  obtain ⟨himg_rec, hadm_base⟩ := hadm
  obtain ⟨himg, htb, hmk, hentoff⟩ := himg_rec
  have htb80 : e.textBytes = 80 := htb
  have hlen_code : e.prog.code.length = 80 := by
    rw [himg]; simpa [Array.length_toList, presetWords_size] using ofWords_code_length e.base (presetWords a.preset).toList
  obtain ⟨hout_al, hcb_fit, hout_fit, hapart⟩ := hent
  have hpc0 : e.state.pc = e.base + BitVec.ofNat 64 (4 * 0) := by rw [hadm_base.pc, hentoff]
  have hx0_0 : e.state.readReg64 (.gpr 0#5) = addr a.committeeBits := by
    have h := hadm_base.argRegs 0 (by simp [argsList, GetCommitteeIndices.argsList])
    simpa [argsList, GetCommitteeIndices.argsList, argReg, addr] using h
  have hx1_0 : e.state.readReg64 (.gpr 1#5) = addr a.out := by
    have h := hadm_base.argRegs 1 (by simp [argsList, GetCommitteeIndices.argsList])
    simpa [argsList, GetCommitteeIndices.argsList, argReg, addr] using h
  have hadd8 : addr a.out + 8#64 = addr (a.out + 8) := by
    unfold Fits at hout_fit
    exact addr_add_nat a.out 8 (by cases hpr : a.preset <;> simp [outMinBytes_eq, hpr] at hout_fit <;> omega)
  have hadd24 : addr a.out + 0x18#64 = addr (a.out + 24) := by
    unfold Fits at hout_fit
    exact addr_add_nat a.out 24 (by cases hpr : a.preset <;> simp [outMinBytes_eq, hpr] at hout_fit <;> omega)
  have hfit_off8 : Fits (a.out + 8) 8 := by
    unfold Fits at hout_fit ⊢; cases hpr : a.preset <;> simp [outMinBytes_eq, hpr] at hout_fit <;> omega
  have hwithin_off8 : ∀ p, Within (a.out + 8) 8 p → spec.writable m a p := by
    intro p hp; dsimp only [spec, Lantern.Reference.GetCommitteeIndices.spec, writable]; unfold Within at hp ⊢
    cases hpr : a.preset <;> simp [outMinBytes_eq, hpr] at * <;> omega
  have hfit_off16 : Fits (a.out + 16) 8 := by
    unfold Fits at hout_fit ⊢; cases hpr : a.preset <;> simp [outMinBytes_eq, hpr] at hout_fit <;> omega
  have hwithin_off16 : ∀ p, Within (a.out + 16) 8 p → spec.writable m a p := by
    intro p hp; dsimp only [spec, Lantern.Reference.GetCommitteeIndices.spec, writable]; unfold Within at hp ⊢
    cases hpr : a.preset <;> simp [outMinBytes_eq, hpr] at * <;> omega
  -- Step 0: mov x2, #0x18
  have hf0 : e.prog.fetchMem e.state.mem e.state.pc = some i0 := by
    rw [hpc0, fetch_at e a.preset e.state.mem himg hadm_base.loaded 0 (by omega), word_at a.preset 0 (by omega)]; exact dec0
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst i0 e.state := ⟨_, rfl⟩
  have hs1_def : s1 = (e.state.writeReg64 (.gpr 2#5) 24#64).advancePC := by
    rw [hs1]; dsimp only [Arm64.Program.evalInst, i0]
    simp [Arm64.execInstWithSvc, execMoveWide, Arm64.State.writeReg, Arm64.State.writeReg64,
      show (2#5 == 31#5) = false from rfl]
  have hs1_run : s1.status = .Running := by rw [hs1_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hadm_base.running]
  have hs1_mem : s1.mem = e.state.mem := by rw [hs1_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64]
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by
    rw [hs1_def, Arm64.State.advancePC, Arm64.State.writeReg64]; dsimp only; rw [hpc0]; exact pc_step e.base 0
  have hs1_sp : s1.sp = e.state.sp := by rw [hs1_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64]
  have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr a.out := by
    rw [hs1_def, readReg64_advancePC, readReg64_gpr_ne (by decide) (by decide) (by decide), hx1_0]
  have hs1_x2 : s1.readReg64 (.gpr 2#5) = 24#64 := by
    rw [hs1_def, readReg64_advancePC]; exact writeReg64_readReg64_same e.state 2#5 (by decide) _
  -- Step 1: str x2, [x1, #8]
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [hs1_mem, hs1_pc, fetch_at e a.preset e.state.mem himg hadm_base.loaded 1 (by omega), word_at a.preset 1 (by omega)]; exact dec1
  have hcanW1 : s1.mem.canWrite (addr (a.out + 8)) 8 = true := by
    rw [hs1_mem]; exact canWrite8_of_within e.state.mem (a.out + 8) (fun p hp => hadm_base.writePerm p (hwithin_off8 p hp)) hfit_off8
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  have hs2_def : s2 = (s1.setMem (s1.mem.write64 (addr (a.out + 8)) 24#64)).advancePC := by
    rw [hs2]; dsimp only [Arm64.Program.evalInst, i1]
    simp [Arm64.execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned, Arm64.AddrMode.baseReg,
      evalAddrMode, hs1_x1, hadd8, hs1_x2, hcanW1, Arm64.Memory.writeSized, MemWidth.bytes]
  have hs2_run : s2.status = .Running := by rw [hs2_def]; simp [Arm64.State.advancePC, Arm64.State.setMem, hs1_run]
  have hs2_mem : s2.mem = e.state.mem.write64 (addr (a.out + 8)) 24#64 := by
    rw [hs2_def]; simp [Arm64.State.advancePC, Arm64.State.setMem, hs1_mem]
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by
    rw [hs2_def, Arm64.State.advancePC, Arm64.State.setMem]; dsimp only; rw [hs1_pc]; exact pc_step e.base 1
  have hs2_sp : s2.sp = e.state.sp := by rw [hs2_def]; simp [Arm64.State.advancePC, Arm64.State.setMem, hs1_sp]
  have hs2_loaded : e.prog.CodeLoaded s2.mem := by
    rw [hs2_mem]
    exact codeLoaded_write64_outside hadm_base.loaded (congrArg Arm64.Program.base himg) hlen_code (a.out + 8) 24#64 hfit_off8
      (fun p hp => by have := hadm_base.dataApart p (hwithin_off8 p hp); unfold image at this; rw [htb80] at this; exact this)
  have hs2_x1 : s2.readReg64 (.gpr 1#5) = addr a.out := by
    rw [hs2_def, readReg64_advancePC]; simp only [Arm64.State.setMem, Arm64.State.readReg64]; exact hs1_x1
  -- Step 2: add x2, x1, #0x18
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    rw [hs2_pc, fetch_at e a.preset s2.mem himg hs2_loaded 2 (by omega), word_at a.preset 2 (by omega)]; exact dec2
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
  have hs3_def : s3 = (s2.writeReg64 (.gpr 2#5) (addr (a.out + 24))).advancePC := by
    rw [hs3]; dsimp only [Arm64.Program.evalInst, i2]
    simp [Arm64.execInstWithSvc, execAddSubImm, evalAddSub, Arm64.State.readReg,
      addWithCarry64_false_res, hs2_x1, hadd24, Arm64.State.writeReg, Arm64.State.writeReg64,
      show (2#5 == 31#5) = false from rfl]
  have hs3_run : s3.status = .Running := by rw [hs3_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs2_run]
  have hs3_mem : s3.mem = s2.mem := by rw [hs3_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64]
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by
    rw [hs3_def, Arm64.State.advancePC, Arm64.State.writeReg64]; dsimp only; rw [hs2_pc]; exact pc_step e.base 2
  have hs3_sp : s3.sp = e.state.sp := by rw [hs3_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs2_sp]
  -- Step 3: mov x3, #0
  have hf3 : e.prog.fetchMem s3.mem s3.pc = some i3 := by
    rw [hs3_mem, hs3_pc, fetch_at e a.preset s2.mem himg hs2_loaded 3 (by omega), word_at a.preset 3 (by omega)]; exact dec3
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst i3 s3 := ⟨_, rfl⟩
  have hs4_def : s4 = (s3.writeReg64 (.gpr 3#5) 0#64).advancePC := by
    rw [hs4]; dsimp only [Arm64.Program.evalInst, i3]
    simp [Arm64.execInstWithSvc, execMoveWide, Arm64.State.writeReg, Arm64.State.writeReg64,
      show (3#5 == 31#5) = false from rfl]
  have hs4_run : s4.status = .Running := by rw [hs4_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs3_run]
  have hs4_mem : s4.mem = s2.mem := by rw [hs4_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs3_mem]
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by
    rw [hs4_def, Arm64.State.advancePC, Arm64.State.writeReg64]; dsimp only; rw [hs3_pc]; exact pc_step e.base 3
  have hs4_sp : s4.sp = e.state.sp := by rw [hs4_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs3_sp]
  have hs4_other : ∀ j : BitVec 5, j ≠ 2#5 → j ≠ 3#5 → j ≠ 31#5 →
      s4.readReg64 (.gpr j) = e.state.readReg64 (.gpr j) := by
    intro j hj2 hj3 hj31
    rw [hs4_def, readReg64_advancePC, readReg64_gpr_ne hj31 (by decide) hj3]
    rw [hs3_def, readReg64_advancePC, readReg64_gpr_ne hj31 (by decide) hj2]
    rw [hs2_def, readReg64_advancePC, readReg64_setMem]
    rw [hs1_def, readReg64_advancePC, readReg64_gpr_ne hj31 (by decide) hj2]
  have hs4_x0 : s4.readReg64 (.gpr 0#5) = addr a.committeeBits := by
    rw [hs4_other 0#5 (by decide) (by decide) (by decide), hx0_0]
  have hs4_x1 : s4.readReg64 (.gpr 1#5) = addr a.out := by
    rw [hs4_other 1#5 (by decide) (by decide) (by decide), hx1_0]
  have hs4_x2 : s4.readReg64 (.gpr 2#5) = addr (a.out + 24 + 8 * 0) := by
    rw [hs4_def, readReg64_advancePC, readReg64_gpr_ne (by decide) (by decide) (by decide)]
    rw [hs3_def, readReg64_advancePC]; simpa [Nat.mul_zero, Nat.add_zero] using writeReg64_readReg64_same s2 2#5 (by decide) _
  have hs4_x3 : s4.readReg64 (.gpr 3#5) = BitVec.ofNat 64 0 := by
    rw [hs4_def, readReg64_advancePC]; exact writeReg64_readReg64_same s3 3#5 (by decide) _
  have hs4_cb : ∀ j < committeeBitsBytes a.preset,
      s4.mem.read8 (addr (a.committeeBits + j)) = m (addr (a.committeeBits + j)) := by
    intro j hj
    rw [hs4_mem, hs2_mem]
    have hnw : ¬Within (a.out + 8) 8 (addr (a.committeeBits + j)) := by
      intro hw
      have hwr := hwithin_off8 _ hw
      dsimp only [spec, Lantern.Reference.GetCommitteeIndices.spec, writable] at hwr
      unfold Within at hwr
      unfold Fits at hcb_fit hout_fit
      have haddr : (addr (a.committeeBits + j)).toNat = a.committeeBits + j := by
        unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [haddr] at hwr
      rcases hapart with hlt | hlt <;> omega
    rw [read8_write64_outside e.state.mem (a.out + 8) hfit_off8 _ _ hnw, hadm_base.memory]
  have hs4_wr : ∀ p, spec.writable m a p → s4.mem.canRead p 1 = true ∧ s4.mem.canWrite p 1 = true := by
    intro p hp; rw [hs4_mem, hs2_mem]
    exact ⟨(canWrite_perm_write64 e.state.mem _ _ p).1 (hadm_base.writePerm p hp).1,
           (canWrite_perm_write64 e.state.mem _ _ p).2 (hadm_base.writePerm p hp).2⟩
  have hs4_rd : ∀ p, spec.readable m a p → s4.mem.canRead p 1 = true := by
    intro p hp; rw [hs4_mem, hs2_mem]; exact (canWrite_perm_write64 e.state.mem _ _ p).1 (hadm_base.readPerm p hp)
  have hs4_saved : ∀ k, 19 ≤ k → k ≤ 29 → s4.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk1 hk2
    have h2 : BitVec.ofNat 5 k ≠ 2#5 := by intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    have h3 : BitVec.ofNat 5 k ≠ 3#5 := by intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    have h31 : BitVec.ofNat 5 k ≠ 31#5 := by intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    exact hs4_other _ h2 h3 h31
  have hs4_x18 : s4.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) :=
    hs4_other 18#5 (by decide) (by decide) (by decide)
  have hs4_x30 : s4.readReg64 (.gpr 30#5) = ret e :=
    hs4_other 30#5 (by decide) (by decide) (by decide)
  -- Run loop
  obtain ⟨f, evs_loop, hwalk_loop, hlen_loop, hacc_loop, hcalls_loop, hstk_loop, hf_run, hf_pc, hf_sp,
    hf_saved, hf_x18, hf_x0, hf_cnt, hf_entries, hf_out⟩ :=
    eval_loop e m a himg htb80 hmk ⟨hout_al, hcb_fit, hout_fit, hapart⟩
      (fun p hp => hadm_base.dataApart p hp)
      (maxCommitteesPerSlot a.preset) 0 0 s4 (Nat.zero_add _) rfl (Nat.zero_le _)
      hs4_run (hs4_mem ▸ hs2_loaded) hs4_pc hs4_sp hs4_x0 hs4_x1 hs4_x2 hs4_x3
      hs4_cb hs4_wr hs4_rd hs4_saved hs4_x18 hs4_x30
  let pre : List Event := [e.mkEvent i0 e.state, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3]
  have hwalk : DWalk e.prog e.mkEvent 0 e.state f (pre ++ evs_loop) :=
    dwalk_step_nc hadm_base.running hf0 (by decide) (by decide)
      (hs1 ▸ dwalk_step_nc hs1_run hf1 (by decide) (by decide)
        (hs2 ▸ dwalk_step_nc hs2_run hf2 (by decide) (by decide)
          (hs3 ▸ dwalk_step_nc hs3_run hf3 (by decide) (by decide)
            (hs4 ▸ hwalk_loop))))
  have hacc_full : (pre ++ evs_loop).flatMap Event.accesses = fullAccesses a m := by
    simp only [hacc_loop, pre, List.flatMap_cons, hmk, mkEv, dataAccesses, evalAddrMode,
      i0, i1, i2, i3, hs1_x1, hadd8, MemWidth.bytes, fullAccesses, List.cons_append, List.nil_append]
  let cols := collectIndices m a.committeeBits 0 (maxCommitteesPerSlot a.preset)
  have hcols_le : cols.length ≤ maxCommitteesPerSlot a.preset :=
    collectIndices_length_le m a.committeeBits 0 (maxCommitteesPerSlot a.preset)
  have hlen_eq : (ref a.preset m a.committeeBits).length = cols.length := by
    have := congrArg List.length (ref_toNat_eq_collectIndices a.preset m a.committeeBits)
    simpa [List.length_map] using this
  have hcalls_nil : calls e (pre ++ evs_loop) = [] := by
    rw [calls_append, hcalls_loop]
    simp [pre, calls, hmk, mkEv, i0, i1, i2, i3]
  have hstk_zero : stackUse e (pre ++ evs_loop) = 0 := by
    rw [stackUse_append e pre evs_loop (by
      apply stackUse_eq_zero_of_sp; intro ev hev
      simp only [pre, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl <;> simp [hmk, mkEv, hs1_sp, hs2_sp, hs3_sp]), hstk_loop]
  have hlen_full : (pre ++ evs_loop).length = 12 + 9 * maxCommitteesPerSlot a.preset +
      (collectIndices m a.committeeBits 0 (maxCommitteesPerSlot a.preset)).length := by
    simp only [pre, List.length_append, List.length_cons, List.length_nil]
    omega
  refine ⟨f, pre ++ evs_loop, hwalk, hacc_full, hcalls_nil, hlen_full, ?_, hf_run, hf_pc, hf_sp, hf_saved, hf_x18⟩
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
  · -- result
    have hret0 : (f.readReg64 (argReg 0)).toNat = 0 := by rw [hf_x0]; rfl
    have hsz_same : HoldsU64 (fun p => f.mem.read8 p) a.out (u64At m a.out) := by
      refine ⟨readLE_lt_pow m a.out 8, ?_⟩
      unfold u64At
      apply readLE_eq_of_agree
      intro k hk
      have hnw_loop : ¬Within (a.out + 24 + 8 * 0) (8 * cols.length) (addr (a.out + k)) := by
        intro hw; unfold Within addr at hw
        have ha : a.out + k < 2 ^ 64 := by unfold Fits at hout_fit; omega
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at hw; omega
      have hnw16 : ¬Within (a.out + 16) 8 (addr (a.out + k)) := by
        intro hw; unfold Within addr at hw
        have ha : a.out + k < 2 ^ 64 := by unfold Fits at hout_fit; omega
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at hw; omega
      have hnw8 : ¬Within (a.out + 8) 8 (addr (a.out + k)) := by
        intro hw; unfold Within addr at hw
        have ha : a.out + k < 2 ^ 64 := by unfold Fits at hout_fit; omega
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at hw; omega
      rw [hf_out _ hnw_loop hnw16, hs4_mem, hs2_mem,
        read8_write64_outside e.state.mem (a.out + 8) hfit_off8 _ _ hnw8, hadm_base.memory]
    have hoff_eq : listOffset (fun p => f.mem.read8 p) a.out = 24 := by
      unfold listOffset
      have hag : u64At (fun p => f.mem.read8 p) (a.out + 8) =
          u64At (fun p => s4.mem.read8 p) (a.out + 8) := by
        unfold u64At
        apply readLE_eq_of_agree
        intro k hk
        have hnw_loop : ¬Within (a.out + 24 + 8 * 0) (8 * cols.length) (addr (a.out + 8 + k)) := by
          intro hw; unfold Within addr at hw
          have ha : a.out + 8 + k < 2 ^ 64 := by unfold Fits at hfit_off8; omega
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at hw; omega
        have hnw16 : ¬Within (a.out + 16) 8 (addr (a.out + 8 + k)) := by
          intro hw; unfold Within addr at hw
          have ha : a.out + 8 + k < 2 ^ 64 := by unfold Fits at hfit_off8; omega
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at hw; omega
        exact hf_out _ hnw_loop hnw16
      rw [hag, hs4_mem, hs2_mem, readLE_write64 e.state.mem (a.out + 8) 24#64 hfit_off8]
      rfl
    have hcnt_eq : listCount (fun p => f.mem.read8 p) a.out =
        (ref a.preset m a.committeeBits).length := by
      rw [hlen_eq]; exact hf_cnt
    have hmap_cols : (ref a.preset m a.committeeBits).map UInt64.toNat = cols :=
      ref_toNat_eq_collectIndices a.preset m a.committeeBits
    have hget_eq : ∀ {l1 l2 : List Nat}, l1 = l2 →
        ∀ (k : Nat) (hk1 : k < l1.length) (hk2 : k < l2.length), l1[k] = l2[k] := by
      rintro l1 _ rfl k hk1 hk2; rfl
    have hentries_eq : ∀ i : Fin (ref a.preset m a.committeeBits).length,
        HoldsU64 (fun p => f.mem.read8 p) (a.out + 24 + 8 * i.val)
          (ref a.preset m a.committeeBits)[i].toNat := by
      intro i
      have hilt : i.val < cols.length := hlen_eq ▸ i.isLt
      have hget : (ref a.preset m a.committeeBits)[i].toNat = cols[i.val] := by
        have h1 := hget_eq hmap_cols i.val (by simp [i.isLt]) hilt
        simpa using h1
      rw [hget]
      refine ⟨?_, ?_⟩
      · have hbd := collectIndices_mem_bounds m a.committeeBits 0 (maxCommitteesPerSlot a.preset)
          cols[i.val] (List.getElem_mem hilt)
        have hmax64 := maxCommittees_le_64 a.preset
        omega
      · simpa [Nat.zero_add] using hf_entries ⟨i.val, hilt⟩
    exact ⟨hret0, hsz_same, hoff_eq, hcnt_eq, hentries_eq⟩
  · -- writes
    intro p hp
    dsimp only [Lantern.Proofs.ARM64.Contract.project] at hp
    unfold dataBytes at hp
    rw [hacc_full] at hp
    simp only [fullAccesses, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', List.mem_flatMap,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨⟨acc, ⟨hacc, hwl⟩, hp_addr⟩, _⟩
    rcases hacc with (rfl | hloop) | rfl
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_addr
      rcases hp_addr with ⟨j, hj, rfl⟩
      left
      apply hwithin_off8
      unfold Within addr
      have hlt : a.out + 8 + j < 2 ^ 64 := by unfold Fits at hfit_off8; omega
      have hlt0 : a.out + 8 < 2 ^ 64 := by unfold Fits at hfit_off8; omega
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hlt0, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt hlt]
      omega
    · left
      exact loopAccesses_writes_subset a m 0 (maxCommitteesPerSlot a.preset) 0 acc
        (Nat.le_of_eq (Nat.zero_add _)) (Nat.zero_le _) hout_fit hloop (by simpa using hwl) p hp_addr
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_addr
      rcases hp_addr with ⟨j, hj, rfl⟩
      left
      apply hwithin_off16
      unfold Within addr
      have hlt : a.out + 16 + j < 2 ^ 64 := by unfold Fits at hfit_off16; omega
      have hlt0 : a.out + 16 < 2 ^ 64 := by unfold Fits at hfit_off16; omega
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hlt0, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt hlt]
      omega
  · -- reads
    intro p hp
    dsimp only [Lantern.Proofs.ARM64.Contract.project] at hp
    unfold dataBytes at hp
    rw [hacc_full] at hp
    simp only [fullAccesses, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', List.mem_flatMap,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨⟨acc, ⟨hacc, hrl⟩, hp_addr⟩, _⟩
    rcases hacc with (rfl | hloop) | rfl
    · simp at hrl
    · left
      exact loopAccesses_reads_subset a m 0 (maxCommitteesPerSlot a.preset) 0 acc
        (Nat.le_of_eq (Nat.zero_add _)) hcb_fit hloop (by simpa using hrl) p hp_addr
    · simp at hrl
  · -- unchanged
    intro p hnw _ _
    have hnw16 : ¬Within (a.out + 16) 8 p := fun h => hnw (hwithin_off16 p h)
    have hnw8 : ¬Within (a.out + 8) 8 p := fun h => hnw (hwithin_off8 p h)
    have hnw_loop : ¬Within (a.out + 24 + 8 * 0) (8 * cols.length) p := by
      intro h; apply hnw
      dsimp only [spec, Lantern.Reference.GetCommitteeIndices.spec, writable]; unfold Within at h ⊢
      cases hpr : a.preset <;> simp only [outMinBytes_eq, maxCommitteesPerSlot_eq, hpr] at hcols_le ⊢ <;> omega
    dsimp only [Lantern.Proofs.ARM64.Contract.project]
    rw [hf_out p hnw_loop hnw16, hs4_mem, hs2_mem,
      read8_write64_outside e.state.mem (a.out + 8) hfit_off8 _ p hnw8, hadm_base.memory]
  · -- rollback
    intro hne
    have hret0 : (f.readReg64 (argReg 0)).toNat = 0 := by rw [hf_x0]; rfl
    exact absurd hret0 hne
  · -- noFailedEffects
    intro _; rfl
  · -- calls
    intro c hc
    dsimp only [Lantern.Proofs.ARM64.Contract.project] at hc
    rw [hcalls_nil] at hc
    cases hc
  · -- stack
    dsimp only [Lantern.Proofs.ARM64.Contract.project]
    rw [hstk_zero]
    exact Nat.zero_le _
  · -- steps
    dsimp only [Lantern.Proofs.ARM64.Contract.project, stepBound]
    have hle : (collectIndices m a.committeeBits 0 (maxCommitteesPerSlot a.preset)).length ≤
        maxCommitteesPerSlot a.preset := hcols_le
    rw [hlen_full]
    omega
  · -- effects
    rfl

/-! ### Top-Level Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

private theorem collectIndices_eq_of_bits_eq (m₁ m₂ : Lantern.Reference.Memory) (cb n : Nat)
    (hbits : ∀ i < n, bitAt m₁ cb i = bitAt m₂ cb i) :
    ∀ rem idx, idx + rem ≤ n →
      collectIndices m₁ cb idx rem = collectIndices m₂ cb idx rem := by
  intro rem
  induction rem with
  | zero => intro _ _; rfl
  | succ rem ih =>
    intro idx hle
    simp only [collectIndices, hbits idx (by omega), ih (idx + 1) (by omega)]

private theorem dataBytes_eq_of_eq (e₁ e₂ : Env) (hpub : SamePublic e₁ e₂)
    (write : Bool) (evs₁ evs₂ : List Event)
    (hacc : evs₁.flatMap Event.accesses = evs₂.flatMap Event.accesses) :
    dataBytes e₁ write evs₁ = dataBytes e₂ write evs₂ := by
  unfold dataBytes
  rw [hacc]
  congr 1
  funext p
  have ⟨hbase, htb, _, hsb, _, hsp, _⟩ := hpub
  simp only [Lantern.Proofs.ARM64.Contract.stack, Lantern.Proofs.ARM64.Contract.image, Within,
    hbase, htb, hsb, hsp]

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent hadm
  obtain ⟨f, evs, hwalk, _, _, _, hguar, _, hpc, hsp, hsaved, hx18⟩ := eval_fn e m a hent hadm
  refine ⟨⟨f, Lantern.Proofs.ARM64.Contract.project e f evs, evs, hwalk, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hwalk', hproj⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hwalk'
  rw [hproj]
  exact ⟨hguar, ⟨hpc, hsp, hsaved, hx18⟩⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 _ hadm1 hadm2 hpub hmem_agree hexec1 hexec2
  obtain ⟨f₁', evs1, hwalk1, hacc1, hcalls1, hlen1, _, _, _, _, _, _⟩ := eval_fn e₁ m₁ a hent1 hadm1
  obtain ⟨f₂', evs2, hwalk2, hacc2, hcalls2, hlen2, _, _, _, _, _, _⟩ := eval_fn e₂ m₂ a hent1 hadm2
  rcases hexec1 with ⟨evs1', hwalk1', hproj1⟩
  rcases hexec2 with ⟨evs2', hwalk2', hproj2⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk1 hwalk1'
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk2 hwalk2'
  rw [hproj1, hproj2]
  have hbits_eq : ∀ i < maxCommitteesPerSlot a.preset, bitAt m₁ a.committeeBits i = bitAt m₂ a.committeeBits i := by
    intro i hi
    unfold bitAt
    have hdiv := idx_div_8_lt a.preset i hi
    have hr : spec.readable m₁ a (addr (a.committeeBits + i / 8)) := by
      dsimp only [spec, Lantern.Reference.GetCommitteeIndices.spec, readable]; unfold Within addr
      have hfit := hent1.2.1; unfold Fits at hfit
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact ⟨Nat.le_add_right _ _, by omega⟩
    rw [hmem_agree _ hr id]
  have hfull_eq : fullAccesses a m₁ = fullAccesses a m₂ := by
    unfold fullAccesses
    rw [loopAccesses_eq_of_bits_eq a m₁ m₂ 0 (maxCommitteesPerSlot a.preset) 0 (Nat.le_of_eq (Nat.zero_add _)) hbits_eq]
  have hacc_eq : evs1.flatMap Event.accesses = evs2.flatMap Event.accesses := by
    rw [hacc1, hacc2, hfull_eq]
  have hreads : (Lantern.Proofs.ARM64.Contract.project e₁ f₁' evs1).reads =
      (Lantern.Proofs.ARM64.Contract.project e₂ f₂' evs2).reads := by
    dsimp only [Lantern.Proofs.ARM64.Contract.project]
    exact dataBytes_eq_of_eq e₁ e₂ hpub false evs1 evs2 hacc_eq
  have hwrites : (Lantern.Proofs.ARM64.Contract.project e₁ f₁' evs1).writes =
      (Lantern.Proofs.ARM64.Contract.project e₂ f₂' evs2).writes := by
    dsimp only [Lantern.Proofs.ARM64.Contract.project]
    exact dataBytes_eq_of_eq e₁ e₂ hpub true evs1 evs2 hacc_eq
  have hcalls : (Lantern.Proofs.ARM64.Contract.project e₁ f₁' evs1).calls =
      (Lantern.Proofs.ARM64.Contract.project e₂ f₂' evs2).calls := by
    dsimp only [Lantern.Proofs.ARM64.Contract.project]
    rw [hcalls1, hcalls2]
  have hsteps : (Lantern.Proofs.ARM64.Contract.project e₁ f₁' evs1).steps =
      (Lantern.Proofs.ARM64.Contract.project e₂ f₂' evs2).steps := by
    dsimp only [Lantern.Proofs.ARM64.Contract.project]
    have hcols_eq : collectIndices m₁ a.committeeBits 0 (maxCommitteesPerSlot a.preset) =
        collectIndices m₂ a.committeeBits 0 (maxCommitteesPerSlot a.preset) :=
      collectIndices_eq_of_bits_eq m₁ m₂ a.committeeBits (maxCommitteesPerSlot a.preset) hbits_eq
        (maxCommitteesPerSlot a.preset) 0 (by omega)
    rw [hlen1, hlen2, hcols_eq]
  exact ⟨hreads, hwrites, hcalls, rfl, hsteps⟩

private def nvProg : Arm64.Program :=
  Arm64.Program.ofWords 0x400000#64 (presetWords .minimal).toList

private def nvCodeMem : Arm64.Memory :=
  mkCodeMem 0x400000#64 nvProg

private def nvMem : Arm64.Memory :=
  { cells := fun p =>
      if (0x100000 ≤ p.toNat ∧ p.toNat < 0x100001) ∨
         (0x200000 ≤ p.toNat ∧ p.toNat < 0x200038) then
        some (some Perm.rw, 0#8)
      else nvCodeMem.cells p }

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.minimal, 0x100000, 0x200000⟩
  let base : BitVec 64 := 0x400000#64
  let sp : BitVec 64 := 0x500000#64
  let regs : RegFile :=
    ((default : RegFile).write 0#5 (addr a.committeeBits)).write 1#5 (addr a.out)
  let s : Arm64.State :=
    { regs := regs
      sp := sp
      pc := base
      pstate := PState.ofBits4 0#4
      mem := nvMem
      status := .Running }
  let e : Env :=
    { state := s
      prog := nvProg
      base := base
      textBytes := 80
      calleeName := fun _ => ""
      mkEvent := mkEv
      stackBytes := 0
      entryOffset := 0 }
  have hCodeLoad : nvProg.CodeLoaded nvCodeMem :=
    mkCodeMem_codeLoaded base (presetWords .minimal) (by decide) (by decide)
  have hLoaded : nvProg.CodeLoaded nvMem := by
    unfold Arm64.Program.CodeLoaded at hCodeLoad ⊢
    obtain ⟨hal, hfit, hbytes⟩ := hCodeLoad
    refine ⟨hal, hfit, fun i hi => ?_⟩
    have hlen : nvProg.code.length = 80 := by
      simpa [nvProg] using (ofWords_code_length base (presetWords .minimal).toList).trans (by decide)
    have hi80 : i < 80 := by rw [hlen] at hi; exact hi
    have haddr : (nvProg.base + BitVec.ofNat 64 i).toNat = 0x400000 + i := by
      change (0x400000#64 + BitVec.ofNat 64 i).toNat = 0x400000 + i
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by decide : 0x400000 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x400000 + i < 2 ^ 64)]
    have hnotData : ¬((0x100000 ≤ (nvProg.base + BitVec.ofNat 64 i).toNat ∧
        (nvProg.base + BitVec.ofNat 64 i).toNat < 0x100001) ∨
        (0x200000 ≤ (nvProg.base + BitVec.ofNat 64 i).toNat ∧
        (nvProg.base + BitVec.ofNat 64 i).toNat < 0x200038)) := by
      rw [haddr]; omega
    have hcell : nvMem.cells (nvProg.base + BitVec.ofNat 64 i) =
        nvCodeMem.cells (nvProg.base + BitVec.ofNat 64 i) := by
      dsimp only [nvMem]; rw [ite_eq_right hnotData]
    change nvMem.read8 _ = nvProg.code[i] ∧ nvMem.perm _ = some Perm.rx ∧ nvMem.isLazyFree _ = false
    simp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell]
    exact hbytes i hi
  refine ⟨e, fun p => nvMem.read8 p, a, ?_, ?_⟩
  · refine ⟨by decide, by unfold Fits; decide, by unfold Fits; decide, Or.inl (by decide)⟩
  · refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_⟩
    refine
      { loaded := hLoaded
        placed := by change (0x400000#64 : BitVec 64).toNat + 80 ≤ 2 ^ 64; decide
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := fun i hi => by
          have hi2 : i < 2 := hi
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
            simp [e, s, regs, argReg, argsList, GetCommitteeIndices.argsList, a,
              Arm64.State.readReg64, Arm64.RegFile.write, Arm64.RegFile.read]
        argFit := fun x hx => by
          simp [argsList, GetCommitteeIndices.argsList, a] at hx
          rcases hx with rfl | rfl <;> decide
        spAligned := by decide
        stackBytes := rfl
        stackRoom := by decide
        stackApart := fun p hp => by
          simp [Lantern.Proofs.ARM64.Contract.stack, e, s, sp] at hp; omega
        dataApart := fun p hw hc => by
          change 0x200000 ≤ p.toNat ∧ p.toNat < 0x200038 at hw
          change 0x400000 ≤ p.toNat ∧ p.toNat < 0x400050 at hc
          omega
        stackPerm := fun p hp => by
          simp [Lantern.Proofs.ARM64.Contract.stack, e, s, sp] at hp; omega
        readPerm := fun p hp => by
          have hmem : (0x100000 ≤ p.toNat ∧ p.toNat < 0x100001) ∨
              (0x200000 ≤ p.toNat ∧ p.toNat < 0x200038) := by
            left
            change Within a.committeeBits (committeeBitsBytes a.preset) p at hp
            unfold Within at hp
            have hc : committeeBitsBytes a.preset = 1 := by
              dsimp only [a]; decide
            rw [hc] at hp
            omega
          have hcell : nvMem.cells p = some (some Perm.rw, 0#8) := by
            simp only [nvMem, hmem, ite_true]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
          rw [hcell]; decide
        writePerm := fun p hp => by
          change 0x200000 ≤ p.toNat ∧ p.toNat < 0x200038 at hp
          have hcell : nvMem.cells p = some (some Perm.rw, 0#8) := by
            dsimp only [nvMem]; simp [hp]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
            Arm64.Memory.allNoLazyFree, Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
          rw [hcell]; decide }

end Lantern.Proofs.ARM64.lantern_get_committee_indices

namespace Lantern.ARM64.lantern_get_committee_indices

abbrev machine : Lantern.Contract.Machine Lantern.Reference.GetCommitteeIndices.Args :=
  Lantern.Proofs.ARM64.lantern_get_committee_indices.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.GetCommitteeIndices.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_get_committee_indices.stepBound

theorem equal : Lantern.Reference.GetCommitteeIndices.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_get_committee_indices.equal

theorem publicTrace : Lantern.Reference.GetCommitteeIndices.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_get_committee_indices.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.GetCommitteeIndices.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_get_committee_indices.nonVacuity

end Lantern.ARM64.lantern_get_committee_indices
