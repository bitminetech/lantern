import LanternModels.ARM64.lantern_compute_columns_for_custody_groupImage
import LanternReference.ComputeColumnsForCustodyGroup
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
Functional equality, public-trace determinism, and non-vacuity (`equal`, `publicTrace`,
`nonVacuity`) for `lantern_compute_columns_for_custody_group` on ARM64 (`fork` object,
26 words / 104 bytes, 0 callees, 0 stack bytes).
-/

namespace Lantern.Proofs.ARM64.lantern_compute_columns_for_custody_group

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_compute_columns_for_custody_group
open Lantern.Reference
open Lantern.Reference.ComputeColumnsForCustodyGroup
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

private abbrev spec := Lantern.Reference.ComputeColumnsForCustodyGroup.spec

def argsList (a : Args) : List Nat :=
  ComputeColumnsForCustodyGroup.argsList a

/-! ### Code Image & Decoded Instructions -/

private theorem words0_size : words0.size = 26 := rfl
private theorem bytes0_size : bytes0.size = 104 := rfl
private theorem relocs_empty : relocations0 = [] := rfl

private def w0  : BitVec 32 := 0xf9409429#32
private def w1  : BitVec 32 := 0xf940000a#32
private def w2  : BitVec 32 := 0xeb09015f#32
private def w3  : BitVec 32 := 0x54000262#32
private def w4  : BitVec 32 := 0xd280100b#32
private def w5  : BitVec 32 := 0x9ac9096b#32
private def w6  : BitVec 32 := 0xf940004c#32
private def w7  : BitVec 32 := 0xf100618c#32
private def w8  : BitVec 32 := 0x54000203#32
private def w9  : BitVec 32 := 0xd343fd8c#32
private def w10 : BitVec 32 := 0xeb0c017f#32
private def w11 : BitVec 32 := 0x540001a8#32
private def w12 : BitVec 32 := 0xd280030c#32
private def w13 : BitVec 32 := 0xa900ac4c#32
private def w14 : BitVec 32 := 0x9100604c#32
private def w15 : BitVec 32 := 0xb40000ab#32
private def w16 : BitVec 32 := 0xf800858a#32
private def w17 : BitVec 32 := 0x8b09014a#32
private def w18 : BitVec 32 := 0xf100056b#32
private def w19 : BitVec 32 := 0x54ffffa1#32
private def w20 : BitVec 32 := 0xd2800000#32
private def w21 : BitVec 32 := 0xd65f03c0#32
private def w22 : BitVec 32 := 0xd2800540#32
private def w23 : BitVec 32 := 0xd65f03c0#32
private def w24 : BitVec 32 := 0xd2800020#32
private def w25 : BitVec 32 := 0xd65f03c0#32

private def i0  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 1#5) 0x128#64)
private def i1  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 0#5) 0#64)
private def i2  : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 10#5) (.gpr 9#5) .LSL 0
private def i3  : Arm64.Instr := .bCond .CS 0x4c#64
private def i4  : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 11#5) 0x80#16 0
private def i5  : Arm64.Instr := .dataProc2 .W64 .UDIV (.gpr 11#5) (.gpr 11#5) (.gpr 9#5)
private def i6  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 12#5) (.Offset (.gpr 2#5) 0#64)
private def i7  : Arm64.Instr := .addSubImm .W64 .SUBS (.gpr 12#5) (.gpr 12#5) 0x18#12 false
private def i8  : Arm64.Instr := .bCond .CC 0x40#64
private def i9  : Arm64.Instr := .bitfield .W64 .UBFM (.gpr 12#5) (.gpr 12#5) 3 63
private def i10 : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 11#5) (.gpr 12#5) .LSL 0
private def i11 : Arm64.Instr := .bCond .HI 0x34#64
private def i12 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 12#5) 0x18#16 0
private def i13 : Arm64.Instr := .stp .W64 (.gpr 12#5) (.gpr 11#5) (.Offset (.gpr 2#5) 8#64)
private def i14 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 12#5) (.gpr 2#5) 0x18#12 false
private def i15 : Arm64.Instr := .cbz .W64 false (.gpr 11#5) 0x14#64
private def i16 : Arm64.Instr := .str .X64 (.gpr 10#5) (.PostIndex (.gpr 12#5) 8#64)
private def i17 : Arm64.Instr := .addSubShift .W64 .ADD (.gpr 10#5) (.gpr 10#5) (.gpr 9#5) .LSL 0
private def i18 : Arm64.Instr := .addSubImm .W64 .SUBS (.gpr 11#5) (.gpr 11#5) 1#12 false
private def i19 : Arm64.Instr := .bCond .NE 0xfffffffffffffff4#64
private def i20 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def i21 : Arm64.Instr := .ret (.gpr 30#5)
private def i22 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0x2a#16 0
private def i23 : Arm64.Instr := .ret (.gpr 30#5)
private def i24 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 1#16 0
private def i25 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec0  : Arm64.decode w0  = some i0  := by decide
private theorem dec1  : Arm64.decode w1  = some i1  := by decide
private theorem dec2  : Arm64.decode w2  = some i2  := by decide
private theorem dec3  : Arm64.decode w3  = some i3  := by decide
private theorem dec4  : Arm64.decode w4  = some i4  := by decide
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
private theorem dec20 : Arm64.decode w20 = some i20 := by decide
private theorem dec21 : Arm64.decode w21 = some i21 := by decide
private theorem dec22 : Arm64.decode w22 = some i22 := by decide
private theorem dec23 : Arm64.decode w23 = some i23 := by decide
private theorem dec24 : Arm64.decode w24 = some i24 := by decide
private theorem dec25 : Arm64.decode w25 = some i25 := by decide

private theorem word_at (k : Nat) (hk : k < 26) :
    words0[k]'(by rw [words0_size]; exact hk) =
      match k with
      | 0 => w0 | 1 => w1 | 2 => w2 | 3 => w3 | 4 => w4 | 5 => w5 | 6 => w6 | 7 => w7
      | 8 => w8 | 9 => w9 | 10 => w10 | 11 => w11 | 12 => w12 | 13 => w13 | 14 => w14
      | 15 => w15 | 16 => w16 | 17 => w17 | 18 => w18 | 19 => w19 | 20 => w20
      | 21 => w21 | 22 => w22 | 23 => w23 | 24 => w24 | _ => w25 := by
  rcases (by omega :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
    k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨
    k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨
    k = 24 ∨ k = 25) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> rfl

/-! ### Contract Machine & Step Bound -/

def mkEv (inst : Arm64.Instr) (s : Arm64.State) : Event :=
  { pc := s.pc
    low := s.sp
    accesses := dataAccesses inst s
    target := match inst with
      | .bl offset => some (s.pc + offset)
      | .blr rn => some (s.readReg64 rn)
      | _ => none }

def HasImage (e : Env) : Prop :=
  e.prog = Arm64.Program.ofWords e.base words0.toList ∧
  e.textBytes = 104 ∧
  e.mkEvent = mkEv ∧
  e.entryOffset = 0

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.ARM64.Contract.machine spec argsList HasImage

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  23 + 4 * (128 / custodyGroups m a)

/-! ### Bit, Memory, & Arithmetic Helpers -/

private theorem regFile_read_write_ne (rf : RegFile) {i j : BitVec 5} (v : BitVec 64) (h : i ≠ j) :
    (rf.write j v).read i = rf.read i := by
  simp [RegFile.read, RegFile.write, h]

private theorem regFile_read_write_same (rf : RegFile) (i : BitVec 5) (v : BitVec 64) :
    (rf.write i v).read i = v := by
  simp [RegFile.read, RegFile.write]

private theorem readReg64_gpr_ne {s : Arm64.State} {i j : BitVec 5} (hi : i ≠ 31#5) (hj : j ≠ 31#5)
    (hne : i ≠ j) (v : BitVec 64) :
    (s.writeReg64 (.gpr j) v).readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  simp [Arm64.State.readReg64, Arm64.State.writeReg64, hi, hj, regFile_read_write_ne _ _ hne]

private theorem readReg64_advancePC (s : Arm64.State) (r : Arm64.Reg) :
    s.advancePC.readReg64 r = s.readReg64 r := rfl

private theorem readReg64_setPC (s : Arm64.State) (pc : BitVec 64) (r : Arm64.Reg) :
    (s.setPC pc).readReg64 r = s.readReg64 r := rfl

private theorem readReg64_setMem (s : Arm64.State) (mem : Arm64.Memory) (r : Arm64.Reg) :
    (s.setMem mem).readReg64 r = s.readReg64 r := rfl

private theorem fetch_at (e : Env) (mem : Arm64.Memory)
    (himg : e.prog = Arm64.Program.ofWords e.base words0.toList)
    (hload : e.prog.CodeLoaded mem) (k : Nat) (hk : k < 26) :
    e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * k)) =
      Arm64.decode (words0[k]'(by rw [words0_size]; exact hk)) := by
  rw [himg]
  exact fetch_word_at e.base words0 mem (himg ▸ hload) ⟨k, by rw [words0_size]; exact hk⟩

private theorem pc_step (base : BitVec 64) (k : Nat) :
    base + BitVec.ofNat 64 (4 * k) + 4#64 = base + BitVec.ofNat 64 (4 * (k + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 1

private theorem dwalk_step_nc {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s f : Arm64.State} {i : Arm64.Instr} {evs : List Event}
    (hrun : s.status = .Running) (hf : prog.fetchMem s.mem s.pc = some i)
    (hnc : isCall i = false) (hnr : isReturn i = false)
    (rest : DWalk prog mkEv 0 (prog.evalInst i s) f evs) :
    DWalk prog mkEv 0 s f (mkEv i s :: evs) := by
  have hd : depthAfter i 0 = 0 := by simp [depthAfter, hnc, hnr]
  exact .step hrun hf (fun h => by simp [hnr] at h) (by rw [hd]; exact rest)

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
    (hcl : prog.CodeLoaded mem) (hbase : prog.base = base) (hlen : prog.code.length = 104)
    (a : Nat) (v : BitVec 64) (hfit : Fits a 8)
    (hapart : ∀ p, Within a 8 p → ¬Within base.toNat 104 p) :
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

private theorem canRead8_of_within (m : Arm64.Memory) (a : Nat)
    (h : ∀ p, Within a 8 p → m.canRead p 1 = true)
    (hfit : Fits a 8) :
    m.canRead (addr a) 8 = true := by
  apply canRead8_of_canRead1
  intro j hj
  exact h _ (addr_within_sub hfit (off := 0) (by omega) hj)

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

private theorem sub65_eq_sub64 (x y : BitVec 64) :
    BitVec.truncate 64 (1#65 + ((~~~x).zeroExtend 65 + y.zeroExtend 65)) = y - x := by
  bv_omega

private theorem sub65_val_eq (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).1 = x - y := by
  unfold AddWithCarry64
  dsimp only
  have h1 : (if true = true then (1#65 : BitVec 65) else 0#65) = 1#65 := rfl
  rw [h1, sub65_eq_sub64 y x]

private theorem cmp_z_flag (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.z = (x - y == 0#64) := by
  unfold AddWithCarry64
  dsimp only
  have h1 : (if true = true then (1#65 : BitVec 65) else 0#65) = 1#65 := rfl
  rw [h1, sub65_eq_sub64 y x]

private theorem u64_sub_eq_zero_iff (x y : BitVec 64) :
    (x - y == 0#64) = (x == y) := by
  cases h : x == y
  · simp only [beq_eq_false_iff_ne] at h ⊢
    intro hsub
    apply h
    have ha := congrArg (· + y) hsub
    simpa [BitVec.sub_add_cancel] using ha
  · simp only [beq_iff_eq] at h ⊢
    subst h
    simp

private theorem evalBitfield_ubfm_3_63 (dst src : BitVec 64) :
    evalBitfield .W64 .UBFM dst src 3 63 = src >>> 3 := by
  simp only [evalBitfield]
  have h : (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM) = true := rfl
  rw [h]
  simp only [Bool.true_and, beq_self_eq_true, ↓reduceIte]

private theorem u64At_eq_read8 (m : Arm64.Memory) (a : Nat) :
    u64At (fun p => m.read8 p) a = readLE (fun p => m.read8 p) a 8 := rfl

private theorem read64_eq_ofNat_u64At (mem : Arm64.Memory) (m : Lantern.Reference.Memory)
    (a : Nat) (hmem : ∀ p, mem.read8 p = m p) (_hfit : Fits a 8) :
    mem.read64 (addr a) = BitVec.ofNat 64 (u64At m a) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At mem m hmem a, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u64At_lt m a)]

/-! ### Per-Instruction Step Lemmas -/

private theorem evalInst_ldr_offset (prog : Arm64.Program) (rt rn : BitVec 5) (off : BitVec 64) (s : Arm64.State)
    (hcan : s.mem.canRead (s.readReg64 (.gpr rn) + off) 8 = true) :
    prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.Offset (.gpr rn) off)) s =
      (s.writeReg64 (.gpr rt) (s.mem.read64 (s.readReg64 (.gpr rn) + off))).advancePC := by
  have hc : Arm64.checkAddrSPAligned s (.Offset (.gpr rn) off) = true := rfl
  have hev : Arm64.evalAddrMode s (.Offset (.gpr rn) off) = (s.readReg64 (.gpr rn) + off, none) := rfl
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execLdr, hc, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, hev, Arm64.MemWidth.bytes, hcan, Arm64.Memory.readSized,
    Arm64.State.writeReg, Arm64.State.writeReg64]

private theorem evalInst_stp_offset (prog : Arm64.Program) (rt1 rt2 rn : BitVec 5) (off : BitVec 64) (s : Arm64.State)
    (hcw1 : s.mem.canWrite (s.readReg64 (.gpr rn) + off) 8 = true)
    (hcw2 : s.mem.canWrite (s.readReg64 (.gpr rn) + off + 8#64) 8 = true) :
    prog.evalInst (.stp .W64 (.gpr rt1) (.gpr rt2) (.Offset (.gpr rn) off)) s =
      (s.setMem ((s.mem.write64 (s.readReg64 (.gpr rn) + off) (s.readReg64 (.gpr rt1))).write64
        (s.readReg64 (.gpr rn) + off + 8#64) (s.readReg64 (.gpr rt2)))).advancePC := by
  have hc : Arm64.checkAddrSPAligned s (.Offset (.gpr rn) off) = true := rfl
  have hev : Arm64.evalAddrMode s (.Offset (.gpr rn) off) = (s.readReg64 (.gpr rn) + off, none) := rfl
  have hcw : (s.mem.canWrite (s.readReg64 (.gpr rn) + off) 8 &&
      s.mem.canWrite (s.readReg64 (.gpr rn) + off + 8#64) 8) = true := by
    rw [hcw1, hcw2]; rfl
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execStp, hc, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, hev, Arm64.MemWidth.bytes, hcw, Arm64.Memory.writeSized]

private theorem evalInst_str_post_gpr (prog : Arm64.Program) (rt rn : BitVec 5) (imm : BitVec 64) (s : Arm64.State)
    (hcw : s.mem.canWrite (s.readReg64 (.gpr rn)) 8 = true) :
    prog.evalInst (.str .X64 (.gpr rt) (.PostIndex (.gpr rn) imm)) s =
      ((s.setMem (s.mem.write64 (s.readReg64 (.gpr rn)) (s.readReg64 (.gpr rt)))).writeReg64
        (.gpr rn) (s.readReg64 (.gpr rn) + imm)).advancePC := by
  have hc : Arm64.checkAddrSPAligned s (.PostIndex (.gpr rn) imm) = true := rfl
  have hev : Arm64.evalAddrMode s (.PostIndex (.gpr rn) imm) =
      (s.readReg64 (.gpr rn), some (.gpr rn, s.readReg64 (.gpr rn) + imm)) := rfl
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execStr, hc, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, hev, Arm64.MemWidth.bytes, hcw, Arm64.Memory.writeSized,
    Arm64.State.writeReg64]

private theorem addWithCarry64_false_res (x y : BitVec 64) :
    (AddWithCarry64 x y false).1 = x + y := by
  unfold AddWithCarry64
  dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte]
  bv_omega

private theorem calls_append (e : Contract.Env) (l1 l2 : List Event) :
    calls e (l1 ++ l2) = calls e l1 ++ calls e l2 := by
  simp [calls, List.filterMap_append]

private theorem stackUse_append (e : Contract.Env) (l1 l2 : List Event)
    (h1 : stackUse e l1 = 0) :
    stackUse e (l1 ++ l2) = stackUse e l2 := by
  unfold stackUse at h1 ⊢
  rw [List.map_append, List.foldl_append, h1]

/-! ### Expected Trace Accesses & Public Filter -/

private noncomputable def expectedLoopAccesses (a : Args) (groups : Nat) : Nat → Nat → List DataAccess
  | _, 0 => []
  | idx, rem + 1 =>
      ⟨true, addr (a.out + 24 + 8 * idx), 8⟩ :: expectedLoopAccesses a groups (idx + 1) rem

private noncomputable def expectedReads (a : Args) (groups group : Nat) : List DataAccess :=
  if groups ≤ group then
    [⟨false, addr (a.config + 296), 8⟩, ⟨false, addr a.custodyGroup, 8⟩]
  else
    [⟨false, addr (a.config + 296), 8⟩, ⟨false, addr a.custodyGroup, 8⟩, ⟨false, addr a.out, 8⟩]

private noncomputable def expectedWrites (a : Args) (groups group outSz : Nat) : List DataAccess :=
  if groups ≤ group then []
  else if outSz < 24 + 8 * (128 / groups) then []
  else
    [⟨true, addr (a.out + 8), 8⟩, ⟨true, addr (a.out + 16), 8⟩] ++
    expectedLoopAccesses a groups 0 (128 / groups)

private def expectedSteps (groups group outSz : Nat) : Nat :=
  if groups ≤ group then 6
  else if outSz < 24 then 11
  else if outSz < 24 + 8 * (128 / groups) then 14
  else 18 + 4 * (128 / groups)

private theorem expectedLoopAccesses_writes_subset (a : Args) (m : Lantern.Reference.Memory)
    (_hlt : custodyGroupVal m a < custodyGroups m a)
    (hlarge : 24 + 8 * (128 / custodyGroups m a) ≤ listSize m a.out)
    (hout_fit : Fits a.out (listSize m a.out)) :
    ∀ idx rem acc,
      idx + rem = 128 / custodyGroups m a →
      acc ∈ expectedLoopAccesses a (custodyGroups m a) idx rem →
      ∀ p ∈ DataAccess.addresses acc, spec.writable m a p := by
  intro idx rem
  induction rem generalizing idx with
  | zero => intro acc _ ha; simp [expectedLoopAccesses] at ha
  | succ rem ih =>
    intro acc hsum ha p hp
    simp only [expectedLoopAccesses, List.mem_cons] at ha
    rcases ha with rfl | hrest
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      dsimp only [spec, ComputeColumnsForCustodyGroup.spec, writable]
      unfold Within addr; unfold Fits at hout_fit
      have h1 : a.out + 24 + 8 * idx < 2 ^ 64 := by omega
      have h2 : a.out + 24 + 8 * idx + j < 2 ^ 64 := by omega
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt h2]
      omega
    · exact ih (idx + 1) acc (by omega) hrest p hp

/-! ### Loop Execution (`run_loop`) -/

private theorem run_loop (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (himg : HasImage e)
    (hlt : custodyGroupVal m a < custodyGroups m a)
    (hlarge : 24 + 8 * (128 / custodyGroups m a) ≤ listSize m a.out)
    (hout_fit : Fits a.out (listSize m a.out))
    (hdata_apart : ∀ p, spec.writable m a p → ¬image e p)
    (_hwr_perm : ∀ p, spec.writable m a p → e.state.mem.canRead p 1 = true ∧ e.state.mem.canWrite p 1 = true) :
    ∀ (rem idx : Nat) (s : Arm64.State),
      0 < rem →
      idx + rem = 128 / custodyGroups m a →
      s.status = .Running →
      e.prog.CodeLoaded s.mem →
      s.pc = e.base + BitVec.ofNat 64 (4 * 16) →
      s.sp = e.state.sp →
      s.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (custodyGroups m a) →
      s.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (custodyGroups m a * idx + custodyGroupVal m a) →
      s.readReg64 (.gpr 11#5) = BitVec.ofNat 64 rem →
      s.readReg64 (.gpr 12#5) = addr (a.out + 24 + 8 * idx) →
      (∀ p, spec.writable m a p → s.mem.canRead p 1 = true ∧ s.mem.canWrite p 1 = true) →
      (∀ k, 19 ≤ k → k ≤ 29 → s.readReg64 (argReg k) = e.state.readReg64 (argReg k)) →
      s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) →
      s.readReg64 (argReg 30) = ret e →
      ∃ f evs,
        DWalk e.prog e.mkEvent 0 s f evs ∧
        evs.length = 4 * rem + 2 ∧
        evs.flatMap Event.accesses = expectedLoopAccesses a (custodyGroups m a) idx rem ∧
        calls e evs = [] ∧
        stackUse e evs = 0 ∧
        f.status = .Running ∧
        f.pc = ret e ∧
        f.sp = e.state.sp ∧
        (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
        f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
        f.readReg64 (argReg 0) = 0#64 ∧
        (∀ p, ¬Within (a.out + 24 + 8 * idx) (8 * rem) p → f.mem.read8 p = s.mem.read8 p) ∧
        (∀ j : Fin rem, readLE (fun p => f.mem.read8 p) (a.out + 24 + 8 * (idx + j.val)) 8 =
          custodyGroups m a * (idx + j.val) + custodyGroupVal m a) := by
  intro rem
  induction rem with
  | zero => intro _ _ hpos; omega
  | succ rem ih =>
    intro idx s _ hsum hrun hload hpc hsp hx9 hx10 hx11 hx12 hperm hsaved hx18 hx30
    rcases himg with ⟨hprog, htb, hmk, _⟩
    have hfit_slot : Fits (a.out + 24 + 8 * idx) 8 := by unfold Fits at hout_fit ⊢; omega
    have hwithin_slot : ∀ p, Within (a.out + 24 + 8 * idx) 8 p → spec.writable m a p := by
      intro p hp; dsimp only [spec, ComputeColumnsForCustodyGroup.spec, writable]; unfold Within at hp ⊢; omega
    have hcw_slot : s.mem.canWrite (s.readReg64 (.gpr 12#5)) 8 = true := by
      rw [hx12]; exact canWrite8_of_within s.mem _ (fun p hp => hperm p (hwithin_slot p hp)) hfit_slot
    -- Step 16: str x10, [x12], #8
    have hf16 : e.prog.fetchMem s.mem s.pc = some i16 := by
      rw [hpc, fetch_at e s.mem hprog hload 16 (by omega), word_at 16 (by omega)]; exact dec16
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst i16 s := ⟨_, rfl⟩
    have hs1_def : s1 = ((s.setMem (s.mem.write64 (addr (a.out + 24 + 8 * idx))
        (BitVec.ofNat 64 (custodyGroups m a * idx + custodyGroupVal m a)))).writeReg64
        (.gpr 12#5) (addr (a.out + 24 + 8 * (idx + 1)))).advancePC := by
      rw [hs1]; dsimp only [i16]
      have hadd : addr (a.out + 24 + 8 * idx) + 8#64 = addr (a.out + 24 + 8 * (idx + 1)) := by
        unfold addr; rw [← BitVec.ofNat_add]; congr 1
      rw [evalInst_str_post_gpr e.prog 10#5 12#5 8#64 s hcw_slot, hx12, hx10, hadd]
    have hs1_run : s1.status = .Running := by rw [hs1_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, Arm64.State.setMem, hrun]
    have hs1_mem : s1.mem = s.mem.write64 (addr (a.out + 24 + 8 * idx))
        (BitVec.ofNat 64 (custodyGroups m a * idx + custodyGroupVal m a)) := by
      rw [hs1_def]; rfl
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 17) := by
      rw [hs1_def, Arm64.State.advancePC, Arm64.State.writeReg64, Arm64.State.setMem]; dsimp only
      rw [hpc]; exact pc_step e.base 16
    have hs1_sp : s1.sp = e.state.sp := by rw [hs1_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, Arm64.State.setMem, hsp]
    have hs1_load : e.prog.CodeLoaded s1.mem := by
      rw [hs1_mem]
      exact codeLoaded_write64_outside hload (congrArg Arm64.Program.base hprog)
        (by simpa [hprog] using (ofWords_code_length e.base words0.toList).trans (by decide))
        (a.out + 24 + 8 * idx) _ hfit_slot
        (fun p hp => by
          have := hdata_apart p (hwithin_slot p hp)
          unfold image at this; rw [htb] at this; exact this)
    have hs1_perm : ∀ p, spec.writable m a p → s1.mem.canRead p 1 = true ∧ s1.mem.canWrite p 1 = true := by
      intro p hp
      rw [hs1_mem]
      have ⟨hr, hw⟩ := hperm p hp
      exact ⟨(canWrite_perm_write64 _ _ _ p).1 hr, (canWrite_perm_write64 _ _ _ p).2 hw⟩
    have hs1_x12 : s1.readReg64 (.gpr 12#5) = addr (a.out + 24 + 8 * (idx + 1)) := by
      rw [hs1_def, readReg64_advancePC]; exact writeReg64_readReg64_same _ 12#5 (by decide) _
    have hs1_ne12 : ∀ j : BitVec 5, j ≠ 12#5 → j ≠ 31#5 → s1.readReg64 (.gpr j) = s.readReg64 (.gpr j) := by
      intro j hj12 hj31
      rw [hs1_def, readReg64_advancePC, readReg64_gpr_ne hj31 (by decide) hj12]; rfl
    -- Step 17: add x10, x10, x9
    have hf17 : e.prog.fetchMem s1.mem s1.pc = some i17 := by
      rw [hs1_pc, fetch_at e s1.mem hprog hs1_load 17 (by omega), word_at 17 (by omega)]; exact dec17
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst i17 s1 := ⟨_, rfl⟩
    have hs2_def : s2 = (s1.writeReg64 (.gpr 10#5)
        (BitVec.ofNat 64 (custodyGroups m a * (idx + 1) + custodyGroupVal m a))).advancePC := by
      rw [hs2]; dsimp only [Arm64.Program.evalInst, i17]
      have hmul : (custodyGroups m a * idx + custodyGroupVal m a) + custodyGroups m a =
          custodyGroups m a * (idx + 1) + custodyGroupVal m a := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      have hadd_x10 : s1.readReg64 (.gpr 10#5) + s1.readReg64 (.gpr 9#5) =
          BitVec.ofNat 64 (custodyGroups m a * (idx + 1) + custodyGroupVal m a) := by
        rw [hs1_ne12 10#5 (by decide) (by decide), hs1_ne12 9#5 (by decide) (by decide),
          hx10, hx9, ← BitVec.ofNat_add, hmul]
      simp only [Arm64.execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
        Arm64.State.readReg, addWithCarry64_false_res, Nat.zero_mod, BitVec.shiftLeft_zero,
        show (10#5 == 31#5) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC]
      rw [hadd_x10]
    have hs2_run : s2.status = .Running := by rw [hs2_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs1_run]
    have hs2_mem : s2.mem = s1.mem := by rw [hs2_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64]
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 18) := by
      rw [hs2_def, Arm64.State.advancePC, Arm64.State.writeReg64]; dsimp only
      rw [hs1_pc]; exact pc_step e.base 17
    have hs2_sp : s2.sp = e.state.sp := by rw [hs2_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs1_sp]
    have hs2_ne10 : ∀ j : BitVec 5, j ≠ 10#5 → j ≠ 31#5 → s2.readReg64 (.gpr j) = s1.readReg64 (.gpr j) := by
      intro j hj10 hj31
      rw [hs2_def, readReg64_advancePC, readReg64_gpr_ne hj31 (by decide) hj10]
    -- Step 18: subs x11, x11, #1
    have hf18 : e.prog.fetchMem s2.mem s2.pc = some i18 := by
      rw [hs2_mem, hs2_pc, fetch_at e s1.mem hprog hs1_load 18 (by omega), word_at 18 (by omega)]; exact dec18
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst i18 s2 := ⟨_, rfl⟩
    have hx11_2 : s2.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (rem + 1) := by
      rw [hs2_ne10 11#5 (by decide) (by decide), hs1_ne12 11#5 (by decide) (by decide), hx11]
    have hrem_lt : rem < 2 ^ 64 := by have := Nat.div_le_self 128 (custodyGroups m a); omega
    have hsub1 : BitVec.ofNat 64 (rem + 1) - 1#64 = BitVec.ofNat 64 rem := by
      rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
    have hs3_def : s3 = ((s2.writeReg64 (.gpr 11#5) (BitVec.ofNat 64 rem)).setPState
        (AddWithCarry64 (BitVec.ofNat 64 (rem + 1)) (~~~1#64) true).2).advancePC := by
      rw [hs3]; dsimp only [Arm64.Program.evalInst, i18]
      have hze1 : BitVec.zeroExtend 64 1#12 = 1#64 := rfl
      simp only [Arm64.execInstWithSvc, execAddSubImm, evalAddSub, Arm64.State.readReg, hx11_2,
        hze1, sub65_val_eq, hsub1, Arm64.State.writeReg, Arm64.State.writeReg64,
        show (11#5 == 31#5) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        Arm64.State.setPState, Arm64.State.advancePC]
    have hs3_run : s3.status = .Running := by rw [hs3_def]; simp [Arm64.State.advancePC, Arm64.State.setPState, Arm64.State.writeReg64, hs2_run]
    have hs3_mem : s3.mem = s1.mem := by rw [hs3_def]; simp [Arm64.State.advancePC, Arm64.State.setPState, Arm64.State.writeReg64, hs2_mem]
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 19) := by
      rw [hs3_def, Arm64.State.advancePC, Arm64.State.setPState, Arm64.State.writeReg64]; dsimp only
      rw [hs2_pc]; exact pc_step e.base 18
    have hs3_sp : s3.sp = e.state.sp := by rw [hs3_def]; simp [Arm64.State.advancePC, Arm64.State.setPState, Arm64.State.writeReg64, hs2_sp]
    have hs3_z : s3.pstate.z = decide (rem = 0) := by
      rw [hs3_def]; dsimp only [Arm64.State.advancePC, Arm64.State.setPState, Arm64.State.writeReg64]
      rw [cmp_z_flag, hsub1]
      cases rem with
      | zero => rfl
      | succ k =>
        change (BitVec.ofNat 64 (k + 1) == 0#64) = decide (Nat.succ k = 0)
        rw [decide_eq_false (Nat.succ_ne_zero k), beq_eq_false_iff_ne]
        intro h0
        have ht := congrArg BitVec.toNat h0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64),
          show (0#64 : BitVec 64).toNat = 0 from rfl] at ht
        omega
    have hs3_ne11 : ∀ j : BitVec 5, j ≠ 11#5 → j ≠ 31#5 → s3.readReg64 (.gpr j) = s2.readReg64 (.gpr j) := by
      intro j hj11 hj31
      rw [hs3_def, readReg64_advancePC]; simp only [Arm64.State.setPState, Arm64.State.readReg64]
      exact readReg64_gpr_ne hj31 (by decide) hj11 _
    -- Step 19: b.ne -0xc (-> word 16)
    have hf19 : e.prog.fetchMem s3.mem s3.pc = some i19 := by
      rw [hs3_mem, hs3_pc, fetch_at e s1.mem hprog hs1_load 19 (by omega), word_at 19 (by omega)]; exact dec19
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst i19 s3 := ⟨_, rfl⟩
    have hval_lt : custodyGroups m a * idx + custodyGroupVal m a < 2 ^ 64 := by
      have := expectedCols_lt hlt (by simp only [expectedCols, List.mem_map, List.mem_range]; exact ⟨idx, by omega, rfl⟩)
      omega
    cases rem with
    | zero =>
      have hcond_f : ConditionHolds .NE s3.pstate = false := by
        simp [ConditionHolds, hs3_z]
      have hs4_def : s4 = s3.advancePC := by
        rw [hs4]; dsimp only [Arm64.Program.evalInst, i19]
        simp [Arm64.execInstWithSvc, hcond_f]
      have hs4_run : s4.status = .Running := by rw [hs4_def]; simp [Arm64.State.advancePC, hs3_run]
      have hs4_mem : s4.mem = s1.mem := by rw [hs4_def]; simp [Arm64.State.advancePC, hs3_mem]
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 20) := by
        rw [hs4_def, Arm64.State.advancePC]; dsimp only; rw [hs3_pc]; exact pc_step e.base 19
      have hs4_sp : s4.sp = e.state.sp := by rw [hs4_def]; simp [Arm64.State.advancePC, hs3_sp]
      have hs4_ne : ∀ j : BitVec 5, j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 31#5 →
          s4.readReg64 (.gpr j) = s.readReg64 (.gpr j) := by
        intro j hj10 hj11 hj12 hj31
        rw [hs4_def, readReg64_advancePC, hs3_ne11 j hj11 hj31, hs2_ne10 j hj10 hj31, hs1_ne12 j hj12 hj31]
      -- Step 20: mov x0, #0
      have hf20 : e.prog.fetchMem s4.mem s4.pc = some i20 := by
        rw [hs4_mem, hs4_pc, fetch_at e s1.mem hprog hs1_load 20 (by omega), word_at 20 (by omega)]; exact dec20
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst i20 s4 := ⟨_, rfl⟩
      have hs5_def : s5 = (s4.writeReg64 (.gpr 0#5) 0#64).advancePC := by
        rw [hs5]; dsimp only [Arm64.Program.evalInst, i20]
        simp [Arm64.execInstWithSvc, execMoveWide, Arm64.State.writeReg, Arm64.State.writeReg64,
          show (0#5 == 31#5) = false from rfl]
      have hs5_run : s5.status = .Running := by rw [hs5_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs4_run]
      have hs5_mem : s5.mem = s1.mem := by rw [hs5_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs4_mem]
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 21) := by
        rw [hs5_def, Arm64.State.advancePC, Arm64.State.writeReg64]; dsimp only; rw [hs4_pc]; exact pc_step e.base 20
      have hs5_sp : s5.sp = e.state.sp := by rw [hs5_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs4_sp]
      have hs5_x0 : s5.readReg64 (argReg 0) = 0#64 := by
        rw [hs5_def, readReg64_advancePC]; exact writeReg64_readReg64_same s4 0#5 (by decide) _
      have hs5_ne0 : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 31#5 →
          s5.readReg64 (.gpr j) = s.readReg64 (.gpr j) := by
        intro j hj0 hj10 hj11 hj12 hj31
        rw [hs5_def, readReg64_advancePC, readReg64_gpr_ne hj31 (by decide) hj0]
        exact hs4_ne j hj10 hj11 hj12 hj31
      -- Step 21: ret
      have hf21 : e.prog.fetchMem s5.mem s5.pc = some i21 := by
        rw [hs5_mem, hs5_pc, fetch_at e s1.mem hprog hs1_load 21 (by omega), word_at 21 (by omega)]; exact dec21
      obtain ⟨f, hf⟩ : ∃ f, f = e.prog.evalInst i21 s5 := ⟨_, rfl⟩
      have hf_def : f = s5.setPC (ret e) := by
        rw [hf]; dsimp only [Arm64.Program.evalInst, i21]
        have hx30' : s5.readReg64 (.gpr 30#5) = ret e := by
          rw [hs5_ne0 30#5 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx30
        simp [Arm64.execInstWithSvc, hx30']
      have hf_run : f.status = .Running := by rw [hf_def]; simp [Arm64.State.setPC, hs5_run]
      have hf_mem : f.mem = s1.mem := by rw [hf_def]; simp [Arm64.State.setPC, hs5_mem]
      have hf_pc : f.pc = ret e := by rw [hf_def]; rfl
      have hf_sp : f.sp = e.state.sp := by rw [hf_def]; simp [Arm64.State.setPC, hs5_sp]
      have hf_x0 : f.readReg64 (argReg 0) = 0#64 := by rw [hf_def]; exact hs5_x0
      have hf_saved : ∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
        intro k hk1 hk2
        have hn : ∀ m ∈ [0, 10, 11, 12, 31], BitVec.ofNat 5 k ≠ BitVec.ofNat 5 m := by
          intro m hm h
          have ht := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl <;> omega
        rw [hf_def]; dsimp only [Arm64.State.setPC, Arm64.State.readReg64, argReg]
        exact (hs5_ne0 _ (hn 0 (by simp)) (hn 10 (by simp)) (hn 11 (by simp)) (hn 12 (by simp))
          (hn 31 (by simp))).trans (hsaved k hk1 hk2)
      have hf_x18 : f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
        rw [hf_def]; dsimp only [Arm64.State.setPC, Arm64.State.readReg64, argReg]
        exact (hs5_ne0 18#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx18
      let evs : List Event :=
        [e.mkEvent i16 s, e.mkEvent i17 s1, e.mkEvent i18 s2, e.mkEvent i19 s3, e.mkEvent i20 s4, e.mkEvent i21 s5]
      have hwalk : DWalk e.prog e.mkEvent 0 s f evs :=
        dwalk_step_nc hrun hf16 (by decide) (by decide)
          (hs1 ▸ dwalk_step_nc hs1_run hf17 (by decide) (by decide)
            (hs2 ▸ dwalk_step_nc hs2_run hf18 (by decide) (by decide)
              (hs3 ▸ dwalk_step_nc hs3_run hf19 (by decide) (by decide)
                (hs4 ▸ dwalk_step_nc hs4_run hf20 (by decide) (by decide)
                  (hs5 ▸ hf ▸ .last hs5_run hf21 (by decide) (by rw [← hf]; exact hf_run))))))
      refine ⟨f, evs, hwalk, rfl, ?_, ?_, ?_, hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0, ?_, ?_⟩
      · simp [evs, hmk, mkEv, dataAccesses, Arm64.evalAddrMode,
          i16, i17, i18, i19, i20, i21, hx12, expectedLoopAccesses]
      · apply calls_eq_nil_of_all; intro ev hev
        simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hmk, mkEv, i16, i17, i18, i19, i20, i21]
      · apply stackUse_eq_zero_of_sp; intro ev hev
        simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hmk, mkEv, hsp, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp]
      · intro p hp
        rw [hf_mem, hs1_mem]
        exact read8_write64_outside s.mem (a.out + 24 + 8 * idx) hfit_slot _ p (by simpa using hp)
      · intro ⟨jv, hjv⟩
        have hj0 : jv = 0 := by omega
        subst hj0
        simp only [Nat.add_zero]
        rw [hf_mem, hs1_mem]
        change u64At (fun p => (s.mem.write64 (addr (a.out + 24 + 8 * idx)) (BitVec.ofNat 64 (custodyGroups m a * idx + custodyGroupVal m a))).read8 p) (a.out + 24 + 8 * idx) = _
        rw [readLE_write64 _ _ _ hfit_slot, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hval_lt]
    | succ rem' =>
      have hcond_t : ConditionHolds .NE s3.pstate = true := by
        simp [ConditionHolds, hs3_z]
      have hs4_def : s4 = s3.setPC (e.base + BitVec.ofNat 64 (4 * 16)) := by
        rw [hs4]; dsimp only [Arm64.Program.evalInst, i19]
        simp only [Arm64.execInstWithSvc, hcond_t, ↓reduceIte, hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact congrArg (fun pc => s3.setPC (e.base + pc)) (by decide)
      have hs4_run : s4.status = .Running := by rw [hs4_def]; simp [Arm64.State.setPC, hs3_run]
      have hs4_mem : s4.mem = s1.mem := by rw [hs4_def]; simp [Arm64.State.setPC, hs3_mem]
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 16) := by rw [hs4_def]; rfl
      have hs4_sp : s4.sp = e.state.sp := by rw [hs4_def]; simp [Arm64.State.setPC, hs3_sp]
      have hs4_x9 : s4.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (custodyGroups m a) := by
        rw [hs4_def, readReg64_setPC, hs3_ne11 9#5 (by decide) (by decide),
          hs2_ne10 9#5 (by decide) (by decide), hs1_ne12 9#5 (by decide) (by decide), hx9]
      have hs4_x10 : s4.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (custodyGroups m a * (idx + 1) + custodyGroupVal m a) := by
        rw [hs4_def, readReg64_setPC, hs3_ne11 10#5 (by decide) (by decide), hs2_def, readReg64_advancePC]
        exact writeReg64_readReg64_same s1 10#5 (by decide) _
      have hs4_x11 : s4.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (rem' + 1) := by
        rw [hs4_def, readReg64_setPC, hs3_def, readReg64_advancePC]; simp only [Arm64.State.setPState, Arm64.State.readReg64]
        exact writeReg64_readReg64_same s2 11#5 (by decide) _
      have hs4_x12 : s4.readReg64 (.gpr 12#5) = addr (a.out + 24 + 8 * (idx + 1)) := by
        rw [hs4_def, readReg64_setPC, hs3_ne11 12#5 (by decide) (by decide),
          hs2_ne10 12#5 (by decide) (by decide), hs1_x12]
      have hs4_ne : ∀ j : BitVec 5, j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 31#5 →
          s4.readReg64 (.gpr j) = s.readReg64 (.gpr j) := by
        intro j hj10 hj11 hj12 hj31
        rw [hs4_def, readReg64_setPC, hs3_ne11 j hj11 hj31, hs2_ne10 j hj10 hj31, hs1_ne12 j hj12 hj31]
      have hs4_saved : ∀ k, 19 ≤ k → k ≤ 29 → s4.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
        intro k hk1 hk2
        have hn : ∀ m ∈ [10, 11, 12, 31], BitVec.ofNat 5 k ≠ BitVec.ofNat 5 m := by
          intro m hm h
          have ht := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl <;> omega
        dsimp only [argReg]
        exact (hs4_ne _ (hn 10 (by simp)) (hn 11 (by simp)) (hn 12 (by simp)) (hn 31 (by simp))).trans (hsaved k hk1 hk2)
      have hs4_x18 : s4.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
        dsimp only [argReg]
        exact (hs4_ne 18#5 (by decide) (by decide) (by decide) (by decide)).trans hx18
      have hs4_x30 : s4.readReg64 (argReg 30) = ret e := by
        dsimp only [argReg]
        exact (hs4_ne 30#5 (by decide) (by decide) (by decide) (by decide)).trans hx30
      obtain ⟨f, evs_tail, hwalk_tail, hlen_tail, hacc_tail, hcalls_tail, hstk_tail, hf_run, hf_pc, hf_sp,
        hf_saved, hf_x18, hf_x0, hf_out, hf_vals⟩ :=
        ih (idx + 1) s4 (Nat.zero_lt_succ rem') (by omega) hs4_run (hs4_mem ▸ hs1_load) hs4_pc hs4_sp
          hs4_x9 hs4_x10 hs4_x11 hs4_x12 (fun p hp => by rw [hs4_mem]; exact hs1_perm p hp)
          hs4_saved hs4_x18 hs4_x30
      let pre : List Event := [e.mkEvent i16 s, e.mkEvent i17 s1, e.mkEvent i18 s2, e.mkEvent i19 s3]
      have hwalk : DWalk e.prog e.mkEvent 0 s f (pre ++ evs_tail) :=
        dwalk_step_nc hrun hf16 (by decide) (by decide)
          (hs1 ▸ dwalk_step_nc hs1_run hf17 (by decide) (by decide)
            (hs2 ▸ dwalk_step_nc hs2_run hf18 (by decide) (by decide)
              (hs3 ▸ dwalk_step_nc hs3_run hf19 (by decide) (by decide)
                (hs4 ▸ hwalk_tail))))
      refine ⟨f, pre ++ evs_tail, hwalk, ?_, ?_, ?_, ?_, hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0, ?_, ?_⟩
      · simp only [pre, List.length_append, List.length_cons, List.length_nil, hlen_tail]; omega
      · simp only [List.flatMap_append, hacc_tail, pre, List.flatMap_cons, List.flatMap_nil,
          hmk, mkEv, dataAccesses, Arm64.evalAddrMode,
          i16, i17, i18, i19, hx12, expectedLoopAccesses]
        simp [List.cons_append, List.nil_append]
      · rw [calls_append, hcalls_tail]
        have hcalls_pre : calls e pre = [] := by
          apply calls_eq_nil_of_all; intro ev hev
          simp only [pre, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl <;> simp [hmk, mkEv, i16, i17, i18, i19]
        rw [hcalls_pre, List.nil_append]
      · rw [stackUse_append e pre evs_tail (by
          apply stackUse_eq_zero_of_sp; intro ev hev
          simp only [pre, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl <;> simp [hmk, mkEv, hsp, hs1_sp, hs2_sp, hs3_sp]), hstk_tail]
      · intro p hp
        have hnw_tail : ¬Within (a.out + 24 + 8 * (idx + 1)) (8 * (rem' + 1)) p := by
          intro hw; apply hp; unfold Within at hw ⊢; omega
        have hnw_slot : ¬Within (a.out + 24 + 8 * idx) 8 p := by
          intro hw; apply hp; unfold Within at hw ⊢; omega
        rw [hf_out p hnw_tail, hs4_mem, hs1_mem, read8_write64_outside s.mem (a.out + 24 + 8 * idx) hfit_slot _ p hnw_slot]
      · intro ⟨jval, hjlt⟩
        cases jval with
        | zero =>
          simp only [Nat.add_zero]
          have hnw_tail : ∀ k < 8, ¬Within (a.out + 24 + 8 * (idx + 1)) (8 * (rem' + 1)) (addr (a.out + 24 + 8 * idx + k)) := by
            intro k hk hw; unfold Within addr at hw
            have hk64 : a.out + 24 + 8 * idx + k < 2 ^ 64 := by unfold Fits at hfit_slot; omega
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64] at hw; omega
          have hag : readLE (fun p => f.mem.read8 p) (a.out + 24 + 8 * idx) 8 =
              readLE (fun p => s4.mem.read8 p) (a.out + 24 + 8 * idx) 8 :=
            readLE_eq_of_agree _ _ _ 8 (fun k hk => hf_out _ (hnw_tail k hk))
          rw [hag, hs4_mem, hs1_mem]
          change u64At (fun p => (s.mem.write64 (addr (a.out + 24 + 8 * idx)) (BitVec.ofNat 64 (custodyGroups m a * idx + custodyGroupVal m a))).read8 p) (a.out + 24 + 8 * idx) = _
          rw [readLE_write64 _ _ _ hfit_slot, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hval_lt]
        | succ j' =>
          have h := hf_vals ⟨j', by omega⟩
          simpa [show idx + 1 + j' = idx + (j' + 1) by omega] using h

private theorem eval_ok_guarantee (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadm_base : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hout_fit : Fits a.out (listSize m a.out))
    (hfit_out8 : Fits a.out 8) (hfit8 : Fits (a.out + 8) 8) (hfit16 : Fits (a.out + 16) 8)
    (hwithin_off8 : ∀ p, Within (a.out + 8) 8 p → spec.writable m a p)
    (hwithin_off16 : ∀ p, Within (a.out + 16) 8 p → spec.writable m a p)
    (hlt : custodyGroupVal m a < custodyGroups m a)
    (hlarge : 24 + 8 * (128 / custodyGroups m a) ≤ listSize m a.out)
    (hcols_lt64 : 128 / custodyGroups m a < 2 ^ 64)
    (hmk : e.mkEvent = mkEv)
    (s1 s6 s14 f : Arm64.State) (pre tail : List Event)
    (hacc0 : dataAccesses i0 e.state = [⟨false, addr (a.config + 296), 8⟩])
    (hacc1 : dataAccesses i1 s1 = [⟨false, addr a.custodyGroup, 8⟩])
    (hacc6 : dataAccesses i6 s6 = [⟨false, addr a.out, 8⟩])
    (hreads_ok3 : ∀ p ∈ dataBytes e false [e.mkEvent i0 e.state, e.mkEvent i1 s1, e.mkEvent i6 s6],
      spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p)
    (hs14_mem : s14.mem = (e.state.mem.write64 (addr (a.out + 8)) 24#64).write64
      (addr (a.out + 16)) (BitVec.ofNat 64 (128 / custodyGroups m a)))
    (hf_x0 : f.readReg64 (argReg 0) = 0#64)
    (hf_out : ∀ p, ¬Within (a.out + 24) (8 * (128 / custodyGroups m a)) p → f.mem.read8 p = s14.mem.read8 p)
    (hf_vals : ∀ j : Fin (128 / custodyGroups m a), readLE (fun p => f.mem.read8 p) (a.out + 24 + 8 * j.val) 8 =
      custodyGroups m a * j.val + custodyGroupVal m a)
    (hacc : (pre ++ tail).flatMap Event.accesses =
      expectedReads a (custodyGroups m a) (custodyGroupVal m a) ++
      expectedWrites a (custodyGroups m a) (custodyGroupVal m a) (listSize m a.out))
    (hcalls : calls e (pre ++ tail) = [])
    (hstk : stackUse e (pre ++ tail) = 0)
    (hlen_tail : tail.length = 2 + 4 * (128 / custodyGroups m a))
    (hpre_len : pre.length = 16) :
    spec.Guarantees .arm64 stepBound (stack e) m a (project e f (pre ++ tail)) := by
  have hsmall : ¬(listSize m a.out < 24 + 8 * (128 / custodyGroups m a)) := by omega
  have hstatus : (project e f (pre ++ tail)).status = Status.OK := by
    dsimp only [project]; exact congrArg BitVec.toNat hf_x0
  have hf_out_size : HoldsU64 (fun p => f.mem.read8 p) a.out (listSize m a.out) := by
    refine ⟨u64At_lt m a.out, ?_⟩
    rw [u64At_eq_read8]
    have hag : readLE (fun p => f.mem.read8 p) a.out 8 = readLE m a.out 8 := by
      apply readLE_eq_of_agree
      intro k hk
      have hnot_mid : ¬Within (a.out + 24) (8 * (128 / custodyGroups m a)) (addr (a.out + k)) := by
        intro h; unfold Within addr at h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_out8; omega)] at h; omega
      have hnot_16 : ¬Within (a.out + 16) 8 (addr (a.out + k)) := by
        intro h; unfold Within addr at h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_out8; omega)] at h; omega
      have hnot_8 : ¬Within (a.out + 8) 8 (addr (a.out + k)) := by
        intro h; unfold Within addr at h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_out8; omega)] at h; omega
      rw [hf_out _ hnot_mid, hs14_mem,
        read8_write64_outside _ (a.out + 16) hfit16 _ _ hnot_16,
        read8_write64_outside _ (a.out + 8) hfit8 _ _ hnot_8,
        hadm_base.memory]
    rw [hag]; rfl
  have hf_offset : listOffset (fun p => f.mem.read8 p) a.out = 24 := by
    change readLE (fun p => f.mem.read8 p) (a.out + 8) 8 = 24
    have hag1 : readLE (fun p => f.mem.read8 p) (a.out + 8) 8 = readLE (fun p => s14.mem.read8 p) (a.out + 8) 8 := by
      apply readLE_eq_of_agree
      intro k hk
      have hnot_mid : ¬Within (a.out + 24) (8 * (128 / custodyGroups m a)) (addr (a.out + 8 + k)) := by
        intro h; unfold Within addr at h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit8; omega)] at h; omega
      exact hf_out _ hnot_mid
    have hag2 : readLE (fun p => s14.mem.read8 p) (a.out + 8) 8 =
        readLE (fun p => (e.state.mem.write64 (addr (a.out + 8)) 24#64).read8 p) (a.out + 8) 8 := by
      apply readLE_eq_of_agree
      intro k hk
      have hnot_16 : ¬Within (a.out + 16) 8 (addr (a.out + 8 + k)) := by
        intro h; unfold Within addr at h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit8; omega)] at h; omega
      rw [hs14_mem]; exact read8_write64_outside _ (a.out + 16) hfit16 _ _ hnot_16
    rw [hag1, hag2]; change u64At (fun p => (e.state.mem.write64 (addr (a.out + 8)) 24#64).read8 p) (a.out + 8) = 24; rw [readLE_write64 _ _ _ hfit8]; rfl
  have hf_count : listCount (fun p => f.mem.read8 p) a.out =
      (expectedCols (custodyGroups m a) (custodyGroupVal m a)).length := by
    rw [expectedCols_length]
    change readLE (fun p => f.mem.read8 p) (a.out + 16) 8 = 128 / custodyGroups m a
    have hag : readLE (fun p => f.mem.read8 p) (a.out + 16) 8 = readLE (fun p => s14.mem.read8 p) (a.out + 16) 8 := by
      apply readLE_eq_of_agree
      intro k hk
      have hnot_mid : ¬Within (a.out + 24) (8 * (128 / custodyGroups m a)) (addr (a.out + 16 + k)) := by
        intro h; unfold Within addr at h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit16; omega)] at h; omega
      exact hf_out _ hnot_mid
    rw [hag, hs14_mem]; change u64At (fun p => ((e.state.mem.write64 (addr (a.out + 8)) 24#64).write64 (addr (a.out + 16)) (BitVec.ofNat 64 (128 / custodyGroups m a))).read8 p) (a.out + 16) = _; rw [readLE_write64 _ _ _ hfit16, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcols_lt64]
  have hf_entries : ∀ i : Fin (expectedCols (custodyGroups m a) (custodyGroupVal m a)).length,
      HoldsU64 (fun p => f.mem.read8 p) (a.out + 24 + 8 * i.val)
        (expectedCols (custodyGroups m a) (custodyGroupVal m a))[i] := by
    intro i
    have hilt' : i.val < 128 / custodyGroups m a :=
      Nat.lt_of_lt_of_eq i.isLt (expectedCols_length (custodyGroups m a) (custodyGroupVal m a))
    have hget := expectedCols_getElem (groups := custodyGroups m a) (group := custodyGroupVal m a) i.val hilt'
    have hval_lt : custodyGroups m a * i.val + custodyGroupVal m a < 2 ^ 64 := by
      have hmul := Nat.mul_le_mul_left (custodyGroups m a) (Nat.succ_le_of_lt hilt')
      have hdiv := Nat.mul_div_le 128 (custodyGroups m a)
      rw [Nat.mul_succ] at hmul
      omega
    have hfin : readLE (fun p => f.mem.read8 p) (a.out + 24 + 8 * i.val) 8 =
        custodyGroups m a * i.val + custodyGroupVal m a := hf_vals ⟨i.val, hilt'⟩
    refine ⟨?_, ?_⟩
    · rw [Fin.getElem_fin, hget]; exact hval_lt
    · rw [Fin.getElem_fin, hget]; exact hfin
  refine
      { result := (result_ok hlt hlarge).mpr ⟨hstatus, hf_out_size, hf_offset, hf_count, hf_entries⟩
        writes := fun p hp => by
          dsimp only [project, dataBytes] at hp; rw [hacc] at hp
          simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', List.mem_flatMap,
            List.mem_append] at hp
          rcases hp with ⟨⟨acc, ⟨hacc_in, hwl⟩, hp_addr⟩, _⟩
          rcases hacc_in with hr | hw
          · simp only [expectedReads, show ¬(custodyGroups m a ≤ custodyGroupVal m a) by omega, ↓reduceIte,
              List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl <;> simp at hwl
          · simp only [expectedWrites, show ¬(custodyGroups m a ≤ custodyGroupVal m a) by omega,
              hsmall, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with (rfl | rfl) | hloop
            · left; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_addr
              rcases hp_addr with ⟨k, hk, rfl⟩
              apply hwithin_off8; unfold Within addr
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by unfold Fits at hfit8; omega),
                Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
                Nat.mod_eq_of_lt (by unfold Fits at hfit8; omega)]
              omega
            · left; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_addr
              rcases hp_addr with ⟨k, hk, rfl⟩
              apply hwithin_off16; unfold Within addr
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by unfold Fits at hfit16; omega),
                Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
                Nat.mod_eq_of_lt (by unfold Fits at hfit16; omega)]
              omega
            · left
              exact expectedLoopAccesses_writes_subset a m hlt hlarge hout_fit 0 (128 / custodyGroups m a)
                acc (Nat.zero_add _) hloop p hp_addr
        reads := fun p hp => by
          dsimp only [project, dataBytes] at hp; rw [hacc] at hp
          have : p ∈ dataBytes e false [e.mkEvent i0 e.state, e.mkEvent i1 s1, e.mkEvent i6 s6] := by
            simp only [dataBytes, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', List.mem_flatMap,
              List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
            rcases hp with ⟨⟨acc, ⟨hacc_in, hwl⟩, hp_addr⟩, hf_stk⟩
            refine ⟨⟨acc, ⟨?_, hwl⟩, hp_addr⟩, hf_stk⟩
            rw [List.mem_append] at hacc_in
            rcases hacc_in with hr | hw
            · simp only [expectedReads, show ¬(custodyGroups m a ≤ custodyGroupVal m a) by omega, ↓reduceIte,
                List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl
              · exact ⟨e.mkEvent i0 e.state, Or.inl rfl, by simp [hmk, mkEv, hacc0]⟩
              · exact ⟨e.mkEvent i1 s1, Or.inr (Or.inl rfl), by simp [hmk, mkEv, hacc1]⟩
              · exact ⟨e.mkEvent i6 s6, Or.inr (Or.inr rfl), by simp [hmk, mkEv, hacc6]⟩
            · exfalso
              simp only [expectedWrites, show ¬(custodyGroups m a ≤ custodyGroupVal m a) by omega,
                hsmall, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with (rfl | rfl) | hloop
              · simp at hwl
              · simp at hwl
              · clear hf_stk hp_addr
                have : ∀ idx rem, acc ∈ expectedLoopAccesses a (custodyGroups m a) idx rem → acc.write = true := by
                  intro idx rem
                  induction rem generalizing idx with
                  | zero => intro h; simp [expectedLoopAccesses] at h
                  | succ rem ih =>
                    intro h; simp only [expectedLoopAccesses, List.mem_cons] at h
                    rcases h with rfl | hrest
                    · rfl
                    · exact ih (idx + 1) hrest
                have := this 0 (128 / custodyGroups m a) hloop
                simp [this] at hwl
          exact hreads_ok3 p this
        unchanged := fun p hnw _ _ => by
          dsimp only [project]
          have hnot_mid : ¬Within (a.out + 24) (8 * (128 / custodyGroups m a)) p := by
            intro h; apply hnw; dsimp only [spec, ComputeColumnsForCustodyGroup.spec, writable]
            unfold Within at h ⊢; omega
          have hnot_16 : ¬Within (a.out + 16) 8 p := by
            intro h; apply hnw; exact hwithin_off16 p h
          have hnot_8 : ¬Within (a.out + 8) 8 p := by
            intro h; apply hnw; exact hwithin_off8 p h
          rw [hf_out p hnot_mid, hs14_mem,
            read8_write64_outside _ (a.out + 16) hfit16 _ p hnot_16,
            read8_write64_outside _ (a.out + 8) hfit8 _ p hnot_8,
            hadm_base.memory p]
        rollback := fun hst _ _ => absurd hstatus hst
        noFailedEffects := fun hst => absurd hstatus hst
        calls := fun c hc => by dsimp only [project] at hc; rw [hcalls] at hc; cases hc
        stack := by dsimp only [project]; rw [hstk]; exact Nat.zero_le _
        steps := by
          dsimp only [project]
          rw [List.length_append, hpre_len, hlen_tail]
          dsimp only [stepBound]
          omega
        effects := rfl }

/-! ### Full Function Execution (`eval_fn`) -/

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hadm : machine.admissible e m a) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      evs.flatMap Event.accesses = expectedReads a (custodyGroups m a) (custodyGroupVal m a) ++
        expectedWrites a (custodyGroups m a) (custodyGroupVal m a) (listSize m a.out) ∧
      calls e evs = [] ∧
      stackUse e evs = 0 ∧
      evs.length = expectedSteps (custodyGroups m a) (custodyGroupVal m a) (listSize m a.out) ∧
      spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) ∧
      Returned e f := by
  rcases hadm with ⟨⟨hprog, htb, hmk, heo⟩, hadm_base⟩
  rcases hent with ⟨hfork, hcg_al, hcg_fit, hcfg_al, hcfg_fit, hout_al, hout_ge8, hout_fit, hap_cg, hap_cfg⟩
  have hrun0 : e.state.status = .Running := hadm_base.running
  have hload0 : e.prog.CodeLoaded e.state.mem := hadm_base.loaded
  have hpc0 : e.state.pc = e.base + BitVec.ofNat 64 (4 * 0) := by
    rw [hadm_base.pc, heo]
  have hsp0 : e.state.sp = e.state.sp := rfl
  have hx0_0 : e.state.readReg64 (.gpr 0#5) = addr a.custodyGroup :=
    hadm_base.argRegs 0 (by simp [argsList, ComputeColumnsForCustodyGroup.argsList])
  have hx1_0 : e.state.readReg64 (.gpr 1#5) = addr a.config :=
    hadm_base.argRegs 1 (by simp [argsList, ComputeColumnsForCustodyGroup.argsList])
  have hx2_0 : e.state.readReg64 (.gpr 2#5) = addr a.out :=
    hadm_base.argRegs 2 (by simp [argsList, ComputeColumnsForCustodyGroup.argsList])
  have hsaved0 : ∀ k, 19 ≤ k → k ≤ 29 → e.state.readReg64 (argReg k) = e.state.readReg64 (argReg k) := fun _ _ _ => rfl
  have hx18_0 : e.state.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := rfl
  have hx30_0 : e.state.readReg64 (argReg 30) = ret e := rfl
  have hfit_cfg_field : Fits (a.config + 296) 8 := by dsimp [Fits, configSize] at hcfg_fit ⊢; omega
  have hfit_out8 : Fits a.out 8 := by unfold Fits at hout_fit ⊢; omega
  have hwithin_cfg : ∀ p, Within (a.config + 296) 8 p → spec.readable m a p := by
    intro p hp; dsimp only [spec, ComputeColumnsForCustodyGroup.spec, readable]; right; left
    unfold Within at hp ⊢; dsimp only [configSize]; omega
  have hwithin_cg : ∀ p, Within a.custodyGroup 8 p → spec.readable m a p := by
    intro p hp; dsimp only [spec, ComputeColumnsForCustodyGroup.spec, readable]; left; exact hp
  have hwithin_out8 : ∀ p, Within a.out 8 p → spec.readable m a p := by
    intro p hp; dsimp only [spec, ComputeColumnsForCustodyGroup.spec, readable]; right; right; exact hp
  have hcr_cfg : e.state.mem.canRead (e.state.readReg64 (.gpr 1#5) + 0x128#64) 8 = true := by
    rw [hx1_0, addr_add_nat a.config 296 (by dsimp [Fits, configSize] at hcfg_fit; omega)]
    exact canRead8_of_within e.state.mem _ (fun p hp => hadm_base.readPerm p (hwithin_cfg p hp)) hfit_cfg_field
  have hcfg_addr : e.state.readReg64 (.gpr 1#5) + 0x128#64 = addr (a.config + 296) := by
    rw [hx1_0, addr_add_nat a.config 296 (by dsimp [Fits, configSize] at hcfg_fit; omega)]
  -- Step 0: ldr x9, [x1, #0x128]
  have hf0 : e.prog.fetchMem e.state.mem e.state.pc = some i0 := by
    rw [hpc0, fetch_at e e.state.mem hprog hload0 0 (by omega), word_at 0 (by omega)]; exact dec0
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst i0 e.state := ⟨_, rfl⟩
  have hs1_def : s1 = (e.state.writeReg64 (.gpr 9#5) (BitVec.ofNat 64 (custodyGroups m a))).advancePC := by
    rw [hs1]; dsimp only [i0]
    rw [evalInst_ldr_offset e.prog 9#5 1#5 0x128#64 e.state hcr_cfg, hcfg_addr]
    rw [read64_eq_ofNat_u64At e.state.mem m (a.config + 296) hadm_base.memory hfit_cfg_field]; rfl
  have hs1_run : s1.status = .Running := by rw [hs1_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hrun0]
  have hs1_mem : s1.mem = e.state.mem := by rw [hs1_def]; rfl
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by
    rw [hs1_def, Arm64.State.advancePC, Arm64.State.writeReg64]; dsimp only; rw [hpc0]; exact pc_step e.base 0
  have hs1_sp : s1.sp = e.state.sp := by rw [hs1_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64]
  have hs1_x9 : s1.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (custodyGroups m a) := by
    rw [hs1_def, readReg64_advancePC]; exact writeReg64_readReg64_same e.state 9#5 (by decide) _
  have hs1_ne9 : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 31#5 → s1.readReg64 (.gpr j) = e.state.readReg64 (.gpr j) := by
    intro j hj9 hj31; rw [hs1_def, readReg64_advancePC, readReg64_gpr_ne hj31 (by decide) hj9]
  -- Step 1: ldr x10, [x0]
  have hcr_cg : s1.mem.canRead (s1.readReg64 (.gpr 0#5) + 0#64) 8 = true := by
    rw [hs1_mem, hs1_ne9 0#5 (by decide) (by decide), hx0_0, BitVec.add_zero]
    exact canRead8_of_within e.state.mem _ (fun p hp => hadm_base.readPerm p (hwithin_cg p hp)) hcg_fit
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [hs1_mem, hs1_pc, fetch_at e e.state.mem hprog hload0 1 (by omega), word_at 1 (by omega)]; exact dec1
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  have hs2_def : s2 = (s1.writeReg64 (.gpr 10#5) (BitVec.ofNat 64 (custodyGroupVal m a))).advancePC := by
    rw [hs2]; dsimp only [i1]
    rw [evalInst_ldr_offset e.prog 10#5 0#5 0#64 s1 hcr_cg,
      hs1_mem, hs1_ne9 0#5 (by decide) (by decide), hx0_0, BitVec.add_zero]
    rw [read64_eq_ofNat_u64At e.state.mem m a.custodyGroup hadm_base.memory hcg_fit]; rfl
  have hs2_run : s2.status = .Running := by rw [hs2_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs1_run]
  have hs2_mem : s2.mem = e.state.mem := by rw [hs2_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs1_mem]
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by
    rw [hs2_def, Arm64.State.advancePC, Arm64.State.writeReg64]; dsimp only; rw [hs1_pc]; exact pc_step e.base 1
  have hs2_sp : s2.sp = e.state.sp := by rw [hs2_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs1_sp]
  have hs2_x10 : s2.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (custodyGroupVal m a) := by
    rw [hs2_def, readReg64_advancePC]; exact writeReg64_readReg64_same s1 10#5 (by decide) _
  have hs2_ne10 : ∀ j : BitVec 5, j ≠ 10#5 → j ≠ 31#5 → s2.readReg64 (.gpr j) = s1.readReg64 (.gpr j) := by
    intro j hj10 hj31; rw [hs2_def, readReg64_advancePC, readReg64_gpr_ne hj31 (by decide) hj10]
  have hs2_x9 : s2.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (custodyGroups m a) := by
    rw [hs2_ne10 9#5 (by decide) (by decide), hs1_x9]
  -- Step 2: cmp x10, x9
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    rw [hs2_mem, hs2_pc, fetch_at e e.state.mem hprog hload0 2 (by omega), word_at 2 (by omega)]; exact dec2
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
  have hs3_def : s3 = (s2.setPState
      (AddWithCarry64 (BitVec.ofNat 64 (custodyGroupVal m a)) (~~~BitVec.ofNat 64 (custodyGroups m a)) true).2).advancePC := by
    rw [hs3]; dsimp only [Arm64.Program.evalInst, i2]
    simp [Arm64.execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
      Arm64.State.readReg, hs2_x10, hs2_x9, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.setPState, Arm64.State.advancePC]
  have hs3_run : s3.status = .Running := by rw [hs3_def]; simp [Arm64.State.advancePC, Arm64.State.setPState, hs2_run]
  have hs3_mem : s3.mem = e.state.mem := by rw [hs3_def]; simp [Arm64.State.advancePC, Arm64.State.setPState, hs2_mem]
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by
    rw [hs3_def, Arm64.State.advancePC, Arm64.State.setPState]; dsimp only; rw [hs2_pc]; exact pc_step e.base 2
  have hs3_sp : s3.sp = e.state.sp := by rw [hs3_def]; simp [Arm64.State.advancePC, Arm64.State.setPState, hs2_sp]
  have hs3_c : s3.pstate.c = decide (custodyGroups m a ≤ custodyGroupVal m a) := by
    rw [hs3_def]; dsimp only [Arm64.State.advancePC, Arm64.State.setPState]
    rw [cmp_cs_flag, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (custodyGroups_lt m a), Nat.mod_eq_of_lt (custodyGroupVal_lt m a)]
  have hs3_regs : ∀ j : BitVec 5, j ≠ 31#5 → s3.readReg64 (.gpr j) = s2.readReg64 (.gpr j) := by
    intro j _; rw [hs3_def, readReg64_advancePC]; rfl
  -- Step 3: b.hs +0x4c (-> word 22)
  have hf3 : e.prog.fetchMem s3.mem s3.pc = some i3 := by
    rw [hs3_mem, hs3_pc, fetch_at e e.state.mem hprog hload0 3 (by omega), word_at 3 (by omega)]; exact dec3
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst i3 s3 := ⟨_, rfl⟩
  have hs4_sp_fn : s4.sp = e.state.sp := by
    rw [hs4]; dsimp only [Arm64.Program.evalInst, i3, Arm64.execInstWithSvc]
    split <;> simp [Arm64.State.setPC, Arm64.State.advancePC, hs3_sp]
  have hacc0 : dataAccesses i0 e.state = [⟨false, addr (a.config + 296), 8⟩] := by
    simp [dataAccesses, i0, Arm64.evalAddrMode, hcfg_addr]
  have hacc1 : dataAccesses i1 s1 = [⟨false, addr a.custodyGroup, 8⟩] := by
    simp [dataAccesses, i1, Arm64.evalAddrMode, hs1_ne9 0#5 (by decide) (by decide), hx0_0]
  have hacc2 : dataAccesses i2 s2 = [] := rfl
  have hacc3 : dataAccesses i3 s3 = [] := rfl
  by_cases hlt : custodyGroupVal m a < custodyGroups m a
  · -- Branch: custodyGroupVal < custodyGroups
    have hge_f : ¬(custodyGroups m a ≤ custodyGroupVal m a) := by omega
    have hcond3_f : ConditionHolds .CS s3.pstate = false := by
      simp [ConditionHolds, hs3_c, hge_f]
    have hs4_def : s4 = s3.advancePC := by
      rw [hs4]; dsimp only [Arm64.Program.evalInst, i3]
      simp [Arm64.execInstWithSvc, hcond3_f]
    have hs4_run : s4.status = .Running := by rw [hs4_def]; simp [Arm64.State.advancePC, hs3_run]
    have hs4_mem : s4.mem = e.state.mem := by rw [hs4_def]; simp [Arm64.State.advancePC, hs3_mem]
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by
      rw [hs4_def, Arm64.State.advancePC]; dsimp only; rw [hs3_pc]; exact pc_step e.base 3
    have hs4_sp : s4.sp = e.state.sp := by rw [hs4_def]; simp [Arm64.State.advancePC, hs3_sp]
    have hs4_regs : ∀ j : BitVec 5, j ≠ 31#5 → s4.readReg64 (.gpr j) = s2.readReg64 (.gpr j) := by
      intro j hj; rw [hs4_def, readReg64_advancePC, hs3_regs j hj]
    -- Step 4: mov x11, #0x80
    have hf4 : e.prog.fetchMem s4.mem s4.pc = some i4 := by
      rw [hs4_mem, hs4_pc, fetch_at e e.state.mem hprog hload0 4 (by omega), word_at 4 (by omega)]; exact dec4
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst i4 s4 := ⟨_, rfl⟩
    have hs5_def : s5 = (s4.writeReg64 (.gpr 11#5) 0x80#64).advancePC := by
      rw [hs5]; dsimp only [Arm64.Program.evalInst, i4]
      simp [Arm64.execInstWithSvc, execMoveWide, Arm64.State.writeReg, Arm64.State.writeReg64,
        show (11#5 == 31#5) = false from rfl]
    have hs5_run : s5.status = .Running := by rw [hs5_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs4_run]
    have hs5_mem : s5.mem = e.state.mem := by rw [hs5_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs4_mem]
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by
      rw [hs5_def, Arm64.State.advancePC, Arm64.State.writeReg64]; dsimp only; rw [hs4_pc]; exact pc_step e.base 4
    have hs5_sp : s5.sp = e.state.sp := by rw [hs5_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs4_sp]
    have hs5_x11 : s5.readReg64 (.gpr 11#5) = 128#64 := by
      rw [hs5_def, readReg64_advancePC]; exact writeReg64_readReg64_same s4 11#5 (by decide) _
    have hs5_ne11 : ∀ j : BitVec 5, j ≠ 11#5 → j ≠ 31#5 → s5.readReg64 (.gpr j) = s4.readReg64 (.gpr j) := by
      intro j hj11 hj31; rw [hs5_def, readReg64_advancePC, readReg64_gpr_ne hj31 (by decide) hj11]
    -- Step 5: udiv x11, x11, x9
    have hx9_5 : s5.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (custodyGroups m a) := by
      rw [hs5_ne11 9#5 (by decide) (by decide), hs4_regs 9#5 (by decide), hs2_x9]
    have hx9_5_nz : s5.readReg64 (.gpr 9#5) ≠ 0#64 := by
      rw [hx9_5]; intro h0
      have ht := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (custodyGroups_lt m a),
        show (0#64 : BitVec 64).toNat = 0 from rfl] at ht
      omega
    have hne5 : (s5.readReg64 (.gpr 9#5) == 0#64) = false := beq_false_of_ne hx9_5_nz
    have hf5 : e.prog.fetchMem s5.mem s5.pc = some i5 := by
      rw [hs5_mem, hs5_pc, fetch_at e e.state.mem hprog hload0 5 (by omega), word_at 5 (by omega)]; exact dec5
    obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst i5 s5 := ⟨_, rfl⟩
    have hs6_def : s6 = (s5.writeReg64 (.gpr 11#5) (BitVec.ofNat 64 (128 / custodyGroups m a))).advancePC := by
      rw [hs6]; dsimp only [Arm64.Program.evalInst, i5]
      have hdiv : s5.readReg64 (.gpr 11#5) / s5.readReg64 (.gpr 9#5) =
          BitVec.ofNat 64 (128 / custodyGroups m a) := by
        rw [hs5_x11, hx9_5]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by decide : 128 < 2 ^ 64),
          Nat.mod_eq_of_lt (custodyGroups_lt m a),
          Nat.mod_eq_of_lt (by have := Nat.div_le_self 128 (custodyGroups m a); omega)]
      simp only [Arm64.execInstWithSvc, execDataProc2, Arm64.State.readReg,
        Arm64.State.writeReg, hne5, Bool.false_eq_true, ↓reduceIte]
      change (s5.writeReg64 (.gpr 11#5) (s5.readReg64 (.gpr 11#5) / s5.readReg64 (.gpr 9#5))).advancePC = _
      rw [hdiv]
    have hs6_run : s6.status = .Running := by rw [hs6_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs5_run]
    have hs6_mem : s6.mem = e.state.mem := by rw [hs6_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs5_mem]
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 6) := by
      rw [hs6_def, Arm64.State.advancePC, Arm64.State.writeReg64]; dsimp only; rw [hs5_pc]; exact pc_step e.base 5
    have hs6_sp : s6.sp = e.state.sp := by rw [hs6_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs5_sp]
    have hs6_x11 : s6.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (128 / custodyGroups m a) := by
      rw [hs6_def, readReg64_advancePC]; exact writeReg64_readReg64_same s5 11#5 (by decide) _
    have hs6_ne11 : ∀ j : BitVec 5, j ≠ 11#5 → j ≠ 31#5 → s6.readReg64 (.gpr j) = s5.readReg64 (.gpr j) := by
      intro j hj11 hj31; rw [hs6_def, readReg64_advancePC, readReg64_gpr_ne hj31 (by decide) hj11]
    -- Step 6: ldr x12, [x2]
    have hx2_6 : s6.readReg64 (.gpr 2#5) = addr a.out := by
      rw [hs6_ne11 2#5 (by decide) (by decide), hs5_ne11 2#5 (by decide) (by decide),
        hs4_regs 2#5 (by decide), hs2_ne10 2#5 (by decide) (by decide),
        hs1_ne9 2#5 (by decide) (by decide), hx2_0]
    have hcr_out : s6.mem.canRead (s6.readReg64 (.gpr 2#5) + 0#64) 8 = true := by
      rw [hs6_mem, hx2_6, BitVec.add_zero]
      exact canRead8_of_within e.state.mem _ (fun p hp => hadm_base.readPerm p (hwithin_out8 p hp)) hfit_out8
    have hf6 : e.prog.fetchMem s6.mem s6.pc = some i6 := by
      rw [hs6_mem, hs6_pc, fetch_at e e.state.mem hprog hload0 6 (by omega), word_at 6 (by omega)]; exact dec6
    obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst i6 s6 := ⟨_, rfl⟩
    have hs7_def : s7 = (s6.writeReg64 (.gpr 12#5) (BitVec.ofNat 64 (listSize m a.out))).advancePC := by
      rw [hs7]; dsimp only [i6]
      rw [evalInst_ldr_offset e.prog 12#5 2#5 0#64 s6 hcr_out,
        hs6_mem, hx2_6, BitVec.add_zero]
      rw [read64_eq_ofNat_u64At e.state.mem m a.out hadm_base.memory hfit_out8]; rfl
    have hs7_run : s7.status = .Running := by rw [hs7_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs6_run]
    have hs7_mem : s7.mem = e.state.mem := by rw [hs7_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs6_mem]
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 7) := by
      rw [hs7_def, Arm64.State.advancePC, Arm64.State.writeReg64]; dsimp only; rw [hs6_pc]; exact pc_step e.base 6
    have hs7_sp : s7.sp = e.state.sp := by rw [hs7_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs6_sp]
    have hs7_x12 : s7.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (listSize m a.out) := by
      rw [hs7_def, readReg64_advancePC]; exact writeReg64_readReg64_same s6 12#5 (by decide) _
    have hs7_ne12 : ∀ j : BitVec 5, j ≠ 12#5 → j ≠ 31#5 → s7.readReg64 (.gpr j) = s6.readReg64 (.gpr j) := by
      intro j hj12 hj31; rw [hs7_def, readReg64_advancePC, readReg64_gpr_ne hj31 (by decide) hj12]
    -- Step 7: subs x12, x12, #0x18
    have hf7 : e.prog.fetchMem s7.mem s7.pc = some i7 := by
      rw [hs7_mem, hs7_pc, fetch_at e e.state.mem hprog hload0 7 (by omega), word_at 7 (by omega)]; exact dec7
    obtain ⟨s8, hs8⟩ : ∃ s8, s8 = e.prog.evalInst i7 s7 := ⟨_, rfl⟩
    have hs8_def : s8 = ((s7.writeReg64 (.gpr 12#5) (BitVec.ofNat 64 (listSize m a.out) - 24#64)).setPState
        (AddWithCarry64 (BitVec.ofNat 64 (listSize m a.out)) (~~~24#64) true).2).advancePC := by
      rw [hs8]; dsimp only [Arm64.Program.evalInst, i7]
      have hze24 : BitVec.zeroExtend 64 24#12 = 24#64 := rfl
      simp only [Arm64.execInstWithSvc, execAddSubImm, evalAddSub, Arm64.State.readReg, hs7_x12,
        hze24, sub65_val_eq, Arm64.State.writeReg, Arm64.State.writeReg64,
        show (12#5 == 31#5) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        Arm64.State.setPState, Arm64.State.advancePC]
    have hs8_run : s8.status = .Running := by rw [hs8_def]; simp [Arm64.State.advancePC, Arm64.State.setPState, Arm64.State.writeReg64, hs7_run]
    have hs8_mem : s8.mem = e.state.mem := by rw [hs8_def]; simp [Arm64.State.advancePC, Arm64.State.setPState, Arm64.State.writeReg64, hs7_mem]
    have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 8) := by
      rw [hs8_def, Arm64.State.advancePC, Arm64.State.setPState, Arm64.State.writeReg64]; dsimp only
      rw [hs7_pc]; exact pc_step e.base 7
    have hs8_sp : s8.sp = e.state.sp := by rw [hs8_def]; simp [Arm64.State.advancePC, Arm64.State.setPState, Arm64.State.writeReg64, hs7_sp]
    have hls_lt : listSize m a.out < 2 ^ 64 := u64At_lt m a.out
    have hs8_c : s8.pstate.c = decide (24 ≤ listSize m a.out) := by
      rw [hs8_def]; dsimp only [Arm64.State.advancePC, Arm64.State.setPState, Arm64.State.writeReg64]
      rw [cmp_cs_flag, show (24#64 : BitVec 64).toNat = 24 from rfl,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hls_lt]
    have hs8_x12 : s8.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (listSize m a.out) - 24#64 := by
      rw [hs8_def, readReg64_advancePC]; simp only [Arm64.State.setPState, Arm64.State.readReg64]
      exact writeReg64_readReg64_same s7 12#5 (by decide) _
    have hs8_ne12 : ∀ j : BitVec 5, j ≠ 12#5 → j ≠ 31#5 → s8.readReg64 (.gpr j) = s7.readReg64 (.gpr j) := by
      intro j hj12 hj31
      rw [hs8_def, readReg64_advancePC]; simp only [Arm64.State.setPState, Arm64.State.readReg64]
      exact readReg64_gpr_ne hj31 (by decide) hj12 _
    -- Step 8: b.lo +0x40 (-> word 24)
    have hf8 : e.prog.fetchMem s8.mem s8.pc = some i8 := by
      rw [hs8_mem, hs8_pc, fetch_at e e.state.mem hprog hload0 8 (by omega), word_at 8 (by omega)]; exact dec8
    obtain ⟨s9, hs9⟩ : ∃ s9, s9 = e.prog.evalInst i8 s8 := ⟨_, rfl⟩
    have hacc4 : dataAccesses i4 s4 = [] := rfl
    have hacc5 : dataAccesses i5 s5 = [] := rfl
    have hacc6 : dataAccesses i6 s6 = [⟨false, addr a.out, 8⟩] := by
      simp [dataAccesses, i6, Arm64.evalAddrMode, hx2_6]
    have hacc7 : dataAccesses i7 s7 = [] := rfl
    have hacc8 : dataAccesses i8 s8 = [] := rfl
    have hreads_ok3 : ∀ p ∈ dataBytes e false
        [e.mkEvent i0 e.state, e.mkEvent i1 s1, e.mkEvent i6 s6],
        spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := by
      intro p hp
      simp only [dataBytes, List.mem_filter, Bool.and_eq_true, List.mem_flatMap,
        List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with ⟨⟨acc, ⟨hacc, _⟩, hp_addr⟩, _⟩
      rcases hacc with ⟨ev, (rfl | rfl | rfl), h_in⟩
      · simp only [hmk, mkEv, hacc0, List.mem_cons, List.not_mem_nil, or_false] at h_in
        subst h_in
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_addr
        rcases hp_addr with ⟨j, hj, rfl⟩
        left; right; left
        dsimp only [Within, addr]; dsimp only [configSize]
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by dsimp [Fits] at hfit_cfg_field; omega),
          Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
          Nat.mod_eq_of_lt (by dsimp [Fits] at hfit_cfg_field; omega)]
        omega
      · simp only [hmk, mkEv, hacc1, List.mem_cons, List.not_mem_nil, or_false] at h_in
        subst h_in
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_addr
        rcases hp_addr with ⟨j, hj, rfl⟩
        left; left
        dsimp only [Within, addr]
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by dsimp [Fits] at hcg_fit; omega),
          Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
          Nat.mod_eq_of_lt (by dsimp [Fits] at hcg_fit; omega)]
        omega
      · simp only [hmk, mkEv, hacc6, List.mem_cons, List.not_mem_nil, or_false] at h_in
        subst h_in
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_addr
        rcases hp_addr with ⟨j, hj, rfl⟩
        left; right; right
        dsimp only [Within, addr]
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by dsimp [Fits] at hfit_out8; omega),
          Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
          Nat.mod_eq_of_lt (by dsimp [Fits] at hfit_out8; omega)]
        omega
    by_cases hlt24 : listSize m a.out < 24
    · -- Branch: listSize < 24 -> BUFFER_TOO_SMALL (11 steps)
      have hcond8_t : ConditionHolds .CC s8.pstate = true := by
        simp [ConditionHolds, hs8_c, hlt24]
      have hs9_def : s9 = s8.setPC (e.base + BitVec.ofNat 64 (4 * 24)) := by
        rw [hs9]; dsimp only [Arm64.Program.evalInst, i8]
        simp only [Arm64.execInstWithSvc, hcond8_t, ↓reduceIte, hs8_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs9_run : s9.status = .Running := by rw [hs9_def]; simp [Arm64.State.setPC, hs8_run]
      have hs9_mem : s9.mem = e.state.mem := by rw [hs9_def]; simp [Arm64.State.setPC, hs8_mem]
      have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (4 * 24) := by rw [hs9_def]; rfl
      have hs9_sp : s9.sp = e.state.sp := by rw [hs9_def]; simp [Arm64.State.setPC, hs8_sp]
      have hs9_regs : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 31#5 →
          s9.readReg64 (.gpr j) = e.state.readReg64 (.gpr j) := by
        intro j hj9 hj10 hj11 hj12 hj31
        rw [hs9_def, readReg64_setPC, hs8_ne12 j hj12 hj31, hs7_ne12 j hj12 hj31,
          hs6_ne11 j hj11 hj31, hs5_ne11 j hj11 hj31, hs4_regs j hj31,
          hs2_ne10 j hj10 hj31, hs1_ne9 j hj9 hj31]
      -- Step 24: mov x0, #1
      have hf24 : e.prog.fetchMem s9.mem s9.pc = some i24 := by
        rw [hs9_mem, hs9_pc, fetch_at e e.state.mem hprog hload0 24 (by omega), word_at 24 (by omega)]; exact dec24
      obtain ⟨s10, hs10⟩ : ∃ s10, s10 = e.prog.evalInst i24 s9 := ⟨_, rfl⟩
      have hs10_def : s10 = (s9.writeReg64 (.gpr 0#5) 1#64).advancePC := by
        rw [hs10]; dsimp only [Arm64.Program.evalInst, i24]
        simp [Arm64.execInstWithSvc, execMoveWide, Arm64.State.writeReg, Arm64.State.writeReg64,
          show (0#5 == 31#5) = false from rfl]
      have hs10_run : s10.status = .Running := by rw [hs10_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs9_run]
      have hs10_mem : s10.mem = e.state.mem := by rw [hs10_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs9_mem]
      have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (4 * 25) := by
        rw [hs10_def, Arm64.State.advancePC, Arm64.State.writeReg64]; dsimp only; rw [hs9_pc]; exact pc_step e.base 24
      have hs10_sp : s10.sp = e.state.sp := by rw [hs10_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs9_sp]
      have hs10_x0 : s10.readReg64 (argReg 0) = 1#64 := by
        rw [hs10_def, readReg64_advancePC]; exact writeReg64_readReg64_same s9 0#5 (by decide) _
      have hs10_ne0 : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 31#5 →
          s10.readReg64 (.gpr j) = e.state.readReg64 (.gpr j) := by
        intro j hj0 hj9 hj10 hj11 hj12 hj31
        rw [hs10_def, readReg64_advancePC, readReg64_gpr_ne hj31 (by decide) hj0]
        exact hs9_regs j hj9 hj10 hj11 hj12 hj31
      -- Step 25: ret
      have hf25 : e.prog.fetchMem s10.mem s10.pc = some i25 := by
        rw [hs10_mem, hs10_pc, fetch_at e e.state.mem hprog hload0 25 (by omega), word_at 25 (by omega)]; exact dec25
      obtain ⟨f, hf⟩ : ∃ f, f = e.prog.evalInst i25 s10 := ⟨_, rfl⟩
      have hf_def : f = s10.setPC (ret e) := by
        rw [hf]; dsimp only [Arm64.Program.evalInst, i25]
        have hx30' : s10.readReg64 (.gpr 30#5) = ret e := by
          rw [hs10_ne0 30#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx30_0
        simp [Arm64.execInstWithSvc, hx30']
      have hf_run : f.status = .Running := by rw [hf_def]; simp [Arm64.State.setPC, hs10_run]
      have hf_mem : f.mem = e.state.mem := by rw [hf_def]; simp [Arm64.State.setPC, hs10_mem]
      have hf_pc : f.pc = ret e := by rw [hf_def]; rfl
      have hf_sp : f.sp = e.state.sp := by rw [hf_def]; simp [Arm64.State.setPC, hs10_sp]
      have hf_saved : ∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
        intro k hk1 hk2
        have hn : ∀ m ∈ [0, 9, 10, 11, 12, 31], BitVec.ofNat 5 k ≠ BitVec.ofNat 5 m := by
          intro m hm h
          have ht := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        rw [hf_def]; dsimp only [Arm64.State.setPC, Arm64.State.readReg64, argReg]
        exact hs10_ne0 _ (hn 0 (by simp)) (hn 9 (by simp)) (hn 10 (by simp)) (hn 11 (by simp))
          (hn 12 (by simp)) (hn 31 (by simp))
      have hf_x18 : f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
        rw [hf_def]; dsimp only [Arm64.State.setPC, Arm64.State.readReg64, argReg]
        exact hs10_ne0 18#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      let evs : List Event :=
        [e.mkEvent i0 e.state, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3,
         e.mkEvent i4 s4, e.mkEvent i5 s5, e.mkEvent i6 s6, e.mkEvent i7 s7,
         e.mkEvent i8 s8, e.mkEvent i24 s9, e.mkEvent i25 s10]
      have hwalk : DWalk e.prog e.mkEvent 0 e.state f evs :=
        dwalk_step_nc hrun0 hf0 (by decide) (by decide)
          (hs1 ▸ dwalk_step_nc hs1_run hf1 (by decide) (by decide)
            (hs2 ▸ dwalk_step_nc hs2_run hf2 (by decide) (by decide)
              (hs3 ▸ dwalk_step_nc hs3_run hf3 (by decide) (by decide)
                (hs4 ▸ dwalk_step_nc hs4_run hf4 (by decide) (by decide)
                  (hs5 ▸ dwalk_step_nc hs5_run hf5 (by decide) (by decide)
                    (hs6 ▸ dwalk_step_nc hs6_run hf6 (by decide) (by decide)
                      (hs7 ▸ dwalk_step_nc hs7_run hf7 (by decide) (by decide)
                        (hs8 ▸ dwalk_step_nc hs8_run hf8 (by decide) (by decide)
                          (hs9 ▸ dwalk_step_nc hs9_run hf24 (by decide) (by decide)
                            (hs10 ▸ hf ▸ .last hs10_run hf25 (by decide) (by rw [← hf]; exact hf_run)))))))))))
      have hacc24 : dataAccesses i24 s9 = [] := rfl
      have hacc25 : dataAccesses i25 s10 = [] := rfl
      have hacc : evs.flatMap Event.accesses = expectedReads a (custodyGroups m a) (custodyGroupVal m a) ++
          expectedWrites a (custodyGroups m a) (custodyGroupVal m a) (listSize m a.out) := by
        simp [evs, hmk, mkEv, hacc0, hacc1, hacc2, hacc3, hacc4, hacc5, hacc6, hacc7, hacc8,
          hacc24, hacc25, expectedReads, expectedWrites,
          show ¬(custodyGroups m a ≤ custodyGroupVal m a) by omega,
          show listSize m a.out < 24 + 8 * (128 / custodyGroups m a) by omega]
      have hcalls : calls e evs = [] := by
        apply calls_eq_nil_of_all; intro ev hev
        simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [hmk, mkEv, i0, i1, i2, i3, i4, i5, i6, i7, i8, i24, i25]
      have hstk : stackUse e evs = 0 := by
        apply stackUse_eq_zero_of_sp; intro ev hev
        simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [hmk, mkEv, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp, hs7_sp, hs8_sp, hs9_sp, hs10_sp]
      have hstatus : (project e f evs).status = Status.BUFFER_TOO_SMALL := by
        dsimp only [project]; rw [hf_def]; exact congrArg BitVec.toNat hs10_x0
      refine ⟨f, evs, hwalk, hacc, hcalls, hstk, ?_, ?_, hf_pc, hf_sp, hf_saved, hf_x18⟩
      · simp [evs, expectedSteps, show ¬(custodyGroups m a ≤ custodyGroupVal m a) by omega, hlt24]
      · refine
          { result := (result_tooSmall hlt (by omega)).mpr hstatus
            writes := fun p hp => by
              dsimp only [project, dataBytes] at hp
              rw [hacc] at hp
              simp [expectedReads, expectedWrites, show ¬(custodyGroups m a ≤ custodyGroupVal m a) by omega,
                show listSize m a.out < 24 + 8 * (128 / custodyGroups m a) by omega] at hp
            reads := fun p hp => by
              dsimp only [project, dataBytes] at hp
              rw [hacc] at hp
              have : p ∈ dataBytes e false [e.mkEvent i0 e.state, e.mkEvent i1 s1, e.mkEvent i6 s6] := by
                simpa [dataBytes, hmk, mkEv, hacc0, hacc1, hacc6, expectedReads, expectedWrites,
                  show ¬(custodyGroups m a ≤ custodyGroupVal m a) by omega,
                  show listSize m a.out < 24 + 8 * (128 / custodyGroups m a) by omega] using hp
              exact hreads_ok3 p this
            unchanged := fun p _ _ _ => by dsimp only [project]; rw [hf_mem]; exact hadm_base.memory p
            rollback := fun _ p hst => by cases hst
            noFailedEffects := fun _ => rfl
            calls := fun c hc => by dsimp only [project] at hc; rw [hcalls] at hc; cases hc
            stack := by dsimp only [project]; rw [hstk]; exact Nat.zero_le _
            steps := by dsimp only [project]; simp [evs, stepBound]; omega
            effects := rfl }
    · -- Branch: 24 ≤ listSize m a.out
      have hge24 : 24 ≤ listSize m a.out := Nat.le_of_not_lt hlt24
      have hcond8_f : ConditionHolds .CC s8.pstate = false := by
        simp [ConditionHolds, hs8_c, hge24]
      have hs9_def : s9 = s8.advancePC := by
        rw [hs9]; dsimp only [Arm64.Program.evalInst, i8]
        simp [Arm64.execInstWithSvc, hcond8_f]
      have hs9_run : s9.status = .Running := by rw [hs9_def]; simp [Arm64.State.advancePC, hs8_run]
      have hs9_mem : s9.mem = e.state.mem := by rw [hs9_def]; simp [Arm64.State.advancePC, hs8_mem]
      have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (4 * 9) := by
        rw [hs9_def, Arm64.State.advancePC]; dsimp only; rw [hs8_pc]; exact pc_step e.base 8
      have hs9_sp : s9.sp = e.state.sp := by rw [hs9_def]; simp [Arm64.State.advancePC, hs8_sp]
      have hs9_x12 : s9.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (listSize m a.out - 24) := by
        rw [hs9_def, readReg64_advancePC, hs8_x12]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hls_lt, Nat.mod_eq_of_lt (by omega : listSize m a.out - 24 < 2 ^ 64)]
        omega
      have hs9_ne12 : ∀ j : BitVec 5, j ≠ 12#5 → j ≠ 31#5 → s9.readReg64 (.gpr j) = s7.readReg64 (.gpr j) := by
        intro j hj12 hj31; rw [hs9_def, readReg64_advancePC, hs8_ne12 j hj12 hj31]
      -- Step 9: lsr x12, x12, #3 (UBFM x12, x12, 3, 63)
      have hf9 : e.prog.fetchMem s9.mem s9.pc = some i9 := by
        rw [hs9_mem, hs9_pc, fetch_at e e.state.mem hprog hload0 9 (by omega), word_at 9 (by omega)]; exact dec9
      obtain ⟨s10, hs10⟩ : ∃ s10, s10 = e.prog.evalInst i9 s9 := ⟨_, rfl⟩
      have hs10_def : s10 = (s9.writeReg64 (.gpr 12#5) (BitVec.ofNat 64 ((listSize m a.out - 24) / 8))).advancePC := by
        rw [hs10]; dsimp only [Arm64.Program.evalInst, i9]
        simp only [Arm64.execInstWithSvc, execBitfield, Arm64.State.readReg]
        change (s9.writeReg .W64 (.gpr 12#5) (evalBitfield .W64 .UBFM (s9.readReg64 (.gpr 12#5))
            (s9.readReg64 (.gpr 12#5)) 3 63)).advancePC = _
        rw [evalBitfield_ubfm_3_63, hs9_x12]
        have hshr : BitVec.ofNat 64 (listSize m a.out - 24) >>> 3 =
            BitVec.ofNat 64 ((listSize m a.out - 24) / 8) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : listSize m a.out - 24 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : (listSize m a.out - 24) / 8 < 2 ^ 64),
            Nat.shiftRight_eq_div_pow]
        rw [hshr]; rfl
      have hs10_run : s10.status = .Running := by rw [hs10_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs9_run]
      have hs10_mem : s10.mem = e.state.mem := by rw [hs10_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs9_mem]
      have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (4 * 10) := by
        rw [hs10_def, Arm64.State.advancePC, Arm64.State.writeReg64]; dsimp only; rw [hs9_pc]; exact pc_step e.base 9
      have hs10_sp : s10.sp = e.state.sp := by rw [hs10_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs9_sp]
      have hs10_x12 : s10.readReg64 (.gpr 12#5) = BitVec.ofNat 64 ((listSize m a.out - 24) / 8) := by
        rw [hs10_def, readReg64_advancePC]; exact writeReg64_readReg64_same s9 12#5 (by decide) _
      have hs10_ne12 : ∀ j : BitVec 5, j ≠ 12#5 → j ≠ 31#5 → s10.readReg64 (.gpr j) = s9.readReg64 (.gpr j) := by
        intro j hj12 hj31; rw [hs10_def, readReg64_advancePC, readReg64_gpr_ne hj31 (by decide) hj12]
      -- Step 10: cmp x11, x12
      have hf10 : e.prog.fetchMem s10.mem s10.pc = some i10 := by
        rw [hs10_mem, hs10_pc, fetch_at e e.state.mem hprog hload0 10 (by omega), word_at 10 (by omega)]; exact dec10
      obtain ⟨s11, hs11⟩ : ∃ s11, s11 = e.prog.evalInst i10 s10 := ⟨_, rfl⟩
      have hx11_10 : s10.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (128 / custodyGroups m a) := by
        rw [hs10_ne12 11#5 (by decide) (by decide), hs9_ne12 11#5 (by decide) (by decide),
          hs7_ne12 11#5 (by decide) (by decide), hs6_x11]
      have hs11_def : s11 = (s10.setPState (AddWithCarry64 (BitVec.ofNat 64 (128 / custodyGroups m a))
          (~~~BitVec.ofNat 64 ((listSize m a.out - 24) / 8)) true).2).advancePC := by
        rw [hs11]; dsimp only [Arm64.Program.evalInst, i10]
        simp [Arm64.execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
          Arm64.State.readReg, hx11_10, hs10_x12, Arm64.State.writeReg, Arm64.State.writeReg64,
          Arm64.State.setPState, Arm64.State.advancePC]
      have hs11_run : s11.status = .Running := by rw [hs11_def]; simp [Arm64.State.advancePC, Arm64.State.setPState, hs10_run]
      have hs11_mem : s11.mem = e.state.mem := by rw [hs11_def]; simp [Arm64.State.advancePC, Arm64.State.setPState, hs10_mem]
      have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 (4 * 11) := by
        rw [hs11_def, Arm64.State.advancePC, Arm64.State.setPState]; dsimp only; rw [hs10_pc]; exact pc_step e.base 10
      have hs11_sp : s11.sp = e.state.sp := by rw [hs11_def]; simp [Arm64.State.advancePC, Arm64.State.setPState, hs10_sp]
      have hcols_lt64 : 128 / custodyGroups m a < 2 ^ 64 := by have := Nat.div_le_self 128 (custodyGroups m a); omega
      have hcap_lt64 : (listSize m a.out - 24) / 8 < 2 ^ 64 := by omega
      have hs11_hi : ConditionHolds .HI s11.pstate = decide ((listSize m a.out - 24) / 8 < 128 / custodyGroups m a) := by
        simp only [ConditionHolds]
        rw [hs11_def]
        dsimp only [Arm64.State.advancePC, Arm64.State.setPState]
        rw [cmp_cs_flag, cmp_z_flag, u64_sub_eq_zero_iff]
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcols_lt64, Nat.mod_eq_of_lt hcap_lt64]
        by_cases hlt_cap : (listSize m a.out - 24) / 8 < 128 / custodyGroups m a
        · have hle : (listSize m a.out - 24) / 8 ≤ 128 / custodyGroups m a := Nat.le_of_lt hlt_cap
          have hne : BitVec.ofNat 64 (128 / custodyGroups m a) ≠ BitVec.ofNat 64 ((listSize m a.out - 24) / 8) := by
            intro heq
            have ht := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcols_lt64, Nat.mod_eq_of_lt hcap_lt64] at ht
            omega
          simp [hlt_cap, hle, hne]
        · have hge : 128 / custodyGroups m a ≤ (listSize m a.out - 24) / 8 := Nat.le_of_not_lt hlt_cap
          rcases Nat.eq_or_lt_of_le hge with heq | hgt
          · simp [heq]
          · simp [hlt_cap, show ¬((listSize m a.out - 24) / 8 ≤ 128 / custodyGroups m a) by omega]
      have hs11_regs : ∀ j : BitVec 5, j ≠ 31#5 → s11.readReg64 (.gpr j) = s10.readReg64 (.gpr j) := by
        intro j _; rw [hs11_def, readReg64_advancePC]; rfl
      -- Step 11: b.hi +0x34 (-> word 24)
      have hf11 : e.prog.fetchMem s11.mem s11.pc = some i11 := by
        rw [hs11_mem, hs11_pc, fetch_at e e.state.mem hprog hload0 11 (by omega), word_at 11 (by omega)]; exact dec11
      obtain ⟨s12, hs12⟩ : ∃ s12, s12 = e.prog.evalInst i11 s11 := ⟨_, rfl⟩
      have hacc9 : dataAccesses i9 s9 = [] := rfl
      have hacc10 : dataAccesses i10 s10 = [] := rfl
      have hacc11 : dataAccesses i11 s11 = [] := rfl
      by_cases hsmall : listSize m a.out < 24 + 8 * (128 / custodyGroups m a)
      · -- Branch: 24 ≤ listSize < 24 + 8 * cols -> BUFFER_TOO_SMALL (14 steps)
        have hcap_lt : (listSize m a.out - 24) / 8 < 128 / custodyGroups m a := by omega
        have hcond11_t : ConditionHolds .HI s11.pstate = true := by rw [hs11_hi]; exact decide_eq_true hcap_lt
        have hs12_def : s12 = s11.setPC (e.base + BitVec.ofNat 64 (4 * 24)) := by
          rw [hs12]; dsimp only [Arm64.Program.evalInst, i11]
          simp only [Arm64.execInstWithSvc, hcond11_t, ↓reduceIte, hs11_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hs12_run : s12.status = .Running := by rw [hs12_def]; simp [Arm64.State.setPC, hs11_run]
        have hs12_mem : s12.mem = e.state.mem := by rw [hs12_def]; simp [Arm64.State.setPC, hs11_mem]
        have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 (4 * 24) := by rw [hs12_def]; rfl
        have hs12_sp : s12.sp = e.state.sp := by rw [hs12_def]; simp [Arm64.State.setPC, hs11_sp]
        have hs12_regs : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 31#5 →
            s12.readReg64 (.gpr j) = e.state.readReg64 (.gpr j) := by
          intro j hj9 hj10 hj11 hj12 hj31
          rw [hs12_def, readReg64_setPC, hs11_regs j hj31, hs10_ne12 j hj12 hj31,
            hs9_ne12 j hj12 hj31, hs7_ne12 j hj12 hj31, hs6_ne11 j hj11 hj31,
            hs5_ne11 j hj11 hj31, hs4_regs j hj31, hs2_ne10 j hj10 hj31, hs1_ne9 j hj9 hj31]
        -- Step 24: mov x0, #1
        have hf24 : e.prog.fetchMem s12.mem s12.pc = some i24 := by
          rw [hs12_mem, hs12_pc, fetch_at e e.state.mem hprog hload0 24 (by omega), word_at 24 (by omega)]; exact dec24
        obtain ⟨s13, hs13⟩ : ∃ s13, s13 = e.prog.evalInst i24 s12 := ⟨_, rfl⟩
        have hs13_def : s13 = (s12.writeReg64 (.gpr 0#5) 1#64).advancePC := by
          rw [hs13]; dsimp only [Arm64.Program.evalInst, i24]
          simp [Arm64.execInstWithSvc, execMoveWide, Arm64.State.writeReg, Arm64.State.writeReg64,
            show (0#5 == 31#5) = false from rfl]
        have hs13_run : s13.status = .Running := by rw [hs13_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs12_run]
        have hs13_mem : s13.mem = e.state.mem := by rw [hs13_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs12_mem]
        have hs13_pc : s13.pc = e.base + BitVec.ofNat 64 (4 * 25) := by
          rw [hs13_def, Arm64.State.advancePC, Arm64.State.writeReg64]; dsimp only; rw [hs12_pc]; exact pc_step e.base 24
        have hs13_sp : s13.sp = e.state.sp := by rw [hs13_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs12_sp]
        have hs13_x0 : s13.readReg64 (argReg 0) = 1#64 := by
          rw [hs13_def, readReg64_advancePC]; exact writeReg64_readReg64_same s12 0#5 (by decide) _
        have hs13_ne0 : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 31#5 →
            s13.readReg64 (.gpr j) = e.state.readReg64 (.gpr j) := by
          intro j hj0 hj9 hj10 hj11 hj12 hj31
          rw [hs13_def, readReg64_advancePC, readReg64_gpr_ne hj31 (by decide) hj0]
          exact hs12_regs j hj9 hj10 hj11 hj12 hj31
        -- Step 25: ret
        have hf25 : e.prog.fetchMem s13.mem s13.pc = some i25 := by
          rw [hs13_mem, hs13_pc, fetch_at e e.state.mem hprog hload0 25 (by omega), word_at 25 (by omega)]; exact dec25
        obtain ⟨f, hf⟩ : ∃ f, f = e.prog.evalInst i25 s13 := ⟨_, rfl⟩
        have hf_def : f = s13.setPC (ret e) := by
          rw [hf]; dsimp only [Arm64.Program.evalInst, i25]
          have hx30' : s13.readReg64 (.gpr 30#5) = ret e := by
            rw [hs13_ne0 30#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx30_0
          simp [Arm64.execInstWithSvc, hx30']
        have hf_run : f.status = .Running := by rw [hf_def]; simp [Arm64.State.setPC, hs13_run]
        have hf_mem : f.mem = e.state.mem := by rw [hf_def]; simp [Arm64.State.setPC, hs13_mem]
        have hf_pc : f.pc = ret e := by rw [hf_def]; rfl
        have hf_sp : f.sp = e.state.sp := by rw [hf_def]; simp [Arm64.State.setPC, hs13_sp]
        have hf_saved : ∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
          intro k hk1 hk2
          have hn : ∀ m ∈ [0, 9, 10, 11, 12, 31], BitVec.ofNat 5 k ≠ BitVec.ofNat 5 m := by
            intro m hm h
            have ht := congrArg BitVec.toNat h
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at ht
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          rw [hf_def]; dsimp only [Arm64.State.setPC, Arm64.State.readReg64, argReg]
          exact hs13_ne0 _ (hn 0 (by simp)) (hn 9 (by simp)) (hn 10 (by simp)) (hn 11 (by simp))
            (hn 12 (by simp)) (hn 31 (by simp))
        have hf_x18 : f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
          rw [hf_def]; dsimp only [Arm64.State.setPC, Arm64.State.readReg64, argReg]
          exact hs13_ne0 18#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        let evs : List Event :=
          [e.mkEvent i0 e.state, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3,
           e.mkEvent i4 s4, e.mkEvent i5 s5, e.mkEvent i6 s6, e.mkEvent i7 s7,
           e.mkEvent i8 s8, e.mkEvent i9 s9, e.mkEvent i10 s10, e.mkEvent i11 s11,
           e.mkEvent i24 s12, e.mkEvent i25 s13]
        have hwalk : DWalk e.prog e.mkEvent 0 e.state f evs :=
          dwalk_step_nc hrun0 hf0 (by decide) (by decide)
            (hs1 ▸ dwalk_step_nc hs1_run hf1 (by decide) (by decide)
              (hs2 ▸ dwalk_step_nc hs2_run hf2 (by decide) (by decide)
                (hs3 ▸ dwalk_step_nc hs3_run hf3 (by decide) (by decide)
                  (hs4 ▸ dwalk_step_nc hs4_run hf4 (by decide) (by decide)
                    (hs5 ▸ dwalk_step_nc hs5_run hf5 (by decide) (by decide)
                      (hs6 ▸ dwalk_step_nc hs6_run hf6 (by decide) (by decide)
                        (hs7 ▸ dwalk_step_nc hs7_run hf7 (by decide) (by decide)
                          (hs8 ▸ dwalk_step_nc hs8_run hf8 (by decide) (by decide)
                            (hs9 ▸ dwalk_step_nc hs9_run hf9 (by decide) (by decide)
                              (hs10 ▸ dwalk_step_nc hs10_run hf10 (by decide) (by decide)
                                (hs11 ▸ dwalk_step_nc hs11_run hf11 (by decide) (by decide)
                                  (hs12 ▸ dwalk_step_nc hs12_run hf24 (by decide) (by decide)
                                    (hs13 ▸ hf ▸ .last hs13_run hf25 (by decide) (by rw [← hf]; exact hf_run))))))))))))))
        have hacc24 : dataAccesses i24 s12 = [] := rfl
        have hacc25 : dataAccesses i25 s13 = [] := rfl
        have hacc : evs.flatMap Event.accesses = expectedReads a (custodyGroups m a) (custodyGroupVal m a) ++
            expectedWrites a (custodyGroups m a) (custodyGroupVal m a) (listSize m a.out) := by
          simp [evs, hmk, mkEv, hacc0, hacc1, hacc2, hacc3, hacc4, hacc5, hacc6, hacc7, hacc8,
            hacc9, hacc10, hacc11, hacc24, hacc25, expectedReads, expectedWrites,
            show ¬(custodyGroups m a ≤ custodyGroupVal m a) by omega, hsmall]
        have hcalls : calls e evs = [] := by
          apply calls_eq_nil_of_all; intro ev hev
          simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [hmk, mkEv, i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i24, i25]
        have hstk : stackUse e evs = 0 := by
          apply stackUse_eq_zero_of_sp; intro ev hev
          simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [hmk, mkEv, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp, hs7_sp, hs8_sp,
              hs9_sp, hs10_sp, hs11_sp, hs12_sp, hs13_sp]
        have hstatus : (project e f evs).status = Status.BUFFER_TOO_SMALL := by
          dsimp only [project]; rw [hf_def]; exact congrArg BitVec.toNat hs13_x0
        refine ⟨f, evs, hwalk, hacc, hcalls, hstk, ?_, ?_, hf_pc, hf_sp, hf_saved, hf_x18⟩
        · simp [evs, expectedSteps, show ¬(custodyGroups m a ≤ custodyGroupVal m a) by omega, hlt24, hsmall]
        · refine
            { result := (result_tooSmall hlt hsmall).mpr hstatus
              writes := fun p hp => by
                dsimp only [project, dataBytes] at hp; rw [hacc] at hp
                simp [expectedReads, expectedWrites, show ¬(custodyGroups m a ≤ custodyGroupVal m a) by omega, hsmall] at hp
              reads := fun p hp => by
                dsimp only [project, dataBytes] at hp; rw [hacc] at hp
                have : p ∈ dataBytes e false [e.mkEvent i0 e.state, e.mkEvent i1 s1, e.mkEvent i6 s6] := by
                  simpa [dataBytes, hmk, mkEv, hacc0, hacc1, hacc6, expectedReads, expectedWrites,
                    show ¬(custodyGroups m a ≤ custodyGroupVal m a) by omega, hsmall] using hp
                exact hreads_ok3 p this
              unchanged := fun p _ _ _ => by dsimp only [project]; rw [hf_mem]; exact hadm_base.memory p
              rollback := fun _ p hst => by cases hst
              noFailedEffects := fun _ => rfl
              calls := fun c hc => by dsimp only [project] at hc; rw [hcalls] at hc; cases hc
              stack := by dsimp only [project]; rw [hstk]; exact Nat.zero_le _
              steps := by dsimp only [project]; simp [evs, stepBound]; omega
              effects := rfl }
      · -- Branch: 24 + 8 * cols ≤ listSize m a.out -> OK
        have hlarge : 24 + 8 * (128 / custodyGroups m a) ≤ listSize m a.out := Nat.le_of_not_lt hsmall
        have hcap_ge : ¬((listSize m a.out - 24) / 8 < 128 / custodyGroups m a) := by omega
        have hcond11_f : ConditionHolds .HI s11.pstate = false := by
          rw [hs11_hi]; exact decide_eq_false hcap_ge
        have hs12_def : s12 = s11.advancePC := by
          rw [hs12]; dsimp only [Arm64.Program.evalInst, i11]
          simp [Arm64.execInstWithSvc, hcond11_f]
        have hs12_run : s12.status = .Running := by rw [hs12_def]; simp [Arm64.State.advancePC, hs11_run]
        have hs12_mem : s12.mem = e.state.mem := by rw [hs12_def]; simp [Arm64.State.advancePC, hs11_mem]
        have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 (4 * 12) := by
          rw [hs12_def, Arm64.State.advancePC]; dsimp only; rw [hs11_pc]; exact pc_step e.base 11
        have hs12_sp : s12.sp = e.state.sp := by rw [hs12_def]; simp [Arm64.State.advancePC, hs11_sp]
        have hs12_regs : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 31#5 →
            s12.readReg64 (.gpr j) = e.state.readReg64 (.gpr j) := by
          intro j hj9 hj10 hj11 hj12 hj31
          rw [hs12_def, readReg64_advancePC, hs11_regs j hj31, hs10_ne12 j hj12 hj31,
            hs9_ne12 j hj12 hj31, hs7_ne12 j hj12 hj31, hs6_ne11 j hj11 hj31,
            hs5_ne11 j hj11 hj31, hs4_regs j hj31, hs2_ne10 j hj10 hj31, hs1_ne9 j hj9 hj31]
        have hx2_12 : s12.readReg64 (.gpr 2#5) = addr a.out := by
          rw [hs12_regs 2#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx2_0]
        have hx9_12 : s12.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (custodyGroups m a) := by
          rw [hs12_def, readReg64_advancePC, hs11_regs 9#5 (by decide), hs10_ne12 9#5 (by decide) (by decide),
            hs9_ne12 9#5 (by decide) (by decide), hs7_ne12 9#5 (by decide) (by decide),
            hs6_ne11 9#5 (by decide) (by decide), hx9_5]
        have hx10_12 : s12.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (custodyGroupVal m a) := by
          rw [hs12_def, readReg64_advancePC, hs11_regs 10#5 (by decide), hs10_ne12 10#5 (by decide) (by decide),
            hs9_ne12 10#5 (by decide) (by decide), hs7_ne12 10#5 (by decide) (by decide),
            hs6_ne11 10#5 (by decide) (by decide), hs5_ne11 10#5 (by decide) (by decide),
            hs4_regs 10#5 (by decide), hs2_x10]
        have hx11_12 : s12.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (128 / custodyGroups m a) := by
          rw [hs12_def, readReg64_advancePC, hs11_regs 11#5 (by decide), hx11_10]
        -- Step 12: mov x12, #0x18
        have hf12 : e.prog.fetchMem s12.mem s12.pc = some i12 := by
          rw [hs12_mem, hs12_pc, fetch_at e e.state.mem hprog hload0 12 (by omega), word_at 12 (by omega)]; exact dec12
        obtain ⟨s13, hs13⟩ : ∃ s13, s13 = e.prog.evalInst i12 s12 := ⟨_, rfl⟩
        have hs13_def : s13 = (s12.writeReg64 (.gpr 12#5) 24#64).advancePC := by
          rw [hs13]; dsimp only [Arm64.Program.evalInst, i12]
          simp [Arm64.execInstWithSvc, execMoveWide, Arm64.State.writeReg, Arm64.State.writeReg64,
            show (12#5 == 31#5) = false from rfl]
        have hs13_run : s13.status = .Running := by rw [hs13_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs12_run]
        have hs13_mem : s13.mem = e.state.mem := by rw [hs13_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs12_mem]
        have hs13_pc : s13.pc = e.base + BitVec.ofNat 64 (4 * 13) := by
          rw [hs13_def, Arm64.State.advancePC, Arm64.State.writeReg64]; dsimp only; rw [hs12_pc]; exact pc_step e.base 12
        have hs13_sp : s13.sp = e.state.sp := by rw [hs13_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs12_sp]
        have hs13_x12 : s13.readReg64 (.gpr 12#5) = 24#64 := by
          rw [hs13_def, readReg64_advancePC]; exact writeReg64_readReg64_same s12 12#5 (by decide) _
        have hs13_ne12 : ∀ j : BitVec 5, j ≠ 12#5 → j ≠ 31#5 → s13.readReg64 (.gpr j) = s12.readReg64 (.gpr j) := by
          intro j hj12 hj31; rw [hs13_def, readReg64_advancePC, readReg64_gpr_ne hj31 (by decide) hj12]
        -- Step 13: stp x12, x11, [x2, #8]
        have hfit8 : Fits (a.out + 8) 8 := by unfold Fits at hout_fit ⊢; omega
        have hfit16 : Fits (a.out + 16) 8 := by unfold Fits at hout_fit ⊢; omega
        have hwithin_off8 : ∀ p, Within (a.out + 8) 8 p → spec.writable m a p := by
          intro p hp; dsimp only [spec, ComputeColumnsForCustodyGroup.spec, writable]; unfold Within at hp ⊢; omega
        have hwithin_off16 : ∀ p, Within (a.out + 16) 8 p → spec.writable m a p := by
          intro p hp; dsimp only [spec, ComputeColumnsForCustodyGroup.spec, writable]; unfold Within at hp ⊢; omega
        have hadd8 : s13.readReg64 (.gpr 2#5) + 8#64 = addr (a.out + 8) := by
          rw [hs13_ne12 2#5 (by decide) (by decide), hx2_12, addr_add_nat a.out 8 (by unfold Fits at hout_fit; omega)]
        have hadd16' : addr (a.out + 8) + 8#64 = addr (a.out + 16) := by
          unfold addr; rw [← BitVec.ofNat_add]
        have hadd16 : s13.readReg64 (.gpr 2#5) + 8#64 + 8#64 = addr (a.out + 16) := by
          rw [hadd8, hadd16']
        have hcw8 : s13.mem.canWrite (s13.readReg64 (.gpr 2#5) + 8#64) 8 = true := by
          rw [hadd8, hs13_mem]; exact canWrite8_of_within e.state.mem _ (fun p hp => hadm_base.writePerm p (hwithin_off8 p hp)) hfit8
        have hcw16 : s13.mem.canWrite (s13.readReg64 (.gpr 2#5) + 8#64 + 8#64) 8 = true := by
          rw [hadd16, hs13_mem]; exact canWrite8_of_within e.state.mem _ (fun p hp => hadm_base.writePerm p (hwithin_off16 p hp)) hfit16
        have hf13 : e.prog.fetchMem s13.mem s13.pc = some i13 := by
          rw [hs13_mem, hs13_pc, fetch_at e e.state.mem hprog hload0 13 (by omega), word_at 13 (by omega)]; exact dec13
        obtain ⟨s14, hs14⟩ : ∃ s14, s14 = e.prog.evalInst i13 s13 := ⟨_, rfl⟩
        have hs14_def : s14 = (s13.setMem ((s13.mem.write64 (addr (a.out + 8)) 24#64).write64
            (addr (a.out + 16)) (BitVec.ofNat 64 (128 / custodyGroups m a)))).advancePC := by
          rw [hs14]; dsimp only [i13]
          rw [evalInst_stp_offset e.prog 12#5 11#5 2#5 8#64 s13 hcw8 hcw16,
            hadd8, hadd16', hs13_x12, hs13_ne12 11#5 (by decide) (by decide), hx11_12]
        have hs14_run : s14.status = .Running := by rw [hs14_def]; simp [Arm64.State.advancePC, Arm64.State.setMem, hs13_run]
        have hs14_mem : s14.mem = (e.state.mem.write64 (addr (a.out + 8)) 24#64).write64
            (addr (a.out + 16)) (BitVec.ofNat 64 (128 / custodyGroups m a)) := by
          rw [hs14_def]; simp [Arm64.State.advancePC, Arm64.State.setMem, hs13_mem]
        have hs14_pc : s14.pc = e.base + BitVec.ofNat 64 (4 * 14) := by
          rw [hs14_def, Arm64.State.advancePC, Arm64.State.setMem]; dsimp only; rw [hs13_pc]; exact pc_step e.base 13
        have hs14_sp : s14.sp = e.state.sp := by rw [hs14_def]; simp [Arm64.State.advancePC, Arm64.State.setMem, hs13_sp]
        have hs14_load : e.prog.CodeLoaded s14.mem := by
          rw [hs14_mem]
          have hcl1 := codeLoaded_write64_outside hload0 (congrArg Arm64.Program.base hprog)
            (by simpa [hprog] using (ofWords_code_length e.base words0.toList).trans (by decide))
            (a.out + 8) 24#64 hfit8
            (fun p hp => by have := hadm_base.dataApart p (hwithin_off8 p hp); unfold image at this; rw [htb] at this; exact this)
          exact codeLoaded_write64_outside hcl1 (congrArg Arm64.Program.base hprog)
            (by simpa [hprog] using (ofWords_code_length e.base words0.toList).trans (by decide))
            (a.out + 16) _ hfit16
            (fun p hp => by have := hadm_base.dataApart p (hwithin_off16 p hp); unfold image at this; rw [htb] at this; exact this)
        have hs14_perm : ∀ p, spec.writable m a p → s14.mem.canRead p 1 = true ∧ s14.mem.canWrite p 1 = true := by
          intro p hp
          rw [hs14_mem]
          have ⟨hr, hw⟩ := hadm_base.writePerm p hp
          exact ⟨(canWrite_perm_write64 _ _ _ p).1 ((canWrite_perm_write64 _ _ _ p).1 hr),
                 (canWrite_perm_write64 _ _ _ p).2 ((canWrite_perm_write64 _ _ _ p).2 hw)⟩
        have hs14_regs : ∀ j : BitVec 5, j ≠ 31#5 → s14.readReg64 (.gpr j) = s13.readReg64 (.gpr j) := by
          intro j _; rw [hs14_def, readReg64_advancePC, readReg64_setMem]
        -- Step 14: add x12, x2, #0x18
        have hf14 : e.prog.fetchMem s14.mem s14.pc = some i14 := by
          rw [hs14_pc, fetch_at e s14.mem hprog hs14_load 14 (by omega), word_at 14 (by omega)]; exact dec14
        obtain ⟨s15, hs15⟩ : ∃ s15, s15 = e.prog.evalInst i14 s14 := ⟨_, rfl⟩
        have hs15_def : s15 = (s14.writeReg64 (.gpr 12#5) (addr (a.out + 24))).advancePC := by
          rw [hs15]; dsimp only [Arm64.Program.evalInst, i14]
          have hadd24 : addr a.out + 0x18#64 = addr (a.out + 24) := by
            unfold addr; rw [← BitVec.ofNat_add]
          simp [Arm64.execInstWithSvc, execAddSubImm, evalAddSub, Arm64.State.readReg,
            addWithCarry64_false_res, hs14_regs 2#5 (by decide), hs13_ne12 2#5 (by decide) (by decide),
            hx2_12, hadd24, Arm64.State.writeReg, Arm64.State.writeReg64,
            show (12#5 == 31#5) = false from rfl]
        have hs15_run : s15.status = .Running := by rw [hs15_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs14_run]
        have hs15_mem : s15.mem = s14.mem := by rw [hs15_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64]
        have hs15_pc : s15.pc = e.base + BitVec.ofNat 64 (4 * 15) := by
          rw [hs15_def, Arm64.State.advancePC, Arm64.State.writeReg64]; dsimp only; rw [hs14_pc]; exact pc_step e.base 14
        have hs15_sp : s15.sp = e.state.sp := by rw [hs15_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs14_sp]
        have hs15_x12 : s15.readReg64 (.gpr 12#5) = addr (a.out + 24) := by
          rw [hs15_def, readReg64_advancePC]; exact writeReg64_readReg64_same s14 12#5 (by decide) _
        have hs15_ne12 : ∀ j : BitVec 5, j ≠ 12#5 → j ≠ 31#5 → s15.readReg64 (.gpr j) = s14.readReg64 (.gpr j) := by
          intro j hj12 hj31; rw [hs15_def, readReg64_advancePC, readReg64_gpr_ne hj31 (by decide) hj12]
        -- Step 15: cbz x11, +0x14 (-> word 20)
        have hf15 : e.prog.fetchMem s15.mem s15.pc = some i15 := by
          rw [hs15_mem, hs15_pc, fetch_at e s14.mem hprog hs14_load 15 (by omega), word_at 15 (by omega)]; exact dec15
        obtain ⟨s16, hs16⟩ : ∃ s16, s16 = e.prog.evalInst i15 s15 := ⟨_, rfl⟩
        have hs15_x11 : s15.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (128 / custodyGroups m a) := by
          rw [hs15_ne12 11#5 (by decide) (by decide), hs14_regs 11#5 (by decide),
            hs13_ne12 11#5 (by decide) (by decide), hx11_12]
        have hacc12 : dataAccesses i12 s12 = [] := rfl
        have hacc13 : dataAccesses i13 s13 = [⟨true, addr (a.out + 8), 8⟩, ⟨true, addr (a.out + 16), 8⟩] := by
          simp [dataAccesses, i13, Arm64.evalAddrMode, hs13_ne12 2#5 (by decide) (by decide), hx2_12,
            addr_add_nat a.out 8 (by unfold Fits at hout_fit; omega),
            addr_add_nat (a.out + 8) 8 (by unfold Fits at hout_fit; omega)]
        have hacc14 : dataAccesses i14 s14 = [] := rfl
        have hacc15 : dataAccesses i15 s15 = [] := rfl
        let pre : List Event :=
          [e.mkEvent i0 e.state, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3,
           e.mkEvent i4 s4, e.mkEvent i5 s5, e.mkEvent i6 s6, e.mkEvent i7 s7,
           e.mkEvent i8 s8, e.mkEvent i9 s9, e.mkEvent i10 s10, e.mkEvent i11 s11,
           e.mkEvent i12 s12, e.mkEvent i13 s13, e.mkEvent i14 s14, e.mkEvent i15 s15]
        have hexit20 : ∃ (f : Arm64.State) (tail : List Event),
            DWalk e.prog e.mkEvent 0 s16 f tail ∧
            tail.length = 2 + 4 * (128 / custodyGroups m a) ∧
            tail.flatMap Event.accesses = expectedLoopAccesses a (custodyGroups m a) 0 (128 / custodyGroups m a) ∧
            calls e tail = [] ∧
            stackUse e tail = 0 ∧
            f.status = .Running ∧
            f.pc = ret e ∧
            f.sp = e.state.sp ∧
            (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
            f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
            f.readReg64 (argReg 0) = 0#64 ∧
            (∀ p, ¬Within (a.out + 24) (8 * (128 / custodyGroups m a)) p → f.mem.read8 p = s14.mem.read8 p) ∧
            (∀ j : Fin (128 / custodyGroups m a), readLE (fun p => f.mem.read8 p) (a.out + 24 + 8 * j.val) 8 =
              custodyGroups m a * j.val + custodyGroupVal m a) := by
          by_cases hcols0 : 128 / custodyGroups m a = 0
          · have hz : (s15.readReg64 (.gpr 11#5) == 0#64) = true := by rw [hs15_x11, hcols0]; rfl
            have hs16_def : s16 = s15.setPC (e.base + BitVec.ofNat 64 (4 * 20)) := by
              rw [hs16]; dsimp only [Arm64.Program.evalInst, i15]
              simp only [Arm64.execInstWithSvc, Arm64.State.readReg]
              have : (s15.readReg64 (.gpr 11#5) == 0#64) = true := hz
              change (if (s15.readReg64 (.gpr 11#5) == 0#64) = true then s15.setPC (s15.pc + 0x14#64) else s15.advancePC) = _
              rw [this]; simp only [↓reduceIte, hs15_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
            have hs16_run : s16.status = .Running := by rw [hs16_def]; simp [Arm64.State.setPC, hs15_run]
            have hs16_mem : s16.mem = s14.mem := by rw [hs16_def]; simp [Arm64.State.setPC, hs15_mem]
            have hs16_pc : s16.pc = e.base + BitVec.ofNat 64 (4 * 20) := by rw [hs16_def]; rfl
            have hs16_sp : s16.sp = e.state.sp := by rw [hs16_def]; simp [Arm64.State.setPC, hs15_sp]
            -- Step 20: mov x0, #0
            have hf20 : e.prog.fetchMem s16.mem s16.pc = some i20 := by
              rw [hs16_mem, hs16_pc, fetch_at e s14.mem hprog hs14_load 20 (by omega), word_at 20 (by omega)]; exact dec20
            obtain ⟨s17, hs17⟩ : ∃ s17, s17 = e.prog.evalInst i20 s16 := ⟨_, rfl⟩
            have hs17_def : s17 = (s16.writeReg64 (.gpr 0#5) 0#64).advancePC := by
              rw [hs17]; dsimp only [Arm64.Program.evalInst, i20]
              simp [Arm64.execInstWithSvc, execMoveWide, Arm64.State.writeReg, Arm64.State.writeReg64,
                show (0#5 == 31#5) = false from rfl]
            have hs17_run : s17.status = .Running := by rw [hs17_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs16_run]
            have hs17_mem : s17.mem = s14.mem := by rw [hs17_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs16_mem]
            have hs17_pc : s17.pc = e.base + BitVec.ofNat 64 (4 * 21) := by
              rw [hs17_def, Arm64.State.advancePC, Arm64.State.writeReg64]; dsimp only; rw [hs16_pc]; exact pc_step e.base 20
            have hs17_sp : s17.sp = e.state.sp := by rw [hs17_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs16_sp]
            have hs17_x0 : s17.readReg64 (argReg 0) = 0#64 := by
              rw [hs17_def, readReg64_advancePC]; exact writeReg64_readReg64_same s16 0#5 (by decide) _
            have hs17_ne0 : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 31#5 →
                s17.readReg64 (.gpr j) = e.state.readReg64 (.gpr j) := by
              intro j hj0 hj9 hj10 hj11 hj12 hj31
              rw [hs17_def, readReg64_advancePC, readReg64_gpr_ne hj31 (by decide) hj0,
                hs16_def, readReg64_setPC, hs15_ne12 j hj12 hj31, hs14_regs j hj31,
                hs13_ne12 j hj12 hj31, hs12_regs j hj9 hj10 hj11 hj12 hj31]
            -- Step 21: ret
            have hf21 : e.prog.fetchMem s17.mem s17.pc = some i21 := by
              rw [hs17_mem, hs17_pc, fetch_at e s14.mem hprog hs14_load 21 (by omega), word_at 21 (by omega)]; exact dec21
            obtain ⟨f, hf⟩ : ∃ f, f = e.prog.evalInst i21 s17 := ⟨_, rfl⟩
            have hf_def : f = s17.setPC (ret e) := by
              rw [hf]; dsimp only [Arm64.Program.evalInst, i21]
              have hx30' : s17.readReg64 (.gpr 30#5) = ret e := by
                rw [hs17_ne0 30#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx30_0
              simp [Arm64.execInstWithSvc, hx30']
            have hf_run : f.status = .Running := by rw [hf_def]; simp [Arm64.State.setPC, hs17_run]
            have hf_mem : f.mem = s14.mem := by rw [hf_def]; simp [Arm64.State.setPC, hs17_mem]
            have hf_pc : f.pc = ret e := by rw [hf_def]; rfl
            have hf_sp : f.sp = e.state.sp := by rw [hf_def]; simp [Arm64.State.setPC, hs17_sp]
            have hf_x0 : f.readReg64 (argReg 0) = 0#64 := by rw [hf_def]; exact hs17_x0
            have hf_saved : ∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
              intro k hk1 hk2
              have hn : ∀ m ∈ [0, 9, 10, 11, 12, 31], BitVec.ofNat 5 k ≠ BitVec.ofNat 5 m := by
                intro m hm h
                have ht := congrArg BitVec.toNat h
                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at ht
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
              rw [hf_def]; dsimp only [Arm64.State.setPC, Arm64.State.readReg64, argReg]
              exact hs17_ne0 _ (hn 0 (by simp)) (hn 9 (by simp)) (hn 10 (by simp)) (hn 11 (by simp))
                (hn 12 (by simp)) (hn 31 (by simp))
            have hf_x18 : f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
              rw [hf_def]; dsimp only [Arm64.State.setPC, Arm64.State.readReg64, argReg]
              exact hs17_ne0 18#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            let tail : List Event := [e.mkEvent i20 s16, e.mkEvent i21 s17]
            have hwalk : DWalk e.prog e.mkEvent 0 s16 f tail :=
              dwalk_step_nc hs16_run hf20 (by decide) (by decide)
                (hs17 ▸ hf ▸ .last hs17_run hf21 (by decide) (by rw [← hf]; exact hf_run))
            refine ⟨f, tail, hwalk, ?_, ?_, ?_, ?_, hf_run, hf_pc, hf_sp, hf_saved, hf_x18, hf_x0,
              fun _ _ => by rw [hf_mem], fun j => by exfalso; have := j.isLt; omega⟩
            · simp [tail, hcols0]
            · have hacc20 : dataAccesses i20 s16 = [] := rfl
              have hacc21 : dataAccesses i21 s17 = [] := rfl
              simp [tail, hmk, mkEv, hacc20, hacc21, hcols0, expectedLoopAccesses]
            · apply calls_eq_nil_of_all; intro ev hev
              simp only [tail, List.mem_cons, List.not_mem_nil, or_false] at hev
              rcases hev with rfl | rfl <;> simp [hmk, mkEv, i20, i21]
            · apply stackUse_eq_zero_of_sp; intro ev hev
              simp only [tail, List.mem_cons, List.not_mem_nil, or_false] at hev
              rcases hev with rfl | rfl <;> simp [hmk, mkEv, hs16_sp, hs17_sp]
          · have hcols_pos : 0 < 128 / custodyGroups m a := Nat.pos_of_ne_zero hcols0
            have hnz : (s15.readReg64 (.gpr 11#5) == 0#64) = false := by
              rw [hs15_x11, beq_eq_false_iff_ne]
              intro h0
              have ht := congrArg BitVec.toNat h0
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcols_lt64,
                show (0#64 : BitVec 64).toNat = 0 from rfl] at ht
              omega
            have hs16_def : s16 = s15.advancePC := by
              rw [hs16]; dsimp only [Arm64.Program.evalInst, i15]
              simp only [Arm64.execInstWithSvc, Arm64.State.readReg]
              have : (s15.readReg64 (.gpr 11#5) == 0#64) = false := hnz
              change (if (s15.readReg64 (.gpr 11#5) == 0#64) = true then s15.setPC (s15.pc + 0x14#64) else s15.advancePC) = _
              rw [this]; rfl
            have hs16_run : s16.status = .Running := by rw [hs16_def]; simp [Arm64.State.advancePC, hs15_run]
            have hs16_mem : s16.mem = s14.mem := by rw [hs16_def]; simp [Arm64.State.advancePC, hs15_mem]
            have hs16_pc : s16.pc = e.base + BitVec.ofNat 64 (4 * 16) := by
              rw [hs16_def, Arm64.State.advancePC]; dsimp only; rw [hs15_pc]; exact pc_step e.base 15
            have hs16_sp : s16.sp = e.state.sp := by rw [hs16_def]; simp [Arm64.State.advancePC, hs15_sp]
            have hs16_ne : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 31#5 →
                s16.readReg64 (.gpr j) = e.state.readReg64 (.gpr j) := by
              intro j hj9 hj10 hj11 hj12 hj31
              rw [hs16_def, readReg64_advancePC, hs15_ne12 j hj12 hj31, hs14_regs j hj31,
                hs13_ne12 j hj12 hj31, hs12_regs j hj9 hj10 hj11 hj12 hj31]
            have hx9_16 : s16.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (custodyGroups m a) := by
              rw [hs16_def, readReg64_advancePC, hs15_ne12 9#5 (by decide) (by decide),
                hs14_regs 9#5 (by decide), hs13_ne12 9#5 (by decide) (by decide), hx9_12]
            have hx10_16 : s16.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (custodyGroups m a * 0 + custodyGroupVal m a) := by
              rw [hs16_def, readReg64_advancePC, hs15_ne12 10#5 (by decide) (by decide),
                hs14_regs 10#5 (by decide), hs13_ne12 10#5 (by decide) (by decide), hx10_12,
                Nat.mul_zero, Nat.zero_add]
            have hx11_16 : s16.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (128 / custodyGroups m a) := by
              rw [hs16_def, readReg64_advancePC, hs15_x11]
            have hx12_16 : s16.readReg64 (.gpr 12#5) = addr (a.out + 24 + 8 * 0) := by
              rw [hs16_def, readReg64_advancePC, hs15_x12, Nat.mul_zero, Nat.add_zero]
            have hs16_saved : ∀ k, 19 ≤ k → k ≤ 29 → s16.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
              intro k hk1 hk2
              have hn : ∀ m ∈ [9, 10, 11, 12, 31], BitVec.ofNat 5 k ≠ BitVec.ofNat 5 m := by
                intro m hm h
                have ht := congrArg BitVec.toNat h
                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at ht
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                rcases hm with rfl | rfl | rfl | rfl | rfl <;> omega
              dsimp only [argReg]
              exact hs16_ne _ (hn 9 (by simp)) (hn 10 (by simp)) (hn 11 (by simp)) (hn 12 (by simp)) (hn 31 (by simp))
            have hs16_x18 : s16.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) :=
              hs16_ne 18#5 (by decide) (by decide) (by decide) (by decide) (by decide)
            have hs16_x30 : s16.readReg64 (argReg 30) = ret e :=
              hs16_ne 30#5 (by decide) (by decide) (by decide) (by decide) (by decide)
            obtain ⟨f, tail, hwalk_t, hlen_t, hacc_t, hcalls_t, hstk_t, hf_run, hf_pc, hf_sp,
              hf_saved, hf_x18, hf_x0, hf_out, hf_vals⟩ :=
              run_loop e m a ⟨hprog, htb, hmk, heo⟩ hlt hlarge hout_fit hadm_base.dataApart
                hadm_base.writePerm (128 / custodyGroups m a) 0 s16 hcols_pos (Nat.zero_add _)
                hs16_run (hs16_mem ▸ hs14_load) hs16_pc hs16_sp hx9_16 hx10_16 hx11_16 hx12_16
                (fun p hp => by rw [hs16_mem]; exact hs14_perm p hp) hs16_saved hs16_x18 hs16_x30
            refine ⟨f, tail, hwalk_t, by omega, hacc_t, hcalls_t, hstk_t, hf_run, hf_pc, hf_sp,
              hf_saved, hf_x18, hf_x0, ?_, ?_⟩
            · intro p hp; rw [hf_out p (by simpa using hp), hs16_mem]
            · intro j; simpa using hf_vals j
        obtain ⟨f, tail, hwalk_tail, hlen_tail, hacc_tail, hcalls_tail, hstk_tail, hf_run, hf_pc, hf_sp,
          hf_saved, hf_x18, hf_x0, hf_out, hf_vals⟩ := hexit20
        have hwalk : DWalk e.prog e.mkEvent 0 e.state f (pre ++ tail) :=
          dwalk_step_nc hrun0 hf0 (by decide) (by decide)
            (hs1 ▸ dwalk_step_nc hs1_run hf1 (by decide) (by decide)
              (hs2 ▸ dwalk_step_nc hs2_run hf2 (by decide) (by decide)
                (hs3 ▸ dwalk_step_nc hs3_run hf3 (by decide) (by decide)
                  (hs4 ▸ dwalk_step_nc hs4_run hf4 (by decide) (by decide)
                    (hs5 ▸ dwalk_step_nc hs5_run hf5 (by decide) (by decide)
                      (hs6 ▸ dwalk_step_nc hs6_run hf6 (by decide) (by decide)
                        (hs7 ▸ dwalk_step_nc hs7_run hf7 (by decide) (by decide)
                          (hs8 ▸ dwalk_step_nc hs8_run hf8 (by decide) (by decide)
                            (hs9 ▸ dwalk_step_nc hs9_run hf9 (by decide) (by decide)
                              (hs10 ▸ dwalk_step_nc hs10_run hf10 (by decide) (by decide)
                                (hs11 ▸ dwalk_step_nc hs11_run hf11 (by decide) (by decide)
                                  (hs12 ▸ dwalk_step_nc hs12_run hf12 (by decide) (by decide)
                                    (hs13 ▸ dwalk_step_nc hs13_run hf13 (by decide) (by decide)
                                      (hs14 ▸ dwalk_step_nc hs14_run hf14 (by decide) (by decide)
                                        (hs15 ▸ dwalk_step_nc hs15_run hf15 (by decide) (by decide)
                                          (hs16 ▸ hwalk_tail))))))))))))))))
        have hacc : (pre ++ tail).flatMap Event.accesses =
            expectedReads a (custodyGroups m a) (custodyGroupVal m a) ++
            expectedWrites a (custodyGroups m a) (custodyGroupVal m a) (listSize m a.out) := by
          rw [List.flatMap_append, hacc_tail]
          simp [pre, hmk, mkEv, hacc0, hacc1, hacc2, hacc3, hacc4, hacc5, hacc6, hacc7, hacc8,
            hacc9, hacc10, hacc11, hacc12, hacc13, hacc14, hacc15, expectedReads, expectedWrites,
            show ¬(custodyGroups m a ≤ custodyGroupVal m a) by omega, hsmall]
        have hcalls : calls e (pre ++ tail) = [] := by
          rw [calls_append, hcalls_tail]
          have hcp : calls e pre = [] := by
            apply calls_eq_nil_of_all; intro ev hev
            simp only [pre, List.mem_cons, List.not_mem_nil, or_false] at hev
            rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp [hmk, mkEv, i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15]
          rw [hcp, List.nil_append]
        have hstk : stackUse e (pre ++ tail) = 0 := by
          rw [stackUse_append e pre tail (by
            apply stackUse_eq_zero_of_sp; intro ev hev
            simp only [pre, List.mem_cons, List.not_mem_nil, or_false] at hev
            rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp [hmk, mkEv, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp, hs7_sp, hs8_sp,
                hs9_sp, hs10_sp, hs11_sp, hs12_sp, hs13_sp, hs14_sp, hs15_sp]), hstk_tail]
        have hguar : spec.Guarantees .arm64 stepBound (stack e) m a (project e f (pre ++ tail)) :=
          eval_ok_guarantee e m a hadm_base hout_fit hfit_out8 hfit8 hfit16 hwithin_off8 hwithin_off16
            hlt (by omega) hcols_lt64 hmk s1 s6 s14 f pre tail hacc0 hacc1 hacc6 hreads_ok3 hs14_mem
            hf_x0 hf_out hf_vals hacc hcalls hstk hlen_tail rfl
        refine ⟨f, pre ++ tail, hwalk, hacc, hcalls, hstk, ?_, hguar, hf_pc, hf_sp, hf_saved, hf_x18⟩
        · simp [pre, hlen_tail, expectedSteps, show ¬(custodyGroups m a ≤ custodyGroupVal m a) by omega, hlt24, hsmall]
          omega
  · -- Branch: custodyGroups ≤ custodyGroupVal -> INVALID_CUSTODY_GROUP (6 steps)
    have hge : custodyGroups m a ≤ custodyGroupVal m a := Nat.le_of_not_lt hlt
    have hcond3_t : ConditionHolds .CS s3.pstate = true := by simp [ConditionHolds, hs3_c, hge]
    have hs4_def : s4 = s3.setPC (e.base + BitVec.ofNat 64 (4 * 22)) := by
      rw [hs4]; dsimp only [Arm64.Program.evalInst, i3]
      simp only [Arm64.execInstWithSvc, hcond3_t, ↓reduceIte, hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs4_run : s4.status = .Running := by rw [hs4_def]; simp [Arm64.State.setPC, hs3_run]
    have hs4_mem : s4.mem = e.state.mem := by rw [hs4_def]; simp [Arm64.State.setPC, hs3_mem]
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 22) := by rw [hs4_def]; rfl
    have hs4_sp : s4.sp = e.state.sp := by rw [hs4_def]; simp [Arm64.State.setPC, hs3_sp]
    have hs4_regs : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → j ≠ 31#5 →
        s4.readReg64 (.gpr j) = e.state.readReg64 (.gpr j) := by
      intro j hj9 hj10 hj31
      rw [hs4_def, readReg64_setPC, hs3_regs j hj31, hs2_ne10 j hj10 hj31, hs1_ne9 j hj9 hj31]
    -- Step 22: mov x0, #0x2a
    have hf22 : e.prog.fetchMem s4.mem s4.pc = some i22 := by
      rw [hs4_mem, hs4_pc, fetch_at e e.state.mem hprog hload0 22 (by omega), word_at 22 (by omega)]; exact dec22
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst i22 s4 := ⟨_, rfl⟩
    have hs5_def : s5 = (s4.writeReg64 (.gpr 0#5) 0x2a#64).advancePC := by
      rw [hs5]; dsimp only [Arm64.Program.evalInst, i22]
      simp [Arm64.execInstWithSvc, execMoveWide, Arm64.State.writeReg, Arm64.State.writeReg64,
        show (0#5 == 31#5) = false from rfl]
    have hs5_run : s5.status = .Running := by rw [hs5_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs4_run]
    have hs5_mem : s5.mem = e.state.mem := by rw [hs5_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs4_mem]
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 23) := by
      rw [hs5_def, Arm64.State.advancePC, Arm64.State.writeReg64]; dsimp only; rw [hs4_pc]; exact pc_step e.base 22
    have hs5_sp : s5.sp = e.state.sp := by rw [hs5_def]; simp [Arm64.State.advancePC, Arm64.State.writeReg64, hs4_sp]
    have hs5_x0 : s5.readReg64 (argReg 0) = 0x2a#64 := by
      rw [hs5_def, readReg64_advancePC]; exact writeReg64_readReg64_same s4 0#5 (by decide) _
    have hs5_ne0 : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 9#5 → j ≠ 10#5 → j ≠ 31#5 →
        s5.readReg64 (.gpr j) = e.state.readReg64 (.gpr j) := by
      intro j hj0 hj9 hj10 hj31
      rw [hs5_def, readReg64_advancePC, readReg64_gpr_ne hj31 (by decide) hj0]
      exact hs4_regs j hj9 hj10 hj31
    -- Step 23: ret
    have hf23 : e.prog.fetchMem s5.mem s5.pc = some i23 := by
      rw [hs5_mem, hs5_pc, fetch_at e e.state.mem hprog hload0 23 (by omega), word_at 23 (by omega)]; exact dec23
    obtain ⟨f, hf⟩ : ∃ f, f = e.prog.evalInst i23 s5 := ⟨_, rfl⟩
    have hf_def : f = s5.setPC (ret e) := by
      rw [hf]; dsimp only [Arm64.Program.evalInst, i23]
      have hx30' : s5.readReg64 (.gpr 30#5) = ret e := by
        rw [hs5_ne0 30#5 (by decide) (by decide) (by decide) (by decide)]; exact hx30_0
      simp [Arm64.execInstWithSvc, hx30']
    have hf_run : f.status = .Running := by rw [hf_def]; simp [Arm64.State.setPC, hs5_run]
    have hf_mem : f.mem = e.state.mem := by rw [hf_def]; simp [Arm64.State.setPC, hs5_mem]
    have hf_pc : f.pc = ret e := by rw [hf_def]; rfl
    have hf_sp : f.sp = e.state.sp := by rw [hf_def]; simp [Arm64.State.setPC, hs5_sp]
    have hf_saved : ∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
      intro k hk1 hk2
      have hn : ∀ m ∈ [0, 9, 10, 31], BitVec.ofNat 5 k ≠ BitVec.ofNat 5 m := by
        intro m hm h
        have ht := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl <;> omega
      rw [hf_def]; dsimp only [Arm64.State.setPC, Arm64.State.readReg64, argReg]
      exact hs5_ne0 _ (hn 0 (by simp)) (hn 9 (by simp)) (hn 10 (by simp)) (hn 31 (by simp))
    have hf_x18 : f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
      rw [hf_def]; dsimp only [Arm64.State.setPC, Arm64.State.readReg64, argReg]
      exact hs5_ne0 18#5 (by decide) (by decide) (by decide) (by decide)
    let evs : List Event :=
      [e.mkEvent i0 e.state, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3, e.mkEvent i22 s4, e.mkEvent i23 s5]
    have hwalk : DWalk e.prog e.mkEvent 0 e.state f evs :=
      dwalk_step_nc hrun0 hf0 (by decide) (by decide)
        (hs1 ▸ dwalk_step_nc hs1_run hf1 (by decide) (by decide)
          (hs2 ▸ dwalk_step_nc hs2_run hf2 (by decide) (by decide)
            (hs3 ▸ dwalk_step_nc hs3_run hf3 (by decide) (by decide)
              (hs4 ▸ dwalk_step_nc hs4_run hf22 (by decide) (by decide)
                (hs5 ▸ hf ▸ .last hs5_run hf23 (by decide) (by rw [← hf]; exact hf_run))))))
    have hacc22 : dataAccesses i22 s4 = [] := rfl
    have hacc23 : dataAccesses i23 s5 = [] := rfl
    have hacc : evs.flatMap Event.accesses = expectedReads a (custodyGroups m a) (custodyGroupVal m a) ++
        expectedWrites a (custodyGroups m a) (custodyGroupVal m a) (listSize m a.out) := by
      simp [evs, hmk, mkEv, hacc0, hacc1, hacc2, hacc3, hacc22, hacc23,
        expectedReads, expectedWrites, hge]
    have hcalls : calls e evs = [] := by
      apply calls_eq_nil_of_all; intro ev hev
      simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hmk, mkEv, i0, i1, i2, i3, i22, i23]
    have hstk : stackUse e evs = 0 := by
      apply stackUse_eq_zero_of_sp; intro ev hev
      simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hmk, mkEv, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp]
    have hstatus : (project e f evs).status = Status.INVALID_CUSTODY_GROUP := by
      dsimp only [project]; rw [hf_def]; exact congrArg BitVec.toNat hs5_x0
    refine ⟨f, evs, hwalk, hacc, hcalls, hstk, ?_, ?_, hf_pc, hf_sp, hf_saved, hf_x18⟩
    · simp [evs, expectedSteps, hge]
    · refine
        { result := (result_invalid hge).mpr hstatus
          writes := fun p hp => by
            dsimp only [project, dataBytes] at hp; rw [hacc] at hp
            simp [expectedReads, expectedWrites, hge] at hp
          reads := fun p hp => by
            dsimp only [project, dataBytes] at hp; rw [hacc] at hp
            simp only [expectedReads, expectedWrites, hge, ↓reduceIte, List.append_nil,
              List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', List.mem_flatMap,
              List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with ⟨⟨acc, ⟨hacc_in, _⟩, hp_addr⟩, _⟩
            rcases hacc_in with rfl | rfl
            · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_addr
              rcases hp_addr with ⟨j, hj, rfl⟩
              left; right; left; dsimp only [Within, addr]; dsimp only [configSize]
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by dsimp [Fits] at hfit_cfg_field; omega),
                Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
                Nat.mod_eq_of_lt (by dsimp [Fits] at hfit_cfg_field; omega)]
              omega
            · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_addr
              rcases hp_addr with ⟨j, hj, rfl⟩
              left; left; dsimp only [Within, addr]
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by dsimp [Fits] at hcg_fit; omega),
                Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
                Nat.mod_eq_of_lt (by dsimp [Fits] at hcg_fit; omega)]
              omega
          unchanged := fun p _ _ _ => by dsimp only [project]; rw [hf_mem]; exact hadm_base.memory p
          rollback := fun _ p hst => by cases hst
          noFailedEffects := fun _ => rfl
          calls := fun c hc => by dsimp only [project] at hc; rw [hcalls] at hc; cases hc
          stack := by dsimp only [project]; rw [hstk]; exact Nat.zero_le _
          steps := by dsimp only [project]; simp [evs, stepBound]; omega
          effects := rfl }

/-! ### Top-Level Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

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
  obtain ⟨f, evs, hwalk, _, _, _, _, hguar, hpc, hsp, hsaved, hx18⟩ := eval_fn e m a hent hadm
  refine ⟨⟨f, Lantern.Proofs.ARM64.Contract.project e f evs, evs, hwalk, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hwalk', hproj⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hwalk'
  rw [hproj]
  exact ⟨hguar, ⟨hpc, hsp, hsaved, hx18⟩⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 hadm1 hadm2 hpub hmem_agree hexec1 hexec2
  obtain ⟨f₁', evs1, hwalk1, hacc1, hcalls1, _, hlen1, _, _, _, _, _⟩ := eval_fn e₁ m₁ a hent1 hadm1
  obtain ⟨f₂', evs2, hwalk2, hacc2, hcalls2, _, hlen2, _, _, _, _, _⟩ := eval_fn e₂ m₂ a hent2 hadm2
  rcases hexec1 with ⟨evs1', hwalk1', hproj1⟩
  rcases hexec2 with ⟨evs2', hwalk2', hproj2⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk1 hwalk1'
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk2 hwalk2'
  rw [hproj1, hproj2]
  have hcg_eq : custodyGroupVal m₁ a = custodyGroupVal m₂ a := by
    unfold custodyGroupVal u64At
    apply readLE_eq_of_agree
    intro k hk
    have hr : spec.readable m₁ a (addr (a.custodyGroup + k)) := by
      dsimp only [spec, ComputeColumnsForCustodyGroup.spec, readable]; left
      unfold Within addr
      have hfit := hent1.2.2.1; unfold Fits at hfit
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    exact hmem_agree _ hr id
  have hcfg_eq : custodyGroups m₁ a = custodyGroups m₂ a := by
    unfold custodyGroups u64At
    apply readLE_eq_of_agree
    intro k hk
    have hr : spec.readable m₁ a (addr (a.config + numberOfCustodyGroupsOffset + k)) := by
      dsimp only [spec, ComputeColumnsForCustodyGroup.spec, readable]; right; left
      unfold Within addr numberOfCustodyGroupsOffset configSize
      have hfit := hent1.2.2.2.2.1; unfold Fits configSize at hfit
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    exact hmem_agree _ hr id
  have hsz_eq : listSize m₁ a.out = listSize m₂ a.out := by
    unfold listSize u64At
    apply readLE_eq_of_agree
    intro k hk
    have hr : spec.readable m₁ a (addr (a.out + k)) := by
      dsimp only [spec, ComputeColumnsForCustodyGroup.spec, readable]; right; right
      unfold Within addr
      have hout_fit := hent1.2.2.2.2.2.2.2.1; unfold Fits at hout_fit
      have hout_ge8 := hent1.2.2.2.2.2.2.1
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    exact hmem_agree _ hr id
  have hacc_eq : evs1.flatMap Event.accesses = evs2.flatMap Event.accesses := by
    rw [hacc1, hacc2, hcg_eq, hcfg_eq, hsz_eq]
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
    dsimp only [Lantern.Proofs.ARM64.Contract.project]; rw [hcalls1, hcalls2]
  have hsteps : (Lantern.Proofs.ARM64.Contract.project e₁ f₁' evs1).steps =
      (Lantern.Proofs.ARM64.Contract.project e₂ f₂' evs2).steps := by
    dsimp only [Lantern.Proofs.ARM64.Contract.project]; rw [hlen1, hlen2, hcg_eq, hcfg_eq, hsz_eq]
  exact ⟨hreads, hwrites, hcalls, rfl, hsteps⟩

/-! ### Non-Vacuity Witness -/

private def nvProg : Arm64.Program :=
  Arm64.Program.ofWords 0x400000#64 words0.toList

private def nvCodeMem : Arm64.Memory :=
  mkCodeMem 0x400000#64 nvProg

private def nvBaseMem : Arm64.Memory :=
  { cells := fun p =>
      if (0x100000 ≤ p.toNat ∧ p.toNat < 0x100008) ∨
         (0x200000 ≤ p.toNat ∧ p.toNat < 0x200000 + configSize) ∨
         (0x300000 ≤ p.toNat ∧ p.toNat < 0x300008) then
        some (some Perm.rw, 0#8)
      else nvCodeMem.cells p }

private def nvMem : Arm64.Memory :=
  nvBaseMem.write64 0x300000#64 8#64

private theorem nv_hlistSize : listSize (fun p => nvMem.read8 p) 0x300000 = 8 := by
  change u64At (fun p => (nvBaseMem.write64 (addr 0x300000) 8#64).read8 p) 0x300000 = 8
  rw [readLE_write64 nvBaseMem 0x300000 8#64 (by unfold Fits; decide)]; rfl

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.mainnet, .fulu, 0x100000, 0x200000, 0x300000⟩
  let base : BitVec 64 := 0x400000#64
  let sp : BitVec 64 := 0x500000#64
  let regs : RegFile :=
    (((default : RegFile).write 0#5 (addr a.custodyGroup)).write 1#5 (addr a.config)).write 2#5 (addr a.out)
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
      textBytes := 104
      calleeName := fun _ => ""
      mkEvent := mkEv
      stackBytes := 0
      entryOffset := 0 }
  have hCodeLoad : nvProg.CodeLoaded nvCodeMem :=
    mkCodeMem_codeLoaded base words0 (by decide) (by decide)
  have hBaseLoad : nvProg.CodeLoaded nvBaseMem := by
    unfold Arm64.Program.CodeLoaded at hCodeLoad ⊢
    obtain ⟨hal, hfit, hbytes⟩ := hCodeLoad
    refine ⟨hal, hfit, fun i hi => ?_⟩
    have hlen : nvProg.code.length = 104 := by
      simpa [nvProg] using (ofWords_code_length base words0.toList).trans (by decide)
    have hi104 : i < 104 := by rw [hlen] at hi; exact hi
    have haddr : (nvProg.base + BitVec.ofNat 64 i).toNat = 0x400000 + i := by
      change (0x400000#64 + BitVec.ofNat 64 i).toNat = 0x400000 + i
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by decide : 0x400000 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x400000 + i < 2 ^ 64)]
    have hnotData : ¬((0x100000 ≤ (nvProg.base + BitVec.ofNat 64 i).toNat ∧
        (nvProg.base + BitVec.ofNat 64 i).toNat < 0x100008) ∨
        (0x200000 ≤ (nvProg.base + BitVec.ofNat 64 i).toNat ∧
        (nvProg.base + BitVec.ofNat 64 i).toNat < 0x200000 + configSize) ∨
        (0x300000 ≤ (nvProg.base + BitVec.ofNat 64 i).toNat ∧
        (nvProg.base + BitVec.ofNat 64 i).toNat < 0x300008)) := by
      rw [haddr]; dsimp only [configSize]; omega
    have hcell : nvBaseMem.cells (nvProg.base + BitVec.ofNat 64 i) =
        nvCodeMem.cells (nvProg.base + BitVec.ofNat 64 i) := by
      dsimp only [nvBaseMem]; rw [ite_eq_right hnotData]
    change nvBaseMem.read8 _ = nvProg.code[i] ∧ nvBaseMem.perm _ = some Perm.rx ∧ nvBaseMem.isLazyFree _ = false
    simp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell]
    exact hbytes i hi
  have hLoaded : nvProg.CodeLoaded nvMem := by
    refine codeLoaded_write64_outside hBaseLoad rfl
      (by simpa [nvProg] using (ofWords_code_length base words0.toList).trans (by decide))
      0x300000 8#64 (by unfold Fits; decide) (fun p hp => by simp only [nvProg, Arm64.Program.ofWords] at *; unfold Within at hp ⊢; rw [show (0x400000#64 : BitVec 64).toNat = 0x400000 from rfl]; omega)
  refine ⟨e, fun p => nvMem.read8 p, a, ?_, ?_⟩
  · refine ⟨Or.inl rfl, by decide, by unfold Fits; decide, by decide, by unfold Fits configSize; decide,
      by decide, by rw [nv_hlistSize]; decide, by rw [nv_hlistSize]; unfold Fits; decide,
      by rw [nv_hlistSize]; dsimp [Apart, a, configSize]; omega,
      by rw [nv_hlistSize]; dsimp [Apart, a, configSize]; omega⟩
  · refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_⟩
    refine
      { loaded := hLoaded
        placed := by change (0x400000#64 : BitVec 64).toNat + 104 ≤ 2 ^ 64; decide
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := fun i hi => by
          have hi3 : i < 3 := hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
            simp [e, s, regs, argReg, argsList, ComputeColumnsForCustodyGroup.argsList, a,
              Arm64.State.readReg64, Arm64.RegFile.write, Arm64.RegFile.read]
        argFit := fun x hx => by
          simp [argsList, ComputeColumnsForCustodyGroup.argsList, a] at hx
          rcases hx with rfl | rfl | rfl <;> decide
        spAligned := by decide
        stackBytes := rfl
        stackRoom := by decide
        stackApart := fun p hp => by
          simp [Lantern.Proofs.ARM64.Contract.stack, e, s, sp] at hp
          refine ⟨?_, ?_, ?_⟩
          · unfold image Within; dsimp [e, base]; omega
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
              dsimp [Within, a, configSize] at h1 h2 <;>
              first | omega | (rw [nv_hlistSize] at h2; omega)
          · rintro ⟨h1, h2⟩; dsimp [Within, a] at h1 h2; rw [nv_hlistSize] at h2; omega
        dataApart := fun p hw hc => by
          dsimp [spec, ComputeColumnsForCustodyGroup.spec, writable, Within, a] at hw
          rw [nv_hlistSize] at hw
          dsimp [image, Within, e, base] at hc
          omega
        stackPerm := fun p hp => by
          simp [Lantern.Proofs.ARM64.Contract.stack, e, s, sp] at hp; omega
        readPerm := fun p hr => by
          have hcan : ∀ (q : BitVec 64), (0x100000 ≤ q.toNat ∧ q.toNat < 0x100008) ∨
              (0x200000 ≤ q.toNat ∧ q.toNat < 0x200000 + configSize) ∨
              (0x300000 ≤ q.toNat ∧ q.toNat < 0x300008) →
              nvBaseMem.canRead q 1 = true := by
            intro q hq
            have hcell : nvBaseMem.cells q = some (some Perm.rw, 0#8) := by
              dsimp only [nvBaseMem]; simp [hq]
            simp [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
              Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell]; decide
          rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · dsimp [Within, a] at h1 h2
            exact (canWrite_perm_write64 nvBaseMem 0x300000 8#64 p).1 (hcan p (Or.inl ⟨h1, h2⟩))
          · dsimp [Within, a] at h1 h2
            exact (canWrite_perm_write64 nvBaseMem 0x300000 8#64 p).1 (hcan p (Or.inr (Or.inl ⟨h1, h2⟩)))
          · dsimp [Within, a] at h1 h2
            exact (canWrite_perm_write64 nvBaseMem 0x300000 8#64 p).1 (hcan p (Or.inr (Or.inr ⟨h1, h2⟩)))
        writePerm := fun p hw => by
          dsimp [spec, ComputeColumnsForCustodyGroup.spec, writable, Within, a] at hw
          rw [nv_hlistSize] at hw
          have hcell : nvBaseMem.cells p = some (some Perm.rw, 0#8) := by
            dsimp only [nvBaseMem]; simp [hw]
          have hbase_rw : nvBaseMem.canRead p 1 = true ∧ nvBaseMem.canWrite p 1 = true := by
            simp [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
              Arm64.Memory.allNoLazyFree, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell]; decide
          exact ⟨(canWrite_perm_write64 nvBaseMem 0x300000 8#64 p).1 hbase_rw.1,
                 (canWrite_perm_write64 nvBaseMem 0x300000 8#64 p).2 hbase_rw.2⟩ }

end Lantern.Proofs.ARM64.lantern_compute_columns_for_custody_group

namespace Lantern.ARM64.lantern_compute_columns_for_custody_group

open Lantern.Proofs.ARM64.lantern_compute_columns_for_custody_group

def machine : Lantern.Contract.Machine Lantern.Reference.ComputeColumnsForCustodyGroup.Args :=
  Lantern.Proofs.ARM64.lantern_compute_columns_for_custody_group.machine

def stepBound :
    Lantern.Reference.Memory → Lantern.Reference.ComputeColumnsForCustodyGroup.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_compute_columns_for_custody_group.stepBound

theorem equal :
    Lantern.Reference.ComputeColumnsForCustodyGroup.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_compute_columns_for_custody_group.equal

theorem publicTrace :
    Lantern.Reference.ComputeColumnsForCustodyGroup.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_compute_columns_for_custody_group.publicTrace

theorem nonVacuity :
    ∃ e m a,
      Lantern.Reference.ComputeColumnsForCustodyGroup.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_compute_columns_for_custody_group.nonVacuity

end Lantern.ARM64.lantern_compute_columns_for_custody_group
