import LanternReference.ComputeMaxDataColumnSidecarSize
import LanternModels.ARM64.lantern_compute_max_data_column_sidecar_sizeImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
ARM64 (`Armv8.0-A`, AAPCS64) proof of `lantern_compute_max_data_column_sidecar_size`.
23 words / 92 bytes (`gloas`, 0-call leaf).
-/
namespace Lantern.ARM64.lantern_compute_max_data_column_sidecar_size

open Arm64
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_compute_max_data_column_sidecar_size
open Lantern.Reference
open Lantern.Reference.ComputeMaxDataColumnSidecarSize
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.ComputeMaxDataColumnSidecarSize.spec

def argsList (a : Args) : List Nat := [a.config, a.out]

def callTarget (_i : Arm64.Instr) (_s : Arm64.State) : Option (BitVec 64) := none

def mkEv (i : Arm64.Instr) (s : Arm64.State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, callTarget i s⟩

private abbrev i0  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 2#5) (.Offset (.gpr 0#5) 208#64)
private abbrev i1  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 0#5) 400#64)
private abbrev i2  : Arm64.Instr := .addSubImm .W64 .SUBS .xzr (.gpr 3#5) 32#12 false
private abbrev i3  : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 4#5) 32#16 0
private abbrev i4  : Arm64.Instr := .condSelect .W64 .CSEL (.gpr 3#5) (.gpr 3#5) (.gpr 4#5) .LS
private abbrev i5  : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 4#5) (.gpr 0#5) 416#12 false
private abbrev i6  : Arm64.Instr := .cbz .W64 false (.gpr 3#5) 24#64
private abbrev i7  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 5#5) (.PostIndex (.gpr 4#5) 16#64)
private abbrev i8  : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 5#5) (.gpr 2#5) .LSL 0
private abbrev i9  : Arm64.Instr := .condSelect .W64 .CSEL (.gpr 2#5) (.gpr 5#5) (.gpr 2#5) .HI
private abbrev i10 : Arm64.Instr := .addSubImm .W64 .SUB (.gpr 3#5) (.gpr 3#5) 1#12 false
private abbrev i11 : Arm64.Instr := .b 0xffffffffffffffec#64
private abbrev i12 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 3#5) 2096#16 0
private abbrev i13 : Arm64.Instr := .dataProc3 .W64 .UMULH (.gpr 4#5) (.gpr 2#5) (.gpr 3#5) .xzr
private abbrev i14 : Arm64.Instr := .cbz .W64 true (.gpr 4#5) 28#64
private abbrev i15 : Arm64.Instr := .dataProc3 .W64 .MADD (.gpr 2#5) (.gpr 2#5) (.gpr 3#5) .xzr
private abbrev i16 : Arm64.Instr := .addSubImm .W64 .ADDS (.gpr 2#5) (.gpr 2#5) 56#12 false
private abbrev i17 : Arm64.Instr := .bCond .CS 16#64
private abbrev i18 : Arm64.Instr := .str .X64 (.gpr 2#5) (.Offset (.gpr 1#5) 0#64)
private abbrev i19 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private abbrev i20 : Arm64.Instr := .ret (.gpr 30#5)
private abbrev i21 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 4#16 0
private abbrev i22 : Arm64.Instr := .ret (.gpr 30#5)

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
private theorem dec16 : Arm64.decode words0[16] = some i16 := by decide
private theorem dec17 : Arm64.decode words0[17] = some i17 := by decide
private theorem dec18 : Arm64.decode words0[18] = some i18 := by decide
private theorem dec19 : Arm64.decode words0[19] = some i19 := by decide
private theorem dec20 : Arm64.decode words0[20] = some i20 := by decide
private theorem dec21 : Arm64.decode words0[21] = some i21 := by decide
private theorem dec22 : Arm64.decode words0[22] = some i22 := by decide

private theorem words0_size : words0.size = 23 := by decide

def HasImage (e : Env) : Prop :=
  e.prog = Arm64.Program.ofWords e.base words0.toList ∧
  e.textBytes = 4 * words0.size ∧
  e.mkEvent = mkEv ∧
  e.entryOffset = 0

def fixEnv (e : Env) : Prop :=
  HasImage e

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 208

/-! ### BitVec & Memory Helpers -/

private theorem canRead8_of_perm {m : Arm64.Memory} {a : Nat} (hfit : Fits a 8)
    (hperm : ∀ p, Within a 8 p → m.canRead p 1 = true) :
    m.canRead (addr a) 8 = true := by
  apply canRead8_of_canRead1
  intro j hj
  apply hperm
  rw [addr_add_nat a j (by unfold Fits at hfit; omega)]
  unfold Within at ⊢; unfold Fits at hfit
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem canWrite8_of_perm {m : Arm64.Memory} {a : Nat} (hfit : Fits a 8)
    (hperm : ∀ p, Within a 8 p → m.canRead p 1 = true ∧ m.canWrite p 1 = true) :
    m.canWrite (addr a) 8 = true := by
  apply canWrite8_of_canWrite1
  intro j hj
  refine (hperm _ ?_).2
  rw [addr_add_nat a j (by unfold Fits at hfit; omega)]
  unfold Within at ⊢; unfold Fits at hfit
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem addWithCarry64_sub_c (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  unfold AddWithCarry64
  dsimp only
  change (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).msb = decide (y.toNat ≤ x.toNat)
  have hx := x.isLt
  have hy := y.isLt
  have hnoty : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := by rw [BitVec.toNat_not]
  have hy65 : ((~~~y).setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat := by
    rw [BitVec.toNat_setWidth, hnoty]; exact Nat.mod_eq_of_lt (by omega)
  have hx65 : (x.setWidth 65).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hsum : ((~~~y).setWidth 65 + x.setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat + x.toNat := by
    rw [BitVec.toNat_add, hy65, hx65]; exact Nat.mod_eq_of_lt (by omega)
  have husum : (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).toNat = 2 ^ 64 + x.toNat - y.toNat := by
    rw [BitVec.toNat_add, hsum, show (1#65 : BitVec 65).toNat = 1 from rfl]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [BitVec.msb_eq_decide, husum]
  by_cases h : y.toNat ≤ x.toNat
  · have hge : 2 ^ 64 ≤ 2 ^ 64 + x.toNat - y.toNat := by omega
    simp [h, hge]
  · have hlt : ¬(2 ^ 64 ≤ 2 ^ 64 + x.toNat - y.toNat) := by omega
    simp [h, hlt]

private theorem addWithCarry64_sub_z (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.z = decide (x = y) := by
  unfold AddWithCarry64
  dsimp only
  have hx := x.isLt
  have hy := y.isLt
  have hnoty : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := by rw [BitVec.toNat_not]
  have hy65 : ((~~~y).setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat := by
    rw [BitVec.toNat_setWidth, hnoty]; exact Nat.mod_eq_of_lt (by omega)
  have hx65 : (x.setWidth 65).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hsum : ((~~~y).setWidth 65 + x.setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat + x.toNat := by
    rw [BitVec.toNat_add, hy65, hx65]; exact Nat.mod_eq_of_lt (by omega)
  have husum : (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).toNat = 2 ^ 64 + x.toNat - y.toNat := by
    rw [BitVec.toNat_add, hsum, show (1#65 : BitVec 65).toNat = 1 from rfl]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  change ((1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).truncate 64 == 0#64) = decide (x = y)
  have hres : ((1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).truncate 64).toNat =
      (2 ^ 64 + x.toNat - y.toNat) % 2 ^ 64 := by
    dsimp only [BitVec.truncate]; rw [BitVec.toNat_setWidth, husum]
  by_cases heq : x = y
  · subst heq
    have h0 : ((1#65 + ((~~~x).setWidth 65 + x.setWidth 65)).truncate 64) = 0#64 := by
      apply BitVec.eq_of_toNat_eq; rw [hres]; simp
    simp [h0]
  · have hne : x.toNat ≠ y.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
    have hnz : ((1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).truncate 64) ≠ 0#64 := by
      intro h0
      have h0n := congrArg BitVec.toNat h0
      rw [hres, show (0#64 : BitVec 64).toNat = 0 from rfl] at h0n
      omega
    simp [heq, hnz]

private theorem condHolds_ls_sub (x y : BitVec 64) :
    ConditionHolds .LS (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat ≤ y.toNat) := by
  simp only [ConditionHolds, addWithCarry64_sub_c, addWithCarry64_sub_z]
  by_cases hle : x.toNat ≤ y.toNat
  · by_cases heq : x = y
    · subst heq; simp
    · have hne : x.toNat ≠ y.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
      have hny : ¬(y.toNat ≤ x.toNat) := by omega
      simp [hle, heq, hny]
  · have hyx : y.toNat ≤ x.toNat := by omega
    have hne : x ≠ y := fun h => by subst h; omega
    simp [hle, hyx, hne]

private theorem condHolds_hi_sub (x y : BitVec 64) :
    ConditionHolds .HI (AddWithCarry64 x (~~~y) true).2 = decide (y.toNat < x.toNat) := by
  simp only [ConditionHolds, addWithCarry64_sub_c, addWithCarry64_sub_z]
  by_cases hlt : y.toNat < x.toNat
  · have hyx : y.toNat ≤ x.toNat := by omega
    have hne : x ≠ y := fun h => by subst h; omega
    simp [hlt, hyx, hne]
  · by_cases heq : x = y
    · subst heq; simp
    · have hne : x.toNat ≠ y.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
      have hny : ¬(y.toNat ≤ x.toNat) := by omega
      simp [hlt, hny]

private theorem sub_imm_eq_addWithCarry (x : BitVec 64) (imm : Nat) (himm : imm < 2 ^ 64) :
    (AddWithCarry64 x (~~~(BitVec.ofNat 64 imm)) true).1 = x - BitVec.ofNat 64 imm := by
  unfold AddWithCarry64; dsimp only
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have hnot : (~~~(BitVec.ofNat 64 imm)).toNat = 2 ^ 64 - 1 - imm := by
    rw [BitVec.toNat_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt himm]
  change (1#65 + ((~~~(BitVec.ofNat 64 imm)).setWidth 65 + x.setWidth 65)).toNat % 2 ^ 64 =
    (x - BitVec.ofNat 64 imm).toNat
  have hn65 : ((~~~(BitVec.ofNat 64 imm)).setWidth 65).toNat = 2 ^ 64 - 1 - imm := by
    rw [BitVec.toNat_setWidth, hnot]; exact Nat.mod_eq_of_lt (by omega)
  have hx65 : (x.setWidth 65).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hsum : ((~~~(BitVec.ofNat 64 imm)).setWidth 65 + x.setWidth 65).toNat =
      2 ^ 64 - 1 - imm + x.toNat := by
    rw [BitVec.toNat_add, hn65, hx65]; exact Nat.mod_eq_of_lt (by omega)
  have husum : (1#65 + ((~~~(BitVec.ofNat 64 imm)).setWidth 65 + x.setWidth 65)).toNat =
      2 ^ 64 - imm + x.toNat := by
    rw [BitVec.toNat_add, hsum, show (1#65 : BitVec 65).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
    omega
  rw [husum, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt himm]

private theorem umulh_val (x y : BitVec 64) :
    ((x.zeroExtend 128 * y.zeroExtend 128) >>> 64).truncate 64 =
      BitVec.ofNat 64 ((x.toNat * y.toNat) / 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have hy : y.toNat < 2 ^ 64 := y.isLt
  have hle : x.toNat * y.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hprod : x.toNat * y.toNat < 2 ^ 128 := by omega
  have h128 : (x.zeroExtend 128 * y.zeroExtend 128).toNat = x.toNat * y.toNat := by
    dsimp only [BitVec.zeroExtend]
    rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 128),
      Nat.mod_eq_of_lt (by omega : y.toNat < 2 ^ 128),
      Nat.mod_eq_of_lt hprod]
  dsimp only [BitVec.truncate]
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, h128, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by omega : x.toNat * y.toNat < 2 ^ 64 * 2 ^ 64))]

private theorem high_zero_iff (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    BitVec.ofNat 64 ((x * y) / 2 ^ 64) = 0#64 ↔ x * y < 2 ^ 64 := by
  have hle : x * y ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hprod : x * y < 2 ^ 64 * 2 ^ 64 := by omega
  have hq : (x * y) / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul hprod
  constructor
  · intro h
    have hnat : (BitVec.ofNat 64 ((x * y) / 2 ^ 64)).toNat = 0 := by rw [h]; rfl
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq] at hnat
    rcases Nat.lt_or_ge (x * y) (2 ^ 64) with hlt | hge
    · exact hlt
    · have : 1 ≤ (x * y) / 2 ^ 64 := Nat.div_pos hge (by decide)
      omega
  · intro hlt
    rw [Nat.div_eq_of_lt hlt]

private theorem holdsU64_write64 (mem : Arm64.Memory) (a : Nat) (v : BitVec 64) (hfit : Fits a 8) :
    HoldsU64 (fun p => (mem.write64 (addr a) v).read8 p) a v.toNat :=
  ⟨v.isLt, readLE_write64 mem a v hfit⟩

private theorem dwalk_flat_step_eq {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s s1 t : Arm64.State} {i : Arm64.Instr} {evs : List Event}
    (hrun : s.status = .Running) (hfetch : prog.fetchMem s.mem s.pc = some i)
    (hret : isReturn i = false) (hcall : isCall i = false)
    (hs1 : s1 = prog.evalInst i s)
    (hrest : DWalk prog mkEv 0 s1 t evs) :
    DWalk prog mkEv 0 s t (mkEv i s :: evs) := by
  subst hs1
  exact dwalk_flat_step hrun hfetch hret hcall hrest

private theorem within_of_ea_offset {cfg : Nat} (hfit : Fits cfg configSize)
    {off : Nat} (hoff : off + 8 ≤ configSize) (k : Nat) (hk : k < 8) :
    Within cfg configSize (addr (cfg + off) + BitVec.ofNat 64 k) := by
  unfold Fits at hfit; unfold Within; dsimp only [Lantern.Reference.addr]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : cfg + off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : cfg + off + k < 2 ^ 64)]
  omega

private theorem within_of_out_offset {out : Nat} (hfit : Fits out 8) (k : Nat) (hk : k < 8) :
    Within out 8 (addr out + BitVec.ofNat 64 k) := by
  unfold Fits at hfit; unfold Within; dsimp only [Lantern.Reference.addr]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : out < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : out + k < 2 ^ 64)]
  omega

private theorem read64_eq_u64At (mem : Arm64.Memory) (m : Lantern.Reference.Memory)
    (hm : ∀ p, mem.read8 p = m p) (a : Nat) (_hfit : Fits a 8) :
    mem.read64 (addr a) = BitVec.ofNat 64 (u64At m a) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At mem m hm a, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (ComputeMaxDataColumnSidecarSize.u64At_lt m a)]

/-! ### Instruction Step Lemmas -/

private theorem step_ldr_off (prog : Arm64.Program) (s : Arm64.State) (rt rn : BitVec 5)
    (off : BitVec 64) (hrt : rt ≠ 31#5) (hcan : s.mem.canRead (s.readReg64 (.gpr rn) + off) 8 = true) :
    let s' := prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.Offset (.gpr rn) off)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rt) = s.mem.read64 (s.readReg64 (.gpr rn) + off) ∧
    (∀ k : BitVec 5, k ≠ rt → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hsp : checkAddrSPAligned s (.Offset (.gpr rn) off) = true := by
    simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg]
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLdr, hsp, evalAddrMode,
    Arm64.State.writeReg, Arm64.MemWidth.bytes, Arm64.Memory.readSized, hcan,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same s rt hrt _

private theorem step_i2 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i2 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = (AddWithCarry64 (s.readReg64 (.gpr 3#5)) (~~~32#64) true).2 ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have him : (32#12 : BitVec 12).zeroExtend 64 = 32#64 := rfl
  unfold Arm64.Program.evalInst i2 Arm64.execInstWithSvc execAddSubImm evalAddSub
    Arm64.State.readReg Arm64.State.writeReg Arm64.State.setPState Arm64.State.advancePC
  simp only [him, Arm64.State.writeReg64]
  exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i3 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i3 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr 4#5) = 32#64 ∧
    (∀ k : BitVec 5, k ≠ 4#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execMoveWide,
    Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ 4#5 (by decide) _

private theorem step_i4 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i4 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr 3#5) =
      (if ConditionHolds .LS s.pstate then s.readReg64 (.gpr 3#5) else s.readReg64 (.gpr 4#5)) ∧
    (∀ k : BitVec 5, k ≠ 3#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execCondSelect,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ 3#5 (by decide) _

private theorem step_i5 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i5 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr 4#5) = s.readReg64 (.gpr 0#5) + 416#64 ∧
    (∀ k : BitVec 5, k ≠ 4#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have him : (416#12 : BitVec 12).zeroExtend 64 = 416#64 := rfl
  unfold Arm64.Program.evalInst i5 Arm64.execInstWithSvc execAddSubImm evalAddSub
    Arm64.State.readReg Arm64.State.writeReg
  simp only [him, Bool.false_eq_true, ↓reduceIte, addWithCarry64_false_res]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => ?_⟩
  · change (Arm64.State.writeReg64 s (.gpr 4#5) _).readReg64 (.gpr 4#5) = _
    exact writeReg64_readReg64_same _ 4#5 (by decide) _
  · change (Arm64.State.writeReg64 s (.gpr 4#5) _).readReg64 (.gpr k) = _
    exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_i6 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i6 s
    s'.pc = (if s.readReg64 (.gpr 3#5) == 0#64 then s.pc + 24#64 else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧ s'.pstate = s.pstate ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases h0 : (s.readReg64 (.gpr 3#5) == 0#64) = true
  · have heq : prog.evalInst i6 s = s.setPC (s.pc + 24#64) := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.readReg, h0]
    rw [heq, h0]; simp only [↓reduceIte]; exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · have h0f : (s.readReg64 (.gpr 3#5) == 0#64) = false := Bool.eq_false_iff.mpr h0
    have heq : prog.evalInst i6 s = s.advancePC := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.readReg, h0f]
    rw [heq, h0f]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i7 (prog : Arm64.Program) (s : Arm64.State)
    (hcan : s.mem.canRead (s.readReg64 (.gpr 4#5)) 8 = true) :
    let s' := prog.evalInst i7 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr 4#5) = s.readReg64 (.gpr 4#5) + 16#64 ∧
    s'.readReg64 (.gpr 5#5) = s.mem.read64 (s.readReg64 (.gpr 4#5)) ∧
    (∀ k : BitVec 5, k ≠ 4#5 → k ≠ 5#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hsp : checkAddrSPAligned s (.PostIndex (.gpr 4#5) 16#64) = true := by
    simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg]
  unfold Arm64.Program.evalInst i7 Arm64.execInstWithSvc execLdr
  simp only [hsp, evalAddrMode, Arm64.MemWidth.bytes, Arm64.Memory.readSized, hcan,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Arm64.State.writeReg]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, fun k hk4 hk5 => ?_⟩
  · change ((s.writeReg64 (.gpr 4#5) _).writeReg64 (.gpr 5#5) _).readReg64 (.gpr 4#5) = _
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_same _ 4#5 (by decide)]
  · change ((s.writeReg64 (.gpr 4#5) _).writeReg64 (.gpr 5#5) _).readReg64 (.gpr 5#5) = _
    exact writeReg64_readReg64_same _ 5#5 (by decide) _
  · change ((s.writeReg64 (.gpr 4#5) _).writeReg64 (.gpr 5#5) _).readReg64 (.gpr k) = _
    rw [writeReg64_readReg64_diff _ _ _ _ hk5, writeReg64_readReg64_diff _ _ _ _ hk4]

private theorem step_i8 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i8 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = (AddWithCarry64 (s.readReg64 (.gpr 5#5)) (~~~(s.readReg64 (.gpr 2#5))) true).2 ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hsh : shiftVal .W64 (s.readReg64 (.gpr 2#5)) .LSL 0 = s.readReg64 (.gpr 2#5) := by
    simp [shiftVal, shift64]
  unfold Arm64.Program.evalInst i8 Arm64.execInstWithSvc execAddSubShift evalAddSub
    Arm64.State.readReg Arm64.State.writeReg Arm64.State.setPState Arm64.State.advancePC
  simp only [hsh, Arm64.State.writeReg64]
  exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i9 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i9 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr 2#5) =
      (if ConditionHolds .HI s.pstate then s.readReg64 (.gpr 5#5) else s.readReg64 (.gpr 2#5)) ∧
    (∀ k : BitVec 5, k ≠ 2#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execCondSelect,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ 2#5 (by decide) _

private theorem step_i10 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i10 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr 3#5) = s.readReg64 (.gpr 3#5) - 1#64 ∧
    (∀ k : BitVec 5, k ≠ 3#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have him : (1#12 : BitVec 12).zeroExtend 64 = 1#64 := rfl
  have hsub := sub_imm_eq_addWithCarry (s.readReg64 (.gpr 3#5)) 1 (by decide)
  unfold Arm64.Program.evalInst i10 Arm64.execInstWithSvc execAddSubImm evalAddSub
    Arm64.State.readReg Arm64.State.writeReg
  simp only [him, Bool.false_eq_true, ↓reduceIte]
  rw [hsub]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => ?_⟩
  · change (Arm64.State.writeReg64 s (.gpr 3#5) _).readReg64 (.gpr 3#5) = _
    exact writeReg64_readReg64_same _ 3#5 (by decide) _
  · change (Arm64.State.writeReg64 s (.gpr 3#5) _).readReg64 (.gpr k) = _
    exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem readReg64_setPC (s : Arm64.State) (p : BitVec 64) (k : BitVec 5) :
    (s.setPC p).readReg64 (.gpr k) = s.readReg64 (.gpr k) := by
  cases s; simp [Arm64.State.setPC, Arm64.State.readReg64]

private theorem step_i11 (prog : Arm64.Program) (s : Arm64.State) :
    (prog.evalInst i11 s).pc = s.pc + 0xffffffffffffffec#64 ∧
    (prog.evalInst i11 s).mem = s.mem ∧
    (prog.evalInst i11 s).status = s.status ∧
    (prog.evalInst i11 s).sp = s.sp ∧
    (prog.evalInst i11 s).pstate = s.pstate ∧
    (∀ k : BitVec 5, (prog.evalInst i11 s).readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst i11 s = s.setPC (s.pc + 0xffffffffffffffec#64) := rfl
  rw [heq]
  cases s
  exact ⟨rfl, rfl, rfl, rfl, rfl, fun k => readReg64_setPC _ _ k⟩

private theorem step_i12 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i12 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 3#5) = 2096#64 ∧
    (∀ k : BitVec 5, k ≠ 3#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execMoveWide,
    Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ 3#5 (by decide) _

private theorem step_i13 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i13 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 4#5) =
      BitVec.ofNat 64 (((s.readReg64 (.gpr 2#5)).toNat * (s.readReg64 (.gpr 3#5)).toNat) / 2 ^ 64) ∧
    (∀ k : BitVec 5, k ≠ 4#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execDataProc3,
    Arm64.State.writeReg, Arm64.State.advancePC, umulh_val]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ 4#5 (by decide) _

private theorem step_i14 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i14 s
    s'.pc = (if s.readReg64 (.gpr 4#5) ≠ 0#64 then s.pc + 28#64 else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases hz : s.readReg64 (.gpr 4#5) = 0#64
  · have hcond : ((s.readReg64 (.gpr 4#5) == 0#64) != true) = false := by simp [hz]
    have hs' : prog.evalInst i14 s = s.advancePC := by
      simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.readReg, hcond,
        Bool.false_eq_true, ↓reduceIte]
    rw [hs']
    refine ⟨?_, rfl, rfl, rfl, fun _ => rfl⟩
    simp [Arm64.State.advancePC, hz]
  · have hcond : ((s.readReg64 (.gpr 4#5) == 0#64) != true) = true := by simp [hz]
    have hs' : prog.evalInst i14 s = s.setPC (s.pc + 28#64) := by
      simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.readReg, hcond,
        ↓reduceIte]
    rw [hs']
    refine ⟨?_, rfl, rfl, rfl, fun _ => rfl⟩
    simp [Arm64.State.setPC, hz]

private theorem step_i15 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i15 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 2#5) =
      BitVec.ofNat 64 (((s.readReg64 (.gpr 2#5)).toNat * (s.readReg64 (.gpr 3#5)).toNat) % 2 ^ 64) ∧
    (∀ k : BitVec 5, k ≠ 2#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hxzr : s.readReg64 .xzr = 0#64 := rfl
  have hmul : s.readReg64 (.gpr 2#5) * s.readReg64 (.gpr 3#5) =
      BitVec.ofNat 64 (((s.readReg64 (.gpr 2#5)).toNat * (s.readReg64 (.gpr 3#5)).toNat) % 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_mul, BitVec.toNat_ofNat]
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execDataProc3, hxzr,
    BitVec.zero_add, hmul, Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ 2#5 (by decide) _

private theorem step_i16 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i16 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) + 56#64 ∧
    s'.pstate.c = decide (2 ^ 64 ≤ (s.readReg64 (.gpr 2#5)).toNat + 56) ∧
    (∀ k : BitVec 5, k ≠ 2#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have him : (56#12 : BitVec 12).zeroExtend 64 = 56#64 := rfl
  have hc : (AddWithCarry64 (s.readReg64 (.gpr 2#5)) 56#64 false).2.c =
      decide (2 ^ 64 ≤ (s.readReg64 (.gpr 2#5)).toNat + 56) := by
    rw [addWithCarry64_false_c]; rfl
  unfold Arm64.Program.evalInst i16 Arm64.execInstWithSvc execAddSubImm evalAddSub
    Arm64.State.readReg Arm64.State.writeReg
  simp only [him, Bool.false_eq_true, ↓reduceIte, addWithCarry64_false_res]
  refine ⟨rfl, rfl, rfl, rfl, ?_, hc, fun k hk => ?_⟩
  · change (Arm64.State.writeReg64 s (.gpr 2#5) _).readReg64 (.gpr 2#5) = _
    exact writeReg64_readReg64_same _ 2#5 (by decide) _
  · change (Arm64.State.writeReg64 s (.gpr 2#5) _).readReg64 (.gpr k) = _
    exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_i17 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i17 s
    s'.pc = (if s.pstate.c then s.pc + 16#64 else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases hc : s.pstate.c = true
  · have hcond : ConditionHolds .CS s.pstate = true := by simp [ConditionHolds, hc]
    have heq : prog.evalInst i17 s = s.setPC (s.pc + 16#64) := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, hcond]
    rw [heq]; simp only [hc, ↓reduceIte]; exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · have hcf : s.pstate.c = false := Bool.eq_false_iff.mpr hc
    have hcond : ConditionHolds .CS s.pstate = false := by simp [ConditionHolds, hcf]
    have heq : prog.evalInst i17 s = s.advancePC := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, hcond]
    rw [heq]; simp only [hcf, Bool.false_eq_true, ↓reduceIte]; exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i18 (prog : Arm64.Program) (s : Arm64.State) (dst v : BitVec 64)
    (hx1 : s.readReg64 (.gpr 1#5) = dst) (hx2 : s.readReg64 (.gpr 2#5) = v)
    (hcan : s.mem.canWrite dst 8 = true) :
    let s' := prog.evalInst i18 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem.write64 dst v ∧
    s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execStr, checkAddrSPAligned,
    checkRegSPAligned, evalAddrMode, AddrMode.baseReg, hx1, hx2, BitVec.add_zero,
    Arm64.MemWidth.bytes, hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Arm64.Memory.writeSized, Arm64.State.advancePC, Arm64.State.setMem]
  exact ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

private theorem step_i19 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i19 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 0#5) = 0#64 ∧
    (∀ k : BitVec 5, k ≠ 0#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execMoveWide,
    Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ 0#5 (by decide) _

private theorem step_i21 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i21 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 0#5) = 4#64 ∧
    (∀ k : BitVec 5, k ≠ 0#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execMoveWide,
    Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ 0#5 (by decide) _

private theorem step_ret (prog : Arm64.Program) (s : Arm64.State) (i : Arm64.Instr)
    (hi : i = i20 ∨ i = i22) (target : BitVec 64)
    (hx30 : s.readReg64 (.gpr 30#5) = target) :
    let s' := prog.evalInst i s
    s'.pc = target ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  rcases hi with rfl | rfl <;>
  · simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, hx30, Arm64.State.setPC]
    exact ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

private theorem codeLoaded_write64 {prog : Arm64.Program} {m : Arm64.Memory}
    {a : Nat} (hfit : Fits a 8) (v : BitVec 64)
    (hl : prog.CodeLoaded m)
    (hapart : ∀ q, Within a 8 q → ¬Within prog.base.toNat prog.code.length q) :
    prog.CodeLoaded (m.write64 (addr a) v) := by
  unfold Arm64.Program.CodeLoaded at hl ⊢
  rcases hl with ⟨halign, hplaced, hbytes⟩
  refine ⟨halign, hplaced, fun i hi => ?_⟩
  have hq : ¬Within a 8 (prog.base + BitVec.ofNat 64 i) := by
    intro hw
    apply hapart _ hw
    unfold Within
    have hbl : prog.base.toNat + prog.code.length ≤ 2 ^ 64 := hplaced
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rcases hbytes i hi with ⟨hr, hp, hf⟩
  exact ⟨by rw [read8_write64_outside m a hfit v _ hq]; exact hr,
         by rw [perm_write64]; exact hp,
         isLazyFree_write64_false m (addr a) _ v hf⟩

/-! ### Epilogue Proof (from 0x30 / word 12) -/

private theorem epilogue_eval (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hprog : e.prog = Arm64.Program.ofWords e.base words0.toList)
    (htb : e.textBytes = 4 * words0.size)
    (hmk : e.mkEvent = mkEv)
    (hload : e.prog.CodeLoaded e.state.mem)
    (hfit_o : Fits a.out 8)
    (hdataApart : ∀ p, spec.writable m a p → ¬image e p)
    (hcan_o : e.state.mem.canWrite (addr a.out) 8 = true)
    (curMax : Nat) (hcur : curMax < 2 ^ 64)
    (s : Arm64.State)
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * 12))
    (hmem : s.mem = e.state.mem)
    (hx1 : s.readReg64 (.gpr 1#5) = addr a.out)
    (hx2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 curMax)
    (hsp : s.sp = e.state.sp)
    (hkept : ∀ k : BitVec 5, 18 ≤ k.toNat → k.toNat ≤ 30 →
      s.readReg64 (.gpr k) = e.state.readReg64 (.gpr k)) :
    ∃ f evs, DWalk e.prog e.mkEvent 0 s f evs ∧
      (if sidecarFixedBytes + curMax * sidecarBlobBytes < 2 ^ 64 then
         (f.readReg64 (argReg 0)).toNat = Status.OK ∧
         HoldsU64 (fun p => f.mem.read8 p) a.out (sidecarFixedBytes + curMax * sidecarBlobBytes) ∧
         f.mem = e.state.mem.write64 (addr a.out)
           (BitVec.ofNat 64 (sidecarFixedBytes + curMax * sidecarBlobBytes))
       else
         (f.readReg64 (argReg 0)).toNat = Status.INVALID_OVERFLOW ∧
         f.mem = e.state.mem) ∧
      evs.flatMap Event.accesses =
        (if sidecarFixedBytes + curMax * sidecarBlobBytes < 2 ^ 64 then
           [⟨true, addr a.out, 8⟩]
         else []) ∧
      (∀ ev ∈ evs, ev.target = none) ∧
      (∀ ev ∈ evs, ev.low = e.state.sp) ∧
      Returned e f ∧
      evs.length =
        (if curMax * 2096 < 2 ^ 64 then
          (if sidecarFixedBytes + curMax * sidecarBlobBytes < 2 ^ 64 then 9 else 8)
         else 5) := by
  have hfetch12 : e.prog.fetchMem s.mem s.pc = some i12 := by
    rw [← dec12, hpc, hmem, hprog]
    exact fetch_word_at e.base words0 e.state.mem (hprog ▸ hload) ⟨12, by rw [words0_size]; decide⟩
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst i12 s := ⟨_, rfl⟩
  have hst12 := step_i12 e.prog s; rw [← hs1_eq] at hst12
  obtain ⟨hs1_pc0, hs1_mem0, hs1_run0, hs1_sp0, hs1_x3, hs1_regs⟩ := hst12
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 13) := by
    rw [hs1_pc0, hpc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs1_mem : s1.mem = e.state.mem := by rw [hs1_mem0, hmem]
  have hs1_run : s1.status = .Running := by rw [hs1_run0, hrun]
  have hs1_sp : s1.sp = e.state.sp := by rw [hs1_sp0, hsp]
  have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr a.out := by rw [hs1_regs 1#5 (by decide), hx1]
  have hs1_x2 : s1.readReg64 (.gpr 2#5) = BitVec.ofNat 64 curMax := by rw [hs1_regs 2#5 (by decide), hx2]
  have hs1_kept : ∀ k : BitVec 5, 18 ≤ k.toNat → k.toNat ≤ 30 →
      s1.readReg64 (.gpr k) = e.state.readReg64 (.gpr k) := fun k hk1 hk2 => by
    rw [hs1_regs k (fun h => by subst h; revert hk1; decide), hkept k hk1 hk2]
  have hfetch13 : e.prog.fetchMem s1.mem s1.pc = some i13 := by
    rw [← dec13, hs1_pc, hs1_mem, hprog]
    exact fetch_word_at e.base words0 e.state.mem (hprog ▸ hload) ⟨13, by rw [words0_size]; decide⟩
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = e.prog.evalInst i13 s1 := ⟨_, rfl⟩
  have hst13 := step_i13 e.prog s1; rw [← hs2_eq] at hst13
  obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, hs2_x4_0, hs2_regs⟩ := hst13
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 14) := by
    rw [hs2_pc0, hs1_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs2_mem : s2.mem = e.state.mem := by rw [hs2_mem0, hs1_mem]
  have hs2_run : s2.status = .Running := by rw [hs2_run0, hs1_run]
  have hs2_sp : s2.sp = e.state.sp := by rw [hs2_sp0, hs1_sp]
  have hs2_x1 : s2.readReg64 (.gpr 1#5) = addr a.out := by rw [hs2_regs 1#5 (by decide), hs1_x1]
  have hs2_x2 : s2.readReg64 (.gpr 2#5) = BitVec.ofNat 64 curMax := by rw [hs2_regs 2#5 (by decide), hs1_x2]
  have hs2_x3 : s2.readReg64 (.gpr 3#5) = 2096#64 := by rw [hs2_regs 3#5 (by decide), hs1_x3]
  have hs2_x4 : s2.readReg64 (.gpr 4#5) = BitVec.ofNat 64 ((curMax * 2096) / 2 ^ 64) := by
    rw [hs2_x4_0, hs1_x2, hs1_x3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur]; rfl
  have hs2_kept : ∀ k : BitVec 5, 18 ≤ k.toNat → k.toNat ≤ 30 →
      s2.readReg64 (.gpr k) = e.state.readReg64 (.gpr k) := fun k hk1 hk2 => by
    rw [hs2_regs k (fun h => by subst h; revert hk1; decide), hs1_kept k hk1 hk2]
  have hfetch14 : e.prog.fetchMem s2.mem s2.pc = some i14 := by
    rw [← dec14, hs2_pc, hs2_mem, hprog]
    exact fetch_word_at e.base words0 e.state.mem (hprog ▸ hload) ⟨14, by rw [words0_size]; decide⟩
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = e.prog.evalInst i14 s2 := ⟨_, rfl⟩
  have hst14 := step_i14 e.prog s2; rw [← hs3_eq] at hst14
  obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, hs3_regs⟩ := hst14
  have hs3_mem : s3.mem = e.state.mem := by rw [hs3_mem0, hs2_mem]
  have hs3_run : s3.status = .Running := by rw [hs3_run0, hs2_run]
  have hs3_sp : s3.sp = e.state.sp := by rw [hs3_sp0, hs2_sp]
  have hs3_kept : ∀ k : BitVec 5, 18 ≤ k.toNat → k.toNat ≤ 30 →
      s3.readReg64 (.gpr k) = e.state.readReg64 (.gpr k) := fun k hk1 hk2 => by
    rw [hs3_regs k, hs2_kept k hk1 hk2]
  have hhz := high_zero_iff curMax 2096 hcur (by decide)
  by_cases hmul : curMax * 2096 < 2 ^ 64
  · have hx4_0 : s2.readReg64 (.gpr 4#5) = 0#64 := by rw [hs2_x4]; exact hhz.mpr hmul
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 15) := by
      rw [hs3_pc0]; simp only [hx4_0, ne_eq, not_true_eq_false, ↓reduceIte]
      rw [hs2_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs3_x1 : s3.readReg64 (.gpr 1#5) = addr a.out := by rw [hs3_regs, hs2_x1]
    have hs3_x2 : s3.readReg64 (.gpr 2#5) = BitVec.ofNat 64 curMax := by rw [hs3_regs, hs2_x2]
    have hs3_x3 : s3.readReg64 (.gpr 3#5) = 2096#64 := by rw [hs3_regs, hs2_x3]
    have hfetch15 : e.prog.fetchMem s3.mem s3.pc = some i15 := by
      rw [← dec15, hs3_pc, hs3_mem, hprog]
      exact fetch_word_at e.base words0 e.state.mem (hprog ▸ hload) ⟨15, by rw [words0_size]; decide⟩
    obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = e.prog.evalInst i15 s3 := ⟨_, rfl⟩
    have hst15 := step_i15 e.prog s3; rw [← hs4_eq] at hst15
    obtain ⟨hs4_pc0, hs4_mem0, hs4_run0, hs4_sp0, hs4_x2_0, hs4_regs⟩ := hst15
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 16) := by
      rw [hs4_pc0, hs3_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs4_mem : s4.mem = e.state.mem := by rw [hs4_mem0, hs3_mem]
    have hs4_run : s4.status = .Running := by rw [hs4_run0, hs3_run]
    have hs4_sp : s4.sp = e.state.sp := by rw [hs4_sp0, hs3_sp]
    have hs4_x1 : s4.readReg64 (.gpr 1#5) = addr a.out := by rw [hs4_regs 1#5 (by decide), hs3_x1]
    have hs4_x2 : s4.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (curMax * 2096) := by
      rw [hs4_x2_0, hs3_x2, hs3_x3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur]
      change BitVec.ofNat 64 ((curMax * 2096) % 2 ^ 64) = _
      rw [Nat.mod_eq_of_lt hmul]
    have hs4_kept : ∀ k : BitVec 5, 18 ≤ k.toNat → k.toNat ≤ 30 →
        s4.readReg64 (.gpr k) = e.state.readReg64 (.gpr k) := fun k hk1 hk2 => by
      rw [hs4_regs k (fun h => by subst h; revert hk1; decide), hs3_kept k hk1 hk2]
    have hfetch16 : e.prog.fetchMem s4.mem s4.pc = some i16 := by
      rw [← dec16, hs4_pc, hs4_mem, hprog]
      exact fetch_word_at e.base words0 e.state.mem (hprog ▸ hload) ⟨16, by rw [words0_size]; decide⟩
    obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = e.prog.evalInst i16 s4 := ⟨_, rfl⟩
    have hst16 := step_i16 e.prog s4; rw [← hs5_eq] at hst16
    obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, hs5_x2_0, hs5_c0, hs5_regs⟩ := hst16
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 17) := by
      rw [hs5_pc0, hs4_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs5_mem : s5.mem = e.state.mem := by rw [hs5_mem0, hs4_mem]
    have hs5_run : s5.status = .Running := by rw [hs5_run0, hs4_run]
    have hs5_sp : s5.sp = e.state.sp := by rw [hs5_sp0, hs4_sp]
    have hs5_x1 : s5.readReg64 (.gpr 1#5) = addr a.out := by rw [hs5_regs 1#5 (by decide), hs4_x1]
    have hs5_x2 : s5.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (sidecarFixedBytes + curMax * sidecarBlobBytes) := by
      rw [hs5_x2_0, hs4_x2, show (56#64 : BitVec 64) = BitVec.ofNat 64 56 from rfl]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hmul, Nat.mod_eq_of_lt (by decide : 56 < 2 ^ 64)]
      unfold sidecarFixedBytes sidecarBlobBytes; congr 1; omega
    have hs5_c : s5.pstate.c = decide (2 ^ 64 ≤ sidecarFixedBytes + curMax * sidecarBlobBytes) := by
      rw [hs5_c0, hs4_x2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmul]
      unfold sidecarFixedBytes sidecarBlobBytes; exact decide_eq_decide.mpr (by omega)
    have hs5_kept : ∀ k : BitVec 5, 18 ≤ k.toNat → k.toNat ≤ 30 →
        s5.readReg64 (.gpr k) = e.state.readReg64 (.gpr k) := fun k hk1 hk2 => by
      rw [hs5_regs k (fun h => by subst h; revert hk1; decide), hs4_kept k hk1 hk2]
    have hfetch17 : e.prog.fetchMem s5.mem s5.pc = some i17 := by
      rw [← dec17, hs5_pc, hs5_mem, hprog]
      exact fetch_word_at e.base words0 e.state.mem (hprog ▸ hload) ⟨17, by rw [words0_size]; decide⟩
    obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = e.prog.evalInst i17 s5 := ⟨_, rfl⟩
    have hst17 := step_i17 e.prog s5; rw [← hs6_eq] at hst17
    obtain ⟨hs6_pc0, hs6_mem0, hs6_run0, hs6_sp0, hs6_regs⟩ := hst17
    have hs6_mem : s6.mem = e.state.mem := by rw [hs6_mem0, hs5_mem]
    have hs6_run : s6.status = .Running := by rw [hs6_run0, hs5_run]
    have hs6_sp : s6.sp = e.state.sp := by rw [hs6_sp0, hs5_sp]
    have hs6_kept : ∀ k : BitVec 5, 18 ≤ k.toNat → k.toNat ≤ 30 →
        s6.readReg64 (.gpr k) = e.state.readReg64 (.gpr k) := fun k hk1 hk2 => by
      rw [hs6_regs k, hs5_kept k hk1 hk2]
    by_cases hsum : sidecarFixedBytes + curMax * sidecarBlobBytes < 2 ^ 64
    · have hcf : s5.pstate.c = false := by rw [hs5_c]; exact decide_eq_false (by omega)
      have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 18) := by
        rw [hs6_pc0, hcf]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hs5_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs6_x1 : s6.readReg64 (.gpr 1#5) = addr a.out := by rw [hs6_regs, hs5_x1]
      have hs6_x2 : s6.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (sidecarFixedBytes + curMax * sidecarBlobBytes) := by
        rw [hs6_regs, hs5_x2]
      have hfetch18 : e.prog.fetchMem s6.mem s6.pc = some i18 := by
        rw [← dec18, hs6_pc, hs6_mem, hprog]
        exact fetch_word_at e.base words0 e.state.mem (hprog ▸ hload) ⟨18, by rw [words0_size]; decide⟩
      obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = e.prog.evalInst i18 s6 := ⟨_, rfl⟩
      have hst18 := step_i18 e.prog s6 (addr a.out)
        (BitVec.ofNat 64 (sidecarFixedBytes + curMax * sidecarBlobBytes)) hs6_x1 hs6_x2 (by rw [hs6_mem]; exact hcan_o)
      rw [← hs7_eq] at hst18
      obtain ⟨hs7_pc0, hs7_mem0, hs7_run0, hs7_sp0, hs7_regs⟩ := hst18
      have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 19) := by
        rw [hs7_pc0, hs6_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs7_mem : s7.mem = e.state.mem.write64 (addr a.out)
          (BitVec.ofNat 64 (sidecarFixedBytes + curMax * sidecarBlobBytes)) := by
        rw [hs7_mem0, hs6_mem]
      have hs7_run : s7.status = .Running := by rw [hs7_run0, hs6_run]
      have hs7_sp : s7.sp = e.state.sp := by rw [hs7_sp0, hs6_sp]
      have hs7_kept : ∀ k : BitVec 5, 18 ≤ k.toNat → k.toNat ≤ 30 →
          s7.readReg64 (.gpr k) = e.state.readReg64 (.gpr k) := fun k hk1 hk2 => by
        rw [hs7_regs k, hs6_kept k hk1 hk2]
      have hapart_w : ∀ q, Within a.out 8 q → ¬Within e.prog.base.toNat e.prog.code.length q := by
        intro q hq hcd
        rw [hprog, ofWords_code_length, Array.length_toList] at hcd
        change Within e.base.toNat (4 * words0.size) q at hcd
        apply hdataApart q hq
        unfold Lantern.Proofs.ARM64.Contract.image
        rw [htb]; exact hcd
      have hload7 : e.prog.CodeLoaded s7.mem := by
        rw [hs7_mem]; exact codeLoaded_write64 hfit_o _ hload hapart_w
      have hfetch19 : e.prog.fetchMem s7.mem s7.pc = some i19 := by
        rw [← dec19, hs7_pc, hprog]
        exact fetch_word_at e.base words0 s7.mem (hprog ▸ hload7) ⟨19, by rw [words0_size]; decide⟩
      obtain ⟨s8, hs8_eq⟩ : ∃ s8, s8 = e.prog.evalInst i19 s7 := ⟨_, rfl⟩
      have hst19 := step_i19 e.prog s7; rw [← hs8_eq] at hst19
      obtain ⟨hs8_pc0, hs8_mem0, hs8_run0, hs8_sp0, hs8_x0, hs8_regs⟩ := hst19
      have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 20) := by
        rw [hs8_pc0, hs7_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs8_mem : s8.mem = s7.mem := hs8_mem0
      have hs8_run : s8.status = .Running := by rw [hs8_run0, hs7_run]
      have hs8_sp : s8.sp = e.state.sp := by rw [hs8_sp0, hs7_sp]
      have hs8_x30 : s8.readReg64 (.gpr 30#5) = ret e := by
        rw [hs8_regs 30#5 (by decide)]; exact hs7_kept 30#5 (by decide) (by decide)
      have hs8_kept : ∀ k : BitVec 5, 18 ≤ k.toNat → k.toNat ≤ 30 →
          s8.readReg64 (.gpr k) = e.state.readReg64 (.gpr k) := fun k hk1 hk2 => by
        rw [hs8_regs k (fun h => by subst h; revert hk1; decide), hs7_kept k hk1 hk2]
      have hfetch20 : e.prog.fetchMem s8.mem s8.pc = some i20 := by
        rw [← dec20, hs8_pc, hs8_mem, hprog]
        exact fetch_word_at e.base words0 s7.mem (hprog ▸ hload7) ⟨20, by rw [words0_size]; decide⟩
      obtain ⟨s9, hs9_eq⟩ : ∃ s9, s9 = e.prog.evalInst i20 s8 := ⟨_, rfl⟩
      have hst20 := step_ret e.prog s8 i20 (Or.inl rfl) (ret e) hs8_x30
      rw [← hs9_eq] at hst20
      obtain ⟨hs9_pc, hs9_mem, hs9_run, hs9_sp, hs9_regs⟩ := hst20
      have hwalk : DWalk e.prog e.mkEvent 0 s s9
          [e.mkEvent i12 s, e.mkEvent i13 s1, e.mkEvent i14 s2, e.mkEvent i15 s3,
           e.mkEvent i16 s4, e.mkEvent i17 s5, e.mkEvent i18 s6, e.mkEvent i19 s7, e.mkEvent i20 s8] :=
        dwalk_flat_step_eq hrun hfetch12 rfl rfl hs1_eq
          (dwalk_flat_step_eq hs1_run hfetch13 rfl rfl hs2_eq
          (dwalk_flat_step_eq hs2_run hfetch14 rfl rfl hs3_eq
          (dwalk_flat_step_eq hs3_run hfetch15 rfl rfl hs4_eq
          (dwalk_flat_step_eq hs4_run hfetch16 rfl rfl hs5_eq
          (dwalk_flat_step_eq hs5_run hfetch17 rfl rfl hs6_eq
          (dwalk_flat_step_eq hs6_run hfetch18 rfl rfl hs7_eq
          (dwalk_flat_step_eq hs7_run hfetch19 rfl rfl hs8_eq
            (by rw [hs9_eq]; exact DWalk.last hs8_run hfetch20 rfl (by rw [← hs9_eq, hs9_run]; exact hs8_run)))))))))
      refine ⟨s9, _, hwalk, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [hsum, ↓reduceIte]
        have hmem9 : s9.mem = e.state.mem.write64 (addr a.out)
            (BitVec.ofNat 64 (sidecarFixedBytes + curMax * sidecarBlobBytes)) := by
          rw [hs9_mem, hs8_mem, hs7_mem]
        refine ⟨?_, ?_, hmem9⟩
        · rw [show argReg 0 = .gpr 0#5 from rfl, hs9_regs, hs8_x0]; rfl
        · rw [hmem9]
          have hholds := holdsU64_write64 e.state.mem a.out
            (BitVec.ofNat 64 (sidecarFixedBytes + curMax * sidecarBlobBytes)) hfit_o
          rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum] at hholds
      · simp only [hsum, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
          hmk, mkEv, dataAccesses, evalAddrMode, hs6_x1, BitVec.add_zero, Arm64.MemWidth.bytes]
      · intro ev hev
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hmk, mkEv, callTarget]
      · intro ev hev
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [hmk, mkEv, hsp, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp, hs7_sp, hs8_sp]
      · refine ⟨hs9_pc, by rw [hs9_sp, hs8_sp], fun k hk1 hk2 => ?_, ?_⟩
        · simp only [argReg]
          rw [hs9_regs, hs8_kept (BitVec.ofNat 5 k)
            (by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)]; omega)
            (by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)]; omega)]
        · rw [show argReg 18 = .gpr 18#5 from rfl, hs9_regs]; exact hs8_kept 18#5 (by decide) (by decide)
      · simp [hmul, hsum]
    · have hct : s5.pstate.c = true := by rw [hs5_c]; exact decide_eq_true (by omega)
      have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 21) := by
        rw [hs6_pc0, hct]; simp only [↓reduceIte]
        rw [hs5_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hfetch21 : e.prog.fetchMem s6.mem s6.pc = some i21 := by
        rw [← dec21, hs6_pc, hs6_mem, hprog]
        exact fetch_word_at e.base words0 e.state.mem (hprog ▸ hload) ⟨21, by rw [words0_size]; decide⟩
      obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = e.prog.evalInst i21 s6 := ⟨_, rfl⟩
      have hst21 := step_i21 e.prog s6; rw [← hs7_eq] at hst21
      obtain ⟨hs7_pc0, hs7_mem0, hs7_run0, hs7_sp0, hs7_x0, hs7_regs⟩ := hst21
      have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 22) := by
        rw [hs7_pc0, hs6_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs7_mem : s7.mem = e.state.mem := by rw [hs7_mem0, hs6_mem]
      have hs7_run : s7.status = .Running := by rw [hs7_run0, hs6_run]
      have hs7_sp : s7.sp = e.state.sp := by rw [hs7_sp0, hs6_sp]
      have hs7_x30 : s7.readReg64 (.gpr 30#5) = ret e := by
        rw [hs7_regs 30#5 (by decide)]; exact hs6_kept 30#5 (by decide) (by decide)
      have hs7_kept : ∀ k : BitVec 5, 18 ≤ k.toNat → k.toNat ≤ 30 →
          s7.readReg64 (.gpr k) = e.state.readReg64 (.gpr k) := fun k hk1 hk2 => by
        rw [hs7_regs k (fun h => by subst h; revert hk1; decide), hs6_kept k hk1 hk2]
      have hfetch22 : e.prog.fetchMem s7.mem s7.pc = some i22 := by
        rw [← dec22, hs7_pc, hs7_mem, hprog]
        exact fetch_word_at e.base words0 e.state.mem (hprog ▸ hload) ⟨22, by rw [words0_size]; decide⟩
      obtain ⟨s8, hs8_eq⟩ : ∃ s8, s8 = e.prog.evalInst i22 s7 := ⟨_, rfl⟩
      have hst22 := step_ret e.prog s7 i22 (Or.inr rfl) (ret e) hs7_x30
      rw [← hs8_eq] at hst22
      obtain ⟨hs8_pc, hs8_mem, hs8_run, hs8_sp, hs8_regs⟩ := hst22
      have hwalk : DWalk e.prog e.mkEvent 0 s s8
          [e.mkEvent i12 s, e.mkEvent i13 s1, e.mkEvent i14 s2, e.mkEvent i15 s3,
           e.mkEvent i16 s4, e.mkEvent i17 s5, e.mkEvent i21 s6, e.mkEvent i22 s7] :=
        dwalk_flat_step_eq hrun hfetch12 rfl rfl hs1_eq
          (dwalk_flat_step_eq hs1_run hfetch13 rfl rfl hs2_eq
          (dwalk_flat_step_eq hs2_run hfetch14 rfl rfl hs3_eq
          (dwalk_flat_step_eq hs3_run hfetch15 rfl rfl hs4_eq
          (dwalk_flat_step_eq hs4_run hfetch16 rfl rfl hs5_eq
          (dwalk_flat_step_eq hs5_run hfetch17 rfl rfl hs6_eq
          (dwalk_flat_step_eq hs6_run hfetch21 rfl rfl hs7_eq
            (by rw [hs8_eq]; exact DWalk.last hs7_run hfetch22 rfl (by rw [← hs8_eq, hs8_run]; exact hs7_run))))))))
      refine ⟨s8, _, hwalk, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [hsum, ↓reduceIte]
        refine ⟨?_, by rw [hs8_mem, hs7_mem]⟩
        rw [show argReg 0 = .gpr 0#5 from rfl, hs8_regs, hs7_x0]; rfl
      · simp only [hsum, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          hmk, mkEv, dataAccesses]
      · intro ev hev
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hmk, mkEv, callTarget]
      · intro ev hev
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [hmk, mkEv, hsp, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp, hs7_sp]
      · refine ⟨hs8_pc, by rw [hs8_sp, hs7_sp], fun k hk1 hk2 => ?_, ?_⟩
        · simp only [argReg]
          rw [hs8_regs, hs7_kept (BitVec.ofNat 5 k)
            (by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)]; omega)
            (by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)]; omega)]
        · rw [show argReg 18 = .gpr 18#5 from rfl, hs8_regs]; exact hs7_kept 18#5 (by decide) (by decide)
      · simp [hmul, hsum]
  · have hx4_nz : s2.readReg64 (.gpr 4#5) ≠ 0#64 := by
      rw [hs2_x4, ne_eq, hhz]; exact hmul
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 21) := by
      rw [hs3_pc0]; simp only [hx4_nz, ne_eq, not_false_eq_true, ↓reduceIte]
      rw [hs2_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hfetch21 : e.prog.fetchMem s3.mem s3.pc = some i21 := by
      rw [← dec21, hs3_pc, hs3_mem, hprog]
      exact fetch_word_at e.base words0 e.state.mem (hprog ▸ hload) ⟨21, by rw [words0_size]; decide⟩
    obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = e.prog.evalInst i21 s3 := ⟨_, rfl⟩
    have hst21 := step_i21 e.prog s3; rw [← hs4_eq] at hst21
    obtain ⟨hs4_pc0, hs4_mem0, hs4_run0, hs4_sp0, hs4_x0, hs4_regs⟩ := hst21
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 22) := by
      rw [hs4_pc0, hs3_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs4_mem : s4.mem = e.state.mem := by rw [hs4_mem0, hs3_mem]
    have hs4_run : s4.status = .Running := by rw [hs4_run0, hs3_run]
    have hs4_sp : s4.sp = e.state.sp := by rw [hs4_sp0, hs3_sp]
    have hs4_x30 : s4.readReg64 (.gpr 30#5) = ret e := by
      rw [hs4_regs 30#5 (by decide)]; exact hs3_kept 30#5 (by decide) (by decide)
    have hs4_kept : ∀ k : BitVec 5, 18 ≤ k.toNat → k.toNat ≤ 30 →
        s4.readReg64 (.gpr k) = e.state.readReg64 (.gpr k) := fun k hk1 hk2 => by
      rw [hs4_regs k (fun h => by subst h; revert hk1; decide), hs3_kept k hk1 hk2]
    have hfetch22 : e.prog.fetchMem s4.mem s4.pc = some i22 := by
      rw [← dec22, hs4_pc, hs4_mem, hprog]
      exact fetch_word_at e.base words0 e.state.mem (hprog ▸ hload) ⟨22, by rw [words0_size]; decide⟩
    obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = e.prog.evalInst i22 s4 := ⟨_, rfl⟩
    have hst22 := step_ret e.prog s4 i22 (Or.inr rfl) (ret e) hs4_x30
    rw [← hs5_eq] at hst22
    obtain ⟨hs5_pc, hs5_mem, hs5_run, hs5_sp, hs5_regs⟩ := hst22
    have hwalk : DWalk e.prog e.mkEvent 0 s s5
        [e.mkEvent i12 s, e.mkEvent i13 s1, e.mkEvent i14 s2, e.mkEvent i21 s3, e.mkEvent i22 s4] :=
      dwalk_flat_step_eq hrun hfetch12 rfl rfl hs1_eq
        (dwalk_flat_step_eq hs1_run hfetch13 rfl rfl hs2_eq
        (dwalk_flat_step_eq hs2_run hfetch14 rfl rfl hs3_eq
        (dwalk_flat_step_eq hs3_run hfetch21 rfl rfl hs4_eq
          (by rw [hs5_eq]; exact DWalk.last hs4_run hfetch22 rfl (by rw [← hs5_eq, hs5_run]; exact hs4_run)))))
    have hsum : ¬(sidecarFixedBytes + curMax * sidecarBlobBytes < 2 ^ 64) := by
      unfold sidecarFixedBytes sidecarBlobBytes; omega
    refine ⟨s5, _, hwalk, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hsum, ↓reduceIte]
      refine ⟨?_, by rw [hs5_mem, hs4_mem]⟩
      rw [show argReg 0 = .gpr 0#5 from rfl, hs5_regs, hs4_x0]; rfl
    · simp only [hsum, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        hmk, mkEv, dataAccesses]
    · intro ev hev
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl <;> simp [hmk, mkEv, callTarget]
    · intro ev hev
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl <;>
        simp [hmk, mkEv, hsp, hs1_sp, hs2_sp, hs3_sp, hs4_sp]
    · refine ⟨hs5_pc, by rw [hs5_sp, hs4_sp], fun k hk1 hk2 => ?_, ?_⟩
      · simp only [argReg]
        rw [hs5_regs, hs4_kept (BitVec.ofNat 5 k)
          (by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)]; omega)
          (by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)]; omega)]
      · rw [show argReg 18 = .gpr 18#5 from rfl, hs5_regs]; exact hs4_kept 18#5 (by decide) (by decide)
    · simp [hmul]

/-! ### Loop Proof (from 0x18 / word 6) -/

private def loopAccesses (cfg idx : Nat) : Nat → List DataAccess
  | 0 => []
  | rem + 1 => ⟨false, addr (cfg + blobScheduleOffset + 16 * idx + 8), 8⟩ :: loopAccesses cfg (idx + 1) rem

private theorem loopAccesses_addr_within {cfg idx rem : Nat}
    (hfit : Fits cfg configSize) (hbound : idx + rem ≤ blobScheduleMax)
    {acc : DataAccess} (ha : acc ∈ loopAccesses cfg idx rem) :
    acc.write = false ∧ acc.bytes = 8 ∧
      ∀ k, k < 8 → Within cfg configSize (acc.address + BitVec.ofNat 64 k) := by
  induction rem generalizing idx with
  | zero => simp [loopAccesses] at ha
  | succ rem ih =>
    simp only [loopAccesses, List.mem_cons] at ha
    rcases ha with rfl | hrest
    · refine ⟨rfl, rfl, fun k hk => ?_⟩
      unfold Fits at hfit; unfold Within; dsimp only [Lantern.Reference.addr]
      unfold blobScheduleOffset blobScheduleMax configSize at *
      have hidx : idx < 32 := by omega
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : cfg + 408 + 16 * idx + 8 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : cfg + 408 + 16 * idx + 8 + k < 2 ^ 64)]
      omega
    · exact ih (by omega) hrest

private theorem loop_step (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hprog : e.prog = Arm64.Program.ofWords e.base words0.toList)
    (hmk : e.mkEvent = mkEv)
    (hload : e.prog.CodeLoaded e.state.mem)
    (hfit_c : Fits a.config configSize)
    (rem idx curMax : Nat) (s : Arm64.State)
    (hcan_entry : e.state.mem.canRead (addr (a.config + blobScheduleOffset + 16 * idx + 8)) 8 = true)
    (hm_eq : ∀ p, e.state.mem.read8 p = m p)
    (hrem_lt : rem + 1 ≤ blobScheduleMax)
    (hidx_bound : idx + (rem + 1) ≤ blobScheduleMax)
    (hcur : curMax < 2 ^ 64)
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * 6))
    (hmem : s.mem = e.state.mem)
    (hx1 : s.readReg64 (.gpr 1#5) = addr a.out)
    (hx2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 curMax)
    (hx3 : s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (rem + 1))
    (hx4 : s.readReg64 (.gpr 4#5) = addr (a.config + blobScheduleOffset + 16 * idx + 8))
    (hsp : s.sp = e.state.sp)
    (hkept : ∀ k : BitVec 5, 18 ≤ k.toNat → k.toNat ≤ 30 →
      s.readReg64 (.gpr k) = e.state.readReg64 (.gpr k)) :
    let nxtMax := if curMax < blobEntryLimit m a.config idx then blobEntryLimit m a.config idx else curMax
    ∃ (s6 : Arm64.State) (evs : List Event),
      evs.length = 6 ∧
      (∀ t rest, DWalk e.prog e.mkEvent 0 s6 t rest → DWalk e.prog e.mkEvent 0 s t (evs ++ rest)) ∧
      evs.flatMap Event.accesses = [⟨false, addr (a.config + blobScheduleOffset + 16 * idx + 8), 8⟩] ∧
      (∀ ev ∈ evs, ev.target = none) ∧
      (∀ ev ∈ evs, ev.low = e.state.sp) ∧
      nxtMax < 2 ^ 64 ∧
      s6.status = .Running ∧
      s6.pc = e.base + BitVec.ofNat 64 (4 * 6) ∧
      s6.mem = e.state.mem ∧
      s6.readReg64 (.gpr 1#5) = addr a.out ∧
      s6.readReg64 (.gpr 2#5) = BitVec.ofNat 64 nxtMax ∧
      s6.readReg64 (.gpr 3#5) = BitVec.ofNat 64 rem ∧
      s6.readReg64 (.gpr 4#5) = addr (a.config + blobScheduleOffset + 16 * (idx + 1) + 8) ∧
      s6.sp = e.state.sp ∧
      (∀ k : BitVec 5, 18 ≤ k.toNat → k.toNat ≤ 30 →
        s6.readReg64 (.gpr k) = e.state.readReg64 (.gpr k)) := by
  intro nxtMax
  have hfetch6 : e.prog.fetchMem s.mem s.pc = some i6 := by
    rw [← dec6, hpc, hmem, hprog]
    exact fetch_word_at e.base words0 e.state.mem (hprog ▸ hload) ⟨6, by rw [words0_size]; decide⟩
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst i6 s := ⟨_, rfl⟩
  have hst6 := step_i6 e.prog s; rw [← hs1_eq] at hst6
  obtain ⟨hs1_pc0, hs1_mem0, hs1_run0, hs1_sp0, _, hs1_regs⟩ := hst6
  have hx3_nz : (s.readReg64 (.gpr 3#5) == 0#64) = false := by
    rw [hx3]; simp only [beq_eq_false_iff_ne, ne_eq]
    intro h
    have hn := congrArg BitVec.toNat h
    have hlt64 : rem + 1 < 2 ^ 64 := by unfold blobScheduleMax at hrem_lt; omega
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at hn
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 7) := by
    rw [hs1_pc0, hx3_nz]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hpc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs1_mem : s1.mem = e.state.mem := by rw [hs1_mem0, hmem]
  have hs1_run : s1.status = .Running := by rw [hs1_run0, hrun]
  have hs1_sp : s1.sp = e.state.sp := by rw [hs1_sp0, hsp]
  have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr a.out := by rw [hs1_regs, hx1]
  have hs1_x2 : s1.readReg64 (.gpr 2#5) = BitVec.ofNat 64 curMax := by rw [hs1_regs, hx2]
  have hs1_x3 : s1.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (rem + 1) := by rw [hs1_regs, hx3]
  have hs1_x4 : s1.readReg64 (.gpr 4#5) = addr (a.config + blobScheduleOffset + 16 * idx + 8) := by
    rw [hs1_regs, hx4]
  have hs1_kept : ∀ k : BitVec 5, 18 ≤ k.toNat → k.toNat ≤ 30 →
      s1.readReg64 (.gpr k) = e.state.readReg64 (.gpr k) := fun k hk1 hk2 => by
    rw [hs1_regs k, hkept k hk1 hk2]
  have hfetch7 : e.prog.fetchMem s1.mem s1.pc = some i7 := by
    rw [← dec7, hs1_pc, hs1_mem, hprog]
    exact fetch_word_at e.base words0 e.state.mem (hprog ▸ hload) ⟨7, by rw [words0_size]; decide⟩
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = e.prog.evalInst i7 s1 := ⟨_, rfl⟩
  have hst7 := step_i7 e.prog s1 (by rw [hs1_mem, hs1_x4]; exact hcan_entry)
  rw [← hs2_eq] at hst7
  obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, _, hs2_x4_0, hs2_x5_0, hs2_regs⟩ := hst7
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 8) := by
    rw [hs2_pc0, hs1_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs2_mem : s2.mem = e.state.mem := by rw [hs2_mem0, hs1_mem]
  have hs2_run : s2.status = .Running := by rw [hs2_run0, hs1_run]
  have hs2_sp : s2.sp = e.state.sp := by rw [hs2_sp0, hs1_sp]
  have hs2_x1 : s2.readReg64 (.gpr 1#5) = addr a.out := by rw [hs2_regs 1#5 (by decide) (by decide), hs1_x1]
  have hs2_x2 : s2.readReg64 (.gpr 2#5) = BitVec.ofNat 64 curMax := by rw [hs2_regs 2#5 (by decide) (by decide), hs1_x2]
  have hs2_x3 : s2.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (rem + 1) := by rw [hs2_regs 3#5 (by decide) (by decide), hs1_x3]
  have hs2_x4 : s2.readReg64 (.gpr 4#5) = addr (a.config + blobScheduleOffset + 16 * (idx + 1) + 8) := by
    rw [hs2_x4_0, hs1_x4]
    apply BitVec.eq_of_toNat_eq
    unfold Fits at hfit_c; unfold blobScheduleOffset blobScheduleMax configSize at *
    have hidx32 : idx < 32 := by omega
    simp only [Lantern.Reference.addr, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.config + 408 + 16 * idx + 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.config + 408 + 16 * (idx + 1) + 8 < 2 ^ 64)]
    omega
  have hfit_entry : Fits (a.config + blobScheduleOffset + 16 * idx + 8) 8 := by
    unfold Fits at hfit_c ⊢; unfold blobScheduleOffset blobScheduleMax configSize at *; omega
  have hlim_lt : blobEntryLimit m a.config idx < 2 ^ 64 := ComputeMaxDataColumnSidecarSize.u64At_lt m _
  have hs2_x5 : s2.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (blobEntryLimit m a.config idx) := by
    rw [hs2_x5_0, hs1_mem, hs1_x4]
    exact read64_eq_u64At e.state.mem m hm_eq (a.config + blobScheduleOffset + 16 * idx + 8) hfit_entry
  have hs2_kept : ∀ k : BitVec 5, 18 ≤ k.toNat → k.toNat ≤ 30 →
      s2.readReg64 (.gpr k) = e.state.readReg64 (.gpr k) := fun k hk1 hk2 => by
    rw [hs2_regs k (fun h => by subst h; revert hk1; decide) (fun h => by subst h; revert hk1; decide), hs1_kept k hk1 hk2]
  have hfetch8 : e.prog.fetchMem s2.mem s2.pc = some i8 := by
    rw [← dec8, hs2_pc, hs2_mem, hprog]
    exact fetch_word_at e.base words0 e.state.mem (hprog ▸ hload) ⟨8, by rw [words0_size]; decide⟩
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = e.prog.evalInst i8 s2 := ⟨_, rfl⟩
  have hst8 := step_i8 e.prog s2; rw [← hs3_eq] at hst8
  obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, hs3_ps0, hs3_regs⟩ := hst8
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 9) := by
    rw [hs3_pc0, hs2_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs3_mem : s3.mem = e.state.mem := by rw [hs3_mem0, hs2_mem]
  have hs3_run : s3.status = .Running := by rw [hs3_run0, hs2_run]
  have hs3_sp : s3.sp = e.state.sp := by rw [hs3_sp0, hs2_sp]
  have hs3_x1 : s3.readReg64 (.gpr 1#5) = addr a.out := by rw [hs3_regs, hs2_x1]
  have hs3_x2 : s3.readReg64 (.gpr 2#5) = BitVec.ofNat 64 curMax := by rw [hs3_regs, hs2_x2]
  have hs3_x3 : s3.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (rem + 1) := by rw [hs3_regs, hs2_x3]
  have hs3_x4 : s3.readReg64 (.gpr 4#5) = addr (a.config + blobScheduleOffset + 16 * (idx + 1) + 8) := by
    rw [hs3_regs, hs2_x4]
  have hs3_x5 : s3.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (blobEntryLimit m a.config idx) := by
    rw [hs3_regs, hs2_x5]
  have hs3_hi : ConditionHolds .HI s3.pstate = decide (curMax < blobEntryLimit m a.config idx) := by
    rw [hs3_ps0, condHolds_hi_sub, hs2_x5, hs2_x2, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hcur, Nat.mod_eq_of_lt hlim_lt]
  have hs3_kept : ∀ k : BitVec 5, 18 ≤ k.toNat → k.toNat ≤ 30 →
      s3.readReg64 (.gpr k) = e.state.readReg64 (.gpr k) := fun k hk1 hk2 => by
    rw [hs3_regs, hs2_kept k hk1 hk2]
  have hfetch9 : e.prog.fetchMem s3.mem s3.pc = some i9 := by
    rw [← dec9, hs3_pc, hs3_mem, hprog]
    exact fetch_word_at e.base words0 e.state.mem (hprog ▸ hload) ⟨9, by rw [words0_size]; decide⟩
  obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = e.prog.evalInst i9 s3 := ⟨_, rfl⟩
  have hst9 := step_i9 e.prog s3; rw [← hs4_eq] at hst9
  obtain ⟨hs4_pc0, hs4_mem0, hs4_run0, hs4_sp0, _, hs4_x2_0, hs4_regs⟩ := hst9
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 10) := by
    rw [hs4_pc0, hs3_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs4_mem : s4.mem = e.state.mem := by rw [hs4_mem0, hs3_mem]
  have hs4_run : s4.status = .Running := by rw [hs4_run0, hs3_run]
  have hs4_sp : s4.sp = e.state.sp := by rw [hs4_sp0, hs3_sp]
  have hs4_x1 : s4.readReg64 (.gpr 1#5) = addr a.out := by rw [hs4_regs 1#5 (by decide), hs3_x1]
  have hs4_x2 : s4.readReg64 (.gpr 2#5) = BitVec.ofNat 64 nxtMax := by
    rw [hs4_x2_0, hs3_hi, hs3_x5, hs3_x2]
    by_cases hc : curMax < blobEntryLimit m a.config idx
    · simp [nxtMax, hc]
    · simp [nxtMax, hc]
  have hs4_x3 : s4.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (rem + 1) := by rw [hs4_regs 3#5 (by decide), hs3_x3]
  have hs4_x4 : s4.readReg64 (.gpr 4#5) = addr (a.config + blobScheduleOffset + 16 * (idx + 1) + 8) := by
    rw [hs4_regs 4#5 (by decide), hs3_x4]
  have hs4_kept : ∀ k : BitVec 5, 18 ≤ k.toNat → k.toNat ≤ 30 →
      s4.readReg64 (.gpr k) = e.state.readReg64 (.gpr k) := fun k hk1 hk2 => by
    rw [hs4_regs k (fun h => by subst h; revert hk1; decide), hs3_kept k hk1 hk2]
  have hfetch10 : e.prog.fetchMem s4.mem s4.pc = some i10 := by
    rw [← dec10, hs4_pc, hs4_mem, hprog]
    exact fetch_word_at e.base words0 e.state.mem (hprog ▸ hload) ⟨10, by rw [words0_size]; decide⟩
  obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = e.prog.evalInst i10 s4 := ⟨_, rfl⟩
  have hst10 := step_i10 e.prog s4; rw [← hs5_eq] at hst10
  obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, _, hs5_x3_0, hs5_regs⟩ := hst10
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 11) := by
    rw [hs5_pc0, hs4_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs5_mem : s5.mem = e.state.mem := by rw [hs5_mem0, hs4_mem]
  have hs5_run : s5.status = .Running := by rw [hs5_run0, hs4_run]
  have hs5_sp : s5.sp = e.state.sp := by rw [hs5_sp0, hs4_sp]
  have hs5_x1 : s5.readReg64 (.gpr 1#5) = addr a.out := by rw [hs5_regs 1#5 (by decide), hs4_x1]
  have hs5_x2 : s5.readReg64 (.gpr 2#5) = BitVec.ofNat 64 nxtMax := by rw [hs5_regs 2#5 (by decide), hs4_x2]
  have hs5_x3 : s5.readReg64 (.gpr 3#5) = BitVec.ofNat 64 rem := by
    rw [hs5_x3_0, hs4_x3]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by
      simp only [BitVec.le_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold blobScheduleMax at hrem_lt; omega : rem + 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64)]
      omega)]
    simp only [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold blobScheduleMax at hrem_lt; omega : rem + 1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by unfold blobScheduleMax at hrem_lt; omega : rem < 2 ^ 64)]
    omega
  have hs5_x4 : s5.readReg64 (.gpr 4#5) = addr (a.config + blobScheduleOffset + 16 * (idx + 1) + 8) := by
    rw [hs5_regs 4#5 (by decide), hs4_x4]
  have hs5_kept : ∀ k : BitVec 5, 18 ≤ k.toNat → k.toNat ≤ 30 →
      s5.readReg64 (.gpr k) = e.state.readReg64 (.gpr k) := fun k hk1 hk2 => by
    rw [hs5_regs k (fun h => by subst h; revert hk1; decide), hs4_kept k hk1 hk2]
  have hfetch11 : e.prog.fetchMem s5.mem s5.pc = some i11 := by
    rw [← dec11, hs5_pc, hs5_mem, hprog]
    exact fetch_word_at e.base words0 e.state.mem (hprog ▸ hload) ⟨11, by rw [words0_size]; decide⟩
  obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = e.prog.evalInst i11 s5 := ⟨_, rfl⟩
  have hst11 := step_i11 e.prog s5; rw [← hs6_eq] at hst11
  obtain ⟨hs6_pc0, hs6_mem0, hs6_run0, hs6_sp0, _, hs6_regs⟩ := hst11
  have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 6) := by
    rw [hs6_pc0, hs5_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs6_mem : s6.mem = e.state.mem := by rw [hs6_mem0, hs5_mem]
  have hs6_run : s6.status = .Running := by rw [hs6_run0, hs5_run]
  have hs6_sp : s6.sp = e.state.sp := by rw [hs6_sp0, hs5_sp]
  have hs6_x1 : s6.readReg64 (.gpr 1#5) = addr a.out := by rw [hs6_regs, hs5_x1]
  have hs6_x2 : s6.readReg64 (.gpr 2#5) = BitVec.ofNat 64 nxtMax := by rw [hs6_regs, hs5_x2]
  have hs6_x3 : s6.readReg64 (.gpr 3#5) = BitVec.ofNat 64 rem := by rw [hs6_regs, hs5_x3]
  have hs6_x4 : s6.readReg64 (.gpr 4#5) = addr (a.config + blobScheduleOffset + 16 * (idx + 1) + 8) := by
    rw [hs6_regs, hs5_x4]
  have hs6_kept : ∀ k : BitVec 5, 18 ≤ k.toNat → k.toNat ≤ 30 →
      s6.readReg64 (.gpr k) = e.state.readReg64 (.gpr k) := fun k hk1 hk2 => by
    rw [hs6_regs, hs5_kept k hk1 hk2]
  have hnxt_lt : nxtMax < 2 ^ 64 := by dsimp [nxtMax]; split; exact hlim_lt; exact hcur
  let evs := [e.mkEvent i6 s, e.mkEvent i7 s1, e.mkEvent i8 s2,
              e.mkEvent i9 s3, e.mkEvent i10 s4, e.mkEvent i11 s5]
  refine ⟨s6, evs, rfl, ?_, ?_, ?_, ?_, hnxt_lt, hs6_run, hs6_pc, hs6_mem,
    hs6_x1, hs6_x2, hs6_x3, hs6_x4, hs6_sp, hs6_kept⟩
  · intro t rest hrest
    exact dwalk_flat_step_eq hrun hfetch6 rfl rfl hs1_eq
      (dwalk_flat_step_eq hs1_run hfetch7 rfl rfl hs2_eq
      (dwalk_flat_step_eq hs2_run hfetch8 rfl rfl hs3_eq
      (dwalk_flat_step_eq hs3_run hfetch9 rfl rfl hs4_eq
      (dwalk_flat_step_eq hs4_run hfetch10 rfl rfl hs5_eq
      (dwalk_flat_step_eq hs5_run hfetch11 rfl rfl hs6_eq hrest)))))
  · simp only [evs, List.flatMap_cons, List.flatMap_nil, List.append_nil, hmk, mkEv,
      dataAccesses, evalAddrMode, hs1_x4, Arm64.MemWidth.bytes]
    rfl
  · intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hmk, mkEv, callTarget]
  · intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hmk, mkEv, hsp, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp]

private theorem loop_eval (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hprog : e.prog = Arm64.Program.ofWords e.base words0.toList)
    (htb : e.textBytes = 4 * words0.size)
    (hmk : e.mkEvent = mkEv)
    (hload : e.prog.CodeLoaded e.state.mem)
    (hfit_c : Fits a.config configSize)
    (hfit_o : Fits a.out 8)
    (hdataApart : ∀ p, spec.writable m a p → ¬image e p)
    (hreadPerm : ∀ p, spec.readable m a p → e.state.mem.canRead p 1 = true)
    (hcan_o : e.state.mem.canWrite (addr a.out) 8 = true)
    (hm_eq : ∀ p, e.state.mem.read8 p = m p) :
    ∀ (rem idx curMax : Nat) (s : Arm64.State),
      idx + rem = blobScheduleCount m a.config →
      blobScheduleCount m a.config ≤ blobScheduleMax →
      curMax < 2 ^ 64 →
      s.status = .Running →
      s.pc = e.base + BitVec.ofNat 64 (4 * 6) →
      s.mem = e.state.mem →
      s.readReg64 (.gpr 1#5) = addr a.out →
      s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 curMax →
      s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 rem →
      s.readReg64 (.gpr 4#5) = addr (a.config + blobScheduleOffset + 16 * idx + 8) →
      s.sp = e.state.sp →
      (∀ k : BitVec 5, 18 ≤ k.toNat → k.toNat ≤ 30 →
        s.readReg64 (.gpr k) = e.state.readReg64 (.gpr k)) →
      ∃ f evs, DWalk e.prog e.mkEvent 0 s f evs ∧
        (if sidecarFixedBytes + scanMaxBlobs m a.config idx rem curMax * sidecarBlobBytes < 2 ^ 64 then
           (f.readReg64 (argReg 0)).toNat = Status.OK ∧
           HoldsU64 (fun p => f.mem.read8 p) a.out (sidecarFixedBytes + scanMaxBlobs m a.config idx rem curMax * sidecarBlobBytes) ∧
           f.mem = e.state.mem.write64 (addr a.out)
             (BitVec.ofNat 64 (sidecarFixedBytes + scanMaxBlobs m a.config idx rem curMax * sidecarBlobBytes))
         else
           (f.readReg64 (argReg 0)).toNat = Status.INVALID_OVERFLOW ∧
           f.mem = e.state.mem) ∧
        evs.flatMap Event.accesses =
          loopAccesses a.config idx rem ++
            (if sidecarFixedBytes + scanMaxBlobs m a.config idx rem curMax * sidecarBlobBytes < 2 ^ 64 then
               [⟨true, addr a.out, 8⟩]
             else []) ∧
        (∀ ev ∈ evs, ev.target = none) ∧
        (∀ ev ∈ evs, ev.low = e.state.sp) ∧
        Returned e f ∧
        evs.length = 6 * rem + 1 +
          (if scanMaxBlobs m a.config idx rem curMax * 2096 < 2 ^ 64 then
            (if sidecarFixedBytes + scanMaxBlobs m a.config idx rem curMax * sidecarBlobBytes < 2 ^ 64 then 9 else 8)
           else 5) := by
  intro rem
  induction rem with
  | zero =>
    intro idx curMax s _ _ hcur hrun hpc hmem hx1 hx2 hx3 _ hsp hkept
    have hfetch6 : e.prog.fetchMem s.mem s.pc = some i6 := by
      rw [← dec6, hpc, hmem, hprog]
      exact fetch_word_at e.base words0 e.state.mem (hprog ▸ hload) ⟨6, by rw [words0_size]; decide⟩
    obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst i6 s := ⟨_, rfl⟩
    have hst6 := step_i6 e.prog s; rw [← hs1_eq] at hst6
    obtain ⟨hs1_pc0, hs1_mem0, hs1_run0, hs1_sp0, _, hs1_regs⟩ := hst6
    have hx3_z : (s.readReg64 (.gpr 3#5) == 0#64) = true := by rw [hx3]; rfl
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 12) := by
      rw [hs1_pc0, hx3_z]; simp only [↓reduceIte]
      rw [hpc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs1_mem : s1.mem = e.state.mem := by rw [hs1_mem0, hmem]
    have hs1_run : s1.status = .Running := by rw [hs1_run0, hrun]
    have hs1_sp : s1.sp = e.state.sp := by rw [hs1_sp0, hsp]
    have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr a.out := by rw [hs1_regs, hx1]
    have hs1_x2 : s1.readReg64 (.gpr 2#5) = BitVec.ofNat 64 curMax := by rw [hs1_regs, hx2]
    have hs1_kept : ∀ k : BitVec 5, 18 ≤ k.toNat → k.toNat ≤ 30 →
        s1.readReg64 (.gpr k) = e.state.readReg64 (.gpr k) := fun k hk1 hk2 => by
      rw [hs1_regs k, hkept k hk1 hk2]
    obtain ⟨f, evs, hwalk, hres, hacc, hca, hsp_e, hret, hlen⟩ :=
      epilogue_eval e m a hprog htb hmk hload hfit_o hdataApart hcan_o
        curMax hcur s1 hs1_run hs1_pc hs1_mem hs1_x1 hs1_x2 hs1_sp hs1_kept
    refine ⟨f, e.mkEvent i6 s :: evs, dwalk_flat_step_eq hrun hfetch6 rfl rfl hs1_eq hwalk,
      ?_, ?_, ?_, ?_, hret, ?_⟩
    · dsimp only [scanMaxBlobs]; exact hres
    · simp only [loopAccesses, List.nil_append, List.flatMap_cons, hmk, mkEv, dataAccesses]
      dsimp only [scanMaxBlobs]; exact hacc
    · intro ev hev
      rcases List.mem_cons.mp hev with rfl | hrest
      · simp [hmk, mkEv, callTarget]
      · exact hca ev hrest
    · intro ev hev
      rcases List.mem_cons.mp hev with rfl | hrest
      · simp [hmk, mkEv, hsp]
      · exact hsp_e ev hrest
    · rw [List.length_cons, hlen]; dsimp only [scanMaxBlobs]; rw [Nat.mul_zero, Nat.zero_add, Nat.add_comm 1]; rfl
  | succ rem ih =>
    intro idx curMax s hidx hcnt hcur hrun hpc hmem hx1 hx2 hx3 hx4 hsp hkept
    have hfit_entry : Fits (a.config + blobScheduleOffset + 16 * idx + 8) 8 := by
      unfold Fits at hfit_c ⊢; unfold blobScheduleOffset blobScheduleMax configSize at *; omega
    have hcan_entry : e.state.mem.canRead (addr (a.config + blobScheduleOffset + 16 * idx + 8)) 8 = true := by
      apply canRead8_of_perm hfit_entry
      intro p hp
      apply hreadPerm p
      change Within a.config configSize p
      unfold Fits at hfit_c; unfold Within at hp ⊢
      unfold blobScheduleOffset blobScheduleMax configSize at *
      have hidx32 : idx < 32 := by omega
      omega
    let nxtMax := if curMax < blobEntryLimit m a.config idx then blobEntryLimit m a.config idx else curMax
    obtain ⟨s6, pref, hplen, hwalk_ext, hacc_pref, hca_pref, hsp_pref, hnxt_lt,
        hs6_run, hs6_pc, hs6_mem, hs6_x1, hs6_x2, hs6_x3, hs6_x4, hs6_sp, hs6_kept⟩ :=
      loop_step e m a hprog hmk hload hfit_c rem idx curMax s hcan_entry hm_eq
        (by omega) (by omega) hcur hrun hpc hmem hx1 hx2 hx3 hx4 hsp hkept
    obtain ⟨f, evs, hwalk, hres, hacc, hca, hsp_e, hret, hlen⟩ :=
      ih (idx + 1) nxtMax s6 (by omega) hcnt hnxt_lt hs6_run hs6_pc hs6_mem
        hs6_x1 hs6_x2 hs6_x3 hs6_x4 hs6_sp hs6_kept
    refine ⟨f, pref ++ evs, hwalk_ext f evs hwalk, ?_, ?_, ?_, ?_, hret, ?_⟩
    · dsimp only [scanMaxBlobs, nxtMax]; exact hres
    · rw [List.flatMap_append, hacc_pref, hacc]
      simp only [loopAccesses, scanMaxBlobs, nxtMax, List.cons_append, List.nil_append]
      rfl
    · intro ev hev
      rcases List.mem_append.mp hev with h1 | h2
      · exact hca_pref ev h1
      · exact hca ev h2
    · intro ev hev
      rcases List.mem_append.mp hev with h1 | h2
      · exact hsp_pref ev h1
      · exact hsp_e ev h2
    · rw [List.length_append, hplen, hlen]
      have htail : (if scanMaxBlobs m a.config (idx + 1) rem nxtMax * 2096 < 2 ^ 64 then
            if sidecarFixedBytes + scanMaxBlobs m a.config (idx + 1) rem nxtMax * sidecarBlobBytes < 2 ^ 64 then 9 else 8
          else 5) =
          (if scanMaxBlobs m a.config idx (rem + 1) curMax * 2096 < 2 ^ 64 then
            if sidecarFixedBytes + scanMaxBlobs m a.config idx (rem + 1) curMax * sidecarBlobBytes < 2 ^ 64 then 9 else 8
          else 5) := by
        dsimp only [scanMaxBlobs, nxtMax]; rfl
      rw [htail]; omega

/-! ### Full Function Evaluation (`eval_fn`) -/

private theorem prefix_eval (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hprog : e.prog = Arm64.Program.ofWords e.base words0.toList)
    (hmk : e.mkEvent = mkEv)
    (hload : e.prog.CodeLoaded e.state.mem)
    (hrun0 : e.state.status = .Running)
    (hpc0 : e.state.pc = e.base + BitVec.ofNat 64 (4 * 0))
    (hx0 : e.state.readReg64 (.gpr 0#5) = addr a.config)
    (hx1 : e.state.readReg64 (.gpr 1#5) = addr a.out)
    (hm_eq : ∀ p, e.state.mem.read8 p = m p)
    (hfit_c : Fits a.config configSize)
    (hcnt_max : blobScheduleCount m a.config ≤ 32)
    (hreadPerm : ∀ p, spec.readable m a p → e.state.mem.canRead p 1 = true) :
    ∃ s6 pref,
      pref.length = 6 ∧
      (∀ f evs, DWalk e.prog e.mkEvent 0 s6 f evs →
        DWalk e.prog e.mkEvent 0 e.state f (pref ++ evs)) ∧
      pref.flatMap Event.accesses =
        [⟨false, addr (a.config + maxBlobsPerBlockElectraOffset), 8⟩,
         ⟨false, addr (a.config + blobScheduleCountOffset), 8⟩] ∧
      (∀ ev ∈ pref, ev.target = none) ∧
      (∀ ev ∈ pref, ev.low = e.state.sp) ∧
      s6.status = .Running ∧
      s6.pc = e.base + BitVec.ofNat 64 (4 * 6) ∧
      s6.mem = e.state.mem ∧
      s6.readReg64 (.gpr 1#5) = addr a.out ∧
      s6.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (u64At m (a.config + maxBlobsPerBlockElectraOffset)) ∧
      s6.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (blobScheduleCount m a.config) ∧
      s6.readReg64 (.gpr 4#5) = addr (a.config + blobScheduleOffset + 16 * 0 + 8) ∧
      s6.sp = e.state.sp ∧
      (∀ k : BitVec 5, 18 ≤ k.toNat → k.toNat ≤ 30 →
        s6.readReg64 (.gpr k) = e.state.readReg64 (.gpr k)) := by
  have hfit_el : Fits (a.config + maxBlobsPerBlockElectraOffset) 8 := by
    unfold Fits at hfit_c ⊢; unfold maxBlobsPerBlockElectraOffset configSize at *; omega
  have hfit_cnt : Fits (a.config + blobScheduleCountOffset) 8 := by
    unfold Fits at hfit_c ⊢; unfold blobScheduleCountOffset configSize at *; omega
  have hcan_el : e.state.mem.canRead (addr (a.config + maxBlobsPerBlockElectraOffset)) 8 = true :=
    canRead8_of_perm hfit_el fun p hp => hreadPerm p (by
      change Within a.config configSize p; unfold Fits at hfit_c; unfold Within at hp ⊢; unfold maxBlobsPerBlockElectraOffset configSize at *; omega)
  have hcan_cnt : e.state.mem.canRead (addr (a.config + blobScheduleCountOffset)) 8 = true :=
    canRead8_of_perm hfit_cnt fun p hp => hreadPerm p (by
      change Within a.config configSize p; unfold Fits at hfit_c; unfold Within at hp ⊢; unfold blobScheduleCountOffset configSize at *; omega)
  have haddr_el : addr a.config + 208#64 = addr (a.config + maxBlobsPerBlockElectraOffset) := by
    apply BitVec.eq_of_toNat_eq
    unfold Fits at hfit_c; dsimp only [Lantern.Reference.addr]; unfold maxBlobsPerBlockElectraOffset configSize at *
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.config < 2 ^ 64),
      Nat.mod_eq_of_lt (by decide : 208 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.config + 208 < 2 ^ 64)]
  have haddr_cnt : addr a.config + 400#64 = addr (a.config + blobScheduleCountOffset) := by
    apply BitVec.eq_of_toNat_eq
    unfold Fits at hfit_c; dsimp only [Lantern.Reference.addr]; unfold blobScheduleCountOffset configSize at *
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.config < 2 ^ 64),
      Nat.mod_eq_of_lt (by decide : 400 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.config + 400 < 2 ^ 64)]
  -- Step 0: ldr x2, [x0, #208]
  have hfetch0 : e.prog.fetchMem e.state.mem e.state.pc = some i0 := by
    rw [← dec0, hpc0, hprog]
    exact fetch_word_at e.base words0 e.state.mem (hprog ▸ hload) ⟨0, by rw [words0_size]; decide⟩
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst i0 e.state := ⟨_, rfl⟩
  have hs1_eq' := hs1_eq; dsimp only [i0] at hs1_eq'
  have hst0 := step_ldr_off e.prog e.state 2#5 0#5 208#64 (by decide)
    (by rw [hx0, haddr_el]; exact hcan_el)
  rw [← hs1_eq'] at hst0
  obtain ⟨hs1_pc0, hs1_mem0, hs1_run0, hs1_sp0, _, hs1_x2_0, hs1_regs⟩ := hst0
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by
    rw [hs1_pc0, hpc0, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs1_mem : s1.mem = e.state.mem := hs1_mem0
  have hs1_run : s1.status = .Running := by rw [hs1_run0, hrun0]
  have hs1_sp : s1.sp = e.state.sp := hs1_sp0
  have hs1_x0 : s1.readReg64 (.gpr 0#5) = addr a.config := by rw [hs1_regs 0#5 (by decide), hx0]
  have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr a.out := by rw [hs1_regs 1#5 (by decide), hx1]
  have hs1_x2 : s1.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (u64At m (a.config + maxBlobsPerBlockElectraOffset)) := by
    rw [hs1_x2_0, hx0, haddr_el]; exact read64_eq_u64At e.state.mem m hm_eq _ hfit_el
  have hs1_kept : ∀ k : BitVec 5, 18 ≤ k.toNat → k.toNat ≤ 30 →
      s1.readReg64 (.gpr k) = e.state.readReg64 (.gpr k) := fun k hk1 hk2 => by
    rw [hs1_regs k (fun h => by subst h; revert hk1; decide)]
  -- Step 1: ldr x3, [x0, #400]
  have hfetch1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [← dec1, hs1_pc, hs1_mem, hprog]
    exact fetch_word_at e.base words0 e.state.mem (hprog ▸ hload) ⟨1, by rw [words0_size]; decide⟩
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  have hs2_eq' := hs2_eq; dsimp only [i1] at hs2_eq'
  have hst1 := step_ldr_off e.prog s1 3#5 0#5 400#64 (by decide)
    (by rw [hs1_mem, hs1_x0, haddr_cnt]; exact hcan_cnt)
  rw [← hs2_eq'] at hst1
  obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, _, hs2_x3_0, hs2_regs⟩ := hst1
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by
    rw [hs2_pc0, hs1_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs2_mem : s2.mem = e.state.mem := by rw [hs2_mem0, hs1_mem]
  have hs2_run : s2.status = .Running := by rw [hs2_run0, hs1_run]
  have hs2_sp : s2.sp = e.state.sp := by rw [hs2_sp0, hs1_sp]
  have hs2_x0 : s2.readReg64 (.gpr 0#5) = addr a.config := by rw [hs2_regs 0#5 (by decide), hs1_x0]
  have hs2_x1 : s2.readReg64 (.gpr 1#5) = addr a.out := by rw [hs2_regs 1#5 (by decide), hs1_x1]
  have hs2_x2 : s2.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (u64At m (a.config + maxBlobsPerBlockElectraOffset)) := by
    rw [hs2_regs 2#5 (by decide), hs1_x2]
  have hs2_x3 : s2.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (blobScheduleCount m a.config) := by
    rw [hs2_x3_0, hs1_mem, hs1_x0, haddr_cnt]
    exact read64_eq_u64At e.state.mem m hm_eq (a.config + blobScheduleCountOffset) hfit_cnt
  have hs2_kept : ∀ k : BitVec 5, 18 ≤ k.toNat → k.toNat ≤ 30 →
      s2.readReg64 (.gpr k) = e.state.readReg64 (.gpr k) := fun k hk1 hk2 => by
    rw [hs2_regs k (fun h => by subst h; revert hk1; decide), hs1_kept k hk1 hk2]
  -- Step 2: cmp x3, #32
  have hfetch2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    rw [← dec2, hs2_pc, hs2_mem, hprog]
    exact fetch_word_at e.base words0 e.state.mem (hprog ▸ hload) ⟨2, by rw [words0_size]; decide⟩
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
  have hst2 := step_i2 e.prog s2; rw [← hs3_eq] at hst2
  obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, hs3_ps0, hs3_regs⟩ := hst2
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by
    rw [hs3_pc0, hs2_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs3_mem : s3.mem = e.state.mem := by rw [hs3_mem0, hs2_mem]
  have hs3_run : s3.status = .Running := by rw [hs3_run0, hs2_run]
  have hs3_sp : s3.sp = e.state.sp := by rw [hs3_sp0, hs2_sp]
  have hs3_x0 : s3.readReg64 (.gpr 0#5) = addr a.config := by rw [hs3_regs, hs2_x0]
  have hs3_x1 : s3.readReg64 (.gpr 1#5) = addr a.out := by rw [hs3_regs, hs2_x1]
  have hs3_x2 : s3.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (u64At m (a.config + maxBlobsPerBlockElectraOffset)) := by
    rw [hs3_regs, hs2_x2]
  have hs3_x3 : s3.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (blobScheduleCount m a.config) := by
    rw [hs3_regs, hs2_x3]
  have hs3_ls : ConditionHolds .LS s3.pstate = true := by
    rw [hs3_ps0, condHolds_ls_sub, hs2_x3, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold blobScheduleCount; exact ComputeMaxDataColumnSidecarSize.u64At_lt m _)]
    have h1 : blobScheduleCount m a.config ≤ 32 := hcnt_max
    simp [h1]
  have hs3_kept : ∀ k : BitVec 5, 18 ≤ k.toNat → k.toNat ≤ 30 →
      s3.readReg64 (.gpr k) = e.state.readReg64 (.gpr k) := fun k hk1 hk2 => by
    rw [hs3_regs, hs2_kept k hk1 hk2]
  -- Step 3: mov x4, #32
  have hfetch3 : e.prog.fetchMem s3.mem s3.pc = some i3 := by
    rw [← dec3, hs3_pc, hs3_mem, hprog]
    exact fetch_word_at e.base words0 e.state.mem (hprog ▸ hload) ⟨3, by rw [words0_size]; decide⟩
  obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = e.prog.evalInst i3 s3 := ⟨_, rfl⟩
  have hst3 := step_i3 e.prog s3; rw [← hs4_eq] at hst3
  obtain ⟨hs4_pc0, hs4_mem0, hs4_run0, hs4_sp0, hs4_ps0, _, hs4_regs⟩ := hst3
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by
    rw [hs4_pc0, hs3_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs4_mem : s4.mem = e.state.mem := by rw [hs4_mem0, hs3_mem]
  have hs4_run : s4.status = .Running := by rw [hs4_run0, hs3_run]
  have hs4_sp : s4.sp = e.state.sp := by rw [hs4_sp0, hs3_sp]
  have hs4_x0 : s4.readReg64 (.gpr 0#5) = addr a.config := by rw [hs4_regs 0#5 (by decide), hs3_x0]
  have hs4_x1 : s4.readReg64 (.gpr 1#5) = addr a.out := by rw [hs4_regs 1#5 (by decide), hs3_x1]
  have hs4_x2 : s4.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (u64At m (a.config + maxBlobsPerBlockElectraOffset)) := by
    rw [hs4_regs 2#5 (by decide), hs3_x2]
  have hs4_x3 : s4.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (blobScheduleCount m a.config) := by
    rw [hs4_regs 3#5 (by decide), hs3_x3]
  have hs4_ls : ConditionHolds .LS s4.pstate = true := by rw [hs4_ps0, hs3_ls]
  have hs4_kept : ∀ k : BitVec 5, 18 ≤ k.toNat → k.toNat ≤ 30 →
      s4.readReg64 (.gpr k) = e.state.readReg64 (.gpr k) := fun k hk1 hk2 => by
    rw [hs4_regs k (fun h => by subst h; revert hk1; decide), hs3_kept k hk1 hk2]
  -- Step 4: csel x3, x3, x4, ls
  have hfetch4 : e.prog.fetchMem s4.mem s4.pc = some i4 := by
    rw [← dec4, hs4_pc, hs4_mem, hprog]
    exact fetch_word_at e.base words0 e.state.mem (hprog ▸ hload) ⟨4, by rw [words0_size]; decide⟩
  obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = e.prog.evalInst i4 s4 := ⟨_, rfl⟩
  have hst4 := step_i4 e.prog s4; rw [← hs5_eq] at hst4
  obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, _, hs5_x3_0, hs5_regs⟩ := hst4
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by
    rw [hs5_pc0, hs4_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs5_mem : s5.mem = e.state.mem := by rw [hs5_mem0, hs4_mem]
  have hs5_run : s5.status = .Running := by rw [hs5_run0, hs4_run]
  have hs5_sp : s5.sp = e.state.sp := by rw [hs5_sp0, hs4_sp]
  have hs5_x0 : s5.readReg64 (.gpr 0#5) = addr a.config := by rw [hs5_regs 0#5 (by decide), hs4_x0]
  have hs5_x1 : s5.readReg64 (.gpr 1#5) = addr a.out := by rw [hs5_regs 1#5 (by decide), hs4_x1]
  have hs5_x2 : s5.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (u64At m (a.config + maxBlobsPerBlockElectraOffset)) := by
    rw [hs5_regs 2#5 (by decide), hs4_x2]
  have hs5_x3 : s5.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (blobScheduleCount m a.config) := by
    simp only [hs5_x3_0, hs4_ls, ↓reduceIte, hs4_x3]
  have hs5_kept : ∀ k : BitVec 5, 18 ≤ k.toNat → k.toNat ≤ 30 →
      s5.readReg64 (.gpr k) = e.state.readReg64 (.gpr k) := fun k hk1 hk2 => by
    rw [hs5_regs k (fun h => by subst h; revert hk1; decide), hs4_kept k hk1 hk2]
  -- Step 5: add x4, x0, #416
  have hfetch5 : e.prog.fetchMem s5.mem s5.pc = some i5 := by
    rw [← dec5, hs5_pc, hs5_mem, hprog]
    exact fetch_word_at e.base words0 e.state.mem (hprog ▸ hload) ⟨5, by rw [words0_size]; decide⟩
  obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = e.prog.evalInst i5 s5 := ⟨_, rfl⟩
  have hst5 := step_i5 e.prog s5; rw [← hs6_eq] at hst5
  obtain ⟨hs6_pc0, hs6_mem0, hs6_run0, hs6_sp0, _, hs6_x4_0, hs6_regs⟩ := hst5
  have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 6) := by
    rw [hs6_pc0, hs5_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs6_mem : s6.mem = e.state.mem := by rw [hs6_mem0, hs5_mem]
  have hs6_run : s6.status = .Running := by rw [hs6_run0, hs5_run]
  have hs6_sp : s6.sp = e.state.sp := by rw [hs6_sp0, hs5_sp]
  have hs6_x1 : s6.readReg64 (.gpr 1#5) = addr a.out := by rw [hs6_regs 1#5 (by decide), hs5_x1]
  have hs6_x2 : s6.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (u64At m (a.config + maxBlobsPerBlockElectraOffset)) := by
    rw [hs6_regs 2#5 (by decide), hs5_x2]
  have hs6_x3 : s6.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (blobScheduleCount m a.config) := by
    rw [hs6_regs 3#5 (by decide), hs5_x3]
  have hs6_x4 : s6.readReg64 (.gpr 4#5) = addr (a.config + blobScheduleOffset + 16 * 0 + 8) := by
    rw [hs6_x4_0, hs5_x0]
    apply BitVec.eq_of_toNat_eq
    unfold Fits at hfit_c; dsimp only [Lantern.Reference.addr]; unfold blobScheduleOffset configSize at *
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.config < 2 ^ 64),
      Nat.mod_eq_of_lt (by decide : 416 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.config + 408 + 16 * 0 + 8 < 2 ^ 64)]
  have hs6_kept : ∀ k : BitVec 5, 18 ≤ k.toNat → k.toNat ≤ 30 →
      s6.readReg64 (.gpr k) = e.state.readReg64 (.gpr k) := fun k hk1 hk2 => by
    rw [hs6_regs k (fun h => by subst h; revert hk1; decide), hs5_kept k hk1 hk2]
  let pref := [e.mkEvent i0 e.state, e.mkEvent i1 s1, e.mkEvent i2 s2,
               e.mkEvent i3 s3, e.mkEvent i4 s4, e.mkEvent i5 s5]
  refine ⟨s6, pref, by simp [pref], ?_, ?_, ?_, ?_, hs6_run, hs6_pc, hs6_mem, hs6_x1, hs6_x2, hs6_x3, hs6_x4, hs6_sp, hs6_kept⟩
  · intro f evs hwalk
    exact dwalk_flat_step_eq hrun0 hfetch0 rfl rfl hs1_eq
      (dwalk_flat_step_eq hs1_run hfetch1 rfl rfl hs2_eq
      (dwalk_flat_step_eq hs2_run hfetch2 rfl rfl hs3_eq
      (dwalk_flat_step_eq hs3_run hfetch3 rfl rfl hs4_eq
      (dwalk_flat_step_eq hs4_run hfetch4 rfl rfl hs5_eq
      (dwalk_flat_step_eq hs5_run hfetch5 rfl rfl hs6_eq hwalk)))))
  · simp only [pref, List.flatMap_cons, List.flatMap_nil, List.append_nil, hmk, mkEv, dataAccesses,
      evalAddrMode, hx0, hs1_x0, haddr_el, haddr_cnt, Arm64.MemWidth.bytes,
      List.nil_append, List.cons_append]
  · intro ev hev
    simp only [pref, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [hmk, mkEv, callTarget]
  · intro ev hev
    simp only [pref, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [hmk, mkEv, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp]

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 1600000 in
private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m) :
    ∃ f evs, DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) ∧
      Returned e f ∧
      evs.flatMap Event.accesses =
        [⟨false, addr (a.config + maxBlobsPerBlockElectraOffset), 8⟩,
         ⟨false, addr (a.config + blobScheduleCountOffset), 8⟩] ++
        loopAccesses a.config 0 (blobScheduleCount m a.config) ++
        (if sidecarFixedBytes + maxBlobs m a.config * sidecarBlobBytes < 2 ^ 64 then
           [⟨true, addr a.out, 8⟩]
         else []) ∧
      (∀ ev ∈ evs, ev.target = none) ∧
      (∀ ev ∈ evs, ev.low = e.state.sp) ∧
      evs.length = 6 + 6 * blobScheduleCount m a.config + 1 +
        (if maxBlobs m a.config * 2096 < 2 ^ 64 then
          (if sidecarFixedBytes + maxBlobs m a.config * sidecarBlobBytes < 2 ^ 64 then 9 else 8)
         else 5) := by
  obtain ⟨hprog, htb, hmk, heoff⟩ := hfix
  obtain ⟨hca, hoa, hfit_c, hfit_o, hapart, hcnt_max⟩ := hent
  have hload := hadm.loaded
  have hrun0 := hadm.running
  have hpc0 : e.state.pc = e.base + BitVec.ofNat 64 (4 * 0) := by
    rw [hadm.pc, heoff]
  have hm_eq := hadm.memory
  have harg0 : 0 < (argsList a).length := by simp [argsList]
  have harg1 : 1 < (argsList a).length := by simp [argsList]
  have hx0 : e.state.readReg64 (.gpr 0#5) = addr a.config := by simpa [argsList, argReg] using hadm.argRegs 0 harg0
  have hx1 : e.state.readReg64 (.gpr 1#5) = addr a.out := by simpa [argsList, argReg] using hadm.argRegs 1 harg1
  have hcan_o : e.state.mem.canWrite (addr a.out) 8 = true :=
    canWrite8_of_perm hfit_o fun p hp => hadm.writePerm p hp
  obtain ⟨s6, pref, hplen, hwalk_pref, hacc_pref, hca_pref, hsp_pref,
      hs6_run, hs6_pc, hs6_mem, hs6_x1, hs6_x2, hs6_x3, hs6_x4, hs6_sp, hs6_kept⟩ :=
    prefix_eval e m a hprog hmk hload hrun0 hpc0 hx0 hx1 hm_eq hfit_c hcnt_max hadm.readPerm
  obtain ⟨f, evs, hwalk, hres, hacc, hca, hsp_e, hret, hlen⟩ :=
    loop_eval e m a hprog htb hmk hload hfit_c hfit_o hadm.dataApart hadm.readPerm hcan_o hm_eq
      (blobScheduleCount m a.config) 0 (u64At m (a.config + maxBlobsPerBlockElectraOffset)) s6
      (Nat.zero_add _) hcnt_max (ComputeMaxDataColumnSidecarSize.u64At_lt m _)
      hs6_run hs6_pc hs6_mem hs6_x1 hs6_x2 hs6_x3 hs6_x4 hs6_sp hs6_kept
  let evs0 := pref ++ evs
  have hwalk0 : DWalk e.prog e.mkEvent 0 e.state f evs0 := hwalk_pref f evs hwalk
  have hacc0 : evs0.flatMap Event.accesses =
      [⟨false, addr (a.config + maxBlobsPerBlockElectraOffset), 8⟩,
       ⟨false, addr (a.config + blobScheduleCountOffset), 8⟩] ++
      loopAccesses a.config 0 (blobScheduleCount m a.config) ++
      (if sidecarFixedBytes + maxBlobs m a.config * sidecarBlobBytes < 2 ^ 64 then
         [⟨true, addr a.out, 8⟩]
       else []) := by
    change (pref ++ evs).flatMap Event.accesses = _
    rw [List.flatMap_append, hacc_pref, hacc, ← List.append_assoc]
    rfl
  have hca0 : ∀ ev ∈ evs0, ev.target = none := by
    intro ev hev
    rcases List.mem_append.mp hev with h1 | h2
    · exact hca_pref ev h1
    · exact hca ev h2
  have hsp0 : ∀ ev ∈ evs0, ev.low = e.state.sp := by
    intro ev hev
    rcases List.mem_append.mp hev with h1 | h2
    · exact hsp_pref ev h1
    · exact hsp_e ev h2
  have hlen0 : evs0.length = 6 + 6 * blobScheduleCount m a.config + 1 +
      (if maxBlobs m a.config * 2096 < 2 ^ 64 then
        (if sidecarFixedBytes + maxBlobs m a.config * sidecarBlobBytes < 2 ^ 64 then 9 else 8)
       else 5) := by
    rw [show evs0 = pref ++ evs from rfl, List.length_append, hplen, hlen]
    unfold maxBlobs
    rw [Nat.add_assoc 6 (6 * blobScheduleCount m a.config) 1, Nat.add_assoc 6]
  have hres' :
      (if sidecarFixedBytes + maxBlobs m a.config * sidecarBlobBytes < 2 ^ 64 then
         (f.readReg64 (argReg 0)).toNat = Status.OK ∧
         HoldsU64 (fun p => f.mem.read8 p) a.out (sidecarFixedBytes + maxBlobs m a.config * sidecarBlobBytes) ∧
         f.mem = e.state.mem.write64 (addr a.out)
           (BitVec.ofNat 64 (sidecarFixedBytes + maxBlobs m a.config * sidecarBlobBytes))
       else
         (f.readReg64 (argReg 0)).toNat = Status.INVALID_OVERFLOW ∧
         f.mem = e.state.mem) := hres
  refine ⟨f, evs0, hwalk0, ?_, hret, hacc0, hca0, hsp0, hlen0⟩
  dsimp only [project]
  refine
    { result := ?_
      writes := ?_
      reads := ?_
      unchanged := ?_
      rollback := ?_
      noFailedEffects := fun _ => rfl
      calls := by rw [calls_eq_nil_of_all e evs0 hca0]; intro _ hc; simp at hc
      stack := by rw [stackUse_eq_zero_of_sp e evs0 hsp0]; exact Nat.zero_le _
      steps := by
        dsimp only
        rw [hlen0]
        have h1 : blobScheduleCount m a.config ≤ 32 := hcnt_max
        unfold stepBound
        split
        · split <;> omega
        · omega
      effects := rfl }
  · change result m a (f.readReg64 (argReg 0)).toNat (fun p => f.mem.read8 p)
    by_cases hsum : sidecarFixedBytes + maxBlobs m a.config * sidecarBlobBytes < 2 ^ 64
    · rw [result_no_overflow hsum]
      simp only [hsum, ↓reduceIte] at hres'
      exact ⟨hres'.1, hres'.2.1⟩
    · rw [result_overflow (by omega)]
      simp only [hsum, ↓reduceIte] at hres'
      refine ⟨hres'.1, fun p => by rw [hres'.2]; exact hm_eq p⟩
  · intro p hp
    unfold Lantern.Proofs.ARM64.Contract.dataBytes at hp
    simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      List.mem_flatMap] at hp
    rcases hp with ⟨⟨acc, ha, hmem_acc⟩, _, _⟩
    simp only [beq_iff_eq] at ha
    rcases ha with ⟨ha_acc, hwr⟩
    rw [← List.mem_flatMap] at ha_acc
    rw [hacc0] at ha_acc
    rcases List.mem_append.mp ha_acc with hpre | hsuf
    · rcases List.mem_append.mp hpre with hhdr | hloop
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hhdr
        rcases hhdr with rfl | rfl <;> simp at hwr
      · have hw := (loopAccesses_addr_within hfit_c (by omega) hloop).1
        simp [hw] at hwr
    · split at hsuf
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsuf
        rcases hsuf with rfl
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hmem_acc
        rcases hmem_acc with ⟨k, hk, rfl⟩
        exact Or.inl (within_of_out_offset hfit_o k hk)
      · simp at hsuf
  · intro p hp
    unfold Lantern.Proofs.ARM64.Contract.dataBytes at hp
    simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      List.mem_flatMap] at hp
    rcases hp with ⟨⟨acc, ha, hmem_acc⟩, _, _⟩
    simp only [beq_iff_eq] at ha
    rcases ha with ⟨ha_acc, hwr⟩
    rw [← List.mem_flatMap] at ha_acc
    rw [hacc0] at ha_acc
    rcases List.mem_append.mp ha_acc with hpre | hsuf
    · rcases List.mem_append.mp hpre with hhdr | hloop
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hhdr
        rcases hhdr with rfl | rfl
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hmem_acc
          rcases hmem_acc with ⟨k, hk, rfl⟩
          exact Or.inl (within_of_ea_offset hfit_c (by unfold maxBlobsPerBlockElectraOffset configSize; omega) k hk)
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hmem_acc
          rcases hmem_acc with ⟨k, hk, rfl⟩
          exact Or.inl (within_of_ea_offset hfit_c (by unfold blobScheduleCountOffset configSize; omega) k hk)
      · have hw := (loopAccesses_addr_within hfit_c (by omega) hloop).2.2
        have hb := (loopAccesses_addr_within hfit_c (by omega) hloop).2.1
        rw [DataAccess.addresses, hb] at hmem_acc
        simp only [List.mem_map, List.mem_range] at hmem_acc
        rcases hmem_acc with ⟨k, hk, rfl⟩
        exact Or.inl (hw k hk)
    · split at hsuf
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsuf
        rcases hsuf with rfl; simp at hwr
      · simp at hsuf
  · intro p hnw _ _
    change ¬writable m a p at hnw
    change f.mem.read8 p = m p
    by_cases hsum : sidecarFixedBytes + maxBlobs m a.config * sidecarBlobBytes < 2 ^ 64
    · simp only [hsum, ↓reduceIte] at hres'
      rw [hres'.2.2, read8_write64_outside _ _ hfit_o _ p hnw, hm_eq p]
    · simp only [hsum, ↓reduceIte] at hres'
      rw [hres'.2, hm_eq p]
  · intro hne p _
    change (f.readReg64 (argReg 0)).toNat ≠ Status.OK at hne
    change f.mem.read8 p = m p
    by_cases hsum : sidecarFixedBytes + maxBlobs m a.config * sidecarBlobBytes < 2 ^ 64
    · simp only [hsum, ↓reduceIte] at hres'
      exact absurd hres'.1 hne
    · simp only [hsum, ↓reduceIte] at hres'
      rw [hres'.2, hm_eq p]

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm⟩
  obtain ⟨f, evs, hwalk, hguar, hret, _⟩ := eval_fn e m a hent hfix hadm
  refine ⟨⟨f, project e f evs, evs, hwalk, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hw', hproj⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hw'
  rw [hproj]
  exact ⟨hguar, hret⟩

private theorem readLE_eq_of_eq {m₁ m₂ : Lantern.Reference.Memory} (a : Nat) :
    ∀ w, (∀ j < w, m₁ (addr (a + j)) = m₂ (addr (a + j))) → readLE m₁ a w = readLE m₂ a w
  | 0, _ => rfl
  | w + 1, h => by
    dsimp only [readLE, byteAt]
    have h0 := h 0 (Nat.zero_lt_succ w)
    rw [Nat.add_zero] at h0
    have hrec := @readLE_eq_of_eq m₁ m₂ (a + 1) w (fun j hj => by
      have := h (j + 1) (by omega)
      rwa [Nat.add_right_comm a 1 j, Nat.add_assoc a j 1])
    rw [h0, hrec]

private theorem u64At_eq_of_within {m₁ m₂ : Lantern.Reference.Memory} {base n a : Nat}
    (hfit : Fits base n) (ha : base ≤ a ∧ a + 8 ≤ base + n)
    (heq : ∀ p, Within base n p → m₁ p = m₂ p) :
    u64At m₁ a = u64At m₂ a := by
  apply readLE_eq_of_eq a 8
  intro j hj
  apply heq (addr (a + j))
  unfold Within Fits at *
  change base ≤ (BitVec.ofNat 64 (a + j)).toNat ∧ (BitVec.ofNat 64 (a + j)).toNat < base + n
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem scanMaxBlobs_eq_of_within {m₁ m₂ : Lantern.Reference.Memory} {cfg : Nat}
    (hfit : Fits cfg configSize) (hm : ∀ p, Within cfg configSize p → m₁ p = m₂ p) :
    ∀ rem idx cur, idx + rem ≤ blobScheduleMax →
      scanMaxBlobs m₁ cfg idx rem cur = scanMaxBlobs m₂ cfg idx rem cur
  | 0, _, cur, _ => rfl
  | rem + 1, idx, cur, hbd => by
    have hent : blobEntryLimit m₁ cfg idx = blobEntryLimit m₂ cfg idx :=
      u64At_eq_of_within hfit
        ⟨by unfold blobScheduleOffset; omega,
         by unfold blobScheduleOffset blobScheduleMax configSize at *; omega⟩
        hm
    simp only [scanMaxBlobs, hent]
    exact scanMaxBlobs_eq_of_within hfit hm rem (idx + 1) _ (by omega)

private theorem dataBytes_eq_of_accesses (e₁ e₂ : Env) (wr : Bool) (evs₁ evs₂ : List Event)
    (hacc : evs₁.flatMap Event.accesses = evs₂.flatMap Event.accesses)
    (hbase : e₁.base = e₂.base) (htb : e₁.textBytes = e₂.textBytes)
    (hsb : e₁.stackBytes = e₂.stackBytes) (hsp : e₁.state.sp = e₂.state.sp) :
    Lantern.Proofs.ARM64.Contract.dataBytes e₁ wr evs₁ = Lantern.Proofs.ARM64.Contract.dataBytes e₂ wr evs₂ := by
  unfold Lantern.Proofs.ARM64.Contract.dataBytes
  rw [hacc]
  congr 1; funext p
  have hstk : decide (Lantern.Proofs.ARM64.Contract.stack e₁ p) = decide (Lantern.Proofs.ARM64.Contract.stack e₂ p) :=
    decide_eq_decide.mpr (by unfold Lantern.Proofs.ARM64.Contract.stack; rw [hsp, hsb])
  have himg : decide (Lantern.Proofs.ARM64.Contract.image e₁ p) = decide (Lantern.Proofs.ARM64.Contract.image e₂ p) :=
    decide_eq_decide.mpr (by unfold Lantern.Proofs.ARM64.Contract.image; rw [hbase, htb])
  rw [hstk, himg]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1⟩ ⟨hfix2, hadm2⟩
    hpub hnonsec ⟨evs₁, hwalk₁, hproj₁⟩ ⟨evs₂, hwalk₂, hproj₂⟩
  obtain ⟨f₁', evs₁', hwalk₁', _, _, hacc₁, hca₁, _, hlen₁⟩ := eval_fn e₁ m₁ a hent1 hfix1 hadm1
  obtain ⟨f₂', evs₂', hwalk₂', _, _, hacc₂, hca₂, _, hlen₂⟩ := eval_fn e₂ m₂ a hent2 hfix2 hadm2
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk₁ hwalk₁'
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk₂ hwalk₂'
  rw [hproj₁, hproj₂]
  have hm_eq : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p := fun p hp => hnonsec p hp (fun hc => hc)
  have hfit_c := hent1.2.2.1
  have hcnt1 := hent1.2.2.2.2.2
  have hcnt_eq : blobScheduleCount m₁ a.config = blobScheduleCount m₂ a.config :=
    u64At_eq_of_within hfit_c
      ⟨by unfold blobScheduleCountOffset; omega, by unfold blobScheduleCountOffset configSize; omega⟩
      hm_eq
  have hel_eq : u64At m₁ (a.config + maxBlobsPerBlockElectraOffset) =
      u64At m₂ (a.config + maxBlobsPerBlockElectraOffset) :=
    u64At_eq_of_within hfit_c
      ⟨by unfold maxBlobsPerBlockElectraOffset; omega, by unfold maxBlobsPerBlockElectraOffset configSize; omega⟩
      hm_eq
  have hmbl_eq : maxBlobs m₁ a.config = maxBlobs m₂ a.config := by
    unfold maxBlobs
    rw [← hcnt_eq, hel_eq]
    exact scanMaxBlobs_eq_of_within hfit_c hm_eq (blobScheduleCount m₁ a.config) 0 _ (by omega)
  have hacc_eq : evs₁.flatMap Event.accesses = evs₂.flatMap Event.accesses := by
    rw [hacc₁, hacc₂, hcnt_eq, hmbl_eq]
  have hlen_eq : evs₁.length = evs₂.length := by
    rw [hlen₁, hlen₂, hcnt_eq, hmbl_eq]
  dsimp only [project]
  refine ⟨?_, ?_, ?_, rfl, hlen_eq⟩
  · exact dataBytes_eq_of_accesses e₁ e₂ false evs₁ evs₂ hacc_eq hpub.1 hpub.2.1 hpub.2.2.2.1 hpub.2.2.2.2.2.1
  · exact dataBytes_eq_of_accesses e₁ e₂ true evs₁ evs₂ hacc_eq hpub.1 hpub.2.1 hpub.2.2.2.1 hpub.2.2.2.2.2.1
  · rw [calls_eq_nil_of_all e₁ evs₁ hca₁, calls_eq_nil_of_all e₂ evs₂ hca₂]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.mainnet, 0x20000, 0x30000⟩
  let base : BitVec 64 := 0x1000#64
  let prog := Arm64.Program.ofWords base words0.toList
  let mem : Arm64.Memory :=
    { cells := fun p =>
        if h : base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length then
          some (some Perm.rx, prog.code[p.toNat - base.toNat]'(by omega))
        else if 0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + configSize then
          some (some Perm.ro, 0#8)
        else if 0x30000 ≤ p.toNat ∧ p.toNat < 0x30000 + 8 then
          some (some Perm.rw, 0#8)
        else none }
  let regs0 : Arm64.RegFile :=
    ((Arm64.RegFile.empty.write 0#5 (addr a.config)).write 1#5 (addr a.out)).write 30#5 0x50000#64
  let s : Arm64.State :=
    { regs := regs0, sp := 0x60000#64, pc := base, mem := mem, status := .Running }
  let e : Env :=
    { base := base, textBytes := 4 * words0.size, entryOffset := 0, prog := prog,
      stackBytes := 0, mkEvent := mkEv, calleeName := fun _ => "", state := s }
  have hlen : prog.code.length = 4 * words0.size := by
    rw [ofWords_code_length, Array.length_toList]
  have hloaded : prog.CodeLoaded mem := by
    unfold Arm64.Program.CodeLoaded
    refine ⟨by decide, by rw [hlen]; decide, fun i hi => ?_⟩
    have hlt : i < 92 := by rw [hlen, words0_size] at hi; exact hi
    have h1 : (base + BitVec.ofNat 64 i).toNat = 0x1000 + i := by
      have hi64 : i < 2 ^ 64 := by omega
      simp [base, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64]; omega
    have hp : base.toNat ≤ (base + BitVec.ofNat 64 i).toNat ∧
        (base + BitVec.ofNat 64 i).toNat < base.toNat + prog.code.length := by
      rw [h1]; change 0x1000 ≤ 0x1000 + i ∧ 0x1000 + i < 0x1000 + prog.code.length; omega
    have hidx : (base + BitVec.ofNat 64 i).toNat - base.toNat = i := by
      rw [h1]; change 0x1000 + i - 0x1000 = i; omega
    have hcell : mem.cells (base + BitVec.ofNat 64 i) = some (some Perm.rx, prog.code[i]) := by
      dsimp only [mem]; rw [dite_eq_left_of_eq_true (eq_true hp)]; simp only [hidx]; rfl
    change mem.read8 (base + BitVec.ofNat 64 i) = prog.code[i] ∧
      mem.perm (base + BitVec.ofNat 64 i) = some Perm.rx ∧
      mem.isLazyFree (base + BitVec.ofNat 64 i) = false
    simp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell]
    exact ⟨trivial, rfl, rfl⟩
  have hcnt0 : blobScheduleCount (fun p => mem.read8 p) a.config = 0 := by
    change readLE (fun p => mem.read8 p) (0x20000 + 400) 8 = 0
    have hzero : ∀ j < 8, mem.read8 (addr (0x20000 + 400 + j)) = 0#8 := fun j hj => by
      have hnot1 : ¬(base.toNat ≤ (addr (0x20000 + 400 + j)).toNat ∧
          (addr (0x20000 + 400 + j)).toNat < base.toNat + prog.code.length) := by
        rw [hlen, words0_size]; change ¬(0x1000 ≤ _ ∧ _ < 0x1000 + 4 * 23)
        simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat]; omega
      have hmem2 : 0x20000 ≤ (addr (0x20000 + 400 + j)).toNat ∧
          (addr (0x20000 + 400 + j)).toNat < 0x20000 + configSize := by
        unfold configSize; simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat]; omega
      have hc : mem.cells (addr (0x20000 + 400 + j)) = some (some Perm.ro, 0#8) := by
        dsimp only [mem]; rw [dite_eq_right hnot1, ite_eq_left hmem2]
      simp [Arm64.Memory.read8, hc]
    have hrec : ∀ w off, off + w ≤ 8 →
        readLE (fun p => mem.read8 p) (0x20000 + 400 + off) w = 0 := by
      intro w
      induction w with
      | zero => intro _ _; rfl
      | succ w ihw =>
        intro off hoffw
        simp only [readLE, byteAt]
        have h1 := hzero off (by omega)
        have h2 := ihw (off + 1) (by omega)
        rw [show 0x20000 + 400 + (off + 1) = 0x20000 + 400 + off + 1 from by omega] at h2
        rw [h1, h2]; rfl
    exact hrec 8 0 (by omega)
  refine ⟨e, fun p => mem.read8 p, a,
    ⟨by decide, by decide, by unfold Fits configSize; decide, by unfold Fits; decide,
     by unfold Apart configSize; dsimp [a]; omega, by rw [hcnt0]; decide⟩,
    ⟨⟨rfl, rfl, rfl, rfl⟩, ?_⟩⟩
  exact
    { loaded := hloaded
      placed := by dsimp only [e, base]; rw [words0_size]; decide
      running := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argRegs := fun i hi => by
        have hi2 : i < 2 := by simpa [argsList] using hi
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
          simp [e, s, regs0, argReg, argsList, a,
            Arm64.State.readReg64, Arm64.RegFile.write, Arm64.RegFile.read] <;> decide
      argFit := fun x hx => by
        simp only [argsList, a, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> decide
      spAligned := by decide
      stackBytes := rfl
      stackRoom := by decide
      stackApart := fun p hp => by simp [Lantern.Proofs.ARM64.Contract.stack, e, s] at hp; omega
      dataApart := fun p hw hc => by
        change 0x30000 ≤ p.toNat ∧ p.toNat < 0x30000 + 8 at hw
        unfold Lantern.Proofs.ARM64.Contract.image Within at hc
        dsimp only [e, base] at hc
        rw [words0_size] at hc
        change 0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 4 * 23 at hc
        omega
      stackPerm := fun p hp => by simp [Lantern.Proofs.ARM64.Contract.stack, e, s] at hp; omega
      readPerm := fun p hp => by
        change 0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + configSize at hp
        have hnot_code : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
          rw [hlen, words0_size]; change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 4 * 23); omega
        have hcell : mem.cells p = some (some Perm.ro, 0#8) := by
          dsimp only [mem]; simp [hnot_code, hp]
        dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
          Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
        rw [hcell]; decide
      writePerm := fun p hp => by
        change 0x30000 ≤ p.toNat ∧ p.toNat < 0x30000 + 8 at hp
        have hnot_code : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
          rw [hlen, words0_size]; change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 4 * 23); omega
        have hnot_c : ¬(0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + configSize) := by
          dsimp only [configSize]; omega
        have hcell : mem.cells p = some (some Perm.rw, 0#8) := by
          dsimp only [mem]; simp [hnot_code, hnot_c, hp]
        dsimp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
          Arm64.Memory.allNoLazyFree, Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
        rw [hcell]; decide }

end Lantern.ARM64.lantern_compute_max_data_column_sidecar_size
