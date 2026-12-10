import LanternReference.U256Lo
import LanternModels.ARM64.lantern_u256_loImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
Formal verification of `lantern_u256_lo` on ARM64 (`Armv8.0-A`, AAPCS64),
across forks `bellatrix`..`gloas`, both presets (`mainnet`, `minimal`), and all 3 OSes
(`linux`, `windows`, `macos`), covering all 7 guarantee groups of `ARCHITECTURE.md` section 8.
-/
namespace Lantern.Proofs.ARM64.lantern_u256_lo

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_u256_lo
open Lantern.Reference
open Lantern.Reference.U256Lo
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers

abbrev Args := Lantern.Reference.U256Lo.Args

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 31

def mkEvent (inst : Arm64.Instr) (s : Arm64.State) : Event :=
  { pc := s.pc
    low := s.sp
    accesses := dataAccesses inst s
    target := if isCall inst then some s.pc else none }

def HasImage (e : Contract.Env) (_v : Variant) : Prop :=
  e.prog = Arm64.Program.ofWords e.base words0.toList ∧
  e.textBytes = 48 ∧
  e.entryOffset = 0 ∧
  e.mkEvent = mkEvent

def fixEnv (e : Contract.Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv

/-! ## Concrete decoded instructions (`words0`) -/

private def i0  : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 4#5) 24#16 0
private def i1  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 2#5) (.RegOffset (.gpr 0#5) (.gpr 4#5) .UXTX 0)
private def i2  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 3#5) (.RegOffset (.gpr 1#5) (.gpr 4#5) .UXTX 0)
private def i3  : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 2#5) (.gpr 3#5) .LSL 0
private def i4  : Arm64.Instr := .bCond .CC 24#64
private def i5  : Arm64.Instr := .bCond .HI 12#64
private def i6  : Arm64.Instr := .addSubImm .W64 .SUBS (.gpr 4#5) (.gpr 4#5) 8#12 false
private def i7  : Arm64.Instr := .bCond .CS 0xffffffffffffffe8#64
private def i8  : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def i9  : Arm64.Instr := .ret (.gpr 30#5)
private def i10 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 1#16 0
private def i11 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec_0  : Arm64.decode words0[0]  = some i0  := by decide
private theorem dec_1  : Arm64.decode words0[1]  = some i1  := by decide
private theorem dec_2  : Arm64.decode words0[2]  = some i2  := by decide
private theorem dec_3  : Arm64.decode words0[3]  = some i3  := by decide
private theorem dec_4  : Arm64.decode words0[4]  = some i4  := by decide
private theorem dec_5  : Arm64.decode words0[5]  = some i5  := by decide
private theorem dec_6  : Arm64.decode words0[6]  = some i6  := by decide
private theorem dec_7  : Arm64.decode words0[7]  = some i7  := by decide
private theorem dec_8  : Arm64.decode words0[8]  = some i8  := by decide
private theorem dec_9  : Arm64.decode words0[9]  = some i9  := by decide
private theorem dec_10 : Arm64.decode words0[10] = some i10 := by decide
private theorem dec_11 : Arm64.decode words0[11] = some i11 := by decide

private theorem fetchAt (e : Env) (m : Arm64.Memory) (idx : Nat) (hIdx : idx < 12)
    (hProg : e.prog = Arm64.Program.ofWords e.base words0.toList)
    (hLoad : e.prog.CodeLoaded m) :
    e.prog.fetchMem m (e.base + BitVec.ofNat 64 (4 * idx)) = Arm64.decode words0[idx] := by
  rw [hProg] at hLoad ⊢
  exact fetch_word_at e.base words0 m hLoad ⟨idx, hIdx⟩

/-! ## Memory, BitVec, and Flag Helpers -/

private theorem addr_add_nat (a b : Nat) : addr a + BitVec.ofNat 64 b = addr (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [addr, BitVec.toNat_add, Nat.mod_add_mod]

private theorem addr_within_sub {base len off k j : Nat} (hFits : Fits base len)
    (hOff : off + k ≤ len) (hj : j < k) :
    Within base len (addr (base + off) + BitVec.ofNat 64 j) := by
  rw [addr_add_nat]
  simp only [Within, addr, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by unfold Fits at hFits; omega)]
  omega

private theorem allPerm_of_forall {m : Arm64.Memory} {p : Option Perm → Bool} {base : BitVec 64} :
    ∀ n : Nat, (∀ j < n, p (m.perm (base + BitVec.ofNat 64 j)) = true) →
      m.allPerm p base n = true
  | 0, _ => rfl
  | n + 1, h => by
    simp only [Arm64.Memory.allPerm, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), allPerm_of_forall n fun j hj => ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 j]
    exact h (j + 1) (by omega)

private theorem allNoLazyFree_of_canRead1 {m : Arm64.Memory} {base : BitVec 64} :
    ∀ n : Nat, (∀ j < n, m.canRead (base + BitVec.ofNat 64 j) 1 = true) →
      m.allNoLazyFree base n = true
  | 0, _ => rfl
  | n + 1, h => by
    simp only [Arm64.Memory.allNoLazyFree, Bool.and_eq_true]
    refine ⟨?_, allNoLazyFree_of_canRead1 n fun j hj => ?_⟩
    · have h0 := h 0 (by omega)
      simp only [Arm64.Memory.canRead, Arm64.Memory.allNoLazyFree, Bool.and_eq_true,
        Bool.and_true, BitVec.add_zero] at h0
      exact h0.2
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 j]
      exact h (j + 1) (by omega)

private theorem canRead8_of_canRead1 (m : Arm64.Memory) (base : BitVec 64)
    (h : ∀ j < 8, m.canRead (base + BitVec.ofNat 64 j) 1 = true) :
    m.canRead base 8 = true := by
  simp only [Arm64.Memory.canRead, Bool.and_eq_true]
  refine ⟨allPerm_of_forall 8 fun j hj => ?_, allNoLazyFree_of_canRead1 8 h⟩
  have hj1 := h j hj
  simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Bool.and_eq_true, Bool.and_true] at hj1
  exact hj1.1

private theorem toNat_append {n m : Nat} (hi : BitVec n) (lo : BitVec m) :
    (hi ++ lo).toNat = hi.toNat * 2 ^ m + lo.toNat := by
  let hi' : BitVec (n + m) := hi.setWidth (n + m)
  let lo' : BitVec (n + m) := lo.setWidth (n + m)
  have hor : hi ++ lo = (hi' <<< m) ||| lo' := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    by_cases hkm : k < m
    · simp [hkm, lo', hk]
    · have hlo : lo'.getLsbD k = false := by
        simp only [lo', BitVec.getLsbD_setWidth, hk]
        change lo.toNat.testBit k = false
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lo.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
      have hlo_b : lo'[k] = false := by simpa [lo', hk] using hlo
      simp [hkm, hi', show k - m < n + m by omega, hk, hlo_b]
  have hdisj : (hi' <<< m) &&& lo' = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
    have hz : (0 : BitVec (n + m)).getLsbD k = false := BitVec.getLsbD_zero
    rw [hz]
    by_cases hkm : k < m
    · simp [hkm]
    · have hlo : lo'.getLsbD k = false := by
        simp only [lo', BitVec.getLsbD_setWidth, hk]
        change lo.toNat.testBit k = false
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lo.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hlo]
  have hadd := BitVec.add_eq_or_of_and_eq_zero (x := hi' <<< m) (y := lo') hdisj
  have hhi_val : hi'.toNat = hi.toNat := by
    dsimp [hi']; rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi.isLt (Nat.pow_le_pow_right (by decide) (by omega)))]
  have hlo_val : lo'.toNat = lo.toNat := by
    dsimp [lo']; rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lo.isLt (Nat.pow_le_pow_right (by decide) (by omega)))]
  rw [hor, ← hadd, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hhi_val, hlo_val]
  have hmul_lt : hi.toNat * 2 ^ m < 2 ^ (n + m) := by
    rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right hi.isLt (Nat.two_pow_pos m)
  have hsum_lt : hi.toNat * 2 ^ m + lo.toNat < 2 ^ (n + m) := by
    have hhi_le : hi.toNat + 1 ≤ 2 ^ n := hi.isLt
    have h1 : (hi.toNat + 1) * 2 ^ m ≤ 2 ^ n * 2 ^ m := Nat.mul_le_mul_right (2 ^ m) hhi_le
    rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add] at h1
    have hlo_lt := lo.isLt
    omega
  rw [Nat.mod_eq_of_lt hmul_lt, Nat.mod_eq_of_lt hsum_lt]

private theorem read64_toNat_eq_u64At (amem : Arm64.Memory) (m : Lantern.Reference.Memory)
    (hMem : ∀ p, amem.read8 p = m p) (base off : Nat) (_hFits : Fits base (off + 8)) :
    (amem.readSized .X64 false (addr (base + off))).toNat = u64At m (base + off) := by

  have hb : ∀ j < 8, (byteAt m (base + off + j)).toNat =
      (amem.read8 (addr (base + off) + BitVec.ofNat 64 j)).toNat := by
    intro j hj
    rw [addr_add_nat, hMem, Nat.add_assoc]
    rfl
  have b0 := hb 0 (by omega); simp only [BitVec.add_zero, Nat.add_zero] at b0
  have b1 := hb 1 (by omega)
  have b2 := hb 2 (by omega)
  have b3 := hb 3 (by omega)
  have b4 := hb 4 (by omega)
  have b5 := hb 5 (by omega)
  have b6 := hb 6 (by omega)
  have b7 := hb 7 (by omega)
  have hrhs : u64At m (base + off) =
      (byteAt m (base + off)).toNat +
      256 * ((byteAt m (base + off + 1)).toNat +
      256 * ((byteAt m (base + off + 2)).toNat +
      256 * ((byteAt m (base + off + 3)).toNat +
      256 * ((byteAt m (base + off + 4)).toNat +
      256 * ((byteAt m (base + off + 5)).toNat +
      256 * ((byteAt m (base + off + 6)).toNat +
      256 * ((byteAt m (base + off + 7)).toNat + 256 * 0))))))) := by
    unfold u64At readLE
    simp only [Nat.add_assoc]
    rfl
  rw [hrhs, b0, b1, b2, b3, b4, b5, b6, b7]
  unfold Arm64.Memory.readSized Arm64.Memory.read64
  simp only [toNat_append, show (2 ^ 8 : Nat) = 256 from rfl, BitVec.add_zero]
  omega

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
  unfold AddWithCarry64
  dsimp only
  change (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).msb = decide (y.toNat ≤ x.toNat)
  have hx := x.isLt
  have hy := y.isLt
  rw [BitVec.msb_eq_decide, sub_carry64_sum]
  by_cases h : y.toNat ≤ x.toNat <;> simp [h] <;> omega

private theorem sub_carry64_z (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.z = decide (x = y) := by
  unfold AddWithCarry64
  dsimp only
  change ((1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).setWidth 64 == 0#64) = decide (x = y)
  have hres : (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).setWidth 64 = x - y := by
    apply BitVec.eq_of_toNat_eq
    have hx := x.isLt
    have hy := y.isLt
    rw [BitVec.toNat_setWidth, sub_carry64_sum, BitVec.toNat_sub]
    omega
  rw [hres, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  exact ⟨fun h => by bv_omega, fun h => by rw [h]; bv_omega⟩

private theorem sub_carry64_res (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).1 = x - y := by
  unfold AddWithCarry64
  dsimp only
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have hy := y.isLt
  change (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).toNat % 2 ^ 64 = (x - y).toNat
  rw [sub_carry64_sum, BitVec.toNat_sub]
  omega

private theorem writeReg64_xzr (s : Arm64.State) (v : BitVec 64) :
    s.writeReg64 .xzr v = s := rfl

private theorem readReg64_writeReg64_gpr (s : Arm64.State) (i j : BitVec 5)
    (_hi : i ≠ 31#5) (hj : j ≠ 31#5) (v : BitVec 64) :
    (s.writeReg64 (.gpr i) v).readReg64 (.gpr j) =
      if j = i then v else s.readReg64 (.gpr j) := by
  by_cases h : j = i
  · subst h; simp only [ite_true]; exact writeReg64_readReg64_same s j hj v
  · simp only [h, ite_false]; exact writeReg64_readReg64_diff s i j v h

/-! ## Single-instruction step lemmas -/

private theorem step_i0 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i0 s
    s'.pc = s.pc + 4#64 ∧
    s'.readReg64 (.gpr 4#5) = 24#64 ∧
    (∀ k : BitVec 5, k ≠ 4#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.status = s.status := by
  refine ⟨rfl, ?_, ?_, rfl, rfl, rfl⟩
  · change (s.writeReg64 (.gpr 4#5) ((24#16 : BitVec 16).zeroExtend 64 <<< 0)).readReg64 (.gpr 4#5) = 24#64
    rw [writeReg64_readReg64_same _ _ (by decide)]; decide
  · intro k hk
    change (s.writeReg64 (.gpr 4#5) _).readReg64 (.gpr k) = _
    exact writeReg64_readReg64_diff _ _ _ _ hk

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

private theorem step_i3 (prog : Arm64.Program) (s : Arm64.State) :
    let x := s.readReg64 (.gpr 2#5)
    let y := s.readReg64 (.gpr 3#5)
    let s' := prog.evalInst i3 s
    s'.pc = s.pc + 4#64 ∧
    s'.pstate.c = decide (y.toNat ≤ x.toNat) ∧
    s'.pstate.z = decide (x = y) ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.status = s.status := by
  have heval : prog.evalInst i3 s =
      (s.setPState (AddWithCarry64 (s.readReg64 (.gpr 2#5)) (~~~(s.readReg64 (.gpr 3#5))) true).2).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc i3 Arm64.execAddSubShift
    simp [shiftVal, shift64, evalAddSub, Arm64.State.writeReg, Arm64.State.readReg]
    rfl
  rw [heval]
  refine ⟨rfl, ?_, ?_, fun _ => rfl, rfl, rfl, rfl⟩
  · exact sub_carry64_c _ _
  · exact sub_carry64_z _ _

private theorem step_bCond (prog : Arm64.Program) (s : Arm64.State) (c : CondCode) (off : BitVec 64) :
    let s' := prog.evalInst (.bCond c off) s
    s'.pc = (if ConditionHolds c s.pstate then s.pc + off else s.pc + 4#64) ∧
    s'.pstate = s.pstate ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.status = s.status := by
  have heval : prog.evalInst (.bCond c off) s =
      if ConditionHolds c s.pstate then s.setPC (s.pc + off) else s.advancePC := rfl
  rw [heval]
  split <;> exact ⟨rfl, rfl, fun _ => rfl, rfl, rfl, rfl⟩

private theorem step_i6 (prog : Arm64.Program) (s : Arm64.State) :
    let x := s.readReg64 (.gpr 4#5)
    let s' := prog.evalInst i6 s
    s'.pc = s.pc + 4#64 ∧
    s'.readReg64 (.gpr 4#5) = x - 8#64 ∧
    s'.pstate.c = decide (8 ≤ x.toNat) ∧
    (∀ k : BitVec 5, k ≠ 4#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.status = s.status := by
  have heval : prog.evalInst i6 s =
      ((s.writeReg64 (.gpr 4#5) (AddWithCarry64 (s.readReg64 (.gpr 4#5)) (~~~8#64) true).1).setPState
        (AddWithCarry64 (s.readReg64 (.gpr 4#5)) (~~~8#64) true).2).advancePC := by
    unfold Arm64.Program.evalInst Arm64.execInstWithSvc i6 Arm64.execAddSubImm
    simp [evalAddSub, Arm64.State.writeReg, Arm64.State.readReg]
  rw [heval]
  refine ⟨rfl, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · change ((s.writeReg64 (.gpr 4#5) _).readReg64 (.gpr 4#5)) = _
    rw [writeReg64_readReg64_same _ _ (by decide), sub_carry64_res]
  · exact sub_carry64_c _ _
  · intro k hk
    change ((s.writeReg64 (.gpr 4#5) _).readReg64 (.gpr k)) = _
    exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_mov_x0 (prog : Arm64.Program) (s : Arm64.State) (imm : BitVec 16) :
    let i : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) imm 0
    let s' := prog.evalInst i s
    s'.pc = s.pc + 4#64 ∧
    s'.readReg64 (.gpr 0#5) = imm.zeroExtend 64 ∧
    (∀ k : BitVec 5, k ≠ 0#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.status = s.status := by
  refine ⟨rfl, ?_, ?_, rfl, rfl, rfl⟩
  · change (s.writeReg64 (.gpr 0#5) (imm.zeroExtend 64 <<< 0)).readReg64 (.gpr 0#5) = imm.zeroExtend 64
    rw [writeReg64_readReg64_same _ _ (by decide)]; simp
  · intro k hk
    change (s.writeReg64 (.gpr 0#5) _).readReg64 (.gpr k) = _
    exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_ret (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i9 s
    s'.pc = s.readReg64 (.gpr 30#5) ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) ∧
    s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.status = s.status :=
  ⟨rfl, fun _ => rfl, rfl, rfl, rfl⟩

/-! ## Inductive Limb Comparison Helpers -/

private def limbsLoFrom : Nat → Lantern.Reference.Memory → Args → Bool
  | 0, m, x => u64At m x.a < u64At m x.b
  | n + 1, m, x =>
    let ak := u64At m (x.a + 8 * (n + 1))
    let bk := u64At m (x.b + 8 * (n + 1))
    ak < bk || (ak == bk && limbsLoFrom n m x)

private def acc8Addrs (p : Nat) : List Lantern.Reference.Address :=
  DataAccess.addresses ⟨false, addr p, 8⟩

private theorem acc8Addrs_within (base len off : Nat) (hFits : Fits base len)
    (hOff : off + 8 ≤ len) :
    ∀ p ∈ acc8Addrs (base + off), Within base len p := by
  intro p hp
  simp only [acc8Addrs, DataAccess.addresses, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨j, hj, rfl⟩
  exact addr_within_sub hFits hOff hj

private def limbsReadsFrom : Nat → Lantern.Reference.Memory → Args → List Lantern.Reference.Address
  | 0, _m, x => acc8Addrs x.a ++ acc8Addrs x.b
  | n + 1, m, x =>
    let ak := u64At m (x.a + 8 * (n + 1))
    let bk := u64At m (x.b + 8 * (n + 1))
    acc8Addrs (x.a + 8 * (n + 1)) ++ acc8Addrs (x.b + 8 * (n + 1)) ++
      (if ak = bk then limbsReadsFrom n m x else [])

private def limbsStepsFrom : Nat → Lantern.Reference.Memory → Args → Nat
  | 0, m, x =>
    let a0 := u64At m x.a
    let b0 := u64At m x.b
    if a0 < b0 then 6 else if b0 < a0 then 7 else 9
  | n + 1, m, x =>
    let ak := u64At m (x.a + 8 * (n + 1))
    let bk := u64At m (x.b + 8 * (n + 1))
    if ak < bk then 6 else if bk < ak then 7 else 7 + limbsStepsFrom n m x



private theorem bool_lt_eq_ite (x y : Nat) (r : Bool) :
    (decide (x < y) || (x == y && r)) = (if x < y then true else if y < x then false else r) := by
  by_cases h1 : x < y <;> by_cases h2 : y < x
  · omega
  · simp [h1]
  · have hne : (x == y) = false := beq_false_of_ne (by omega)
    simp [h1, h2, hne]
  · have heq : x = y := by omega
    subst heq; simp

private theorem limbsLoFrom_3_eq (m : Lantern.Reference.Memory) (x : Args) :
    limbsLoFrom 3 m x = u256Lo m x := by
  rw [u256Lo_eq_limbsLo]
  change (decide (u64At m (x.a + 24) < u64At m (x.b + 24)) ||
    (u64At m (x.a + 24) == u64At m (x.b + 24) &&
    (decide (u64At m (x.a + 16) < u64At m (x.b + 16)) ||
    (u64At m (x.a + 16) == u64At m (x.b + 16) &&
    (decide (u64At m (x.a + 8) < u64At m (x.b + 8)) ||
    (u64At m (x.a + 8) == u64At m (x.b + 8) &&
      decide (u64At m x.a < u64At m x.b))))))) =
    limbsLo (u64At m (x.a + 24)) (u64At m (x.a + 16)) (u64At m (x.a + 8)) (u64At m x.a)
      (u64At m (x.b + 24)) (u64At m (x.b + 16)) (u64At m (x.b + 8)) (u64At m x.b)
  unfold limbsLo
  rw [bool_lt_eq_ite (u64At m (x.a + 24)) (u64At m (x.b + 24)),
      bool_lt_eq_ite (u64At m (x.a + 16)) (u64At m (x.b + 16)),
      bool_lt_eq_ite (u64At m (x.a + 8)) (u64At m (x.b + 8))]

private theorem limbsStepsFrom_le : ∀ (n : Nat) (m : Lantern.Reference.Memory) (x : Args),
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

private theorem limbsReadsFrom_readable : ∀ (n : Nat) (_hn : n ≤ 3) (m : Lantern.Reference.Memory)
    (x : Args) (_hent : spec.entry m x) (p : Lantern.Reference.Address),
    p ∈ limbsReadsFrom n m x → spec.readable m x p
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
  have b1 : byteAt m₁ (base + off + 1) = byteAt m₂ (base + off + 1) := hb 1 (by omega)
  have b2 : byteAt m₁ (base + off + 2) = byteAt m₂ (base + off + 2) := hb 2 (by omega)
  have b3 : byteAt m₁ (base + off + 3) = byteAt m₂ (base + off + 3) := hb 3 (by omega)
  have b4 : byteAt m₁ (base + off + 4) = byteAt m₂ (base + off + 4) := hb 4 (by omega)
  have b5 : byteAt m₁ (base + off + 5) = byteAt m₂ (base + off + 5) := hb 5 (by omega)
  have b6 : byteAt m₁ (base + off + 6) = byteAt m₂ (base + off + 6) := hb 6 (by omega)
  have b7 : byteAt m₁ (base + off + 7) = byteAt m₂ (base + off + 7) := hb 7 (by omega)
  simp only [u64At, readLE, Nat.add_assoc] at *
  rw [b0, b1, b2, b3, b4, b5, b6, b7]

private theorem limbsFrom_congr : ∀ (n : Nat) (_hn : n ≤ 3) {m₁ m₂ : Lantern.Reference.Memory}
    {a : Args} (_hent : spec.entry m₁ a) (_hmem : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p),
    limbsReadsFrom n m₁ a = limbsReadsFrom n m₂ a ∧ limbsStepsFrom n m₁ a = limbsStepsFrom n m₂ a
  | 0, _, m₁, m₂, a, hent, hmem => by
    rcases hent with ⟨_, ha_fit, _, hb_fit⟩
    have ha0 : u64At m₁ a.a = u64At m₂ a.a := by
      simpa using u64At_congr a.a 32 0 ha_fit (by omega) (fun p hp => hmem p (Or.inl hp))
    have hb0 : u64At m₁ a.b = u64At m₂ a.b := by
      simpa using u64At_congr a.b 32 0 hb_fit (by omega) (fun p hp => hmem p (Or.inr hp))
    simp [limbsReadsFrom, limbsStepsFrom, ha0, hb0]
  | n + 1, hn, m₁, m₂, a, hent, hmem => by
    have hent' := hent
    rcases hent' with ⟨_, ha_fit, _, hb_fit⟩
    have ih := limbsFrom_congr n (by omega) hent hmem
    have ha : u64At m₁ (a.a + 8 * (n + 1)) = u64At m₂ (a.a + 8 * (n + 1)) :=
      u64At_congr a.a 32 (8 * (n + 1)) ha_fit (by omega) (fun p hp => hmem p (Or.inl hp))
    have hb : u64At m₁ (a.b + 8 * (n + 1)) = u64At m₂ (a.b + 8 * (n + 1)) :=
      u64At_congr a.b 32 (8 * (n + 1)) hb_fit (by omega) (fun p hp => hmem p (Or.inr hp))
    simp [limbsReadsFrom, limbsStepsFrom, ha, hb, ih.1, ih.2]

private noncomputable def nonStackImageFilter (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !decide (stack e p) && !decide (image e p)

private theorem dataBytes_eq_filter (e : Env) (write : Bool) (evs : List Event) :
    Contract.dataBytes e write evs =
      (((evs.flatMap Event.accesses).filter fun a => a.write == write).flatMap
        DataAccess.addresses).filter (nonStackImageFilter e) := rfl

private theorem filter_rd_pair (e : Env) (x y : BitVec 64) :
    List.filter (nonStackImageFilter e)
      (List.flatMap DataAccess.addresses
        (List.filter (fun a => a.write == false)
          [{ write := false, address := x, bytes := 8 },
           { write := false, address := y, bytes := 8 }])) =
    List.filter (nonStackImageFilter e) (DataAccess.addresses { write := false, address := x, bytes := 8 }) ++
    List.filter (nonStackImageFilter e) (DataAccess.addresses { write := false, address := y, bytes := 8 }) := by
  simp [List.flatMap_cons, List.filter_append]

/-! ## Tail (`i8/i9` and `i10/i11`) & Loop Induction Proofs -/

private theorem eval_ret0 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadm : Contract.Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hProg : e.prog = Arm64.Program.ofWords e.base words0.toList)
    (hMk : e.mkEvent = mkEvent)
    (s : Arm64.State) (hs_run : s.status = .Running) (hs_mem : s.mem = e.state.mem)
    (hs_pc : s.pc = e.base + 32#64) (hs_sp : s.sp = e.state.sp)
    (hs_x30 : s.readReg64 (.gpr 30#5) = ret e)
    (hs_saved : ∀ k, isCalleeSaved k = true → s.readReg64 (argReg k) = e.state.readReg64 (argReg k)) :
    ∃ f evs, DWalk e.prog e.mkEvent 0 s f evs ∧
      f.readReg64 (argReg 0) = 0#64 ∧ f.mem = e.state.mem ∧ Returned e f ∧
      (∀ ev ∈ evs, ev.low = e.state.sp ∧ ev.accesses = [] ∧ ev.target = none) ∧
      evs.length = 2 := by
  have hf8 : e.prog.fetchMem s.mem s.pc = some i8 := by
    rw [hs_pc, show (32#64 : BitVec 64) = BitVec.ofNat 64 (4 * 8) by decide,
      fetchAt e s.mem 8 (by decide) hProg (hs_mem ▸ hadm.loaded)]
    exact dec_8
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst i8 s := ⟨_, rfl⟩
  dsimp only [i8] at hs1_eq
  have hst1 := step_mov_x0 e.prog s 0#16
  dsimp only at hst1
  rw [← hs1_eq] at hst1
  have hs1_run : s1.status = .Running := hst1.2.2.2.2.2.trans hs_run
  have hs1_mem : s1.mem = e.state.mem := hst1.2.2.2.1.trans hs_mem
  have hs1_pc : s1.pc = e.base + 36#64 := by rw [hst1.1, hs_pc, BitVec.add_assoc]; rfl
  have hs1_sp : s1.sp = e.state.sp := hst1.2.2.2.2.1.trans hs_sp
  have hs1_x0 : s1.readReg64 (.gpr 0#5) = 0#64 := by simpa using hst1.2.1
  have hs1_x30 : s1.readReg64 (.gpr 30#5) = ret e :=
    (hst1.2.2.1 30#5 (by decide)).trans hs_x30
  have hs1_saved : ∀ k, isCalleeSaved k = true → s1.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk
    have hk_bound : k ≠ 0 ∧ k < 31 := by
      simp only [isCalleeSaved, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq] at hk
      omega
    have hk5 : BitVec.ofNat 5 k ≠ 0#5 := by
      intro h
      have ht := congrArg BitVec.toNat h
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at ht
      exact hk_bound.1 ht
    exact (hst1.2.2.1 (BitVec.ofNat 5 k) hk5).trans (hs_saved k hk)
  have hf9 : e.prog.fetchMem s1.mem s1.pc = some i9 := by
    rw [hs1_pc, show (36#64 : BitVec 64) = BitVec.ofNat 64 (4 * 9) by decide,
      fetchAt e s1.mem 9 (by decide) hProg (hs1_mem ▸ hadm.loaded)]
    exact dec_9
  obtain ⟨f, hf_eq⟩ : ∃ f, f = e.prog.evalInst i9 s1 := ⟨_, rfl⟩
  have hst2 := step_ret e.prog s1
  rw [← hf_eq] at hst2
  have hf_run : f.status = .Running := hst2.2.2.2.2.trans hs1_run
  refine ⟨f, [e.mkEvent i8 s, e.mkEvent i9 s1], ?_, ?_, hst2.2.2.1.trans hs1_mem, ?_, ?_, rfl⟩
  · exact dwalk_flat_step hs_run hf8 rfl rfl (hs1_eq ▸ (hf_eq ▸ DWalk.last (mkEv := e.mkEvent) hs1_run hf9 rfl (hf_eq ▸ hf_run)))
  · exact (hst2.2.1 0#5).trans hs1_x0
  · refine ⟨hst2.1.trans hs1_x30, hst2.2.2.2.1.trans hs1_sp, ?_, ?_⟩
    · intro k hk19 hk29
      exact (hst2.2.1 (BitVec.ofNat 5 k)).trans
        (hs1_saved k (by simp [isCalleeSaved]; omega))
    · exact (hst2.2.1 (BitVec.ofNat 5 18)).trans (hs1_saved 18 (by decide))
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl
    · simp [hMk, mkEvent, hs_sp, dataAccesses, i8, isCall]
    · simp [hMk, mkEvent, hs1_sp, dataAccesses, i9, isCall]

private theorem eval_ret1 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadm : Contract.Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hProg : e.prog = Arm64.Program.ofWords e.base words0.toList)
    (hMk : e.mkEvent = mkEvent)
    (s : Arm64.State) (hs_run : s.status = .Running) (hs_mem : s.mem = e.state.mem)
    (hs_pc : s.pc = e.base + 40#64) (hs_sp : s.sp = e.state.sp)
    (hs_x30 : s.readReg64 (.gpr 30#5) = ret e)
    (hs_saved : ∀ k, isCalleeSaved k = true → s.readReg64 (argReg k) = e.state.readReg64 (argReg k)) :
    ∃ f evs, DWalk e.prog e.mkEvent 0 s f evs ∧
      f.readReg64 (argReg 0) = 1#64 ∧ f.mem = e.state.mem ∧ Returned e f ∧
      (∀ ev ∈ evs, ev.low = e.state.sp ∧ ev.accesses = [] ∧ ev.target = none) ∧
      evs.length = 2 := by
  have hf10 : e.prog.fetchMem s.mem s.pc = some i10 := by
    rw [hs_pc, show (40#64 : BitVec 64) = BitVec.ofNat 64 (4 * 10) by decide,
      fetchAt e s.mem 10 (by decide) hProg (hs_mem ▸ hadm.loaded)]
    exact dec_10
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst i10 s := ⟨_, rfl⟩
  dsimp only [i10] at hs1_eq
  have hst1 := step_mov_x0 e.prog s 1#16
  dsimp only at hst1
  rw [← hs1_eq] at hst1
  have hs1_run : s1.status = .Running := hst1.2.2.2.2.2.trans hs_run
  have hs1_mem : s1.mem = e.state.mem := hst1.2.2.2.1.trans hs_mem
  have hs1_pc : s1.pc = e.base + 44#64 := by rw [hst1.1, hs_pc, BitVec.add_assoc]; rfl
  have hs1_sp : s1.sp = e.state.sp := hst1.2.2.2.2.1.trans hs_sp
  have hs1_x0 : s1.readReg64 (.gpr 0#5) = 1#64 := by simpa using hst1.2.1
  have hs1_x30 : s1.readReg64 (.gpr 30#5) = ret e :=
    (hst1.2.2.1 30#5 (by decide)).trans hs_x30
  have hs1_saved : ∀ k, isCalleeSaved k = true → s1.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk
    have hk_bound : k ≠ 0 ∧ k < 31 := by
      simp only [isCalleeSaved, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq] at hk
      omega
    have hk5 : BitVec.ofNat 5 k ≠ 0#5 := by
      intro h
      have ht := congrArg BitVec.toNat h
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at ht
      exact hk_bound.1 ht
    exact (hst1.2.2.1 (BitVec.ofNat 5 k) hk5).trans (hs_saved k hk)
  have hf11 : e.prog.fetchMem s1.mem s1.pc = some i11 := by
    rw [hs1_pc, show (44#64 : BitVec 64) = BitVec.ofNat 64 (4 * 11) by decide,
      fetchAt e s1.mem 11 (by decide) hProg (hs1_mem ▸ hadm.loaded)]
    exact dec_11
  obtain ⟨f, hf_eq⟩ : ∃ f, f = e.prog.evalInst i11 s1 := ⟨_, rfl⟩
  change f = e.prog.evalInst i9 s1 at hf_eq
  have hst2 := step_ret e.prog s1
  rw [← hf_eq] at hst2
  have hf_run : f.status = .Running := hst2.2.2.2.2.trans hs1_run
  refine ⟨f, [e.mkEvent i10 s, e.mkEvent i11 s1], ?_, ?_, hst2.2.2.1.trans hs1_mem, ?_, ?_, rfl⟩
  · exact dwalk_flat_step hs_run hf10 rfl rfl (hs1_eq ▸ (hf_eq ▸ DWalk.last (mkEv := e.mkEvent) hs1_run hf11 rfl (hf_eq ▸ hf_run)))
  · exact (hst2.2.1 0#5).trans hs1_x0
  · refine ⟨hst2.1.trans hs1_x30, hst2.2.2.2.1.trans hs1_sp, ?_, ?_⟩
    · intro k hk19 hk29
      exact (hst2.2.1 (BitVec.ofNat 5 k)).trans
        (hs1_saved k (by simp [isCalleeSaved]; omega))
    · exact (hst2.2.1 (BitVec.ofNat 5 18)).trans (hs1_saved 18 (by decide))
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl
    · simp [hMk, mkEvent, hs_sp, dataAccesses, i10, isCall]
    · simp [hMk, mkEvent, hs1_sp, dataAccesses, i11, isCall]

private theorem eval_cmp_step (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : Contract.Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hProg : e.prog = Arm64.Program.ofWords e.base words0.toList)
    (hMk : e.mkEvent = mkEvent)
    (k : Nat) (hk_le : k + 8 ≤ 32) (s : Arm64.State)
    (hs_run : s.status = .Running) (hs_mem : s.mem = e.state.mem)
    (hs_pc : s.pc = e.base + 4#64) (hs_sp : s.sp = e.state.sp)
    (hs_x0 : s.readReg64 (.gpr 0#5) = addr a.a) (hs_x1 : s.readReg64 (.gpr 1#5) = addr a.b)
    (hs_x4 : s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 k) (hs_x30 : s.readReg64 (.gpr 30#5) = ret e)
    (hs_saved : ∀ r, isCalleeSaved r = true → s.readReg64 (argReg r) = e.state.readReg64 (argReg r)) :
    ∃ s3 ev1 ev2 ev3,
      s.status = .Running ∧ e.prog.fetchMem s.mem s.pc = some i1 ∧
      isReturn i1 = false ∧ isCall i1 = false ∧
      let s1 := e.prog.evalInst i1 s
      s1.status = .Running ∧ e.prog.fetchMem s1.mem s1.pc = some i2 ∧
      isReturn i2 = false ∧ isCall i2 = false ∧
      let s2 := e.prog.evalInst i2 s1
      s2.status = .Running ∧ e.prog.fetchMem s2.mem s2.pc = some i3 ∧
      isReturn i3 = false ∧ isCall i3 = false ∧
      s3 = e.prog.evalInst i3 s2 ∧
      ev1 = e.mkEvent i1 s ∧ ev2 = e.mkEvent i2 s1 ∧ ev3 = e.mkEvent i3 s2 ∧
      s3.status = .Running ∧ s3.mem = e.state.mem ∧ s3.pc = e.base + 16#64 ∧ s3.sp = e.state.sp ∧
      s3.pstate.c = decide (u64At m (a.b + k) ≤ u64At m (a.a + k)) ∧
      s3.pstate.z = decide (u64At m (a.a + k) = u64At m (a.b + k)) ∧
      s3.readReg64 (.gpr 0#5) = addr a.a ∧ s3.readReg64 (.gpr 1#5) = addr a.b ∧
      s3.readReg64 (.gpr 4#5) = BitVec.ofNat 64 k ∧ s3.readReg64 (.gpr 30#5) = ret e ∧
      (∀ r, isCalleeSaved r = true → s3.readReg64 (argReg r) = e.state.readReg64 (argReg r)) ∧
      ev1.low = e.state.sp ∧ ev2.low = e.state.sp ∧ ev3.low = e.state.sp ∧
      ev1.target = none ∧ ev2.target = none ∧ ev3.target = none ∧
      ev1.accesses = [⟨false, addr (a.a + k), 8⟩] ∧
      ev2.accesses = [⟨false, addr (a.b + k), 8⟩] ∧
      ev3.accesses = [] := by
  rcases hent with ⟨_, ha_fit, _, hb_fit⟩
  have ha_ea : s.readReg64 (.gpr 0#5) + s.readReg64 (.gpr 4#5) = addr (a.a + k) := by
    rw [hs_x0, hs_x4, addr_add_nat]
  have hb_ea : s.readReg64 (.gpr 1#5) + s.readReg64 (.gpr 4#5) = addr (a.b + k) := by
    rw [hs_x1, hs_x4, addr_add_nat]
  have ha_can : s.mem.canRead (s.readReg64 (.gpr 0#5) + s.readReg64 (.gpr 4#5)) 8 = true := by
    rw [ha_ea, hs_mem]
    apply canRead8_of_canRead1
    intro j hj
    exact hadm.readPerm _ (Or.inl (addr_within_sub ha_fit hk_le hj))
  have hb_can : s.mem.canRead (s.readReg64 (.gpr 1#5) + s.readReg64 (.gpr 4#5)) 8 = true := by
    rw [hb_ea, hs_mem]
    apply canRead8_of_canRead1
    intro j hj
    exact hadm.readPerm _ (Or.inr (addr_within_sub hb_fit hk_le hj))
  have hf1 : e.prog.fetchMem s.mem s.pc = some i1 := by
    rw [hs_pc, show (4#64 : BitVec 64) = BitVec.ofNat 64 (4 * 1) by decide,
      fetchAt e s.mem 1 (by decide) hProg (hs_mem ▸ hadm.loaded)]
    exact dec_1
  let s1 := e.prog.evalInst i1 s
  have hst1 := step_ldr_reg e.prog s 2#5 0#5 4#5 (by decide) (by decide) ha_can
  dsimp only at hst1
  change s1.pc = _ ∧ s1.readReg64 (.gpr 2#5) = _ ∧ (∀ k : BitVec 5, k ≠ 2#5 → s1.readReg64 (.gpr k) = _) ∧
    s1.mem = _ ∧ s1.sp = _ ∧ s1.status = _ ∧ dataAccesses i1 s = _ at hst1
  have hs1_run : s1.status = .Running := hst1.2.2.2.2.2.1.trans hs_run
  have hs1_mem : s1.mem = e.state.mem := hst1.2.2.2.1.trans hs_mem
  have hs1_pc : s1.pc = e.base + 8#64 := by rw [hst1.1, hs_pc, BitVec.add_assoc]; rfl
  have hs1_sp : s1.sp = e.state.sp := hst1.2.2.2.2.1.trans hs_sp
  have hs1_x2_toNat : (s1.readReg64 (.gpr 2#5)).toNat = u64At m (a.a + k) := by
    rw [hst1.2.1, ha_ea, hs_mem]
    exact read64_toNat_eq_u64At e.state.mem m hadm.memory a.a k (by unfold Fits at ha_fit ⊢; omega)
  have hs1_x0 : s1.readReg64 (.gpr 0#5) = addr a.a := (hst1.2.2.1 0#5 (by decide)).trans hs_x0
  have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr a.b := (hst1.2.2.1 1#5 (by decide)).trans hs_x1
  have hs1_x4 : s1.readReg64 (.gpr 4#5) = BitVec.ofNat 64 k := (hst1.2.2.1 4#5 (by decide)).trans hs_x4
  have hs1_x30 : s1.readReg64 (.gpr 30#5) = ret e := (hst1.2.2.1 30#5 (by decide)).trans hs_x30
  have hs1_saved : ∀ r, isCalleeSaved r = true → s1.readReg64 (argReg r) = e.state.readReg64 (argReg r) := by
    intro r hr
    have hr_bound : r ≠ 2 ∧ r < 31 := by
      simp only [isCalleeSaved, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
      omega
    have hr5 : BitVec.ofNat 5 r ≠ 2#5 := by
      intro h; have ht := congrArg BitVec.toNat h
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r < 32)] at ht; exact hr_bound.1 ht
    exact (hst1.2.2.1 (BitVec.ofNat 5 r) hr5).trans (hs_saved r hr)
  have hacc1 : (e.mkEvent i1 s).accesses = [⟨false, addr (a.a + k), 8⟩] := by
    rw [hMk]; dsimp only [mkEvent]; rw [hst1.2.2.2.2.2.2, ha_ea]
  have hb_can1 : s1.mem.canRead (s1.readReg64 (.gpr 1#5) + s1.readReg64 (.gpr 4#5)) 8 = true := by
    rw [hs1_mem, hs1_x1, hs1_x4, addr_add_nat]
    rw [hs_mem, hb_ea] at hb_can; exact hb_can
  have hb_ea1 : s1.readReg64 (.gpr 1#5) + s1.readReg64 (.gpr 4#5) = addr (a.b + k) := by
    rw [hs1_x1, hs1_x4, addr_add_nat]
  have hf2 : e.prog.fetchMem s1.mem s1.pc = some i2 := by
    rw [hs1_pc, show (8#64 : BitVec 64) = BitVec.ofNat 64 (4 * 2) by decide,
      fetchAt e s1.mem 2 (by decide) hProg (hs1_mem ▸ hadm.loaded)]
    exact dec_2
  let s2 := e.prog.evalInst i2 s1
  have hst2 := step_ldr_reg e.prog s1 3#5 1#5 4#5 (by decide) (by decide) hb_can1
  dsimp only at hst2
  change s2.pc = _ ∧ s2.readReg64 (.gpr 3#5) = _ ∧ (∀ k : BitVec 5, k ≠ 3#5 → s2.readReg64 (.gpr k) = _) ∧
    s2.mem = _ ∧ s2.sp = _ ∧ s2.status = _ ∧ dataAccesses i2 s1 = _ at hst2
  have hs2_run : s2.status = .Running := hst2.2.2.2.2.2.1.trans hs1_run
  have hs2_mem : s2.mem = e.state.mem := hst2.2.2.2.1.trans hs1_mem
  have hs2_pc : s2.pc = e.base + 12#64 := by rw [hst2.1, hs1_pc, BitVec.add_assoc]; rfl
  have hs2_sp : s2.sp = e.state.sp := hst2.2.2.2.2.1.trans hs1_sp
  have hs2_x2 : s2.readReg64 (.gpr 2#5) = s1.readReg64 (.gpr 2#5) := hst2.2.2.1 2#5 (by decide)
  have hs2_x3_toNat : (s2.readReg64 (.gpr 3#5)).toNat = u64At m (a.b + k) := by
    rw [hst2.2.1, hb_ea1, hs1_mem]
    exact read64_toNat_eq_u64At e.state.mem m hadm.memory a.b k (by unfold Fits at hb_fit ⊢; omega)
  have hs2_x0 : s2.readReg64 (.gpr 0#5) = addr a.a := (hst2.2.2.1 0#5 (by decide)).trans hs1_x0
  have hs2_x1 : s2.readReg64 (.gpr 1#5) = addr a.b := (hst2.2.2.1 1#5 (by decide)).trans hs1_x1
  have hs2_x4 : s2.readReg64 (.gpr 4#5) = BitVec.ofNat 64 k := (hst2.2.2.1 4#5 (by decide)).trans hs1_x4
  have hs2_x30 : s2.readReg64 (.gpr 30#5) = ret e := (hst2.2.2.1 30#5 (by decide)).trans hs1_x30
  have hs2_saved : ∀ r, isCalleeSaved r = true → s2.readReg64 (argReg r) = e.state.readReg64 (argReg r) := by
    intro r hr
    have hr_bound : r ≠ 3 ∧ r < 31 := by
      simp only [isCalleeSaved, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
      omega
    have hr5 : BitVec.ofNat 5 r ≠ 3#5 := by
      intro h; have ht := congrArg BitVec.toNat h
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r < 32)] at ht; exact hr_bound.1 ht
    exact (hst2.2.2.1 (BitVec.ofNat 5 r) hr5).trans (hs1_saved r hr)
  have hacc2 : (e.mkEvent i2 s1).accesses = [⟨false, addr (a.b + k), 8⟩] := by
    rw [hMk]; dsimp only [mkEvent]; rw [hst2.2.2.2.2.2.2, hb_ea1]
  have hf3 : e.prog.fetchMem s2.mem s2.pc = some i3 := by
    rw [hs2_pc, show (12#64 : BitVec 64) = BitVec.ofNat 64 (4 * 3) by decide,
      fetchAt e s2.mem 3 (by decide) hProg (hs2_mem ▸ hadm.loaded)]
    exact dec_3
  let s3 := e.prog.evalInst i3 s2
  have hst3 := step_i3 e.prog s2
  have hs3_c : s3.pstate.c = decide (u64At m (a.b + k) ≤ u64At m (a.a + k)) := by
    rw [hst3.2.1, hs2_x2, hs1_x2_toNat, hs2_x3_toNat]
  have hs3_z : s3.pstate.z = decide (u64At m (a.a + k) = u64At m (a.b + k)) := by
    rw [hst3.2.2.1, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    constructor
    · intro h; have ht := congrArg BitVec.toNat h
      rw [hs2_x2, hs1_x2_toNat, hs2_x3_toNat] at ht; exact ht
    · intro h; apply BitVec.eq_of_toNat_eq
      rw [hs2_x2, hs1_x2_toNat, hs2_x3_toNat]; exact h
  refine ⟨s3, e.mkEvent i1 s, e.mkEvent i2 s1, e.mkEvent i3 s2,
    hs_run, hf1, rfl, rfl,
    hs1_run, hf2, rfl, rfl,
    hs2_run, hf3, rfl, rfl,
    rfl, rfl, rfl, rfl,
    hst3.2.2.2.2.2.2.trans hs2_run,
    hst3.2.2.2.2.1.trans hs2_mem,
    by rw [hst3.1, hs2_pc, BitVec.add_assoc]; rfl,
    hst3.2.2.2.2.2.1.trans hs2_sp,
    hs3_c, hs3_z,
    (hst3.2.2.2.1 0#5).trans hs2_x0,
    (hst3.2.2.2.1 1#5).trans hs2_x1,
    (hst3.2.2.2.1 4#5).trans hs2_x4,
    (hst3.2.2.2.1 30#5).trans hs2_x30,
    fun r hr => by simp only [argReg] at *; exact (hst3.2.2.2.1 (BitVec.ofNat 5 r)).trans (hs2_saved r hr),
    by simp [hMk, mkEvent, hs_sp],
    by simp [hMk, mkEvent, hs1_sp],
    by simp [hMk, mkEvent, hs2_sp],
    by simp [hMk, mkEvent, i1, isCall],
    by simp [hMk, mkEvent, i2, isCall],
    by simp [hMk, mkEvent, i3, isCall],
    hacc1, hacc2, by simp [hMk, mkEvent, dataAccesses, i3]⟩

private theorem eval_branch_tail (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadm : Contract.Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hProg : e.prog = Arm64.Program.ofWords e.base words0.toList)
    (hMk : e.mkEvent = mkEvent)
    (k : Nat) (hk_lt : k < 2 ^ 64)
    (s3 : Arm64.State)
    (hs3_run : s3.status = .Running) (hs3_mem : s3.mem = e.state.mem)
    (hs3_pc : s3.pc = e.base + 16#64) (hs3_sp : s3.sp = e.state.sp)
    (hs3_c : s3.pstate.c = decide (u64At m (a.b + k) ≤ u64At m (a.a + k)))
    (hs3_z : s3.pstate.z = decide (u64At m (a.a + k) = u64At m (a.b + k)))
    (hs3_x0 : s3.readReg64 (.gpr 0#5) = addr a.a) (hs3_x1 : s3.readReg64 (.gpr 1#5) = addr a.b)
    (hs3_x4 : s3.readReg64 (.gpr 4#5) = BitVec.ofNat 64 k) (hs3_x30 : s3.readReg64 (.gpr 30#5) = ret e)
    (hs3_saved : ∀ r, isCalleeSaved r = true → s3.readReg64 (argReg r) = e.state.readReg64 (argReg r))
    (hlt : ¬u64At m (a.a + k) < u64At m (a.b + k))
    (hgt : ¬u64At m (a.b + k) < u64At m (a.a + k)) :
    ∃ s7 ev4 ev5 ev6 ev7,
      s3.status = .Running ∧ e.prog.fetchMem s3.mem s3.pc = some i4 ∧
      isReturn i4 = false ∧ isCall i4 = false ∧
      let s4 := e.prog.evalInst i4 s3
      s4.status = .Running ∧ e.prog.fetchMem s4.mem s4.pc = some i5 ∧
      isReturn i5 = false ∧ isCall i5 = false ∧
      let s5 := e.prog.evalInst i5 s4
      s5.status = .Running ∧ e.prog.fetchMem s5.mem s5.pc = some i6 ∧
      isReturn i6 = false ∧ isCall i6 = false ∧
      let s6 := e.prog.evalInst i6 s5
      s6.status = .Running ∧ e.prog.fetchMem s6.mem s6.pc = some i7 ∧
      isReturn i7 = false ∧ isCall i7 = false ∧
      s7 = e.prog.evalInst i7 s6 ∧
      ev4 = e.mkEvent i4 s3 ∧ ev5 = e.mkEvent i5 s4 ∧ ev6 = e.mkEvent i6 s5 ∧ ev7 = e.mkEvent i7 s6 ∧
      s7.status = .Running ∧ s7.mem = e.state.mem ∧ s7.sp = e.state.sp ∧
      s7.pc = (if 8 ≤ k then e.base + 4#64 else e.base + 32#64) ∧
      s7.readReg64 (.gpr 0#5) = addr a.a ∧ s7.readReg64 (.gpr 1#5) = addr a.b ∧
      s7.readReg64 (.gpr 4#5) = BitVec.ofNat 64 k - 8#64 ∧ s7.readReg64 (.gpr 30#5) = ret e ∧
      (∀ r, isCalleeSaved r = true → s7.readReg64 (argReg r) = e.state.readReg64 (argReg r)) ∧
      ev4.low = e.state.sp ∧ ev5.low = e.state.sp ∧ ev6.low = e.state.sp ∧ ev7.low = e.state.sp ∧
      ev4.target = none ∧ ev5.target = none ∧ ev6.target = none ∧ ev7.target = none ∧
      ev4.accesses = [] ∧ ev5.accesses = [] ∧ ev6.accesses = [] ∧ ev7.accesses = [] := by
  have heq_limb : u64At m (a.a + k) = u64At m (a.b + k) := by omega
  have hf4 : e.prog.fetchMem s3.mem s3.pc = some i4 := by
    rw [hs3_pc, show (16#64 : BitVec 64) = BitVec.ofNat 64 (4 * 4) by decide,
      fetchAt e s3.mem 4 (by decide) hProg (hs3_mem ▸ hadm.loaded)]
    exact dec_4
  let s4 := e.prog.evalInst i4 s3
  have hst4 := step_bCond e.prog s3 .CC 24#64
  dsimp only at hst4
  change s4.pc = _ ∧ s4.pstate = _ ∧ (∀ k : BitVec 5, s4.readReg64 (.gpr k) = _) ∧
    s4.mem = _ ∧ s4.sp = _ ∧ s4.status = _ at hst4
  have hcond4 : ConditionHolds .CC s3.pstate = false := by simp [ConditionHolds, hs3_c]; omega
  have hs4_run : s4.status = .Running := hst4.2.2.2.2.2.trans hs3_run
  have hs4_mem : s4.mem = e.state.mem := hst4.2.2.2.1.trans hs3_mem
  have hs4_sp : s4.sp = e.state.sp := hst4.2.2.2.2.1.trans hs3_sp
  have hs4_pc : s4.pc = e.base + 20#64 := by
    rw [hst4.1]; simp only [hcond4, Bool.false_eq_true, ↓reduceIte, hs3_pc, BitVec.add_assoc]; rfl
  have hf5 : e.prog.fetchMem s4.mem s4.pc = some i5 := by
    rw [hs4_pc, show (20#64 : BitVec 64) = BitVec.ofNat 64 (4 * 5) by decide,
      fetchAt e s4.mem 5 (by decide) hProg (hs4_mem ▸ hadm.loaded)]
    exact dec_5
  let s5 := e.prog.evalInst i5 s4
  have hst5 := step_bCond e.prog s4 .HI 12#64
  dsimp only at hst5
  change s5.pc = _ ∧ s5.pstate = _ ∧ (∀ k : BitVec 5, s5.readReg64 (.gpr k) = _) ∧
    s5.mem = _ ∧ s5.sp = _ ∧ s5.status = _ at hst5
  have hcond5 : ConditionHolds .HI s4.pstate = false := by
    simp [ConditionHolds, hst4.2.1, hs3_z, heq_limb]
  have hs5_run : s5.status = .Running := hst5.2.2.2.2.2.trans hs4_run
  have hs5_mem : s5.mem = e.state.mem := hst5.2.2.2.1.trans hs4_mem
  have hs5_sp : s5.sp = e.state.sp := hst5.2.2.2.2.1.trans hs4_sp
  have hs5_pc : s5.pc = e.base + 24#64 := by
    rw [hst5.1]; simp only [hcond5, Bool.false_eq_true, ↓reduceIte, hs4_pc, BitVec.add_assoc]; rfl
  have hs5_x4 : s5.readReg64 (.gpr 4#5) = BitVec.ofNat 64 k := by
    rw [hst5.2.2.1, hst4.2.2.1]; exact hs3_x4
  have hf6 : e.prog.fetchMem s5.mem s5.pc = some i6 := by
    rw [hs5_pc, show (24#64 : BitVec 64) = BitVec.ofNat 64 (4 * 6) by decide,
      fetchAt e s5.mem 6 (by decide) hProg (hs5_mem ▸ hadm.loaded)]
    exact dec_6
  let s6 := e.prog.evalInst i6 s5
  have hst6 := step_i6 e.prog s5
  have hs6_run : s6.status = .Running := hst6.2.2.2.2.2.2.trans hs5_run
  have hs6_mem : s6.mem = e.state.mem := hst6.2.2.2.2.1.trans hs5_mem
  have hs6_sp : s6.sp = e.state.sp := hst6.2.2.2.2.2.1.trans hs5_sp
  have hs6_pc : s6.pc = e.base + 28#64 := by rw [hst6.1, hs5_pc, BitVec.add_assoc]; rfl
  have hs6_c : s6.pstate.c = decide (8 ≤ k) := by
    rw [hst6.2.2.1, hs5_x4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk_lt]
  have hf7 : e.prog.fetchMem s6.mem s6.pc = some i7 := by
    rw [hs6_pc, show (28#64 : BitVec 64) = BitVec.ofNat 64 (4 * 7) by decide,
      fetchAt e s6.mem 7 (by decide) hProg (hs6_mem ▸ hadm.loaded)]
    exact dec_7
  let s7 := e.prog.evalInst i7 s6
  have hst7 := step_bCond e.prog s6 .CS 0xffffffffffffffe8#64
  dsimp only at hst7
  change s7.pc = _ ∧ s7.pstate = _ ∧ (∀ k : BitVec 5, s7.readReg64 (.gpr k) = _) ∧
    s7.mem = _ ∧ s7.sp = _ ∧ s7.status = _ at hst7
  have hs7_pc : s7.pc = (if 8 ≤ k then e.base + 4#64 else e.base + 32#64) := by
    rw [hst7.1]
    by_cases h8 : 8 ≤ k
    · have hc : ConditionHolds .CS s6.pstate = true := by simp [ConditionHolds, hs6_c, h8]
      simp only [hc, ↓reduceIte, h8, hs6_pc, BitVec.add_assoc]; rfl
    · have hc : ConditionHolds .CS s6.pstate = false := by simp [ConditionHolds, hs6_c, h8]
      simp only [hc, Bool.false_eq_true, ↓reduceIte, h8, hs6_pc, BitVec.add_assoc]; rfl
  refine ⟨s7, e.mkEvent i4 s3, e.mkEvent i5 s4, e.mkEvent i6 s5, e.mkEvent i7 s6,
    hs3_run, hf4, rfl, rfl,
    hs4_run, hf5, rfl, rfl,
    hs5_run, hf6, rfl, rfl,
    hs6_run, hf7, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl,
    hst7.2.2.2.2.2.trans hs6_run,
    hst7.2.2.2.1.trans hs6_mem,
    hst7.2.2.2.2.1.trans hs6_sp,
    hs7_pc,
    (hst7.2.2.1 0#5).trans ((hst6.2.2.2.1 0#5 (by decide)).trans (by rw [hst5.2.2.1, hst4.2.2.1]; exact hs3_x0)),
    (hst7.2.2.1 1#5).trans ((hst6.2.2.2.1 1#5 (by decide)).trans (by rw [hst5.2.2.1, hst4.2.2.1]; exact hs3_x1)),
    by rw [hst7.2.2.1, hst6.2.1, hs5_x4],
    (hst7.2.2.1 30#5).trans ((hst6.2.2.2.1 30#5 (by decide)).trans (by rw [hst5.2.2.1, hst4.2.2.1]; exact hs3_x30)),
    fun r hr => by
      have hr_bound : r ≠ 4 ∧ r < 31 := by
        simp only [isCalleeSaved, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
        omega
      have hr5 : BitVec.ofNat 5 r ≠ 4#5 := by
        intro h; have ht := congrArg BitVec.toNat h
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r < 32)] at ht; exact hr_bound.1 ht
      simp only [argReg] at *
      rw [hst7.2.2.1, hst6.2.2.2.1 _ hr5, hst5.2.2.1, hst4.2.2.1]
      exact hs3_saved r hr,
    by simp [hMk, mkEvent, hs3_sp],
    by simp [hMk, mkEvent, hs4_sp],
    by simp [hMk, mkEvent, hs5_sp],
    by simp [hMk, mkEvent, hs6_sp],
    by simp [hMk, mkEvent, i4, isCall],
    by simp [hMk, mkEvent, i5, isCall],
    by simp [hMk, mkEvent, i6, isCall],
    by simp [hMk, mkEvent, i7, isCall],
    by simp [hMk, mkEvent, dataAccesses, i4],
    by simp [hMk, mkEvent, dataAccesses, i5],
    by simp [hMk, mkEvent, dataAccesses, i6],
    by simp [hMk, mkEvent, dataAccesses, i7]⟩

private theorem eval_iter_lt (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : Contract.Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hProg : e.prog = Arm64.Program.ofWords e.base words0.toList)
    (hMk : e.mkEvent = mkEvent)
    (n : Nat) (hn : n ≤ 3) (s : Arm64.State)
    (hs_run : s.status = .Running) (hs_mem : s.mem = e.state.mem) (hs_pc : s.pc = e.base + 4#64) (hs_sp : s.sp = e.state.sp)
    (hs_x0 : s.readReg64 (.gpr 0#5) = addr a.a) (hs_x1 : s.readReg64 (.gpr 1#5) = addr a.b)
    (hs_x4 : s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (8 * n)) (hs_x30 : s.readReg64 (.gpr 30#5) = ret e)
    (hs_saved : ∀ k, isCalleeSaved k = true → s.readReg64 (argReg k) = e.state.readReg64 (argReg k))
    (hlt : u64At m (a.a + 8 * n) < u64At m (a.b + 8 * n)) :
    ∃ f evs, DWalk e.prog e.mkEvent 0 s f evs ∧
      (f.readReg64 (argReg 0)).toNat = (if limbsLoFrom n m a then 1 else 0) ∧
      f.mem = e.state.mem ∧ Returned e f ∧
      (∀ ev ∈ evs, ev.low = e.state.sp) ∧
      (∀ ev ∈ evs, ev.target = none) ∧
      Contract.dataBytes e true evs = [] ∧
      Contract.dataBytes e false evs = (limbsReadsFrom n m a).filter (nonStackImageFilter e) ∧
      evs.length = limbsStepsFrom n m a := by
  obtain ⟨s3, ev1, ev2, ev3, hr0, hf1, hnr1, hnc1, hr1, hf2, hnr2, hnc2, hr2, hf3, hnr3, hnc3,
    hs3_eq, hev1, hev2, hev3, hs3_run, hs3_mem, hs3_pc, hs3_sp, hs3_c, _,
    _, _, _, hs3_x30, hs3_saved, hl1, hl2, hl3, ht1, ht2, ht3, ha1, ha2, ha3⟩ :=
    eval_cmp_step e m a hent hadm hProg hMk (8 * n) (by omega) s
      hs_run hs_mem hs_pc hs_sp hs_x0 hs_x1 hs_x4 hs_x30 hs_saved
  have hf4 : e.prog.fetchMem s3.mem s3.pc = some i4 := by
    rw [hs3_pc, show (16#64 : BitVec 64) = BitVec.ofNat 64 (4 * 4) by decide,
      fetchAt e s3.mem 4 (by decide) hProg (hs3_mem ▸ hadm.loaded)]
    exact dec_4
  let s4 := e.prog.evalInst i4 s3
  have hst4 := step_bCond e.prog s3 .CC 24#64
  dsimp only at hst4
  change s4.pc = _ ∧ s4.pstate = _ ∧ (∀ k : BitVec 5, s4.readReg64 (.gpr k) = _) ∧
    s4.mem = _ ∧ s4.sp = _ ∧ s4.status = _ at hst4
  have hcond4 : ConditionHolds .CC s3.pstate = true := by simp [ConditionHolds, hs3_c]; omega
  have hs4_pc : s4.pc = e.base + 40#64 := by
    rw [hst4.1]; simp only [hcond4, ↓reduceIte, hs3_pc, BitVec.add_assoc]; rfl
  obtain ⟨f, evs, hdw, hx0, hmem, hret, hev_tail, hlen⟩ :=
    eval_ret1 e m a hadm hProg hMk s4 (hst4.2.2.2.2.2.trans hs3_run)
      (hst4.2.2.2.1.trans hs3_mem) hs4_pc (hst4.2.2.2.2.1.trans hs3_sp)
      (by rw [hst4.2.2.1]; exact hs3_x30)
      (fun r hr => by simp only [argReg] at *; rw [hst4.2.2.1]; exact hs3_saved r hr)
  refine ⟨f, ev1 :: ev2 :: ev3 :: e.mkEvent i4 s3 :: evs, ?_, ?_, hmem, hret, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hev1, hev2, hev3]
    exact dwalk_flat_step hr0 hf1 hnr1 hnc1
      (dwalk_flat_step hr1 hf2 hnr2 hnc2
        (dwalk_flat_step hr2 hf3 hnr3 hnc3
          (hs3_eq ▸ dwalk_flat_step hs3_run hf4 rfl rfl hdw)))
  · rw [hx0]
    cases n with
    | zero =>
      have hlt' : u64At m a.a < u64At m a.b := by simpa using hlt
      simp [limbsLoFrom, hlt']
    | succ m' => simp [limbsLoFrom, hlt]
  · intro ev hev; simp only [List.mem_cons] at hev
    rcases hev with rfl | rfl | rfl | rfl | hev
    · exact hl1
    · exact hl2
    · exact hl3
    · simp [hMk, mkEvent, hs3_sp]
    · exact (hev_tail ev hev).1
  · intro ev hev; simp only [List.mem_cons] at hev
    rcases hev with rfl | rfl | rfl | rfl | hev
    · exact ht1
    · exact ht2
    · exact ht3
    · simp [hMk, mkEvent, i4, isCall]
    · exact (hev_tail ev hev).2.2
  · rw [dataBytes_eq_filter]
    have hacc_tail : evs.flatMap Event.accesses = [] := by
      rw [List.flatMap_eq_nil_iff]; intro ev hev; exact (hev_tail ev hev).2.1
    have ha4 : (e.mkEvent i4 s3).accesses = [] := by simp [hMk, mkEvent, dataAccesses, i4]
    have hacc_all : (ev1 :: ev2 :: ev3 :: e.mkEvent i4 s3 :: evs).flatMap Event.accesses =
        [⟨false, addr (a.a + 8 * n), 8⟩, ⟨false, addr (a.b + 8 * n), 8⟩] := by
      simp [List.flatMap_cons, ha1, ha2, ha3, ha4, hacc_tail]
    rw [hacc_all]; rfl
  · rw [dataBytes_eq_filter]
    have hacc_tail : evs.flatMap Event.accesses = [] := by
      rw [List.flatMap_eq_nil_iff]; intro ev hev; exact (hev_tail ev hev).2.1
    have ha4 : (e.mkEvent i4 s3).accesses = [] := by simp [hMk, mkEvent, dataAccesses, i4]
    have hacc_all : (ev1 :: ev2 :: ev3 :: e.mkEvent i4 s3 :: evs).flatMap Event.accesses =
        [⟨false, addr (a.a + 8 * n), 8⟩, ⟨false, addr (a.b + 8 * n), 8⟩] := by
      simp [List.flatMap_cons, ha1, ha2, ha3, ha4, hacc_tail]
    have hread_eq : limbsReadsFrom n m a = acc8Addrs (a.a + 8 * n) ++ acc8Addrs (a.b + 8 * n) := by
      cases n with
      | zero => simp [limbsReadsFrom]
      | succ m' =>
        have hne : u64At m (a.a + 8 * (m' + 1)) ≠ u64At m (a.b + 8 * (m' + 1)) := by omega
        simp [limbsReadsFrom, hne]
    rw [hacc_all, filter_rd_pair, hread_eq]
    simp only [acc8Addrs, List.filter_append]
  · have hst_eq : limbsStepsFrom n m a = 6 := by
      cases n with
      | zero =>
        have hlt' : u64At m a.a < u64At m a.b := by simpa using hlt
        simp [limbsStepsFrom, hlt']
      | succ m' => simp [limbsStepsFrom, hlt]
    simp [hlen, hst_eq]

private theorem eval_iter_gt (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : Contract.Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hProg : e.prog = Arm64.Program.ofWords e.base words0.toList)
    (hMk : e.mkEvent = mkEvent)
    (n : Nat) (hn : n ≤ 3) (s : Arm64.State)
    (hs_run : s.status = .Running) (hs_mem : s.mem = e.state.mem) (hs_pc : s.pc = e.base + 4#64) (hs_sp : s.sp = e.state.sp)
    (hs_x0 : s.readReg64 (.gpr 0#5) = addr a.a) (hs_x1 : s.readReg64 (.gpr 1#5) = addr a.b)
    (hs_x4 : s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (8 * n)) (hs_x30 : s.readReg64 (.gpr 30#5) = ret e)
    (hs_saved : ∀ k, isCalleeSaved k = true → s.readReg64 (argReg k) = e.state.readReg64 (argReg k))
    (hlt : ¬u64At m (a.a + 8 * n) < u64At m (a.b + 8 * n))
    (hgt : u64At m (a.b + 8 * n) < u64At m (a.a + 8 * n)) :
    ∃ f evs, DWalk e.prog e.mkEvent 0 s f evs ∧
      (f.readReg64 (argReg 0)).toNat = (if limbsLoFrom n m a then 1 else 0) ∧
      f.mem = e.state.mem ∧ Returned e f ∧
      (∀ ev ∈ evs, ev.low = e.state.sp) ∧
      (∀ ev ∈ evs, ev.target = none) ∧
      Contract.dataBytes e true evs = [] ∧
      Contract.dataBytes e false evs = (limbsReadsFrom n m a).filter (nonStackImageFilter e) ∧
      evs.length = limbsStepsFrom n m a := by
  obtain ⟨s3, ev1, ev2, ev3, hr0, hf1, hnr1, hnc1, hr1, hf2, hnr2, hnc2, hr2, hf3, hnr3, hnc3,
    hs3_eq, hev1, hev2, hev3, hs3_run, hs3_mem, hs3_pc, hs3_sp, hs3_c, hs3_z,
    _, _, _, hs3_x30, hs3_saved, hl1, hl2, hl3, ht1, ht2, ht3, ha1, ha2, ha3⟩ :=
    eval_cmp_step e m a hent hadm hProg hMk (8 * n) (by omega) s
      hs_run hs_mem hs_pc hs_sp hs_x0 hs_x1 hs_x4 hs_x30 hs_saved
  have hf4 : e.prog.fetchMem s3.mem s3.pc = some i4 := by
    rw [hs3_pc, show (16#64 : BitVec 64) = BitVec.ofNat 64 (4 * 4) by decide,
      fetchAt e s3.mem 4 (by decide) hProg (hs3_mem ▸ hadm.loaded)]
    exact dec_4
  let s4 := e.prog.evalInst i4 s3
  have hst4 := step_bCond e.prog s3 .CC 24#64
  dsimp only at hst4
  change s4.pc = _ ∧ s4.pstate = _ ∧ (∀ k : BitVec 5, s4.readReg64 (.gpr k) = _) ∧
    s4.mem = _ ∧ s4.sp = _ ∧ s4.status = _ at hst4
  have hcond4 : ConditionHolds .CC s3.pstate = false := by simp [ConditionHolds, hs3_c]; omega
  have hs4_run : s4.status = .Running := hst4.2.2.2.2.2.trans hs3_run
  have hs4_mem : s4.mem = e.state.mem := hst4.2.2.2.1.trans hs3_mem
  have hs4_sp : s4.sp = e.state.sp := hst4.2.2.2.2.1.trans hs3_sp
  have hs4_pc : s4.pc = e.base + 20#64 := by
    rw [hst4.1]; simp only [hcond4, Bool.false_eq_true, ↓reduceIte, hs3_pc, BitVec.add_assoc]; rfl
  have hf5 : e.prog.fetchMem s4.mem s4.pc = some i5 := by
    rw [hs4_pc, show (20#64 : BitVec 64) = BitVec.ofNat 64 (4 * 5) by decide,
      fetchAt e s4.mem 5 (by decide) hProg (hs4_mem ▸ hadm.loaded)]
    exact dec_5
  let s5 := e.prog.evalInst i5 s4
  have hst5 := step_bCond e.prog s4 .HI 12#64
  dsimp only at hst5
  change s5.pc = _ ∧ s5.pstate = _ ∧ (∀ k : BitVec 5, s5.readReg64 (.gpr k) = _) ∧
    s5.mem = _ ∧ s5.sp = _ ∧ s5.status = _ at hst5
  have hcond5 : ConditionHolds .HI s4.pstate = true := by
    simp only [ConditionHolds, hst4.2.1, hs3_c, hs3_z, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  have hs5_pc : s5.pc = e.base + 32#64 := by
    rw [hst5.1]; simp only [hcond5, ↓reduceIte, hs4_pc, BitVec.add_assoc]; rfl
  obtain ⟨f, evs, hdw, hx0, hmem, hret, hev_tail, hlen⟩ :=
    eval_ret0 e m a hadm hProg hMk s5 (hst5.2.2.2.2.2.trans hs4_run)
      (hst5.2.2.2.1.trans hs4_mem) hs5_pc (hst5.2.2.2.2.1.trans hs4_sp)
      (by rw [hst5.2.2.1, hst4.2.2.1]; exact hs3_x30)
      (fun r hr => by simp only [argReg] at *; rw [hst5.2.2.1, hst4.2.2.1]; exact hs3_saved r hr)
  refine ⟨f, ev1 :: ev2 :: ev3 :: e.mkEvent i4 s3 :: e.mkEvent i5 s4 :: evs,
    ?_, ?_, hmem, hret, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hev1, hev2, hev3]
    exact dwalk_flat_step hr0 hf1 hnr1 hnc1
      (dwalk_flat_step hr1 hf2 hnr2 hnc2
        (dwalk_flat_step hr2 hf3 hnr3 hnc3
          (hs3_eq ▸ dwalk_flat_step hs3_run hf4 rfl rfl
            (dwalk_flat_step hs4_run hf5 rfl rfl hdw))))
  · rw [hx0]
    have hne_bool : (u64At m (a.a + 8 * n) == u64At m (a.b + 8 * n)) = false := by simp; omega
    cases n with
    | zero =>
      have hlt' : ¬(u64At m a.a < u64At m a.b) := by simpa using hlt
      simp [limbsLoFrom, hlt']
    | succ m' => simp [limbsLoFrom, hlt, hne_bool]
  · intro ev hev; simp only [List.mem_cons] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | hev
    · exact hl1
    · exact hl2
    · exact hl3
    · simp [hMk, mkEvent, hs3_sp]
    · simp [hMk, mkEvent, hs4_sp]
    · exact (hev_tail ev hev).1
  · intro ev hev; simp only [List.mem_cons] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | hev
    · exact ht1
    · exact ht2
    · exact ht3
    · simp [hMk, mkEvent, i4, isCall]
    · simp [hMk, mkEvent, i5, isCall]
    · exact (hev_tail ev hev).2.2
  · rw [dataBytes_eq_filter]
    have hacc_tail : evs.flatMap Event.accesses = [] := by
      rw [List.flatMap_eq_nil_iff]; intro ev hev; exact (hev_tail ev hev).2.1
    have ha4 : (e.mkEvent i4 s3).accesses = [] := by simp [hMk, mkEvent, dataAccesses, i4]
    have ha5 : (e.mkEvent i5 s4).accesses = [] := by simp [hMk, mkEvent, dataAccesses, i5]
    have hacc_all : (ev1 :: ev2 :: ev3 :: e.mkEvent i4 s3 :: e.mkEvent i5 s4 :: evs).flatMap Event.accesses =
        [⟨false, addr (a.a + 8 * n), 8⟩, ⟨false, addr (a.b + 8 * n), 8⟩] := by
      simp [List.flatMap_cons, ha1, ha2, ha3, ha4, ha5, hacc_tail]
    rw [hacc_all]; rfl
  · rw [dataBytes_eq_filter]
    have hacc_tail : evs.flatMap Event.accesses = [] := by
      rw [List.flatMap_eq_nil_iff]; intro ev hev; exact (hev_tail ev hev).2.1
    have ha4 : (e.mkEvent i4 s3).accesses = [] := by simp [hMk, mkEvent, dataAccesses, i4]
    have ha5 : (e.mkEvent i5 s4).accesses = [] := by simp [hMk, mkEvent, dataAccesses, i5]
    have hacc_all : (ev1 :: ev2 :: ev3 :: e.mkEvent i4 s3 :: e.mkEvent i5 s4 :: evs).flatMap Event.accesses =
        [⟨false, addr (a.a + 8 * n), 8⟩, ⟨false, addr (a.b + 8 * n), 8⟩] := by
      simp [List.flatMap_cons, ha1, ha2, ha3, ha4, ha5, hacc_tail]
    have hread_eq : limbsReadsFrom n m a = acc8Addrs (a.a + 8 * n) ++ acc8Addrs (a.b + 8 * n) := by
      cases n with
      | zero => simp [limbsReadsFrom]
      | succ m' =>
        have hne : u64At m (a.a + 8 * (m' + 1)) ≠ u64At m (a.b + 8 * (m' + 1)) := by omega
        simp [limbsReadsFrom, hne]
    rw [hacc_all, filter_rd_pair, hread_eq]
    simp only [acc8Addrs, List.filter_append]
  · have hst_eq : limbsStepsFrom n m a = 7 := by
      cases n with
      | zero =>
        have hlt' : ¬(u64At m a.a < u64At m a.b) := by simpa using hlt
        have hgt' : u64At m a.b < u64At m a.a := by simpa using hgt
        simp [limbsStepsFrom, hlt', hgt']
      | succ m' => simp [limbsStepsFrom, hlt, hgt]
    simp [hlen, hst_eq]

private theorem eval_iter_eq_zero (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : Contract.Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hProg : e.prog = Arm64.Program.ofWords e.base words0.toList)
    (hMk : e.mkEvent = mkEvent)
    (s : Arm64.State)
    (hs_run : s.status = .Running) (hs_mem : s.mem = e.state.mem) (hs_pc : s.pc = e.base + 4#64) (hs_sp : s.sp = e.state.sp)
    (hs_x0 : s.readReg64 (.gpr 0#5) = addr a.a) (hs_x1 : s.readReg64 (.gpr 1#5) = addr a.b)
    (hs_x4 : s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (8 * 0)) (hs_x30 : s.readReg64 (.gpr 30#5) = ret e)
    (hs_saved : ∀ k, isCalleeSaved k = true → s.readReg64 (argReg k) = e.state.readReg64 (argReg k))
    (hlt : ¬u64At m (a.a + 8 * 0) < u64At m (a.b + 8 * 0))
    (hgt : ¬u64At m (a.b + 8 * 0) < u64At m (a.a + 8 * 0)) :
    ∃ f evs, DWalk e.prog e.mkEvent 0 s f evs ∧
      (f.readReg64 (argReg 0)).toNat = (if limbsLoFrom 0 m a then 1 else 0) ∧
      f.mem = e.state.mem ∧ Returned e f ∧
      (∀ ev ∈ evs, ev.low = e.state.sp) ∧
      (∀ ev ∈ evs, ev.target = none) ∧
      Contract.dataBytes e true evs = [] ∧
      Contract.dataBytes e false evs = (limbsReadsFrom 0 m a).filter (nonStackImageFilter e) ∧
      evs.length = limbsStepsFrom 0 m a := by
  obtain ⟨s3, ev1, ev2, ev3, hr0, hf1, hnr1, hnc1, hr1, hf2, hnr2, hnc2, hr2, hf3, hnr3, hnc3,
    hs3_eq, hev1, hev2, hev3, hs3_run, hs3_mem, hs3_pc, hs3_sp, hs3_c, hs3_z,
    hs3_x0, hs3_x1, hs3_x4, hs3_x30, hs3_saved,
    hl1, hl2, hl3, ht1, ht2, ht3, ha1, ha2, ha3⟩ :=
    eval_cmp_step e m a hent hadm hProg hMk 0 (by omega) s
      hs_run hs_mem hs_pc hs_sp hs_x0 hs_x1 hs_x4 hs_x30 hs_saved
  obtain ⟨s7, ev4, ev5, ev6, ev7, hr3, hf4, hnr4, hnc4, hr4, hf5, hnr5, hnc5,
    hr5, hf6, hnr6, hnc6, hr6, hf7, hnr7, hnc7, hs7_eq, hev4, hev5, hev6, hev7,
    hs7_run, hs7_mem, hs7_sp, hs7_pc, _, _, _, hs7_x30, hs7_saved,
    hl4, hl5, hl6, hl7, ht4, ht5, ht6, ht7, ha4, ha5, ha6, ha7⟩ :=
    eval_branch_tail e m a hadm hProg hMk 0 (by decide) s3 hs3_run hs3_mem hs3_pc hs3_sp
      hs3_c hs3_z hs3_x0 hs3_x1 hs3_x4 hs3_x30 hs3_saved (by simpa using hlt) (by simpa using hgt)
  have hs7_pc0 : s7.pc = e.base + 32#64 := by simpa using hs7_pc
  obtain ⟨f, evs, hdw, hx0, hmem, hret, hev_tail, hlen⟩ :=
    eval_ret0 e m a hadm hProg hMk s7 hs7_run hs7_mem hs7_pc0 hs7_sp hs7_x30 hs7_saved
  refine ⟨f, ev1 :: ev2 :: ev3 :: ev4 :: ev5 :: ev6 :: ev7 :: evs,
    ?_, ?_, hmem, hret, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hev1, hev2, hev3, hev4, hev5, hev6, hev7]
    exact dwalk_flat_step hr0 hf1 hnr1 hnc1
      (dwalk_flat_step hr1 hf2 hnr2 hnc2
        (dwalk_flat_step hr2 hf3 hnr3 hnc3
          (hs3_eq ▸ dwalk_flat_step hr3 hf4 hnr4 hnc4
            (dwalk_flat_step hr4 hf5 hnr5 hnc5
              (dwalk_flat_step hr5 hf6 hnr6 hnc6
                (dwalk_flat_step hr6 hf7 hnr7 hnc7 (hs7_eq ▸ hdw)))))))
  · rw [hx0]
    have hlt' : ¬(u64At m a.a < u64At m a.b) := by simpa using hlt
    simp [limbsLoFrom, hlt']
  · intro ev hev; simp only [List.mem_cons] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hev
    · exact hl1
    · exact hl2
    · exact hl3
    · exact hl4
    · exact hl5
    · exact hl6
    · exact hl7
    · exact (hev_tail ev hev).1
  · intro ev hev; simp only [List.mem_cons] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hev
    · exact ht1
    · exact ht2
    · exact ht3
    · exact ht4
    · exact ht5
    · exact ht6
    · exact ht7
    · exact (hev_tail ev hev).2.2
  · rw [dataBytes_eq_filter]
    have hacc_tail : evs.flatMap Event.accesses = [] := by
      rw [List.flatMap_eq_nil_iff]; intro ev hev; exact (hev_tail ev hev).2.1
    have hacc_all : (ev1 :: ev2 :: ev3 :: ev4 :: ev5 :: ev6 :: ev7 :: evs).flatMap Event.accesses =
        [⟨false, addr (a.a + 8 * 0), 8⟩, ⟨false, addr (a.b + 8 * 0), 8⟩] := by
      simp [List.flatMap_cons, ha1, ha2, ha3, ha4, ha5, ha6, ha7, hacc_tail]
    rw [hacc_all]; rfl
  · rw [dataBytes_eq_filter]
    have hacc_tail : evs.flatMap Event.accesses = [] := by
      rw [List.flatMap_eq_nil_iff]; intro ev hev; exact (hev_tail ev hev).2.1
    have hacc_all : (ev1 :: ev2 :: ev3 :: ev4 :: ev5 :: ev6 :: ev7 :: evs).flatMap Event.accesses =
        [⟨false, addr (a.a + 8 * 0), 8⟩, ⟨false, addr (a.b + 8 * 0), 8⟩] := by
      simp [List.flatMap_cons, ha1, ha2, ha3, ha4, ha5, ha6, ha7, hacc_tail]
    rw [hacc_all, filter_rd_pair]
    simp only [limbsReadsFrom, Nat.mul_zero, Nat.add_zero, acc8Addrs, List.filter_append]
  · have hlt' : ¬(u64At m a.a < u64At m a.b) := by simpa using hlt
    have hgt' : ¬(u64At m a.b < u64At m a.a) := by simpa using hgt
    simp [hlen, limbsStepsFrom, hlt', hgt']

private theorem eval_iter_eq_succ (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : Contract.Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hProg : e.prog = Arm64.Program.ofWords e.base words0.toList)
    (hMk : e.mkEvent = mkEvent)
    (m' : Nat) (hm' : m' + 1 ≤ 3) (s : Arm64.State)
    (hs_run : s.status = .Running) (hs_mem : s.mem = e.state.mem) (hs_pc : s.pc = e.base + 4#64) (hs_sp : s.sp = e.state.sp)
    (hs_x0 : s.readReg64 (.gpr 0#5) = addr a.a) (hs_x1 : s.readReg64 (.gpr 1#5) = addr a.b)
    (hs_x4 : s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (8 * (m' + 1))) (hs_x30 : s.readReg64 (.gpr 30#5) = ret e)
    (hs_saved : ∀ k, isCalleeSaved k = true → s.readReg64 (argReg k) = e.state.readReg64 (argReg k))
    (hlt : ¬u64At m (a.a + 8 * (m' + 1)) < u64At m (a.b + 8 * (m' + 1)))
    (hgt : ¬u64At m (a.b + 8 * (m' + 1)) < u64At m (a.a + 8 * (m' + 1)))
    (hrec : ∀ s' : Arm64.State,
      s'.status = .Running → s'.mem = e.state.mem → s'.pc = e.base + 4#64 → s'.sp = e.state.sp →
      s'.readReg64 (.gpr 0#5) = addr a.a → s'.readReg64 (.gpr 1#5) = addr a.b →
      s'.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (8 * m') → s'.readReg64 (.gpr 30#5) = ret e →
      (∀ k, isCalleeSaved k = true → s'.readReg64 (argReg k) = e.state.readReg64 (argReg k)) →
      ∃ f evs, DWalk e.prog e.mkEvent 0 s' f evs ∧
        (f.readReg64 (argReg 0)).toNat = (if limbsLoFrom m' m a then 1 else 0) ∧
        f.mem = e.state.mem ∧ Returned e f ∧
        (∀ ev ∈ evs, ev.low = e.state.sp) ∧
        (∀ ev ∈ evs, ev.target = none) ∧
        Contract.dataBytes e true evs = [] ∧
        Contract.dataBytes e false evs = (limbsReadsFrom m' m a).filter (nonStackImageFilter e) ∧
        evs.length = limbsStepsFrom m' m a) :
    ∃ f evs, DWalk e.prog e.mkEvent 0 s f evs ∧
      (f.readReg64 (argReg 0)).toNat = (if limbsLoFrom (m' + 1) m a then 1 else 0) ∧
      f.mem = e.state.mem ∧ Returned e f ∧
      (∀ ev ∈ evs, ev.low = e.state.sp) ∧
      (∀ ev ∈ evs, ev.target = none) ∧
      Contract.dataBytes e true evs = [] ∧
      Contract.dataBytes e false evs = (limbsReadsFrom (m' + 1) m a).filter (nonStackImageFilter e) ∧
      evs.length = limbsStepsFrom (m' + 1) m a := by
  obtain ⟨s3, ev1, ev2, ev3, hr0, hf1, hnr1, hnc1, hr1, hf2, hnr2, hnc2, hr2, hf3, hnr3, hnc3,
    hs3_eq, hev1, hev2, hev3, hs3_run, hs3_mem, hs3_pc, hs3_sp, hs3_c, hs3_z,
    hs3_x0, hs3_x1, hs3_x4, hs3_x30, hs3_saved,
    hl1, hl2, hl3, ht1, ht2, ht3, ha1, ha2, ha3⟩ :=
    eval_cmp_step e m a hent hadm hProg hMk (8 * (m' + 1)) (by omega) s
      hs_run hs_mem hs_pc hs_sp hs_x0 hs_x1 hs_x4 hs_x30 hs_saved
  obtain ⟨s7, ev4, ev5, ev6, ev7, hr3, hf4, hnr4, hnc4, hr4, hf5, hnr5, hnc5,
    hr5, hf6, hnr6, hnc6, hr6, hf7, hnr7, hnc7, hs7_eq, hev4, hev5, hev6, hev7,
    hs7_run, hs7_mem, hs7_sp, hs7_pc, hs7_x0, hs7_x1, hs7_x4, hs7_x30, hs7_saved,
    hl4, hl5, hl6, hl7, ht4, ht5, ht6, ht7, ha4, ha5, ha6, ha7⟩ :=
    eval_branch_tail e m a hadm hProg hMk (8 * (m' + 1)) (by omega) s3 hs3_run hs3_mem hs3_pc hs3_sp
      hs3_c hs3_z hs3_x0 hs3_x1 hs3_x4 hs3_x30 hs3_saved hlt hgt
  have heq_limb : u64At m (a.a + 8 * (m' + 1)) = u64At m (a.b + 8 * (m' + 1)) := by omega
  have hs7_pc' : s7.pc = e.base + 4#64 := by
    have h8 : 8 ≤ 8 * (m' + 1) := by omega
    simpa [h8] using hs7_pc
  have hs7_x4' : s7.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (8 * m') := by
    rw [hs7_x4]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 8 * (m' + 1) < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 8 * m' < 2 ^ 64)]
    omega
  obtain ⟨f, evs, hdw, hx0, hmem, hret, hsp_tail, hcall_tail, hwr_tail, hrd_tail, hlen_tail⟩ :=
    hrec s7 hs7_run hs7_mem hs7_pc' hs7_sp hs7_x0 hs7_x1 hs7_x4' hs7_x30 hs7_saved
  refine ⟨f, ev1 :: ev2 :: ev3 :: ev4 :: ev5 :: ev6 :: ev7 :: evs,
    ?_, ?_, hmem, hret, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hev1, hev2, hev3, hev4, hev5, hev6, hev7]
    exact dwalk_flat_step hr0 hf1 hnr1 hnc1
      (dwalk_flat_step hr1 hf2 hnr2 hnc2
        (dwalk_flat_step hr2 hf3 hnr3 hnc3
          (hs3_eq ▸ dwalk_flat_step hr3 hf4 hnr4 hnc4
            (dwalk_flat_step hr4 hf5 hnr5 hnc5
              (dwalk_flat_step hr5 hf6 hnr6 hnc6
                (dwalk_flat_step hr6 hf7 hnr7 hnc7 (hs7_eq ▸ hdw)))))))
  · rw [hx0]; simp [limbsLoFrom, heq_limb]
  · intro ev hev; simp only [List.mem_cons] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hev
    · exact hl1
    · exact hl2
    · exact hl3
    · exact hl4
    · exact hl5
    · exact hl6
    · exact hl7
    · exact hsp_tail ev hev
  · intro ev hev; simp only [List.mem_cons] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hev
    · exact ht1
    · exact ht2
    · exact ht3
    · exact ht4
    · exact ht5
    · exact ht6
    · exact ht7
    · exact hcall_tail ev hev
  · rw [dataBytes_eq_filter] at hwr_tail ⊢
    have hwr_pre : (ev1 :: ev2 :: ev3 :: ev4 :: ev5 :: ev6 :: ev7 :: evs).flatMap Event.accesses =
        [⟨false, addr (a.a + 8 * (m' + 1)), 8⟩, ⟨false, addr (a.b + 8 * (m' + 1)), 8⟩] ++ evs.flatMap Event.accesses := by
      simp [List.flatMap_cons, ha1, ha2, ha3, ha4, ha5, ha6, ha7]
    rw [hwr_pre, List.filter_append]
    change List.filter (nonStackImageFilter e)
        (([] ++ (List.filter (fun a => a.write == true) (evs.flatMap Event.accesses)).flatMap DataAccess.addresses)) = []
    rw [List.nil_append]
    exact hwr_tail
  · rw [dataBytes_eq_filter] at hrd_tail ⊢
    have hrd_pre : (ev1 :: ev2 :: ev3 :: ev4 :: ev5 :: ev6 :: ev7 :: evs).flatMap Event.accesses =
        [⟨false, addr (a.a + 8 * (m' + 1)), 8⟩, ⟨false, addr (a.b + 8 * (m' + 1)), 8⟩] ++ evs.flatMap Event.accesses := by
      simp [List.flatMap_cons, ha1, ha2, ha3, ha4, ha5, ha6, ha7]
    rw [hrd_pre, List.filter_append, List.flatMap_append, List.filter_append, hrd_tail, filter_rd_pair]
    simp only [limbsReadsFrom, heq_limb, ↓reduceIte, List.filter_append, acc8Addrs]
  · simp [hlen_tail, limbsStepsFrom, heq_limb]; omega

private theorem eval_iter (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : Contract.Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hProg : e.prog = Arm64.Program.ofWords e.base words0.toList)
    (hMk : e.mkEvent = mkEvent) :
    ∀ (n : Nat) (_hn : n ≤ 3) (s : Arm64.State),
      s.status = .Running → s.mem = e.state.mem → s.pc = e.base + 4#64 → s.sp = e.state.sp →
      s.readReg64 (.gpr 0#5) = addr a.a → s.readReg64 (.gpr 1#5) = addr a.b →
      s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (8 * n) → s.readReg64 (.gpr 30#5) = ret e →
      (∀ k, isCalleeSaved k = true → s.readReg64 (argReg k) = e.state.readReg64 (argReg k)) →
      ∃ f evs, DWalk e.prog e.mkEvent 0 s f evs ∧
        (f.readReg64 (argReg 0)).toNat = (if limbsLoFrom n m a then 1 else 0) ∧
        f.mem = e.state.mem ∧ Returned e f ∧
        (∀ ev ∈ evs, ev.low = e.state.sp) ∧
        (∀ ev ∈ evs, ev.target = none) ∧
        Contract.dataBytes e true evs = [] ∧
        Contract.dataBytes e false evs = (limbsReadsFrom n m a).filter (nonStackImageFilter e) ∧
        evs.length = limbsStepsFrom n m a
  | 0, hn, s, hrun, hmem, hpc, hsp, hx0, hx1, hx4, hx30, hsav => by
    by_cases hlt : u64At m (a.a + 8 * 0) < u64At m (a.b + 8 * 0)
    · exact eval_iter_lt e m a hent hadm hProg hMk 0 hn s hrun hmem hpc hsp hx0 hx1 hx4 hx30 hsav hlt
    · by_cases hgt : u64At m (a.b + 8 * 0) < u64At m (a.a + 8 * 0)
      · exact eval_iter_gt e m a hent hadm hProg hMk 0 hn s hrun hmem hpc hsp hx0 hx1 hx4 hx30 hsav hlt hgt
      · exact eval_iter_eq_zero e m a hent hadm hProg hMk s hrun hmem hpc hsp hx0 hx1 hx4 hx30 hsav hlt hgt
  | m' + 1, hn, s, hrun, hmem, hpc, hsp, hx0, hx1, hx4, hx30, hsav => by
    by_cases hlt : u64At m (a.a + 8 * (m' + 1)) < u64At m (a.b + 8 * (m' + 1))
    · exact eval_iter_lt e m a hent hadm hProg hMk (m' + 1) hn s hrun hmem hpc hsp hx0 hx1 hx4 hx30 hsav hlt
    · by_cases hgt : u64At m (a.b + 8 * (m' + 1)) < u64At m (a.a + 8 * (m' + 1))
      · exact eval_iter_gt e m a hent hadm hProg hMk (m' + 1) hn s hrun hmem hpc hsp hx0 hx1 hx4 hx30 hsav hlt hgt
      · exact eval_iter_eq_succ e m a hent hadm hProg hMk m' hn s hrun hmem hpc hsp hx0 hx1 hx4 hx30 hsav hlt hgt
          (fun s' h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
            eval_iter e m a hent hadm hProg hMk m' (by omega) s' h1 h2 h3 h4 h5 h6 h7 h8 h9)
private theorem eval_main (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hfix : fixEnv e)
    (hadm : Contract.Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ f evs, DWalk e.prog e.mkEvent 0 e.state f evs ∧
      (f.readReg64 (argReg 0)).toNat = (if u256Lo m a then 1 else 0) ∧
      f.mem = e.state.mem ∧ Returned e f ∧
      Contract.stackUse e evs = 0 ∧
      Contract.calls e evs = [] ∧
      Contract.dataBytes e true evs = [] ∧
      Contract.dataBytes e false evs = (limbsReadsFrom 3 m a).filter (nonStackImageFilter e) ∧
      evs.length = 1 + limbsStepsFrom 3 m a ∧
      1 + limbsStepsFrom 3 m a ≤ stepBound m a ∧
      (∀ p ∈ Contract.dataBytes e false evs, spec.readable m a p) := by
  rcases hfix with ⟨v, _hv, hProg, _hBytes, hEntry, hMk⟩
  have hpc0 : e.state.pc = e.base + 0#64 := by rw [hadm.pc, hEntry]
  have hx0 : e.state.readReg64 (.gpr 0#5) = addr a.a := by
    have h := hadm.argRegs 0 (by simp [argsList])
    simpa [argsList, argReg, addr] using h
  have hx1 : e.state.readReg64 (.gpr 1#5) = addr a.b := by
    have h := hadm.argRegs 1 (by simp [argsList])
    simpa [argsList, argReg, addr] using h
  -- Step 0: i0 (mov x4, #24) at +0 -> +4
  have hf0 : e.prog.fetchMem e.state.mem e.state.pc = some i0 := by
    rw [hpc0, show (0#64 : BitVec 64) = BitVec.ofNat 64 (4 * 0) by decide,
      fetchAt e e.state.mem 0 (by decide) hProg hadm.loaded]
    exact dec_0
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst i0 e.state := ⟨_, rfl⟩
  have hst0 := step_i0 e.prog e.state
  rw [← hs1_eq] at hst0
  have hs1_run : s1.status = .Running := hst0.2.2.2.2.2.trans hadm.running
  have hs1_mem : s1.mem = e.state.mem := hst0.2.2.2.1
  have hs1_pc : s1.pc = e.base + 4#64 := by rw [hst0.1, hpc0, BitVec.add_assoc]; rfl
  have hs1_sp : s1.sp = e.state.sp := hst0.2.2.2.2.1
  have hs1_x0 : s1.readReg64 (.gpr 0#5) = addr a.a := (hst0.2.2.1 0#5 (by decide)).trans hx0
  have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr a.b := (hst0.2.2.1 1#5 (by decide)).trans hx1
  have hs1_x4 : s1.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (8 * 3) := by simpa using hst0.2.1
  have hs1_x30 : s1.readReg64 (.gpr 30#5) = ret e := hst0.2.2.1 30#5 (by decide)
  have hs1_saved : ∀ k, isCalleeSaved k = true → s1.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk
    have hk_bound : k ≠ 4 ∧ k < 31 := by
      simp only [isCalleeSaved, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hk
      omega
    have hk5 : BitVec.ofNat 5 k ≠ 4#5 := by
      intro h; have ht := congrArg BitVec.toNat h
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at ht; exact hk_bound.1 ht
    exact hst0.2.2.1 (BitVec.ofNat 5 k) hk5
  have hacc0 : (e.mkEvent i0 e.state).accesses = [] := by simp [hMk, mkEvent, dataAccesses, i0]
  obtain ⟨f, evs, hdw, hx0_fin, hmem_fin, hret_fin, hsp_tail, hcall_tail, hwr_tail, hrd_tail, hlen_tail⟩ :=
    eval_iter e m a hent hadm hProg hMk 3 (by decide) s1 hs1_run hs1_mem hs1_pc hs1_sp
      hs1_x0 hs1_x1 hs1_x4 hs1_x30 hs1_saved
  refine ⟨f, e.mkEvent i0 e.state :: evs, ?_, ?_, hmem_fin, hret_fin, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact dwalk_flat_step hadm.running hf0 rfl rfl (hs1_eq ▸ hdw)
  · rw [hx0_fin, limbsLoFrom_3_eq]
  · apply stackUse_eq_zero_of_sp
    intro ev hev
    simp only [List.mem_cons] at hev
    rcases hev with rfl | hev
    · simp [hMk, mkEvent]
    · exact hsp_tail ev hev
  · apply calls_eq_nil_of_all
    intro ev hev
    simp only [List.mem_cons] at hev
    rcases hev with rfl | hev
    · simp [hMk, mkEvent, i0, isCall]
    · exact hcall_tail ev hev
  · rw [dataBytes_eq_filter] at hwr_tail ⊢
    simp only [List.flatMap_cons, hacc0, List.nil_append]
    exact hwr_tail
  · rw [dataBytes_eq_filter] at hrd_tail ⊢
    simp only [List.flatMap_cons, hacc0, List.nil_append]
    exact hrd_tail
  · simp [hlen_tail, Nat.add_comm]
  · have hle := limbsStepsFrom_le 3 m a
    simp [stepBound] at *; omega
  · intro p hp
    rw [dataBytes_eq_filter] at hrd_tail
    simp only [dataBytes_eq_filter, List.flatMap_cons, hacc0, List.nil_append] at hp
    change p ∈ Contract.dataBytes e false evs at hp
    rw [dataBytes_eq_filter, hrd_tail] at hp
    simp only [List.mem_filter] at hp
    exact limbsReadsFrom_readable 3 (by decide) m a hent p hp.1

/-! ## Contract Proofs: Equal, PublicTrace, Non-Vacuity -/

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm_arm⟩
  obtain ⟨f, evs, hdw, hres, hmem, hret, hstk, hcalls, hwr, _hrd, hlen, hbound, hread⟩ :=
    eval_main e m a hent hfix hadm_arm
  refine ⟨⟨f, Contract.project e f evs, ⟨evs, hdw, rfl⟩⟩, ?_⟩
  rintro f' run ⟨evs', hdw', rfl⟩
  obtain ⟨rfl, rfl⟩ := hdw.unique hdw'
  refine ⟨?_, hret⟩
  exact
    { result := ⟨fun p => by change f.mem.read8 p = m p; rw [hmem]; exact hadm_arm.memory p,
        by change (f.readReg64 (argReg 0)).toNat = if u256Lo m a then 1 else 0; exact hres⟩
      writes := fun p hp => by
        change p ∈ Contract.dataBytes e true evs at hp
        rw [hwr] at hp; cases hp
      reads := fun p hp =>
        Or.inl (hread p (by change p ∈ (Contract.project e f evs).reads at hp; exact hp))
      unchanged := fun p _ _ _ => by change f.mem.read8 p = m p; rw [hmem]; exact hadm_arm.memory p
      rollback := fun _ p hst => False.elim hst
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by
        change c ∈ Contract.calls e evs at hc
        rw [hcalls] at hc; cases hc
      stack := by change Contract.stackUse e evs ≤ spec.stackBound .arm64 m a; rw [hstk]; exact Nat.zero_le _
      steps := by change evs.length ≤ stepBound m a; rw [hlen]; exact hbound
      effects := rfl }

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ hent₁ hent₂ ⟨hfix₁, hadm_arm₁⟩ ⟨hfix₂, hadm_arm₂⟩ hpub hrmem hexec₁ hexec₂
  rcases hexec₁ with ⟨evs₁, hdw₁, rfl⟩
  rcases hexec₂ with ⟨evs₂, hdw₂, rfl⟩
  obtain ⟨f₁', evs₁', hdw₁', _, _, _, _, hcalls₁, hwr₁, hrd₁, hlen₁, _, _⟩ :=
    eval_main e₁ m₁ a hent₁ hfix₁ hadm_arm₁
  obtain ⟨f₂', evs₂', hdw₂', _, _, _, _, hcalls₂, hwr₂, hrd₂, hlen₂, _, _⟩ :=
    eval_main e₂ m₂ a hent₂ hfix₂ hadm_arm₂
  obtain ⟨rfl, rfl⟩ := hdw₁.unique hdw₁'
  obtain ⟨rfl, rfl⟩ := hdw₂.unique hdw₂'
  have hcongr := limbsFrom_congr 3 (by decide) hent₁ (fun p hp => hrmem p hp id)
  have hflt : nonStackImageFilter e₁ = nonStackImageFilter e₂ := by
    funext p
    rcases hpub with ⟨hbase, htext, _, hstkBytes, _, hsp, _⟩
    simp only [nonStackImageFilter, stack, image, Within, hbase, htext, hstkBytes, hsp]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · change Contract.dataBytes e₁ false evs₁ = Contract.dataBytes e₂ false evs₂
    rw [hrd₁, hrd₂, hcongr.1, hflt]
  · change Contract.dataBytes e₁ true evs₁ = Contract.dataBytes e₂ true evs₂
    rw [hwr₁, hwr₂]
  · change Contract.calls e₁ evs₁ = Contract.calls e₂ evs₂
    rw [hcalls₁, hcalls₂]
  · change evs₁.length = evs₂.length
    rw [hlen₁, hlen₂, hcongr.2]

namespace Witness

private def wBase : BitVec 64 := 0x400000#64
private def wSp : BitVec 64 := 0x800000#64
private def wRet : BitVec 64 := 0x500000#64
private def wArgs : Args := ⟨0x100000, 0x200000⟩
private def wProg : Arm64.Program := Arm64.Program.ofWords wBase words0.toList

private def wMem : Arm64.Memory :=
  { cells := fun p =>
      if h : (p - wBase).toNat < 48 then
        some (some Perm.rx, wProg.code[(p - wBase).toNat]'(by
          rw [wProg, ofWords_code_length, Array.length_toList]; exact h))
      else if (0x100000 ≤ p.toNat ∧ p.toNat < 0x100020) ∨
          (0x200000 ≤ p.toNat ∧ p.toNat < 0x200020) then
        some (some Perm.rw, 0#8)
      else none }

private def wRegs : Arm64.RegFile :=
  { regs := fun r =>
      if r = 0#5 then addr wArgs.a
      else if r = 1#5 then addr wArgs.b
      else if r = 30#5 then wRet
      else 0#64 }

private def wState : Arm64.State :=
  { regs := wRegs
    sp := wSp
    pc := wBase
    pstate := {}
    mem := wMem
    status := .Running }

private def wEnv : Contract.Env :=
  { state := wState
    prog := wProg
    base := wBase
    textBytes := 48
    calleeName := fun _ => ""
    mkEvent := mkEvent
    stackBytes := 0
    entryOffset := 0 }

theorem nonVacuity :
    ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hv0 : ⟨none, .mainnet, some .bellatrix, 0⟩ ∈ variants := by simp [variants]
  refine ⟨wEnv, wMem.read8, wArgs, ?_, ⟨⟨⟨none, .mainnet, some .bellatrix, 0⟩, hv0, ⟨rfl, rfl, rfl, rfl⟩⟩, ?_⟩⟩
  · simp [spec, entry, Fits, wArgs]
  · refine ⟨?_, by decide, rfl, rfl, fun _ => rfl, by decide, ?_, ?_, by decide, rfl,
      by decide, ?_, ?_, ?_, ?_, ?_⟩
    · unfold Arm64.Program.CodeLoaded
      change wBase.toNat % 4 = 0 ∧ wBase.toNat + wProg.code.length ≤ 2 ^ 64 ∧
        ∀ (i : Nat) (hi : i < wProg.code.length),
          wMem.read8 (wBase + BitVec.ofNat 64 i) = wProg.code[i] ∧
            wMem.perm (wBase + BitVec.ofNat 64 i) = some Perm.rx ∧
              wMem.isLazyFree (wBase + BitVec.ofNat 64 i) = false
      have hLen : wProg.code.length = 48 := by
        rw [wProg, ofWords_code_length, Array.length_toList]; decide
      refine ⟨by decide, by rw [hLen]; decide, fun i hi => ?_⟩
      have hi48 : i < 48 := by rw [hLen] at hi; exact hi
      have hSub : (wBase + BitVec.ofNat 64 i) - wBase = BitVec.ofNat 64 i := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel]
      have hMod : (BitVec.ofNat 64 i).toNat = i := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, wMem, hSub, hMod,
        hi48]
      exact ⟨by simp, rfl, rfl⟩
    · intro i hi
      match i with
      | 0 => simp [wEnv, wState, wRegs, Arm64.State.readReg64, Arm64.RegFile.read, argReg, argsList, addr]
      | 1 => simp [wEnv, wState, wRegs, Arm64.State.readReg64, Arm64.RegFile.read, argReg, argsList, addr]
      | _ + 2 => change _ < 2 at hi; omega
    · intro x hx
      simp only [argsList, wArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega
    · intro p hp
      simp only [stack, wEnv, wState, wSp] at hp
      omega
    · intro p hp hw
      simp only [spec] at hp
    · intro p hp
      simp only [stack, wEnv, wState, wSp] at hp
      omega
    · intro p hp
      have hRange : (0x100000 ≤ p.toNat ∧ p.toNat < 0x100020) ∨
          (0x200000 ≤ p.toNat ∧ p.toNat < 0x200020) := by
        simp only [spec, readable, Within, wArgs] at hp; omega
      have hNotCode : ¬((p - wBase).toNat < 48) := by
        intro hc
        have hb : wBase.toNat = 0x400000 := by decide
        have hSub : (p - wBase).toNat = 2 ^ 64 + p.toNat - wBase.toNat := by
          rw [BitVec.toNat_sub]; omega
        rw [hb] at hSub; omega
      have hMemRw : wMem.perm p = some Perm.rw ∧ wMem.isLazyFree p = false := by
        simp only [Arm64.Memory.perm, Arm64.Memory.isLazyFree, wMem, hNotCode,
          hRange, ite_true]
        exact ⟨rfl, rfl⟩
      simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
        wEnv, wState, hMemRw.1, hMemRw.2]
      rfl
    · intro p hp
      simp only [spec] at hp

end Witness

end Lantern.Proofs.ARM64.lantern_u256_lo

namespace Lantern.ARM64.lantern_u256_lo

abbrev machine : Lantern.Contract.Machine Lantern.Reference.U256Lo.Args :=
  Lantern.Proofs.ARM64.lantern_u256_lo.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.U256Lo.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_u256_lo.stepBound

theorem equal :
    Lantern.Reference.U256Lo.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_u256_lo.equal

theorem publicTrace :
    Lantern.Reference.U256Lo.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_u256_lo.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.U256Lo.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_u256_lo.Witness.nonVacuity

end Lantern.ARM64.lantern_u256_lo
