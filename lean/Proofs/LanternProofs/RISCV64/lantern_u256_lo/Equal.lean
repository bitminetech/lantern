import LanternReference.U256Lo
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_u256_loImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers

/-!
RV64GC / LP64D formal equivalence, public-trace non-interference, and non-vacuity proofs
for `lantern_u256_lo` (`bellatrix`..`gloas` × `mainnet`/`minimal`) over the pinned `LeanRV64D`
Sail model, reusing `LanternProofs.RISCV64.Helpers` and `LanternProofs.RISCV64.SailDataHelpers`
and resolving the three `R_RISCV_BRANCH` relocations recorded in `relocations0`.
-/
noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_u256_lo

open Lantern.Reference Lantern.Reference.U256Lo
open Lantern.Contract Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_u256_lo
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData

private theorem toNat_append {n m : Nat} (hi : BitVec n) (lo : BitVec m) :
    (BitVec.append hi lo).toNat = hi.toNat * 2 ^ m + lo.toNat := by
  let hi' : BitVec (n + m) := hi.setWidth (n + m)
  let lo' : BitVec (n + m) := lo.setWidth (n + m)
  have hor : BitVec.append hi lo = (hi' <<< m) ||| lo' := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    change (hi ++ lo).getLsbD k = ((hi' <<< m) ||| lo').getLsbD k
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

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Args := Lantern.Reference.U256Lo.Args

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 35

/-! ## Linked Image (`R_RISCV_BRANCH` Relocations) & Concrete Instructions -/

private theorem bytes0_size : bytes0.size = 40 := by decide

/-- Apply the three `R_RISCV_BRANCH` relocations from `relocations0`:
    - `0x12 -> .local+0x24` (`+18`): patches byte `0x13` from `0xe0` to `0xe9` (`0x0062e963`);
    - `0x16 -> .local+0x20` (`+10`): patches byte `0x17` from `0x60` to `0x65` (`0x00536563`);
    - `0x1c -> .local+0x2` (`-26`): patches bytes `0x1c..0x1f` to `0xe3, 0x53, 0x07, 0xfe` (`0xfe0753e3`). -/
def linkedByte (i : Nat) : BitVec 8 :=
  let raw : UInt8 := if h : i < bytes0.size then bytes0[i] else 0
  let patched : UInt8 :=
    if relocations0 = [
        ⟨0x12, ".local+0x24", "R_RISCV_BRANCH"⟩,
        ⟨0x16, ".local+0x20", "R_RISCV_BRANCH"⟩,
        ⟨0x1c, ".local+0x2", "R_RISCV_BRANCH"⟩] then
      if i = 0x13 then 0xe9
      else if i = 0x17 then 0x65
      else if i = 0x1c then 0xe3
      else if i = 0x1d then 0x53
      else if i = 0x1e then 0x07
      else if i = 0x1f then 0xfe
      else raw
    else raw
  BitVec.ofNat 8 patched.toNat

private def i00 : instruction := .Make_instruction_C (.C_LI (24#6, .Regidx 14#5))
private def i02 : instruction := .Make_instruction_R (.RTYPE (.Regidx 14#5, .Regidx 10#5, .Regidx 5#5, .ADD))
private def i06 : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 5#5, .Regidx 5#5, false, 8))
private def i0a : instruction := .Make_instruction_R (.RTYPE (.Regidx 14#5, .Regidx 11#5, .Regidx 6#5, .ADD))
private def i0e : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 6#5, .Regidx 6#5, false, 8))
private def i12 : instruction := .Make_instruction_B (.BTYPE (18#13, .Regidx 6#5, .Regidx 5#5, .BLTU))
private def i16 : instruction := .Make_instruction_B (.BTYPE (10#13, .Regidx 5#5, .Regidx 6#5, .BLTU))
private def i1a : instruction := .Make_instruction_C (.C_ADDI (0x38#6, .Regidx 14#5))
private def i1c : instruction := .Make_instruction_B (.BTYPE (0x1fe6#13, .Regidx 0#5, .Regidx 14#5, .BGE))
private def i20 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private def i22 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))
private def i24 : instruction := .Make_instruction_C (.C_LI (1#6, .Regidx 10#5))
private def i26 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_L (.LOAD (0#12, .Regidx 5#5, .Regidx 5#5, false, 8)) =>
      [⟨false, s.reg 5#5, 8⟩]
  | .Make_instruction_L (.LOAD (0#12, .Regidx 6#5, .Regidx 6#5, false, 8)) =>
      [⟨false, s.reg 6#5, 8⟩]
  | _ => []

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_LI (imm, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (imm.signExtend 64)
  | .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .ADD)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + s.reg rs2)
  | .Make_instruction_L (.LOAD (0#12, .Regidx rs1, .Regidx rd, false, 8)) =>
      cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg rs1))
  | .Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BLTU)) =>
      let nextPC := if (s.reg rs1).toNat < (s.reg rs2).toNat then s.pc + imm.signExtend 64
        else (cpuAdvance s 4).pc
      { s with pc := nextPC }
  | .Make_instruction_C (.C_ADDI (imm, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rd + imm.signExtend 64)
  | .Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BGE)) =>
      let nextPC := if zopz0zKzJ_s (s.reg rs1) (s.reg rs2) then s.pc + imm.signExtend 64
        else (cpuAdvance s 4).pc
      { s with pc := nextPC }
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) }
  | _ => s

private theorem cpuStep_ret_eq (s : CPU) :
    cpuStep s i22 = { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) } := rfl

inductive SailWalk (canRead : Addr → Nat → Bool) :
    SailMachine → CPU → SailMachine → CPU → List Event → Prop
  | ret {m : SailMachine} {s : CPU} {m' : SailMachine} (ins : instruction)
      (hRet : isRetIns ins = true)
      (hRun : stepScalar.run m = .ok (some ins) m')
      (hAgree : StateAgrees canRead m' (cpuStep s ins)) :
      SailWalk canRead m s m' (cpuStep s ins)
        [⟨s.pc, s.reg 2#5, dataAccessesAt s ins, none⟩]
  | step {m : SailMachine} {s : CPU} {m' mf : SailMachine} {sf : CPU} {evs : List Event}
      (ins : instruction)
      (hNotRet : isRetIns ins = false)
      (hRun : stepScalar.run m = .ok (some ins) m')
      (hAgree : StateAgrees canRead m' (cpuStep s ins))
      (hRest : SailWalk canRead m' (cpuStep s ins) mf sf evs) :
      SailWalk canRead m s mf sf
        (⟨s.pc, s.reg 2#5, dataAccessesAt s ins, none⟩ :: evs)

theorem SailWalk.unique {canRead : Addr → Nat → Bool}
    {m mf₁ mf₂ : SailMachine} {s sf₁ sf₂ : CPU} {evs₁ evs₂ : List Event}
    (h₁ : SailWalk canRead m s mf₁ sf₁ evs₁)
    (h₂ : SailWalk canRead m s mf₂ sf₂ evs₂) :
    mf₁ = mf₂ ∧ sf₁ = sf₂ ∧ evs₁ = evs₂ := by
  induction h₁ generalizing mf₂ sf₂ evs₂ with
  | ret ins₁ hRet₁ hRun₁ _ =>
    cases h₂ with
    | ret ins₂ _ hRun₂ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨hIns, hmEq⟩ := EStateM.Result.ok.inj hRun₂
      have hEq : ins₁ = ins₂ := Option.some.inj hIns
      subst hmEq
      exact ⟨rfl, by rw [hEq], by rw [hEq]⟩
    | step ins₂ hNotRet₂ hRun₂ _ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨hIns, _⟩ := EStateM.Result.ok.inj hRun₂
      have hEq : ins₁ = ins₂ := Option.some.inj hIns
      subst hEq
      simp [hRet₁] at hNotRet₂
  | step ins₁ hNotRet₁ hRun₁ _ _ ih =>
    cases h₂ with
    | ret ins₂ hRet₂ hRun₂ _ =>
      rw [hRun₁] at hRun₂
      obtain ⟨hIns, _⟩ := EStateM.Result.ok.inj hRun₂
      have hEq : ins₁ = ins₂ := Option.some.inj hIns
      subst hEq
      simp [hRet₂] at hNotRet₁
    | step ins₂ _ hRun₂ _ rest₂ =>
      rw [hRun₁] at hRun₂
      obtain ⟨hIns, hmEq⟩ := EStateM.Result.ok.inj hRun₂
      have hEq : ins₁ = ins₂ := Option.some.inj hIns
      subst hmEq
      obtain ⟨hm, hs, hevs⟩ := ih (by simpa [hEq] using rest₂)
      exact ⟨hm, hs, by rw [hEq, hevs]⟩

def HasImage (e : Env) (_v : Variant) : Prop :=
  e.textBytes = 40 ∧
  e.entryOffset = 0 ∧
  e.bound = 0 ∧
  e.board = ScalarBoard e.sail ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.placed = (RAMWindow e.base 40 ∧ e.base.toNat % 4 = 0 ∧
    ∀ i < 40, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte i) ∧
  e.imageRead = (∀ p, image e p → e.canRead p 1 = true) ∧
  (∀ a, e.canRead a 1 = true → RAMWindow a 1) ∧
  e.execRun = SailWalk e.canRead

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv

/-! ## Concrete Decode Proofs -/

private theorem dec_00 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4761#16).run m = .ok i00 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i00
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_02 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00e502b3#32).run m = .ok i02 m := by
  unfold ext_decode encdec_backwards i02
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off m b.bare, run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_06 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0002b283#32).run m = .ok i06 m := by
  unfold ext_decode encdec_backwards i06
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off m b.bare, run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_0a (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00e58333#32).run m = .ok i0a m := by
  unfold ext_decode encdec_backwards i0a
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off m b.bare, run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_0e (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00033303#32).run m = .ok i0e m := by
  unfold ext_decode encdec_backwards i0e
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off m b.bare, run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_12 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0062e963#32).run m = .ok i12 m := by
  unfold ext_decode encdec_backwards i12
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off m b.bare, run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_16 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00536563#32).run m = .ok i16 m := by
  unfold ext_decode encdec_backwards i16
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off m b.bare, run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

private theorem dec_1a (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x1761#16).run m = .ok i1a m := by
  unfold ext_decode_compressed encdec_compressed_backwards i1a
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_1c (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0xfe0753e3#32).run m = .ok i1c m := by
  unfold ext_decode encdec_backwards i1c
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off m b.bare, run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  rfl

private theorem dec_20 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4501#16).run m = .ok i20 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i20
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_24 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4505#16).run m = .ok i24 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i24
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_jr (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8082#16).run m = .ok i22 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i22
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_zca_ok m b.bare]

/-! ## Memory, BitVec, and Fetch Helpers -/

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



private theorem read64Mem_toNat_eq_u64At (rmem : Lantern.Reference.Memory)
    (m : Lantern.Reference.Memory) (hMem : ∀ p, rmem p = m p)
    (base off : Nat) :
    (read64Mem rmem (addr (base + off))).toNat = u64At m (base + off) := by
  have hb : ∀ j < 8, (byteAt m (base + off + j)).toNat =
      (rmem (addr (base + off) + BitVec.ofNat 64 j)).toNat := by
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
    unfold u64At readLE; simp only [Nat.add_assoc]; rfl
  rw [hrhs, b0, b1, b2, b3, b4, b5, b6, b7]
  unfold read64Mem
  change (BitVec.append (BitVec.append (BitVec.append (BitVec.append (BitVec.append (BitVec.append
    (BitVec.append (rmem (addr (base + off) + 7#64)) (rmem (addr (base + off) + 6#64)))
    (rmem (addr (base + off) + 5#64))) (rmem (addr (base + off) + 4#64)))
    (rmem (addr (base + off) + 3#64))) (rmem (addr (base + off) + 2#64)))
    (rmem (addr (base + off) + 1#64))) (rmem (addr (base + off)))).toNat = _
  simp only [toNat_append, show (2 ^ 8 : Nat) = 256 from rfl]
  omega

private theorem canReadSpan_of {canRead : Addr → Nat → Bool} {a : Addr} :
    ∀ n : Nat, (∀ j < n, canRead (a + BitVec.ofNat 64 j) 1 = true) → canReadSpan canRead a n = true
  | 0, _ => rfl
  | n + 1, h => by
    simp only [canReadSpan, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), canReadSpan_of n fun j hj => ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 j]
    exact h (j + 1) (by omega)

private theorem ramWindow8_of {canRead : Addr → Nat → Bool} {a : Addr}
    (hNoWrap : a.toNat + 8 ≤ 2 ^ 64)
    (hrw : ∀ p, canRead p 1 = true → RAMWindow p 1)
    (hc : ∀ j < 8, canRead (a + BitVec.ofNat 64 j) 1 = true) :
    RAMWindow a 8 := by
  have w0 := hrw (a + 0#64) (hc 0 (by omega))
  have w7 := hrw (a + 7#64) (hc 7 (by omega))
  rw [BitVec.add_zero] at w0
  have h7 : (a + 7#64).toNat = a.toNat + 7 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  unfold RAMWindow at w0 w7 ⊢
  rw [h7] at w7
  exact ⟨w0.1, by omega⟩

private theorem readValue2_code (mem : Lantern.Reference.Memory) (base : Addr) (off : Nat)
    (hoff : off + 2 ≤ 40)
    (hcode : ∀ i < 40, mem (base + BitVec.ofNat 64 i) = linkedByte i) :
    readValue mem (base + BitVec.ofNat 64 off) 2 =
      (linkedByte (off + 1)).append (linkedByte off) := by
  rw [readValue_two, read16Mem]
  have h0 : mem (base + BitVec.ofNat 64 off) = linkedByte off := hcode off (by omega)
  have h1 : mem ((base + BitVec.ofNat 64 off) + 1#64) = linkedByte (off + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hcode (off + 1) (by omega)
  rw [h0, h1]

private theorem readValue4_code (mem : Lantern.Reference.Memory) (base : Addr) (off : Nat)
    (hoff : off + 4 ≤ 40)
    (hcode : ∀ i < 40, mem (base + BitVec.ofNat 64 i) = linkedByte i) :
    readValue mem (base + BitVec.ofNat 64 off) 4 =
      (((linkedByte (off + 3)).append (linkedByte (off + 2))).append
        (linkedByte (off + 1))).append (linkedByte off) := by
  rw [readValue_four, read32Mem]
  have hb (k : Nat) (hk : k < 4) :
      mem ((base + BitVec.ofNat 64 off) + BitVec.ofNat 64 k) = linkedByte (off + k) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hcode (off + k) (by omega)
  have h0 : mem (base + BitVec.ofNat 64 off) = linkedByte off := by simpa using hb 0 (by omega)
  rw [h0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega)]

private theorem mod2_base_add (base : Addr) (off : Nat) (halign : base.toNat % 4 = 0)
    (heven : off % 2 = 0) (hfit : base.toNat + off < 2 ^ 64) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hlt : off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hfit]
  omega

private theorem unaligned_mod4_false (base : Addr) (off : Nat) (halign : base.toNat % 4 = 0)
    (hoff2 : off % 4 = 2) (hfit : base.toNat + off < 2 ^ 64) :
    is_aligned_vaddr (.Virtaddr (base + BitVec.ofNat 64 off)) 4 = true → False := by
  intro h
  have hpcNat : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega), Nat.mod_eq_of_lt hfit]
  have hal : ((base + BitVec.ofNat 64 off).toNat : Int).tmod 4 = 0 := by
    simpa [is_aligned_vaddr, is_aligned_paddr, Sail.BitVec.toNatInt] using h
  have ht : (Int.ofNat (base + BitVec.ofNat 64 off).toNat).tmod (↑(4 : Nat) : Int) =
      Int.ofNat ((base + BitVec.ofNat 64 off).toNat % 4) :=
    Int.ofNat_tmod _ 4
  change (Int.ofNat (base + BitVec.ofNat 64 off).toNat).tmod (↑(4 : Nat) : Int) = 0 at hal
  rw [ht] at hal
  have hmod4 : (base + BitVec.ofNat 64 off).toNat % 4 = 0 := Int.ofNat.inj hal
  rw [hpcNat] at hmod4
  omega

private theorem map_code_span {canRead : Addr → Nat → Bool}
    (base : Addr) (off k : Nat) (hk : off + k ≤ 40)
    (himg : ∀ p, Within base.toNat 40 p → canRead p 1 = true)
    (hNoWrap : base.toNat + 40 ≤ 2 ^ 64) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) k = true := by
  apply canReadSpan_of
  intro j hj
  apply himg
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  unfold Within
  have hlt : off + j < 2 ^ 64 := by omega
  have hsum : base.toNat + (off + j) < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hsum]
  omega

private theorem mask1_eq_of_even (a : Addr) (ha : a.toNat % 2 = 0) :
    a &&& ~~~(1 : Addr) = a := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [ha]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  by_cases hne : i = 0
  · subst hne; simp [h0]
  · have hmaskBit : (~~~(1 : Addr))[i] = true := by
      revert hi hne; revert i; decide
    simp [BitVec.getElem_and]
    intro _
    exact hmaskBit

private theorem access0_of_mod2 (a : Addr) (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have hbit : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    exact decide_eq_false (by omega)
  simp [Sail.BitVec.access, hbit]

private theorem cpuPut_reg_self (s : CPU) {d : Reg} (hd : d ≠ 0#5) (v : Addr) :
    (cpuPut s d v).reg d = v := by
  rw [cpuPut_reg]; simp [hd]

private theorem cpuPut_reg_other (s : CPU) {d r : Reg} (hne : r ≠ d) (v : Addr) :
    (cpuPut s d v).reg r = s.reg r := by
  rw [cpuPut_reg]
  by_cases hr0 : r = 0#5
  · subst hr0; simp [CPU.reg]
  · simp [hr0, hne]

private theorem signExtend_6_12_64 (imm : BitVec 6) :
    (imm.signExtend 12 : BitVec 12).signExtend 64 = imm.signExtend 64 := by
  revert imm; decide

private theorem zreg_eq : zreg = .Regidx 0#5 := congrArg regidx.Regidx (by decide)

private theorem exec_BGE_0 (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (hb : BareMachine m) (imm : BitVec 13) (rs1 : Reg)
    (h0 : s.reg 0#5 = 0#64)
    (haligned : Sail.BitVec.access (s.pc + imm.signExtend 64) 0 = 0#1)
    (b : Bool) (hz : zopz0zKzJ_s (s.reg rs1) 0#64 = b) :
    (executeSupported (.Make_instruction_B (.BTYPE (imm, .Regidx 0#5, .Regidx rs1, .BGE)))).run m =
      .ok (.Retire_Success ())
        (if b then setNextPC m (s.pc + imm.signExtend 64) else m) := by
  have hz' : zopz0zKzJ_s (s.reg rs1) (s.reg 0#5) = b := by rw [h0]; exact hz
  cases b with
  | true =>
    simp [executeSupported, executeScalar, execute_BTYPE,
      run_readGpr m s hagree, hz', run_readRegister m hagree.pc,
      sign_extend, Sail.BitVec.signExtend, run_jump_to _ _ hb haligned]
  | false =>
    simp [executeSupported, executeScalar, execute_BTYPE,
      run_readGpr m s hagree, hz', RETIRE_SUCCESS]

/-! ## Single-Instruction Step Theorems (`step_00` .. `step_26`) -/

private theorem step_00 (e : Env) (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees e.canRead m s)
    (hBaseAlign : e.base.toNat % 4 = 0) (hWinCode : RAMWindow e.base 40)
    (hText : e.textBytes = 40) (hImgRead : ∀ p, image e p → e.canRead p 1 = true)
    (hPc : s.pc = e.base + BitVec.ofNat 64 0)
    (hCode : ∀ i < 40, s.mem (e.base + BitVec.ofNat 64 i) = linkedByte i) :
    ∃ m', stepScalar.run m = .ok (some i00) m' ∧
      ScalarBoard m' ∧ StateAgrees e.canRead m' (cpuStep s i00) := by
  have hmod2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_base_add e.base 0 hBaseAlign (by decide) (by have := hWinCode.2; omega)
  have hwin2 : RAMWindow s.pc 2 := by rw [hPc]; exact hWinCode.offset (k := 0) (size := 2) (by omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro _; rw [hPc]; exact hWinCode.offset (k := 0) (size := 4) (by omega)
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan e.canRead s.pc 2 = true := by
    intro _; rw [hPc]; exact map_code_span e.base 0 2 (by omega) (fun p hp => hImgRead p (by simpa [image, hText] using hp)) hWinCode.noWrap
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan e.canRead s.pc 4 = true := by
    intro _; rw [hPc]; exact map_code_span e.base 0 4 (by omega) (fun p hp => hImgRead p (by simpa [image, hText] using hp)) hWinCode.noWrap
  have hread2 : readValue s.mem s.pc 2 = 0x4761#16 := by
    rw [hPc, readValue2_code s.mem e.base 0 (by omega) hCode]; decide
  let fall := (cpuAdvance s 2).pc
  let next := setNextPC m fall
  have hrn := hAgree.regs.next fall
  have hexp : (executeSupported i00).run next =
      .ok (.ExecuteAs (.Make_instruction_I (.ITYPE ((24#6 : BitVec 6).signExtend 12, zreg, .Regidx 14#5, .ADDI)))) next := by
    dsimp only [executeSupported, executeScalar, i00]; rfl
  have hexec := exec_ITYPE next s hrn ((24#6 : BitVec 6).signExtend 12) 0#5 14#5 .ADDI
  have hzero : s.reg 0#5 = 0#64 := rfl
  have hexec' : (executeSupported (.Make_instruction_I (.ITYPE ((24#6 : BitVec 6).signExtend 12, zreg, .Regidx 14#5, .ADDI)))).run next =
      .ok (.Retire_Success ()) (writeGpr next 14#5 ((24#6 : BitVec 6).signExtend 64)) := by
    rw [zreg_eq]
    simpa [hzero, signExtend_6_12_64] using hexec
  obtain ⟨m', hret, hbm', hvm'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 i00
      (.Make_instruction_I (.ITYPE ((24#6 : BitVec 6).signExtend 12, zreg, .Regidx 14#5, .ADDI)))
      14#5 ((24#6 : BitVec 6).signExtend 64) hexp hexec'
  have hstep := stepScalar_rvc m m' s hAgree hBoard hmod2 hwin2 hwin4 hmap2 hmap4
    0x4761#16 hread2 (by decide) i00 (dec_00 m hBoard) hret
  exact ⟨m', hstep, hbm', hvm'⟩

private theorem step_02 (e : Env) (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees e.canRead m s)
    (hBaseAlign : e.base.toNat % 4 = 0) (hWinCode : RAMWindow e.base 40)
    (hText : e.textBytes = 40) (hImgRead : ∀ p, image e p → e.canRead p 1 = true)
    (hPc : s.pc = e.base + BitVec.ofNat 64 2)
    (hCode : ∀ i < 40, s.mem (e.base + BitVec.ofNat 64 i) = linkedByte i) :
    ∃ m', stepScalar.run m = .ok (some i02) m' ∧
      ScalarBoard m' ∧ StateAgrees e.canRead m' (cpuStep s i02) := by
  have hmod2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_base_add e.base 2 hBaseAlign (by decide) (by have := hWinCode.2; omega)
  have hwin4 : RAMWindow s.pc 4 := by rw [hPc]; exact hWinCode.offset (k := 2) (size := 4) (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan e.canRead s.pc 4 = true := by
    intro _; rw [hPc]; exact map_code_span e.base 2 4 (by omega) (fun p hp => hImgRead p (by simpa [image, hText] using hp)) hWinCode.noWrap
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan e.canRead s.pc 2 = true := by
    intro _; rw [hPc]; exact map_code_span e.base 2 2 (by omega) (fun p hp => hImgRead p (by simpa [image, hText] using hp)) hWinCode.noWrap
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan e.canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact map_code_span e.base 4 2 (by omega) (fun p hp => hImgRead p (by simpa [image, hText] using hp)) hWinCode.noWrap
  have hread4 : readValue s.mem s.pc 4 = 0x00e502b3#32 := by
    rw [hPc, readValue4_code s.mem e.base 2 (by omega) hCode]; decide
  have hrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, readValue2_code s.mem e.base 2 (by omega) hCode]; decide
  let fall := (cpuAdvance s 4).pc
  let next := setNextPC m fall
  have hexec := exec_RTYPE next s (hAgree.regs.next fall) 14#5 10#5 5#5 .ADD
  obtain ⟨m', hret, hbm', hvm'⟩ :=
    retire_gpr m s hAgree hBoard 4 i02 5#5 (s.reg 10#5 + s.reg 14#5) hexec
  have hstep := stepScalar_base m m' s hAgree hBoard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x00e502b3#32 hread4 hrvc i02 (dec_02 m hBoard) hret
  exact ⟨m', hstep, hbm', hvm'⟩

private theorem step_06 (e : Env) (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees e.canRead m s)
    (hBaseAlign : e.base.toNat % 4 = 0) (hWinCode : RAMWindow e.base 40)
    (hText : e.textBytes = 40) (hImgRead : ∀ p, image e p → e.canRead p 1 = true)
    (hPc : s.pc = e.base + BitVec.ofNat 64 6)
    (hCode : ∀ i < 40, s.mem (e.base + BitVec.ofNat 64 i) = linkedByte i)
    (hCan : canReadSpan e.canRead (s.reg 5#5) 8 = true)
    (hAlign : (s.reg 5#5).toNat % 8 = 0)
    (hWin : RAMWindow (s.reg 5#5) 8) :
    ∃ m', stepScalar.run m = .ok (some i06) m' ∧
      ScalarBoard m' ∧ StateAgrees e.canRead m' (cpuStep s i06) := by
  have hmod2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_base_add e.base 6 hBaseAlign (by decide) (by have := hWinCode.2; omega)
  have hwin4 : RAMWindow s.pc 4 := by rw [hPc]; exact hWinCode.offset (k := 6) (size := 4) (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan e.canRead s.pc 4 = true := by
    intro _; rw [hPc]; exact map_code_span e.base 6 4 (by omega) (fun p hp => hImgRead p (by simpa [image, hText] using hp)) hWinCode.noWrap
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan e.canRead s.pc 2 = true := by
    intro _; rw [hPc]; exact map_code_span e.base 6 2 (by omega) (fun p hp => hImgRead p (by simpa [image, hText] using hp)) hWinCode.noWrap
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan e.canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact map_code_span e.base 8 2 (by omega) (fun p hp => hImgRead p (by simpa [image, hText] using hp)) hWinCode.noWrap
  have hread4 : readValue s.mem s.pc 4 = 0x0002b283#32 := by
    rw [hPc, readValue4_code s.mem e.base 6 (by omega) hCode]; decide
  have hrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, readValue2_code s.mem e.base 6 (by omega) hCode]; decide
  let fall := (cpuAdvance s 4).pc
  let next := setNextPC m fall
  have hbn := hBoard.of_system (SystemRegistersAgree.setNextPC m fall)
  have hrn := hAgree.regs.next fall
  have hramn := hAgree.ram.of_mem_eq (after := next) rfl
  have hwin' : RAMWindow (s.reg 5#5 + (0#12 : BitVec 12).signExtend 64) 8 := by simpa using hWin
  have halign' : (s.reg 5#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by simpa using hAlign
  have hcan' : canReadSpan e.canRead (s.reg 5#5 + (0#12 : BitVec 12).signExtend 64) 8 = true := by simpa using hCan
  have hexec := execute_LOAD8_RAM next s 5#5 5#5 0#12 hbn hrn hramn hwin' halign' hcan'
  have hexec' : (executeSupported i06).run next =
      .ok (.Retire_Success ()) (writeGpr next 5#5 (read64Mem s.mem (s.reg 5#5))) := by
    simpa [i06] using hexec
  obtain ⟨m', hret, hbm', hvm'⟩ :=
    retire_gpr m s hAgree hBoard 4 i06 5#5 (read64Mem s.mem (s.reg 5#5)) hexec'
  have hstep := stepScalar_base m m' s hAgree hBoard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x0002b283#32 hread4 hrvc i06 (dec_06 m hBoard) hret
  exact ⟨m', hstep, hbm', hvm'⟩

private theorem step_0a (e : Env) (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees e.canRead m s)
    (hBaseAlign : e.base.toNat % 4 = 0) (hWinCode : RAMWindow e.base 40)
    (hText : e.textBytes = 40) (hImgRead : ∀ p, image e p → e.canRead p 1 = true)
    (hPc : s.pc = e.base + BitVec.ofNat 64 10)
    (hCode : ∀ i < 40, s.mem (e.base + BitVec.ofNat 64 i) = linkedByte i) :
    ∃ m', stepScalar.run m = .ok (some i0a) m' ∧
      ScalarBoard m' ∧ StateAgrees e.canRead m' (cpuStep s i0a) := by
  have hmod2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_base_add e.base 10 hBaseAlign (by decide) (by have := hWinCode.2; omega)
  have hwin4 : RAMWindow s.pc 4 := by rw [hPc]; exact hWinCode.offset (k := 10) (size := 4) (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan e.canRead s.pc 4 = true := by
    intro _; rw [hPc]; exact map_code_span e.base 10 4 (by omega) (fun p hp => hImgRead p (by simpa [image, hText] using hp)) hWinCode.noWrap
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan e.canRead s.pc 2 = true := by
    intro _; rw [hPc]; exact map_code_span e.base 10 2 (by omega) (fun p hp => hImgRead p (by simpa [image, hText] using hp)) hWinCode.noWrap
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan e.canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact map_code_span e.base 12 2 (by omega) (fun p hp => hImgRead p (by simpa [image, hText] using hp)) hWinCode.noWrap
  have hread4 : readValue s.mem s.pc 4 = 0x00e58333#32 := by
    rw [hPc, readValue4_code s.mem e.base 10 (by omega) hCode]; decide
  have hrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, readValue2_code s.mem e.base 10 (by omega) hCode]; decide
  let fall := (cpuAdvance s 4).pc
  let next := setNextPC m fall
  have hexec := exec_RTYPE next s (hAgree.regs.next fall) 14#5 11#5 6#5 .ADD
  obtain ⟨m', hret, hbm', hvm'⟩ :=
    retire_gpr m s hAgree hBoard 4 i0a 6#5 (s.reg 11#5 + s.reg 14#5) hexec
  have hstep := stepScalar_base m m' s hAgree hBoard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x00e58333#32 hread4 hrvc i0a (dec_0a m hBoard) hret
  exact ⟨m', hstep, hbm', hvm'⟩

private theorem step_0e (e : Env) (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees e.canRead m s)
    (hBaseAlign : e.base.toNat % 4 = 0) (hWinCode : RAMWindow e.base 40)
    (hText : e.textBytes = 40) (hImgRead : ∀ p, image e p → e.canRead p 1 = true)
    (hPc : s.pc = e.base + BitVec.ofNat 64 14)
    (hCode : ∀ i < 40, s.mem (e.base + BitVec.ofNat 64 i) = linkedByte i)
    (hCan : canReadSpan e.canRead (s.reg 6#5) 8 = true)
    (hAlign : (s.reg 6#5).toNat % 8 = 0)
    (hWin : RAMWindow (s.reg 6#5) 8) :
    ∃ m', stepScalar.run m = .ok (some i0e) m' ∧
      ScalarBoard m' ∧ StateAgrees e.canRead m' (cpuStep s i0e) := by
  have hmod2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_base_add e.base 14 hBaseAlign (by decide) (by have := hWinCode.2; omega)
  have hwin4 : RAMWindow s.pc 4 := by rw [hPc]; exact hWinCode.offset (k := 14) (size := 4) (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan e.canRead s.pc 4 = true := by
    intro _; rw [hPc]; exact map_code_span e.base 14 4 (by omega) (fun p hp => hImgRead p (by simpa [image, hText] using hp)) hWinCode.noWrap
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan e.canRead s.pc 2 = true := by
    intro _; rw [hPc]; exact map_code_span e.base 14 2 (by omega) (fun p hp => hImgRead p (by simpa [image, hText] using hp)) hWinCode.noWrap
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan e.canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact map_code_span e.base 16 2 (by omega) (fun p hp => hImgRead p (by simpa [image, hText] using hp)) hWinCode.noWrap
  have hread4 : readValue s.mem s.pc 4 = 0x00033303#32 := by
    rw [hPc, readValue4_code s.mem e.base 14 (by omega) hCode]; decide
  have hrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, readValue2_code s.mem e.base 14 (by omega) hCode]; decide
  let fall := (cpuAdvance s 4).pc
  let next := setNextPC m fall
  have hbn := hBoard.of_system (SystemRegistersAgree.setNextPC m fall)
  have hrn := hAgree.regs.next fall
  have hramn := hAgree.ram.of_mem_eq (after := next) rfl
  have hwin' : RAMWindow (s.reg 6#5 + (0#12 : BitVec 12).signExtend 64) 8 := by simpa using hWin
  have halign' : (s.reg 6#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by simpa using hAlign
  have hcan' : canReadSpan e.canRead (s.reg 6#5 + (0#12 : BitVec 12).signExtend 64) 8 = true := by simpa using hCan
  have hexec := execute_LOAD8_RAM next s 6#5 6#5 0#12 hbn hrn hramn hwin' halign' hcan'
  have hexec' : (executeSupported i0e).run next =
      .ok (.Retire_Success ()) (writeGpr next 6#5 (read64Mem s.mem (s.reg 6#5))) := by
    simpa [i0e] using hexec
  obtain ⟨m', hret, hbm', hvm'⟩ :=
    retire_gpr m s hAgree hBoard 4 i0e 6#5 (read64Mem s.mem (s.reg 6#5)) hexec'
  have hstep := stepScalar_base m m' s hAgree hBoard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x00033303#32 hread4 hrvc i0e (dec_0e m hBoard) hret
  exact ⟨m', hstep, hbm', hvm'⟩

private theorem step_12 (e : Env) (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees e.canRead m s)
    (hBaseAlign : e.base.toNat % 4 = 0) (hWinCode : RAMWindow e.base 40)
    (hText : e.textBytes = 40) (hImgRead : ∀ p, image e p → e.canRead p 1 = true)
    (hPc : s.pc = e.base + BitVec.ofNat 64 18)
    (hCode : ∀ i < 40, s.mem (e.base + BitVec.ofNat 64 i) = linkedByte i) :
    ∃ m', stepScalar.run m = .ok (some i12) m' ∧
      ScalarBoard m' ∧ StateAgrees e.canRead m' (cpuStep s i12) := by
  have hmod2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_base_add e.base 18 hBaseAlign (by decide) (by have := hWinCode.2; omega)
  have hwin4 : RAMWindow s.pc 4 := by rw [hPc]; exact hWinCode.offset (k := 18) (size := 4) (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan e.canRead s.pc 4 = true := by
    intro _; rw [hPc]; exact map_code_span e.base 18 4 (by omega) (fun p hp => hImgRead p (by simpa [image, hText] using hp)) hWinCode.noWrap
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan e.canRead s.pc 2 = true := by
    intro _; rw [hPc]; exact map_code_span e.base 18 2 (by omega) (fun p hp => hImgRead p (by simpa [image, hText] using hp)) hWinCode.noWrap
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan e.canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact map_code_span e.base 20 2 (by omega) (fun p hp => hImgRead p (by simpa [image, hText] using hp)) hWinCode.noWrap
  have hread4 : readValue s.mem s.pc 4 = 0x0062e963#32 := by
    rw [hPc, readValue4_code s.mem e.base 18 (by omega) hCode]; decide
  have hrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, readValue2_code s.mem e.base 18 (by omega) hCode]; decide
  let fall := (cpuAdvance s 4).pc
  let next := setNextPC m fall
  have hbn := hBoard.of_system (SystemRegistersAgree.setNextPC m fall)
  have hrn := hAgree.regs.next fall
  have haligned : Sail.BitVec.access (s.pc + (18#13 : BitVec 13).signExtend 64) 0 = 0#1 := by
    apply access0_of_mod2
    have h18 : (18#13 : BitVec 13).signExtend 64 = 18#64 := rfl
    rw [h18, hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact mod2_base_add e.base 36 hBaseAlign (by decide) (by have := hWinCode.2; omega)
  have hexec := exec_BLTU next s hrn hbn.bare 18#13 6#5 5#5 haligned
  have hexec' : (executeSupported i12).run (setNextPC m (s.pc + 4#64)) =
      .ok (.Retire_Success ())
        (if decide ((s.reg 5#5).toNat < (s.reg 6#5).toNat) = true then
          setNextPC (setNextPC m (s.pc + 4#64)) (s.pc + (18#13 : BitVec 13).signExtend 64)
        else setNextPC m (s.pc + 4#64)) := by
    dsimp only [i12]
    change (executeSupported _).run next = _
    rw [hexec]
    by_cases h : (s.reg 5#5).toNat < (s.reg 6#5).toNat <;> simp [h, next, fall]
  obtain ⟨m', hret, hbm', hvm'⟩ :=
    retire_branch m s hAgree hBoard 4 i12 (decide ((s.reg 5#5).toNat < (s.reg 6#5).toNat))
      (s.pc + (18#13 : BitVec 13).signExtend 64) hexec'
  have hstep := stepScalar_base m m' s hAgree hBoard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x0062e963#32 hread4 hrvc i12 (dec_12 m hBoard) hret
  refine ⟨m', hstep, hbm', ?_⟩
  simpa [cpuStep, i12] using hvm'

private theorem step_16 (e : Env) (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees e.canRead m s)
    (hBaseAlign : e.base.toNat % 4 = 0) (hWinCode : RAMWindow e.base 40)
    (hText : e.textBytes = 40) (hImgRead : ∀ p, image e p → e.canRead p 1 = true)
    (hPc : s.pc = e.base + BitVec.ofNat 64 22)
    (hCode : ∀ i < 40, s.mem (e.base + BitVec.ofNat 64 i) = linkedByte i) :
    ∃ m', stepScalar.run m = .ok (some i16) m' ∧
      ScalarBoard m' ∧ StateAgrees e.canRead m' (cpuStep s i16) := by
  have hmod2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_base_add e.base 22 hBaseAlign (by decide) (by have := hWinCode.2; omega)
  have hwin4 : RAMWindow s.pc 4 := by rw [hPc]; exact hWinCode.offset (k := 22) (size := 4) (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan e.canRead s.pc 4 = true := by
    intro _; rw [hPc]; exact map_code_span e.base 22 4 (by omega) (fun p hp => hImgRead p (by simpa [image, hText] using hp)) hWinCode.noWrap
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan e.canRead s.pc 2 = true := by
    intro _; rw [hPc]; exact map_code_span e.base 22 2 (by omega) (fun p hp => hImgRead p (by simpa [image, hText] using hp)) hWinCode.noWrap
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan e.canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact map_code_span e.base 24 2 (by omega) (fun p hp => hImgRead p (by simpa [image, hText] using hp)) hWinCode.noWrap
  have hread4 : readValue s.mem s.pc 4 = 0x00536563#32 := by
    rw [hPc, readValue4_code s.mem e.base 22 (by omega) hCode]; decide
  have hrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, readValue2_code s.mem e.base 22 (by omega) hCode]; decide
  let fall := (cpuAdvance s 4).pc
  let next := setNextPC m fall
  have hbn := hBoard.of_system (SystemRegistersAgree.setNextPC m fall)
  have hrn := hAgree.regs.next fall
  have haligned : Sail.BitVec.access (s.pc + (10#13 : BitVec 13).signExtend 64) 0 = 0#1 := by
    apply access0_of_mod2
    have h10 : (10#13 : BitVec 13).signExtend 64 = 10#64 := rfl
    rw [h10, hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact mod2_base_add e.base 32 hBaseAlign (by decide) (by have := hWinCode.2; omega)
  have hexec := exec_BLTU next s hrn hbn.bare 10#13 5#5 6#5 haligned
  have hexec' : (executeSupported i16).run (setNextPC m (s.pc + 4#64)) =
      .ok (.Retire_Success ())
        (if decide ((s.reg 6#5).toNat < (s.reg 5#5).toNat) = true then
          setNextPC (setNextPC m (s.pc + 4#64)) (s.pc + (10#13 : BitVec 13).signExtend 64)
        else setNextPC m (s.pc + 4#64)) := by
    dsimp only [i16]
    change (executeSupported _).run next = _
    rw [hexec]
    by_cases h : (s.reg 6#5).toNat < (s.reg 5#5).toNat <;> simp [h, next, fall]
  obtain ⟨m', hret, hbm', hvm'⟩ :=
    retire_branch m s hAgree hBoard 4 i16 (decide ((s.reg 6#5).toNat < (s.reg 5#5).toNat))
      (s.pc + (10#13 : BitVec 13).signExtend 64) hexec'
  have hstep := stepScalar_base m m' s hAgree hBoard hmod2 hwin4 hmap4 hmap2a hmap2b
    0x00536563#32 hread4 hrvc i16 (dec_16 m hBoard) hret
  refine ⟨m', hstep, hbm', ?_⟩
  simpa [cpuStep, i16] using hvm'

private theorem step_1a (e : Env) (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees e.canRead m s)
    (hBaseAlign : e.base.toNat % 4 = 0) (hWinCode : RAMWindow e.base 40)
    (hText : e.textBytes = 40) (hImgRead : ∀ p, image e p → e.canRead p 1 = true)
    (hPc : s.pc = e.base + BitVec.ofNat 64 26)
    (hCode : ∀ i < 40, s.mem (e.base + BitVec.ofNat 64 i) = linkedByte i) :
    ∃ m', stepScalar.run m = .ok (some i1a) m' ∧
      ScalarBoard m' ∧ StateAgrees e.canRead m' (cpuStep s i1a) := by
  have hmod2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_base_add e.base 26 hBaseAlign (by decide) (by have := hWinCode.2; omega)
  have hwin2 : RAMWindow s.pc 2 := by rw [hPc]; exact hWinCode.offset (k := 26) (size := 2) (by omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun h =>
    False.elim (unaligned_mod4_false e.base 26 hBaseAlign (by decide) (by have := hWinCode.2; omega) (hPc ▸ h))
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan e.canRead s.pc 2 = true := by
    intro _; rw [hPc]; exact map_code_span e.base 26 2 (by omega) (fun p hp => hImgRead p (by simpa [image, hText] using hp)) hWinCode.noWrap
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan e.canRead s.pc 4 = true := fun h =>
    False.elim (unaligned_mod4_false e.base 26 hBaseAlign (by decide) (by have := hWinCode.2; omega) (hPc ▸ h))
  have hread2 : readValue s.mem s.pc 2 = 0x1761#16 := by
    rw [hPc, readValue2_code s.mem e.base 26 (by omega) hCode]; decide
  let fall := (cpuAdvance s 2).pc
  let next := setNextPC m fall
  have hrn := hAgree.regs.next fall
  have hexp : (executeSupported i1a).run next =
      .ok (.ExecuteAs (.Make_instruction_I (.ITYPE ((0x38#6 : BitVec 6).signExtend 12, .Regidx 14#5, .Regidx 14#5, .ADDI)))) next := by
    dsimp only [executeSupported, executeScalar, i1a]; rfl
  have hexec := exec_ITYPE next s hrn ((0x38#6 : BitVec 6).signExtend 12) 14#5 14#5 .ADDI
  have hexec' : (executeSupported (.Make_instruction_I (.ITYPE ((0x38#6 : BitVec 6).signExtend 12, .Regidx 14#5, .Regidx 14#5, .ADDI)))).run next =
      .ok (.Retire_Success ()) (writeGpr next 14#5 (s.reg 14#5 + (0x38#6 : BitVec 6).signExtend 64)) := by
    simpa [show (((0x38#6 : BitVec 6).signExtend 12 : BitVec 12).signExtend 64) = (0x38#6 : BitVec 6).signExtend 64 by decide] using hexec
  obtain ⟨m', hret, hbm', hvm'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 i1a
      (.Make_instruction_I (.ITYPE ((0x38#6 : BitVec 6).signExtend 12, .Regidx 14#5, .Regidx 14#5, .ADDI)))
      14#5 (s.reg 14#5 + (0x38#6 : BitVec 6).signExtend 64) hexp hexec'
  have hstep := stepScalar_rvc m m' s hAgree hBoard hmod2 hwin2 hwin4 hmap2 hmap4
    0x1761#16 hread2 (by decide) i1a (dec_1a m hBoard) hret
  exact ⟨m', hstep, hbm', hvm'⟩

private theorem step_1c (e : Env) (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees e.canRead m s)
    (hBaseAlign : e.base.toNat % 4 = 0) (hWinCode : RAMWindow e.base 40)
    (hText : e.textBytes = 40) (hImgRead : ∀ p, image e p → e.canRead p 1 = true)
    (hPc : s.pc = e.base + BitVec.ofNat 64 28)
    (hCode : ∀ i < 40, s.mem (e.base + BitVec.ofNat 64 i) = linkedByte i)
    (b : Bool) (hz : zopz0zKzJ_s (s.reg 14#5) 0#64 = b) :
    ∃ m', stepScalar.run m = .ok (some i1c) m' ∧
      ScalarBoard m' ∧ StateAgrees e.canRead m' (cpuStep s i1c) := by
  have hmod2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_base_add e.base 28 hBaseAlign (by decide) (by have := hWinCode.2; omega)
  have hwin4 : RAMWindow s.pc 4 := by rw [hPc]; exact hWinCode.offset (k := 28) (size := 4) (by omega)
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan e.canRead s.pc 4 = true := by
    intro _; rw [hPc]; exact map_code_span e.base 28 4 (by omega) (fun p hp => hImgRead p (by simpa [image, hText] using hp)) hWinCode.noWrap
  have hmap2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan e.canRead s.pc 2 = true := by
    intro _; rw [hPc]; exact map_code_span e.base 28 2 (by omega) (fun p hp => hImgRead p (by simpa [image, hText] using hp)) hWinCode.noWrap
  have hmap2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan e.canRead (s.pc + 2#64) 2 = true := by
    intro _; rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact map_code_span e.base 30 2 (by omega) (fun p hp => hImgRead p (by simpa [image, hText] using hp)) hWinCode.noWrap
  have hread4 : readValue s.mem s.pc 4 = 0xfe0753e3#32 := by
    rw [hPc, readValue4_code s.mem e.base 28 (by omega) hCode]; decide
  have hrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, readValue2_code s.mem e.base 28 (by omega) hCode]; decide
  let fall := (cpuAdvance s 4).pc
  let next := setNextPC m fall
  have hbn := hBoard.of_system (SystemRegistersAgree.setNextPC m fall)
  have hrn := hAgree.regs.next fall
  have haligned : Sail.BitVec.access (s.pc + (0x1fe6#13 : BitVec 13).signExtend 64) 0 = 0#1 := by
    apply access0_of_mod2
    have hm26 : (0x1fe6#13 : BitVec 13).signExtend 64 = 0xffffffffffffffe6#64 := by decide
    have h2 : (28#64 + 0xffffffffffffffe6#64 : Addr) = 2#64 := by decide
    rw [hm26, hPc, BitVec.add_assoc, h2]
    exact mod2_base_add e.base 2 hBaseAlign (by decide) (by have := hWinCode.2; omega)
  have hexec := exec_BGE_0 next s hrn hbn.bare 0x1fe6#13 14#5 rfl haligned b hz
  obtain ⟨m', hret, hbm', hvm'⟩ :=
    retire_branch m s hAgree hBoard 4 i1c b (s.pc + (0x1fe6#13 : BitVec 13).signExtend 64) hexec
  have hstep := stepScalar_base m m' s hAgree hBoard hmod2 hwin4 hmap4 hmap2a hmap2b
    0xfe0753e3#32 hread4 hrvc i1c (dec_1c m hBoard) hret
  have hs0 : s.reg 0#5 = 0#64 := rfl
  refine ⟨m', hstep, hbm', ?_⟩
  simpa [cpuStep, i1c, hs0, hz] using hvm'

private theorem step_cli_a0 (e : Env) (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees e.canRead m s)
    (hBaseAlign : e.base.toNat % 4 = 0) (hWinCode : RAMWindow e.base 40)
    (hText : e.textBytes = 40) (hImgRead : ∀ p, image e p → e.canRead p 1 = true)
    (hCode : ∀ i < 40, s.mem (e.base + BitVec.ofNat 64 i) = linkedByte i)
    (imm : BitVec 6) (off : Nat) (hoff : off = 32 ∨ off = 36)
    (hw16 : BitVec 16)
    (hread_imm : readValue s.mem s.pc 2 = hw16)
    (hrvc : isRVC hw16 = true)
    (hdec : (ext_decode_compressed hw16).run m = .ok (.Make_instruction_C (.C_LI (imm, .Regidx 10#5))) m)
    (hPc : s.pc = e.base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some (.Make_instruction_C (.C_LI (imm, .Regidx 10#5)))) m' ∧
      ScalarBoard m' ∧ StateAgrees e.canRead m' (cpuStep s (.Make_instruction_C (.C_LI (imm, .Regidx 10#5)))) := by
  have _ := hCode
  have hoff_lt : off + 4 ≤ 40 := by rcases hoff with rfl | rfl <;> omega
  have hmod2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_base_add e.base off hBaseAlign (by rcases hoff with rfl | rfl <;> decide) (by have := hWinCode.2; omega)
  have hwin2 : RAMWindow s.pc 2 := by rw [hPc]; exact hWinCode.offset (k := off) (size := 2) (by omega)
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro _; rw [hPc]; exact hWinCode.offset (k := off) (size := 4) hoff_lt
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan e.canRead s.pc 2 = true := by
    intro _; rw [hPc]; exact map_code_span e.base off 2 (by omega) (fun p hp => hImgRead p (by simpa [image, hText] using hp)) hWinCode.noWrap
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan e.canRead s.pc 4 = true := by
    intro _; rw [hPc]; exact map_code_span e.base off 4 hoff_lt (fun p hp => hImgRead p (by simpa [image, hText] using hp)) hWinCode.noWrap
  let fall := (cpuAdvance s 2).pc
  let next := setNextPC m fall
  have hrn := hAgree.regs.next fall
  let ins := instruction.Make_instruction_C (.C_LI (imm, .Regidx 10#5))
  let exp := instruction.Make_instruction_I (.ITYPE (imm.signExtend 12, zreg, .Regidx 10#5, .ADDI))
  have hexp : (executeSupported ins).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, ins, exp]; rfl
  have hexec := exec_ITYPE next s hrn (imm.signExtend 12) 0#5 10#5 .ADDI
  have hzero : s.reg 0#5 = 0#64 := rfl
  have hexec' : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 10#5 (imm.signExtend 64)) := by
    dsimp only [exp]
    rw [zreg_eq]
    simpa [hzero, signExtend_6_12_64] using hexec
  obtain ⟨m', hret, hbm', hvm'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 ins exp 10#5 (imm.signExtend 64) hexp hexec'
  have hstep := stepScalar_rvc m m' s hAgree hBoard hmod2 hwin2 hwin4 hmap2 hmap4
    hw16 hread_imm hrvc ins hdec hret
  exact ⟨m', hstep, hbm', hvm'⟩

private theorem step_ret (e : Env) (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees e.canRead m s)
    (hBaseAlign : e.base.toNat % 4 = 0) (hWinCode : RAMWindow e.base 40)
    (hText : e.textBytes = 40) (hImgRead : ∀ p, image e p → e.canRead p 1 = true)
    (hCode : ∀ i < 40, s.mem (e.base + BitVec.ofNat 64 i) = linkedByte i)
    (off : Nat) (hoff : off = 34 ∨ off = 38)
    (hPc : s.pc = e.base + BitVec.ofNat 64 off)
    (hRaEven : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some i22) m' ∧
      ScalarBoard m' ∧ StateAgrees e.canRead m' (cpuStep s i22) := by
  have hoff_le : off + 2 ≤ 40 := by rcases hoff with rfl | rfl <;> omega
  have hoff4 : off % 4 = 2 := by rcases hoff with rfl | rfl <;> decide
  have hmod2 : s.pc.toNat % 2 = 0 := by
    rw [hPc]; exact mod2_base_add e.base off hBaseAlign (by omega) (by have := hWinCode.2; omega)
  have hwin2 : RAMWindow s.pc 2 := by rw [hPc]; exact hWinCode.offset (k := off) (size := 2) hoff_le
  have hwin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun h =>
    False.elim (unaligned_mod4_false e.base off hBaseAlign hoff4 (by have := hWinCode.2; omega) (hPc ▸ h))
  have hmap2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan e.canRead s.pc 2 = true := by
    intro _; rw [hPc]; exact map_code_span e.base off 2 hoff_le (fun p hp => hImgRead p (by simpa [image, hText] using hp)) hWinCode.noWrap
  have hmap4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan e.canRead s.pc 4 = true := fun h =>
    False.elim (unaligned_mod4_false e.base off hBaseAlign hoff4 (by have := hWinCode.2; omega) (hPc ▸ h))
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hPc, readValue2_code s.mem e.base off hoff_le hCode]
    rcases hoff with rfl | rfl <;> decide
  let fall := (cpuAdvance s 2).pc
  let next := setNextPC m fall
  have hbn := hBoard.of_system (SystemRegistersAgree.setNextPC m fall)
  have hrn := hAgree.regs.next fall
  have hexp : (executeSupported i22).run next =
      .ok (.ExecuteAs (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))) next := by
    dsimp only [executeSupported, executeScalar, i22]; rfl
  have hexec := run_JALR_zero next s hrn hbn 1#5 0#5 fall (lookup_setNextPC m fall) hRaEven
  have hmask : s.reg 1#5 &&& ~~~(1 : Addr) = s.reg 1#5 := mask1_eq_of_even _ hRaEven
  have hexec' : (executeSupported (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))).run next =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC next (s.reg 1#5 &&& ~~~(1 : Addr))) 0#5 fall) := by
    rw [hmask]; exact hexec
  obtain ⟨m', hret, hbm', hvm'⟩ :=
    retire_jump_expanded m s hAgree hBoard 2 i22
      (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))
      (s.reg 1#5 &&& ~~~(1 : Addr)) hexp hexec'
  have hstep := stepScalar_rvc m m' s hAgree hBoard hmod2 hwin2 hwin4 hmap2 hmap4
    0x8082#16 hread2 (by decide) i22 (dec_jr m hBoard) hret
  exact ⟨m', hstep, hbm', hvm'⟩

/-! ## Filter, Limb Recursion & Symbolic Execution -/

private noncomputable def nonStackImageFilter (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !decide (Contract.stack e p) && !decide (Contract.image e p)

private theorem nonStackImageFilter_eq (e₁ e₂ : Env)
    (hbase : e₁.base = e₂.base) (hsz : e₁.textBytes = e₂.textBytes)
    (hbnd : e₁.bound = e₂.bound) (hrsp : e₁.cpu.reg 2 = e₂.cpu.reg 2) :
    nonStackImageFilter e₁ = nonStackImageFilter e₂ := by
  funext p
  simp only [nonStackImageFilter]
  have hrsp' : e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5 := hrsp
  have hs : Contract.stack e₁ p ↔ Contract.stack e₂ p := by simp [Contract.stack, hbnd, hrsp']
  have hi : Contract.image e₁ p ↔ Contract.image e₂ p := by simp [Contract.image, hbase, hsz]
  simp only [decide_eq_decide.mpr hs, decide_eq_decide.mpr hi]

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
    if a0 < b0 then 7 else if b0 < a0 then 8 else 10
  | n + 1, m, x =>
    let ak := u64At m (x.a + 8 * (n + 1))
    let bk := u64At m (x.b + 8 * (n + 1))
    if ak < bk then 7 else if bk < ak then 8 else 8 + limbsStepsFrom n m x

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
    limbsStepsFrom n m x ≤ 8 * n + 10
  | 0, m, x => by unfold limbsStepsFrom; dsimp only; split; omega; split <;> omega
  | n + 1, m, x => by
    have ih := limbsStepsFrom_le n m x
    unfold limbsStepsFrom; dsimp only; split; omega; split <;> omega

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

private theorem dataBytes_eq_filter (e : Env) (write : Bool) (evs : List Event) :
    Contract.dataBytes e write evs =
      (((evs.flatMap Event.accesses).filter fun a => a.write == write).flatMap
        DataAccess.addresses).filter (nonStackImageFilter e) := rfl

private theorem filter_rd_pair (e : Env) (x y : Addr) :
    List.filter (nonStackImageFilter e)
      (List.flatMap DataAccess.addresses
        (List.filter (fun a => a.write == false)
          [{ write := false, address := x, bytes := 8 },
           { write := false, address := y, bytes := 8 }])) =
    List.filter (nonStackImageFilter e) (DataAccess.addresses { write := false, address := x, bytes := 8 }) ++
    List.filter (nonStackImageFilter e) (DataAccess.addresses { write := false, address := y, bytes := 8 }) := by
  simp [List.flatMap_cons, List.filter_append]

private theorem lp64dPreserved_ne_5_6_10_14 {r : Nat} (hr : r ∈ lp64dPreservedRegs) :
    BitVec.ofNat 5 r ≠ 5#5 ∧ BitVec.ofNat 5 r ≠ 6#5 ∧
    BitVec.ofNat 5 r ≠ 10#5 ∧ BitVec.ofNat 5 r ≠ 14#5 := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at ht; omega)

/-! ## Tail Return (`0x20/0x22`, `0x24/0x26`) & Loop Proofs -/

private theorem eval_ret0 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hText : e.textBytes = 40) (hBaseAlign : e.base.toNat % 4 = 0)
    (hWinCode : RAMWindow e.base 40)
    (hImgRead : ∀ p, image e p → e.canRead p 1 = true)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (m0 : SailMachine) (s0 : CPU)
    (hb0 : ScalarBoard m0) (hv0 : StateAgrees e.canRead m0 s0)
    (hpc0 : s0.pc = e.base + BitVec.ofNat 64 32)
    (hcode0 : ∀ i < 40, s0.mem (e.base + BitVec.ofNat 64 i) = linkedByte i)
    (hmem0 : s0.mem = m)
    (hra0 : s0.reg 1#5 = e.cpu.reg 1#5) (hsp0 : s0.reg 2#5 = e.cpu.reg 2#5)
    (hpres0 : ∀ r ∈ lp64dPreservedRegs, s0.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ mf f evs, SailWalk e.canRead m0 s0 mf f evs ∧
      (f.reg 10#5).toNat = 0 ∧ f.mem = m ∧ Returned e ⟨mf, f⟩ ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 ∧ ev.accesses = [] ∧ ev.target = none) ∧
      evs.length = 2 := by
  have hread20 : readValue s0.mem s0.pc 2 = 0x4501#16 := by
    rw [hpc0, readValue2_code s0.mem e.base 32 (by omega) hcode0]; decide
  obtain ⟨m1, hs1, hb1, hv1⟩ :=
    step_cli_a0 e m0 s0 hb0 hv0 hBaseAlign hWinCode hText hImgRead hcode0 0#6 32 (Or.inl rfl)
      0x4501#16 hread20 (by decide) (dec_20 m0 hb0) hpc0
  let s1 := cpuStep s0 i20
  have hpc1 : s1.pc = e.base + BitVec.ofNat 64 34 := by
    change (cpuPut (cpuAdvance s0 2) 10#5 _).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, hpc0, pc_add_eq e.base 40 32 2 hWinCode.noWrap (by decide)]
  have hcode1 : ∀ i < 40, s1.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
    simpa [s1, cpuStep, i20] using hcode0
  have hmem1 : s1.mem = m := by simpa [s1, cpuStep, i20] using hmem0
  have hra1 : s1.reg 1#5 = e.cpu.reg 1#5 := by
    simpa [s1, cpuStep, i20] using (by rw [cpuPut_reg_other _ (by decide : (1#5 : Reg) ≠ 10#5), cpuAdvance_reg]; exact hra0)
  have hsp1 : s1.reg 2#5 = e.cpu.reg 2#5 := by
    simpa [s1, cpuStep, i20] using (by rw [cpuPut_reg_other _ (by decide : (2#5 : Reg) ≠ 10#5), cpuAdvance_reg]; exact hsp0)
  have ha0_1 : s1.reg 10#5 = 0#64 := by
    simpa [s1, cpuStep, i20] using cpuPut_reg_self (cpuAdvance s0 2) (by decide : (10#5 : Reg) ≠ 0#5) ((0#6 : BitVec 6).signExtend 64)
  have hpres1 : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have ⟨_, _, hne10, _⟩ := lp64dPreserved_ne_5_6_10_14 hr
    simpa [s1, cpuStep, i20] using (by rw [cpuPut_reg_other _ hne10, cpuAdvance_reg]; exact hpres0 r hr)
  have hRaEven1 : (s1.reg 1#5).toNat % 2 = 0 := by rw [hra1]; exact hAdm.raEven
  obtain ⟨mf, hs2, _, hv2⟩ :=
    step_ret e m1 s1 hb1 hv1 hBaseAlign hWinCode hText hImgRead hcode1 34 (Or.inl rfl) hpc1 hRaEven1
  let f := cpuStep s1 i22
  refine ⟨mf, f, [⟨s0.pc, s0.reg 2#5, dataAccessesAt s0 i20, none⟩,
      ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i22, none⟩],
    .step i20 rfl hs1 hv1 (.ret i22 rfl hs2 hv2), ?_, ?_, ?_, ?_, rfl⟩
  · have hfa0 : f.reg 10#5 = s1.reg 10#5 := rfl
    rw [hfa0, ha0_1]; rfl
  · exact hmem1
  · refine ⟨?_, ?_⟩
    · dsimp only [f]
      have h1 : (1#5 : Reg) = 1 := rfl
      rw [cpuStep_ret_eq, hra1, h1, mask1_eq_of_even _ hAdm.raEven]
    · intro r hr
      change s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)
      exact hpres1 r hr
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl
    · exact ⟨hsp0, rfl, rfl⟩
    · exact ⟨hsp1, rfl, rfl⟩

private theorem eval_ret1 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hText : e.textBytes = 40) (hBaseAlign : e.base.toNat % 4 = 0)
    (hWinCode : RAMWindow e.base 40)
    (hImgRead : ∀ p, image e p → e.canRead p 1 = true)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (m0 : SailMachine) (s0 : CPU)
    (hb0 : ScalarBoard m0) (hv0 : StateAgrees e.canRead m0 s0)
    (hpc0 : s0.pc = e.base + BitVec.ofNat 64 36)
    (hcode0 : ∀ i < 40, s0.mem (e.base + BitVec.ofNat 64 i) = linkedByte i)
    (hmem0 : s0.mem = m)
    (hra0 : s0.reg 1#5 = e.cpu.reg 1#5) (hsp0 : s0.reg 2#5 = e.cpu.reg 2#5)
    (hpres0 : ∀ r ∈ lp64dPreservedRegs, s0.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ mf f evs, SailWalk e.canRead m0 s0 mf f evs ∧
      (f.reg 10#5).toNat = 1 ∧ f.mem = m ∧ Returned e ⟨mf, f⟩ ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 ∧ ev.accesses = [] ∧ ev.target = none) ∧
      evs.length = 2 := by
  have hread24 : readValue s0.mem s0.pc 2 = 0x4505#16 := by
    rw [hpc0, readValue2_code s0.mem e.base 36 (by omega) hcode0]; decide
  obtain ⟨m1, hs1, hb1, hv1⟩ :=
    step_cli_a0 e m0 s0 hb0 hv0 hBaseAlign hWinCode hText hImgRead hcode0 1#6 36 (Or.inr rfl)
      0x4505#16 hread24 (by decide) (dec_24 m0 hb0) hpc0
  let s1 := cpuStep s0 i24
  have hpc1 : s1.pc = e.base + BitVec.ofNat 64 38 := by
    change (cpuPut (cpuAdvance s0 2) 10#5 _).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, hpc0, pc_add_eq e.base 40 36 2 hWinCode.noWrap (by decide)]
  have hcode1 : ∀ i < 40, s1.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
    simpa [s1, cpuStep, i24] using hcode0
  have hmem1 : s1.mem = m := by simpa [s1, cpuStep, i24] using hmem0
  have hra1 : s1.reg 1#5 = e.cpu.reg 1#5 := by
    simpa [s1, cpuStep, i24] using (by rw [cpuPut_reg_other _ (by decide : (1#5 : Reg) ≠ 10#5), cpuAdvance_reg]; exact hra0)
  have hsp1 : s1.reg 2#5 = e.cpu.reg 2#5 := by
    simpa [s1, cpuStep, i24] using (by rw [cpuPut_reg_other _ (by decide : (2#5 : Reg) ≠ 10#5), cpuAdvance_reg]; exact hsp0)
  have ha0_1 : s1.reg 10#5 = 1#64 := by
    simpa [s1, cpuStep, i24] using cpuPut_reg_self (cpuAdvance s0 2) (by decide : (10#5 : Reg) ≠ 0#5) ((1#6 : BitVec 6).signExtend 64)
  have hpres1 : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have ⟨_, _, hne10, _⟩ := lp64dPreserved_ne_5_6_10_14 hr
    simpa [s1, cpuStep, i24] using (by rw [cpuPut_reg_other _ hne10, cpuAdvance_reg]; exact hpres0 r hr)
  have hRaEven1 : (s1.reg 1#5).toNat % 2 = 0 := by rw [hra1]; exact hAdm.raEven
  obtain ⟨mf, hs2, _, hv2⟩ :=
    step_ret e m1 s1 hb1 hv1 hBaseAlign hWinCode hText hImgRead hcode1 38 (Or.inr rfl) hpc1 hRaEven1
  let f := cpuStep s1 i22
  refine ⟨mf, f, [⟨s0.pc, s0.reg 2#5, dataAccessesAt s0 i24, none⟩,
      ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i22, none⟩],
    .step i24 rfl hs1 hv1 (.ret i22 rfl hs2 hv2), ?_, ?_, ?_, ?_, rfl⟩
  · have hfa0 : f.reg 10#5 = s1.reg 10#5 := rfl
    rw [hfa0, ha0_1]; rfl
  · exact hmem1
  · refine ⟨?_, ?_⟩
    · dsimp only [f]
      have h1 : (1#5 : Reg) = 1 := rfl
      rw [cpuStep_ret_eq, hra1, h1, mask1_eq_of_even _ hAdm.raEven]
    · intro r hr
      change s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)
      exact hpres1 r hr
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl
    · exact ⟨hsp0, rfl, rfl⟩
    · exact ⟨hsp1, rfl, rfl⟩

private theorem eval_cmp_prefix (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hText : e.textBytes = 40) (hBaseAlign : e.base.toNat % 4 = 0)
    (hWinCode : RAMWindow e.base 40) (hImgRead : ∀ p, image e p → e.canRead p 1 = true)
    (hCanReadWin : ∀ p, e.canRead p 1 = true → RAMWindow p 1)
    (hEnt : spec.entry m a)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (k : Nat) (hk_le : k + 8 ≤ 32) (hk_align : k % 8 = 0)
    (m0 : SailMachine) (s0 : CPU)
    (hb0 : ScalarBoard m0) (hv0 : StateAgrees e.canRead m0 s0)
    (hpc0 : s0.pc = e.base + BitVec.ofNat 64 2)
    (hcode0 : ∀ i < 40, s0.mem (e.base + BitVec.ofNat 64 i) = linkedByte i)
    (hmem0 : s0.mem = m)
    (ha0 : s0.reg 10#5 = addr a.a) (ha1 : s0.reg 11#5 = addr a.b)
    (ha4 : s0.reg 14#5 = BitVec.ofNat 64 k)
    (hra0 : s0.reg 1#5 = e.cpu.reg 1#5) (hsp0 : s0.reg 2#5 = e.cpu.reg 2#5)
    (hpres0 : ∀ r ∈ lp64dPreservedRegs, s0.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ m4 s4 ev0 ev1 ev2 ev3,
      (∀ mf sf evs, SailWalk e.canRead m4 s4 mf sf evs →
        SailWalk e.canRead m0 s0 mf sf (ev0 :: ev1 :: ev2 :: ev3 :: evs)) ∧
      ScalarBoard m4 ∧ StateAgrees e.canRead m4 s4 ∧
      s4.pc = e.base + BitVec.ofNat 64 18 ∧
      (∀ i < 40, s4.mem (e.base + BitVec.ofNat 64 i) = linkedByte i) ∧
      s4.mem = m ∧
      (s4.reg 5#5).toNat = u64At m (a.a + k) ∧
      (s4.reg 6#5).toNat = u64At m (a.b + k) ∧
      s4.reg 10#5 = addr a.a ∧ s4.reg 11#5 = addr a.b ∧
      s4.reg 14#5 = BitVec.ofNat 64 k ∧
      s4.reg 1#5 = e.cpu.reg 1#5 ∧ s4.reg 2#5 = e.cpu.reg 2#5 ∧
      (∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      ev0.sp = e.cpu.reg 2#5 ∧ ev1.sp = e.cpu.reg 2#5 ∧
      ev2.sp = e.cpu.reg 2#5 ∧ ev3.sp = e.cpu.reg 2#5 ∧
      ev0.target = none ∧ ev1.target = none ∧ ev2.target = none ∧ ev3.target = none ∧
      ev0.accesses = [] ∧ ev1.accesses = [⟨false, addr (a.a + k), 8⟩] ∧
      ev2.accesses = [] ∧ ev3.accesses = [⟨false, addr (a.b + k), 8⟩] := by
  rcases hEnt with ⟨ha_mod, ha_fit, hb_mod, hb_fit⟩
  obtain ⟨m1, hs1, hb1, hv1⟩ :=
    step_02 e m0 s0 hb0 hv0 hBaseAlign hWinCode hText hImgRead hpc0 hcode0
  let s1 := cpuStep s0 i02
  have hpc1 : s1.pc = e.base + BitVec.ofNat 64 6 := by
    change (cpuPut (cpuAdvance s0 4) 5#5 _).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, hpc0, pc_add_eq e.base 40 2 4 hWinCode.noWrap (by decide)]
  have hcode1 : ∀ i < 40, s1.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
    simpa [s1, cpuStep, i02] using hcode0
  have hmem1 : s1.mem = m := by simpa [s1, cpuStep, i02] using hmem0
  have ht0_1 : s1.reg 5#5 = addr (a.a + k) := by
    change (cpuPut (cpuAdvance s0 4) 5#5 (s0.reg 10#5 + s0.reg 14#5)).reg 5#5 = _
    rw [cpuPut_reg_self _ (by decide), ha0, ha4, addr_add_nat]
  have ha0_1 : s1.reg 10#5 = addr a.a := by
    change (cpuPut (cpuAdvance s0 4) 5#5 _).reg 10#5 = _
    rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, ha0]
  have ha1_1 : s1.reg 11#5 = addr a.b := by
    change (cpuPut (cpuAdvance s0 4) 5#5 _).reg 11#5 = _
    rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, ha1]
  have ha4_1 : s1.reg 14#5 = BitVec.ofNat 64 k := by
    change (cpuPut (cpuAdvance s0 4) 5#5 _).reg 14#5 = _
    rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, ha4]
  have hra1 : s1.reg 1#5 = e.cpu.reg 1#5 := by
    change (cpuPut (cpuAdvance s0 4) 5#5 _).reg 1#5 = _
    rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, hra0]
  have hsp1 : s1.reg 2#5 = e.cpu.reg 2#5 := by
    change (cpuPut (cpuAdvance s0 4) 5#5 _).reg 2#5 = _
    rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, hsp0]
  have hpres1 : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨hne5, _, _, _⟩ := lp64dPreserved_ne_5_6_10_14 hr
    change (cpuPut (cpuAdvance s0 4) 5#5 _).reg (BitVec.ofNat 5 r) = _
    rw [cpuPut_reg_other _ hne5, cpuAdvance_reg]; exact hpres0 r hr
  have ha_can : canReadSpan e.canRead (s1.reg 5#5) 8 = true := by
    rw [ht0_1]; apply canReadSpan_of; intro j hj
    exact hAdm.readPerm _ (Or.inl (addr_within_sub ha_fit hk_le hj))
  have ha_align : (s1.reg 5#5).toNat % 8 = 0 := by
    rw [ht0_1]; unfold Fits at ha_fit
    simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.a + k < 2 ^ 64)]
    omega
  have ha_win : RAMWindow (s1.reg 5#5) 8 := by
    rw [ht0_1]; apply ramWindow8_of
    · unfold Fits at ha_fit
      simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.a + k < 2 ^ 64)]
      omega
    · exact hCanReadWin
    · intro j hj; exact hAdm.readPerm _ (Or.inl (addr_within_sub ha_fit hk_le hj))
  obtain ⟨m2, hs2, hb2, hv2⟩ :=
    step_06 e m1 s1 hb1 hv1 hBaseAlign hWinCode hText hImgRead hpc1 hcode1 ha_can ha_align ha_win
  let s2 := cpuStep s1 i06
  have hpc2 : s2.pc = e.base + BitVec.ofNat 64 10 := by
    change (cpuPut (cpuAdvance s1 4) 5#5 _).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, hpc1, pc_add_eq e.base 40 6 4 hWinCode.noWrap (by decide)]
  have hcode2 : ∀ i < 40, s2.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
    simpa [s2, cpuStep, i06] using hcode1
  have hmem2 : s2.mem = m := by simpa [s2, cpuStep, i06] using hmem1
  have ht0_2_toNat : (s2.reg 5#5).toNat = u64At m (a.a + k) := by
    change ((cpuPut (cpuAdvance s1 4) 5#5 (read64Mem s1.mem (s1.reg 5#5))).reg 5#5).toNat = _
    rw [cpuPut_reg_self _ (by decide), ht0_1]
    exact read64Mem_toNat_eq_u64At s1.mem m (fun p => by rw [hmem1]) a.a k
  have ha0_2 : s2.reg 10#5 = addr a.a := by
    change (cpuPut (cpuAdvance s1 4) 5#5 _).reg 10#5 = _
    rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, ha0_1]
  have ha1_2 : s2.reg 11#5 = addr a.b := by
    change (cpuPut (cpuAdvance s1 4) 5#5 _).reg 11#5 = _
    rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, ha1_1]
  have ha4_2 : s2.reg 14#5 = BitVec.ofNat 64 k := by
    change (cpuPut (cpuAdvance s1 4) 5#5 _).reg 14#5 = _
    rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, ha4_1]
  have hra2 : s2.reg 1#5 = e.cpu.reg 1#5 := by
    change (cpuPut (cpuAdvance s1 4) 5#5 _).reg 1#5 = _
    rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, hra1]
  have hsp2 : s2.reg 2#5 = e.cpu.reg 2#5 := by
    change (cpuPut (cpuAdvance s1 4) 5#5 _).reg 2#5 = _
    rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, hsp1]
  have hpres2 : ∀ r ∈ lp64dPreservedRegs, s2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨hne5, _, _, _⟩ := lp64dPreserved_ne_5_6_10_14 hr
    change (cpuPut (cpuAdvance s1 4) 5#5 _).reg (BitVec.ofNat 5 r) = _
    rw [cpuPut_reg_other _ hne5, cpuAdvance_reg]; exact hpres1 r hr
  obtain ⟨m3, hs3, hb3, hv3⟩ :=
    step_0a e m2 s2 hb2 hv2 hBaseAlign hWinCode hText hImgRead hpc2 hcode2
  let s3 := cpuStep s2 i0a
  have hpc3 : s3.pc = e.base + BitVec.ofNat 64 14 := by
    change (cpuPut (cpuAdvance s2 4) 6#5 _).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, hpc2, pc_add_eq e.base 40 10 4 hWinCode.noWrap (by decide)]
  have hcode3 : ∀ i < 40, s3.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
    simpa [s3, cpuStep, i0a] using hcode2
  have hmem3 : s3.mem = m := by simpa [s3, cpuStep, i0a] using hmem2
  have ht0_3_toNat : (s3.reg 5#5).toNat = u64At m (a.a + k) := by
    change ((cpuPut (cpuAdvance s2 4) 6#5 _).reg 5#5).toNat = _
    rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, ht0_2_toNat]
  have ht1_3 : s3.reg 6#5 = addr (a.b + k) := by
    change (cpuPut (cpuAdvance s2 4) 6#5 (s2.reg 11#5 + s2.reg 14#5)).reg 6#5 = _
    rw [cpuPut_reg_self _ (by decide), ha1_2, ha4_2, addr_add_nat]
  have ha0_3 : s3.reg 10#5 = addr a.a := by
    change (cpuPut (cpuAdvance s2 4) 6#5 _).reg 10#5 = _
    rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, ha0_2]
  have ha1_3 : s3.reg 11#5 = addr a.b := by
    change (cpuPut (cpuAdvance s2 4) 6#5 _).reg 11#5 = _
    rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, ha1_2]
  have ha4_3 : s3.reg 14#5 = BitVec.ofNat 64 k := by
    change (cpuPut (cpuAdvance s2 4) 6#5 _).reg 14#5 = _
    rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, ha4_2]
  have hra3 : s3.reg 1#5 = e.cpu.reg 1#5 := by
    change (cpuPut (cpuAdvance s2 4) 6#5 _).reg 1#5 = _
    rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, hra2]
  have hsp3 : s3.reg 2#5 = e.cpu.reg 2#5 := by
    change (cpuPut (cpuAdvance s2 4) 6#5 _).reg 2#5 = _
    rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, hsp2]
  have hpres3 : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨_, hne6, _, _⟩ := lp64dPreserved_ne_5_6_10_14 hr
    change (cpuPut (cpuAdvance s2 4) 6#5 _).reg (BitVec.ofNat 5 r) = _
    rw [cpuPut_reg_other _ hne6, cpuAdvance_reg]; exact hpres2 r hr
  have hb_can : canReadSpan e.canRead (s3.reg 6#5) 8 = true := by
    rw [ht1_3]; apply canReadSpan_of; intro j hj
    exact hAdm.readPerm _ (Or.inr (addr_within_sub hb_fit hk_le hj))
  have hb_align : (s3.reg 6#5).toNat % 8 = 0 := by
    rw [ht1_3]; unfold Fits at hb_fit
    simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.b + k < 2 ^ 64)]
    omega
  have hb_win : RAMWindow (s3.reg 6#5) 8 := by
    rw [ht1_3]; apply ramWindow8_of
    · unfold Fits at hb_fit
      simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.b + k < 2 ^ 64)]
      omega
    · exact hCanReadWin
    · intro j hj; exact hAdm.readPerm _ (Or.inr (addr_within_sub hb_fit hk_le hj))
  obtain ⟨m4, hs4, hb4, hv4⟩ :=
    step_0e e m3 s3 hb3 hv3 hBaseAlign hWinCode hText hImgRead hpc3 hcode3 hb_can hb_align hb_win
  let s4 := cpuStep s3 i0e
  refine ⟨m4, s4,
    ⟨s0.pc, s0.reg 2#5, dataAccessesAt s0 i02, none⟩,
    ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i06, none⟩,
    ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i0a, none⟩,
    ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i0e, none⟩,
    fun mf sf evs hw =>
      .step i02 rfl hs1 hv1 (.step i06 rfl hs2 hv2 (.step i0a rfl hs3 hv3 (.step i0e rfl hs4 hv4 hw))),
    hb4, hv4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hsp0, hsp1, hsp2, hsp3, rfl, rfl, rfl, rfl,
    rfl, by simp [dataAccessesAt, i06, ht0_1], rfl, by simp [dataAccessesAt, i0e, ht1_3]⟩
  · change (cpuPut (cpuAdvance s3 4) 6#5 _).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, hpc3, pc_add_eq e.base 40 14 4 hWinCode.noWrap (by decide)]
  · simpa [s4, cpuStep, i0e] using hcode3
  · simpa [s4, cpuStep, i0e] using hmem3
  · change ((cpuPut (cpuAdvance s3 4) 6#5 _).reg 5#5).toNat = _
    rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, ht0_3_toNat]
  · change ((cpuPut (cpuAdvance s3 4) 6#5 (read64Mem s3.mem (s3.reg 6#5))).reg 6#5).toNat = _
    rw [cpuPut_reg_self _ (by decide), ht1_3]
    exact read64Mem_toNat_eq_u64At s3.mem m (fun p => by rw [hmem3]) a.b k
  · change (cpuPut (cpuAdvance s3 4) 6#5 _).reg 10#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, ha0_3]
  · change (cpuPut (cpuAdvance s3 4) 6#5 _).reg 11#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, ha1_3]
  · change (cpuPut (cpuAdvance s3 4) 6#5 _).reg 14#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, ha4_3]
  · change (cpuPut (cpuAdvance s3 4) 6#5 _).reg 1#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, hra3]
  · change (cpuPut (cpuAdvance s3 4) 6#5 _).reg 2#5 = _; rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, hsp3]
  · intro r hr; have ⟨_, hne6, _, _⟩ := lp64dPreserved_ne_5_6_10_14 hr
    change (cpuPut (cpuAdvance s3 4) 6#5 _).reg (BitVec.ofNat 5 r) = _
    rw [cpuPut_reg_other _ hne6, cpuAdvance_reg]; exact hpres3 r hr

private theorem cpuStep_i1c_reg (s : CPU) (r : Reg) : (cpuStep s i1c).reg r = s.reg r := rfl
private theorem cpuStep_i1c_mem (s : CPU) : (cpuStep s i1c).mem = s.mem := rfl

private theorem eval_branch_tail (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hText : e.textBytes = 40) (hBaseAlign : e.base.toNat % 4 = 0)
    (hWinCode : RAMWindow e.base 40) (hImgRead : ∀ p, image e p → e.canRead p 1 = true)
    (m4 : SailMachine) (s4 : CPU)
    (hb4 : ScalarBoard m4) (hv4 : StateAgrees e.canRead m4 s4)
    (hpc4 : s4.pc = e.base + BitVec.ofNat 64 18)
    (hcode4 : ∀ i < 40, s4.mem (e.base + BitVec.ofNat 64 i) = linkedByte i)
    (hmem4 : s4.mem = m)
    (ht0_4 : (s4.reg 5#5).toNat = u64At m (a.a + k))
    (ht1_4 : (s4.reg 6#5).toNat = u64At m (a.b + k))
    (ha0_4 : s4.reg 10#5 = addr a.a) (ha1_4 : s4.reg 11#5 = addr a.b)
    (ha4_4 : s4.reg 14#5 = BitVec.ofNat 64 k)
    (hra4 : s4.reg 1#5 = e.cpu.reg 1#5) (hsp4 : s4.reg 2#5 = e.cpu.reg 2#5)
    (hpres4 : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hk : k = 0 ∨ k = 8 ∨ k = 16 ∨ k = 24)
    (hlt : ¬u64At m (a.a + k) < u64At m (a.b + k))
    (hgt : ¬u64At m (a.b + k) < u64At m (a.a + k)) :
    ∃ m8 s8 ev4 ev5 ev6 ev7,
      (∀ mf sf evs, SailWalk e.canRead m8 s8 mf sf evs →
        SailWalk e.canRead m4 s4 mf sf (ev4 :: ev5 :: ev6 :: ev7 :: evs)) ∧
      ScalarBoard m8 ∧ StateAgrees e.canRead m8 s8 ∧
      s8.pc = (if k = 0 then e.base + BitVec.ofNat 64 32 else e.base + BitVec.ofNat 64 2) ∧
      (∀ i < 40, s8.mem (e.base + BitVec.ofNat 64 i) = linkedByte i) ∧
      s8.mem = m ∧
      s8.reg 10#5 = addr a.a ∧ s8.reg 11#5 = addr a.b ∧
      s8.reg 14#5 = BitVec.ofNat 64 k + 0xfffffffffffffff8#64 ∧
      s8.reg 1#5 = e.cpu.reg 1#5 ∧ s8.reg 2#5 = e.cpu.reg 2#5 ∧
      (∀ r ∈ lp64dPreservedRegs, s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      ev4.sp = e.cpu.reg 2#5 ∧ ev5.sp = e.cpu.reg 2#5 ∧
      ev6.sp = e.cpu.reg 2#5 ∧ ev7.sp = e.cpu.reg 2#5 ∧
      ev4.target = none ∧ ev5.target = none ∧ ev6.target = none ∧ ev7.target = none ∧
      ev4.accesses = [] ∧ ev5.accesses = [] ∧ ev6.accesses = [] ∧ ev7.accesses = [] := by
  obtain ⟨m5, hs5, hb5, hv5⟩ :=
    step_12 e m4 s4 hb4 hv4 hBaseAlign hWinCode hText hImgRead hpc4 hcode4
  let s5 := cpuStep s4 i12
  have hlt4 : ¬((s4.reg 5#5).toNat < (s4.reg 6#5).toNat) := by rw [ht0_4, ht1_4]; exact hlt
  have hpc5 : s5.pc = e.base + BitVec.ofNat 64 22 := by
    change (if (s4.reg 5#5).toNat < (s4.reg 6#5).toNat then _ else (cpuAdvance s4 4).pc) = _
    simp only [hlt4, ↓reduceIte]; rw [cpuAdvance_pc, hpc4, pc_add_eq e.base 40 18 4 hWinCode.noWrap (by decide)]
  have hcode5 : ∀ i < 40, s5.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
    simpa [s5, cpuStep, i12] using hcode4
  have hmem5 : s5.mem = m := by simpa [s5, cpuStep, i12] using hmem4
  have hreg5 : ∀ r, s5.reg r = s4.reg r := fun _ => rfl
  obtain ⟨m6, hs6, hb6, hv6⟩ :=
    step_16 e m5 s5 hb5 hv5 hBaseAlign hWinCode hText hImgRead hpc5 hcode5
  let s6 := cpuStep s5 i16
  have hgt5 : ¬((s5.reg 6#5).toNat < (s5.reg 5#5).toNat) := by
    rw [hreg5, hreg5, ht0_4, ht1_4]; exact hgt
  have hpc6 : s6.pc = e.base + BitVec.ofNat 64 26 := by
    change (if (s5.reg 6#5).toNat < (s5.reg 5#5).toNat then _ else (cpuAdvance s5 4).pc) = _
    simp only [hgt5, ↓reduceIte]; rw [cpuAdvance_pc, hpc5, pc_add_eq e.base 40 22 4 hWinCode.noWrap (by decide)]
  have hcode6 : ∀ i < 40, s6.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
    simpa [s6, cpuStep, i16] using hcode5
  have hmem6 : s6.mem = m := by simpa [s6, cpuStep, i16] using hmem5
  have hreg6 : ∀ r, s6.reg r = s4.reg r := fun r => hreg5 r
  obtain ⟨m7, hs7, hb7, hv7⟩ :=
    step_1a e m6 s6 hb6 hv6 hBaseAlign hWinCode hText hImgRead hpc6 hcode6
  let s7 := cpuStep s6 i1a
  have hpc7 : s7.pc = e.base + BitVec.ofNat 64 28 := by
    change (cpuPut (cpuAdvance s6 2) 14#5 _).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, hpc6, pc_add_eq e.base 40 26 2 hWinCode.noWrap (by decide)]
  have hcode7 : ∀ i < 40, s7.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
    simpa [s7, cpuStep, i1a] using hcode6
  have hmem7 : s7.mem = m := by simpa [s7, cpuStep, i1a] using hmem6
  have ha0_7 : s7.reg 10#5 = addr a.a := by
    change (cpuPut (cpuAdvance s6 2) 14#5 _).reg 10#5 = _
    rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, hreg6, ha0_4]
  have ha1_7 : s7.reg 11#5 = addr a.b := by
    change (cpuPut (cpuAdvance s6 2) 14#5 _).reg 11#5 = _
    rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, hreg6, ha1_4]
  have hm8_eq : (0x38#6 : BitVec 6).signExtend 64 = 0xfffffffffffffff8#64 := by decide
  have ha4_7 : s7.reg 14#5 = BitVec.ofNat 64 k + 0xfffffffffffffff8#64 := by
    change (cpuPut (cpuAdvance s6 2) 14#5 (s6.reg 14#5 + (0x38#6 : BitVec 6).signExtend 64)).reg 14#5 = _
    rw [cpuPut_reg_self _ (by decide), hreg6, ha4_4, hm8_eq]
  have hra7 : s7.reg 1#5 = e.cpu.reg 1#5 := by
    change (cpuPut (cpuAdvance s6 2) 14#5 _).reg 1#5 = _
    rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, hreg6, hra4]
  have hsp7 : s7.reg 2#5 = e.cpu.reg 2#5 := by
    change (cpuPut (cpuAdvance s6 2) 14#5 _).reg 2#5 = _
    rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, hreg6, hsp4]
  have hpres7 : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨_, _, _, hne14⟩ := lp64dPreserved_ne_5_6_10_14 hr
    change (cpuPut (cpuAdvance s6 2) 14#5 _).reg (BitVec.ofNat 5 r) = _
    rw [cpuPut_reg_other _ hne14, cpuAdvance_reg, hreg6]; exact hpres4 r hr
  let b : Bool := decide (k ≠ 0)
  have hz7 : zopz0zKzJ_s (s7.reg 14#5) 0#64 = b := by
    rw [ha4_7]
    rcases hk with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨m8, hs8, hb8, hv8⟩ :=
    step_1c e m7 s7 hb7 hv7 hBaseAlign hWinCode hText hImgRead hpc7 hcode7 b hz7
  let s8 := cpuStep s7 i1c
  have hpc8 : s8.pc = (if k = 0 then e.base + BitVec.ofNat 64 32 else e.base + BitVec.ofNat 64 2) := by
    dsimp only [s8, cpuStep, i1c]
    have hs7_0 : s7.reg 0#5 = 0#64 := rfl
    rw [hs7_0, hz7]
    by_cases hk0 : k = 0
    · have hbF : b = false := by simp [b, hk0]
      simp only [hbF, hk0, Bool.false_eq_true, ↓reduceIte, cpuAdvance_pc, hpc7]
      exact pc_add_eq e.base 40 28 4 hWinCode.noWrap (by decide)
    · have hbT : b = true := by simp [b, hk0]
      have hm26 : (0x1fe6#13 : BitVec 13).signExtend 64 = 0xffffffffffffffe6#64 := by decide
      have h2 : (28#64 + 0xffffffffffffffe6#64 : Addr) = 2#64 := by decide
      simp only [hbT, hk0, ↓reduceIte, hpc7, hm26, BitVec.add_assoc, h2]
  have hcode8 : ∀ i < 40, s8.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
    intro i hi; dsimp only [s8]; rw [cpuStep_i1c_mem]; exact hcode7 i hi
  have hmem8 : s8.mem = m := by dsimp only [s8]; rw [cpuStep_i1c_mem]; exact hmem7
  have hreg8 : ∀ r, s8.reg r = s7.reg r := fun r => cpuStep_i1c_reg s7 r
  refine ⟨m8, s8,
    ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i12, none⟩,
    ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i16, none⟩,
    ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i1a, none⟩,
    ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 i1c, none⟩,
    fun mf sf evs hw =>
      .step i12 rfl hs5 hv5 (.step i16 rfl hs6 hv6 (.step i1a rfl hs7 hv7 (.step i1c rfl hs8 hv8 hw))),
    hb8, hv8, hpc8,
    hcode8, hmem8,
    (hreg8 10#5).trans ha0_7, (hreg8 11#5).trans ha1_7, (hreg8 14#5).trans ha4_7,
    (hreg8 1#5).trans hra7, (hreg8 2#5).trans hsp7,
    fun r hr => (hreg8 (BitVec.ofNat 5 r)).trans (hpres7 r hr),
    hsp4, by dsimp only; exact hsp4, by dsimp only; exact hsp4, hsp7,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem eval_iter_lt (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hText : e.textBytes = 40) (hBaseAlign : e.base.toNat % 4 = 0)
    (hWinCode : RAMWindow e.base 40) (hImgRead : ∀ p, image e p → e.canRead p 1 = true)
    (hCanReadWin : ∀ p, e.canRead p 1 = true → RAMWindow p 1)
    (hEnt : spec.entry m a)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (n : Nat) (hn : n ≤ 3)
    (m0 : SailMachine) (s0 : CPU)
    (hb0 : ScalarBoard m0) (hv0 : StateAgrees e.canRead m0 s0)
    (hpc0 : s0.pc = e.base + BitVec.ofNat 64 2)
    (hcode0 : ∀ i < 40, s0.mem (e.base + BitVec.ofNat 64 i) = linkedByte i)
    (hmem0 : s0.mem = m)
    (ha0 : s0.reg 10#5 = addr a.a) (ha1 : s0.reg 11#5 = addr a.b)
    (ha4 : s0.reg 14#5 = BitVec.ofNat 64 (8 * n))
    (hra0 : s0.reg 1#5 = e.cpu.reg 1#5) (hsp0 : s0.reg 2#5 = e.cpu.reg 2#5)
    (hpres0 : ∀ r ∈ lp64dPreservedRegs, s0.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hlt : u64At m (a.a + 8 * n) < u64At m (a.b + 8 * n)) :
    ∃ mf f evs, SailWalk e.canRead m0 s0 mf f evs ∧
      (f.reg 10#5).toNat = (if limbsLoFrom n m a then 1 else 0) ∧
      f.mem = m ∧ Returned e ⟨mf, f⟩ ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
      (∀ ev ∈ evs, ev.target = none) ∧
      Contract.dataBytes e true evs = [] ∧
      Contract.dataBytes e false evs = (limbsReadsFrom n m a).filter (nonStackImageFilter e) ∧
      evs.length = limbsStepsFrom n m a := by
  obtain ⟨m4, s4, ev0, ev1, ev2, ev3, hpre, hb4, hv4, hpc4, hcode4, hmem4,
    ht0_4, ht1_4, _, _, _, hra4, hsp4, hpres4, hl0, hl1, hl2, hl3, ht0, ht1, ht2, ht3,
    ha_0, ha_1, ha_2, ha_3⟩ :=
    eval_cmp_prefix e m a hText hBaseAlign hWinCode hImgRead hCanReadWin hEnt hAdm
      (8 * n) (by omega) (by omega) m0 s0 hb0 hv0 hpc0 hcode0 hmem0 ha0 ha1 ha4 hra0 hsp0 hpres0
  obtain ⟨m5, hs5, hb5, hv5⟩ :=
    step_12 e m4 s4 hb4 hv4 hBaseAlign hWinCode hText hImgRead hpc4 hcode4
  let s5 := cpuStep s4 i12
  have hlt4 : (s4.reg 5#5).toNat < (s4.reg 6#5).toNat := by rw [ht0_4, ht1_4]; exact hlt
  have hpc5 : s5.pc = e.base + BitVec.ofNat 64 36 := by
    change (if (s4.reg 5#5).toNat < (s4.reg 6#5).toNat then s4.pc + (18#13 : BitVec 13).signExtend 64 else _) = _
    simp only [hlt4, ↓reduceIte]; rw [ hpc4, show (18#13 : BitVec 13).signExtend 64 = BitVec.ofNat 64 18 from rfl,
      pc_add_eq e.base 40 18 18 hWinCode.noWrap (by decide)]
  have hcode5 : ∀ i < 40, s5.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
    simpa [s5, cpuStep, i12] using hcode4
  have hmem5 : s5.mem = m := by simpa [s5, cpuStep, i12] using hmem4
  have hra5 : s5.reg 1#5 = e.cpu.reg 1#5 := hra4
  have hsp5 : s5.reg 2#5 = e.cpu.reg 2#5 := hsp4
  have hpres5 : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := hpres4
  obtain ⟨mf, f, evs, hwalk_tail, hfa0, hfmem, hret, hev_tail, hlen_tail⟩ :=
    eval_ret1 e m a hText hBaseAlign hWinCode hImgRead hAdm m5 s5 hb5 hv5 hpc5 hcode5 hmem5 hra5 hsp5 hpres5
  let ev4 : Event := ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i12, none⟩
  refine ⟨mf, f, ev0 :: ev1 :: ev2 :: ev3 :: ev4 :: evs,
    hpre _ _ _ (.step i12 rfl hs5 hv5 hwalk_tail), ?_, hfmem, hret, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfa0]
    cases n with
    | zero =>
      have hlt' : u64At m a.a < u64At m a.b := by simpa using hlt
      simp [limbsLoFrom, hlt']
    | succ m' => simp [limbsLoFrom, hlt]
  · intro ev hev; simp only [List.mem_cons] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | hev
    · exact hl0
    · exact hl1
    · exact hl2
    · exact hl3
    · exact hsp4
    · exact (hev_tail ev hev).1
  · intro ev hev; simp only [List.mem_cons] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | hev
    · exact ht0
    · exact ht1
    · exact ht2
    · exact ht3
    · rfl
    · exact (hev_tail ev hev).2.2
  · rw [dataBytes_eq_filter]
    have hacc_tail : evs.flatMap Event.accesses = [] := by
      rw [List.flatMap_eq_nil_iff]; intro ev hev; exact (hev_tail ev hev).2.1
    have ha4 : ev4.accesses = [] := rfl
    have hacc_all : (ev0 :: ev1 :: ev2 :: ev3 :: ev4 :: evs).flatMap Event.accesses =
        [⟨false, addr (a.a + 8 * n), 8⟩, ⟨false, addr (a.b + 8 * n), 8⟩] := by
      simp [List.flatMap_cons, ha_0, ha_1, ha_2, ha_3, ha4, hacc_tail]
    rw [hacc_all]; rfl
  · rw [dataBytes_eq_filter]
    have hacc_tail : evs.flatMap Event.accesses = [] := by
      rw [List.flatMap_eq_nil_iff]; intro ev hev; exact (hev_tail ev hev).2.1
    have ha4 : ev4.accesses = [] := rfl
    have hacc_all : (ev0 :: ev1 :: ev2 :: ev3 :: ev4 :: evs).flatMap Event.accesses =
        [⟨false, addr (a.a + 8 * n), 8⟩, ⟨false, addr (a.b + 8 * n), 8⟩] := by
      simp [List.flatMap_cons, ha_0, ha_1, ha_2, ha_3, ha4, hacc_tail]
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
        have hlt' : u64At m a.a < u64At m a.b := by simpa using hlt
        simp [limbsStepsFrom, hlt']
      | succ m' => simp [limbsStepsFrom, hlt]
    simp [hlen_tail, hst_eq]

private theorem eval_iter_gt (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hText : e.textBytes = 40) (hBaseAlign : e.base.toNat % 4 = 0)
    (hWinCode : RAMWindow e.base 40) (hImgRead : ∀ p, image e p → e.canRead p 1 = true)
    (hCanReadWin : ∀ p, e.canRead p 1 = true → RAMWindow p 1)
    (hEnt : spec.entry m a)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (n : Nat) (hn : n ≤ 3)
    (m0 : SailMachine) (s0 : CPU)
    (hb0 : ScalarBoard m0) (hv0 : StateAgrees e.canRead m0 s0)
    (hpc0 : s0.pc = e.base + BitVec.ofNat 64 2)
    (hcode0 : ∀ i < 40, s0.mem (e.base + BitVec.ofNat 64 i) = linkedByte i)
    (hmem0 : s0.mem = m)
    (ha0 : s0.reg 10#5 = addr a.a) (ha1 : s0.reg 11#5 = addr a.b)
    (ha4 : s0.reg 14#5 = BitVec.ofNat 64 (8 * n))
    (hra0 : s0.reg 1#5 = e.cpu.reg 1#5) (hsp0 : s0.reg 2#5 = e.cpu.reg 2#5)
    (hpres0 : ∀ r ∈ lp64dPreservedRegs, s0.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hlt : ¬u64At m (a.a + 8 * n) < u64At m (a.b + 8 * n))
    (hgt : u64At m (a.b + 8 * n) < u64At m (a.a + 8 * n)) :
    ∃ mf f evs, SailWalk e.canRead m0 s0 mf f evs ∧
      (f.reg 10#5).toNat = (if limbsLoFrom n m a then 1 else 0) ∧
      f.mem = m ∧ Returned e ⟨mf, f⟩ ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
      (∀ ev ∈ evs, ev.target = none) ∧
      Contract.dataBytes e true evs = [] ∧
      Contract.dataBytes e false evs = (limbsReadsFrom n m a).filter (nonStackImageFilter e) ∧
      evs.length = limbsStepsFrom n m a := by
  obtain ⟨m4, s4, ev0, ev1, ev2, ev3, hpre, hb4, hv4, hpc4, hcode4, hmem4,
    ht0_4, ht1_4, _, _, _, hra4, hsp4, hpres4, hl0, hl1, hl2, hl3, ht0, ht1, ht2, ht3,
    ha_0, ha_1, ha_2, ha_3⟩ :=
    eval_cmp_prefix e m a hText hBaseAlign hWinCode hImgRead hCanReadWin hEnt hAdm
      (8 * n) (by omega) (by omega) m0 s0 hb0 hv0 hpc0 hcode0 hmem0 ha0 ha1 ha4 hra0 hsp0 hpres0
  obtain ⟨m5, hs5, hb5, hv5⟩ :=
    step_12 e m4 s4 hb4 hv4 hBaseAlign hWinCode hText hImgRead hpc4 hcode4
  let s5 := cpuStep s4 i12
  have hlt4 : ¬((s4.reg 5#5).toNat < (s4.reg 6#5).toNat) := by rw [ht0_4, ht1_4]; exact hlt
  have hpc5 : s5.pc = e.base + BitVec.ofNat 64 22 := by
    change (if (s4.reg 5#5).toNat < (s4.reg 6#5).toNat then _ else (cpuAdvance s4 4).pc) = _
    simp only [hlt4, ↓reduceIte]; rw [cpuAdvance_pc, hpc4, pc_add_eq e.base 40 18 4 hWinCode.noWrap (by decide)]
  have hcode5 : ∀ i < 40, s5.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
    simpa [s5, cpuStep, i12] using hcode4
  have hmem5 : s5.mem = m := by simpa [s5, cpuStep, i12] using hmem4
  have hreg5 : ∀ r, s5.reg r = s4.reg r := fun _ => rfl
  obtain ⟨m6, hs6, hb6, hv6⟩ :=
    step_16 e m5 s5 hb5 hv5 hBaseAlign hWinCode hText hImgRead hpc5 hcode5
  let s6 := cpuStep s5 i16
  have hgt5 : (s5.reg 6#5).toNat < (s5.reg 5#5).toNat := by
    rw [hreg5, hreg5, ht0_4, ht1_4]; exact hgt
  have hpc6 : s6.pc = e.base + BitVec.ofNat 64 32 := by
    change (if (s5.reg 6#5).toNat < (s5.reg 5#5).toNat then s5.pc + (10#13 : BitVec 13).signExtend 64 else _) = _
    simp only [hgt5, ↓reduceIte]; rw [ hpc5, show (10#13 : BitVec 13).signExtend 64 = BitVec.ofNat 64 10 from rfl,
      pc_add_eq e.base 40 22 10 hWinCode.noWrap (by decide)]
  have hcode6 : ∀ i < 40, s6.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
    simpa [s6, cpuStep, i16] using hcode5
  have hmem6 : s6.mem = m := by simpa [s6, cpuStep, i16] using hmem5
  have hra6 : s6.reg 1#5 = e.cpu.reg 1#5 := hra4
  have hsp6 : s6.reg 2#5 = e.cpu.reg 2#5 := hsp4
  have hpres6 : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := hpres4
  obtain ⟨mf, f, evs, hwalk_tail, hfa0, hfmem, hret, hev_tail, hlen_tail⟩ :=
    eval_ret0 e m a hText hBaseAlign hWinCode hImgRead hAdm m6 s6 hb6 hv6 hpc6 hcode6 hmem6 hra6 hsp6 hpres6
  let ev4 : Event := ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i12, none⟩
  let ev5 : Event := ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i16, none⟩
  refine ⟨mf, f, ev0 :: ev1 :: ev2 :: ev3 :: ev4 :: ev5 :: evs,
    hpre _ _ _ (.step i12 rfl hs5 hv5 (.step i16 rfl hs6 hv6 hwalk_tail)),
    ?_, hfmem, hret, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfa0]
    have hne_bool : (u64At m (a.a + 8 * n) == u64At m (a.b + 8 * n)) = false := by simp; omega
    cases n with
    | zero =>
      have hlt' : ¬(u64At m a.a < u64At m a.b) := by simpa using hlt
      simp [limbsLoFrom, hlt']
    | succ m' => simp [limbsLoFrom, hlt, hne_bool]
  · intro ev hev; simp only [List.mem_cons] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | hev
    · exact hl0
    · exact hl1
    · exact hl2
    · exact hl3
    · exact hsp4
    · dsimp only [ev5]; rw [hreg5]; exact hsp4
    · exact (hev_tail ev hev).1
  · intro ev hev; simp only [List.mem_cons] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | hev
    · exact ht0
    · exact ht1
    · exact ht2
    · exact ht3
    · rfl
    · rfl
    · exact (hev_tail ev hev).2.2
  · rw [dataBytes_eq_filter]
    have hacc_tail : evs.flatMap Event.accesses = [] := by
      rw [List.flatMap_eq_nil_iff]; intro ev hev; exact (hev_tail ev hev).2.1
    have ha4 : ev4.accesses = [] := rfl
    have ha5 : ev5.accesses = [] := rfl
    have hacc_all : (ev0 :: ev1 :: ev2 :: ev3 :: ev4 :: ev5 :: evs).flatMap Event.accesses =
        [⟨false, addr (a.a + 8 * n), 8⟩, ⟨false, addr (a.b + 8 * n), 8⟩] := by
      simp [List.flatMap_cons, ha_0, ha_1, ha_2, ha_3, ha4, ha5, hacc_tail]
    rw [hacc_all]; rfl
  · rw [dataBytes_eq_filter]
    have hacc_tail : evs.flatMap Event.accesses = [] := by
      rw [List.flatMap_eq_nil_iff]; intro ev hev; exact (hev_tail ev hev).2.1
    have ha4 : ev4.accesses = [] := rfl
    have ha5 : ev5.accesses = [] := rfl
    have hacc_all : (ev0 :: ev1 :: ev2 :: ev3 :: ev4 :: ev5 :: evs).flatMap Event.accesses =
        [⟨false, addr (a.a + 8 * n), 8⟩, ⟨false, addr (a.b + 8 * n), 8⟩] := by
      simp [List.flatMap_cons, ha_0, ha_1, ha_2, ha_3, ha4, ha5, hacc_tail]
    have hread_eq : limbsReadsFrom n m a = acc8Addrs (a.a + 8 * n) ++ acc8Addrs (a.b + 8 * n) := by
      cases n with
      | zero => simp [limbsReadsFrom]
      | succ m' =>
        have hne : u64At m (a.a + 8 * (m' + 1)) ≠ u64At m (a.b + 8 * (m' + 1)) := by omega
        simp [limbsReadsFrom, hne]
    rw [hacc_all, filter_rd_pair, hread_eq]
    simp only [acc8Addrs, List.filter_append]
  · have hst_eq : limbsStepsFrom n m a = 8 := by
      cases n with
      | zero =>
        have hlt' : ¬(u64At m a.a < u64At m a.b) := by simpa using hlt
        have hgt' : u64At m a.b < u64At m a.a := by simpa using hgt
        simp [limbsStepsFrom, hlt', hgt']
      | succ m' => simp [limbsStepsFrom, hlt, hgt]
    simp [hlen_tail, hst_eq]

private theorem eval_iter_eq_zero (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hText : e.textBytes = 40) (hBaseAlign : e.base.toNat % 4 = 0)
    (hWinCode : RAMWindow e.base 40) (hImgRead : ∀ p, image e p → e.canRead p 1 = true)
    (hCanReadWin : ∀ p, e.canRead p 1 = true → RAMWindow p 1)
    (hEnt : spec.entry m a)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (m0 : SailMachine) (s0 : CPU)
    (hb0 : ScalarBoard m0) (hv0 : StateAgrees e.canRead m0 s0)
    (hpc0 : s0.pc = e.base + BitVec.ofNat 64 2)
    (hcode0 : ∀ i < 40, s0.mem (e.base + BitVec.ofNat 64 i) = linkedByte i)
    (hmem0 : s0.mem = m)
    (ha0 : s0.reg 10#5 = addr a.a) (ha1 : s0.reg 11#5 = addr a.b)
    (ha4 : s0.reg 14#5 = BitVec.ofNat 64 (8 * 0))
    (hra0 : s0.reg 1#5 = e.cpu.reg 1#5) (hsp0 : s0.reg 2#5 = e.cpu.reg 2#5)
    (hpres0 : ∀ r ∈ lp64dPreservedRegs, s0.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hlt : ¬u64At m (a.a + 8 * 0) < u64At m (a.b + 8 * 0))
    (hgt : ¬u64At m (a.b + 8 * 0) < u64At m (a.a + 8 * 0)) :
    ∃ mf f evs, SailWalk e.canRead m0 s0 mf f evs ∧
      (f.reg 10#5).toNat = (if limbsLoFrom 0 m a then 1 else 0) ∧
      f.mem = m ∧ Returned e ⟨mf, f⟩ ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
      (∀ ev ∈ evs, ev.target = none) ∧
      Contract.dataBytes e true evs = [] ∧
      Contract.dataBytes e false evs = (limbsReadsFrom 0 m a).filter (nonStackImageFilter e) ∧
      evs.length = limbsStepsFrom 0 m a := by
  obtain ⟨m4, s4, ev0, ev1, ev2, ev3, hpre, hb4, hv4, hpc4, hcode4, hmem4,
    ht0_4, ht1_4, ha0_4, ha1_4, ha4_4, hra4, hsp4, hpres4,
    hl0, hl1, hl2, hl3, ht0, ht1, ht2, ht3, ha_0, ha_1, ha_2, ha_3⟩ :=
    eval_cmp_prefix e m a hText hBaseAlign hWinCode hImgRead hCanReadWin hEnt hAdm
      0 (by omega) (by omega) m0 s0 hb0 hv0 hpc0 hcode0 hmem0 ha0 ha1 ha4 hra0 hsp0 hpres0
  obtain ⟨m8, s8, ev4, ev5, ev6, ev7, hmid, hb8, hv8, hpc8, hcode8, hmem8,
    _, _, _, hra8, hsp8, hpres8, hl4, hl5, hl6, hl7, ht4, ht5, ht6, ht7,
    ha_4, ha_5, ha_6, ha_7⟩ :=
    eval_branch_tail e m a hText hBaseAlign hWinCode hImgRead m4 s4 hb4 hv4 hpc4 hcode4 hmem4
      ht0_4 ht1_4 ha0_4 ha1_4 ha4_4 hra4 hsp4 hpres4 (Or.inl rfl) (by simpa using hlt) (by simpa using hgt)
  have hpc8' : s8.pc = e.base + BitVec.ofNat 64 32 := by simpa using hpc8
  obtain ⟨mf, f, evs, hwalk_tail, hfa0, hfmem, hret, hev_tail, hlen_tail⟩ :=
    eval_ret0 e m a hText hBaseAlign hWinCode hImgRead hAdm m8 s8 hb8 hv8 hpc8' hcode8 hmem8 hra8 hsp8 hpres8
  refine ⟨mf, f, ev0 :: ev1 :: ev2 :: ev3 :: ev4 :: ev5 :: ev6 :: ev7 :: evs,
    hpre _ _ _ (hmid _ _ _ hwalk_tail), ?_, hfmem, hret, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfa0]
    have hlt' : ¬(u64At m a.a < u64At m a.b) := by simpa using hlt
    simp [limbsLoFrom, hlt']
  · intro ev hev; simp only [List.mem_cons] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hev
    · exact hl0
    · exact hl1
    · exact hl2
    · exact hl3
    · exact hl4
    · exact hl5
    · exact hl6
    · exact hl7
    · exact (hev_tail ev hev).1
  · intro ev hev; simp only [List.mem_cons] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hev
    · exact ht0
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
    have hacc_all : (ev0 :: ev1 :: ev2 :: ev3 :: ev4 :: ev5 :: ev6 :: ev7 :: evs).flatMap Event.accesses =
        [⟨false, addr (a.a + 8 * 0), 8⟩, ⟨false, addr (a.b + 8 * 0), 8⟩] := by
      simp [List.flatMap_cons, ha_0, ha_1, ha_2, ha_3, ha_4, ha_5, ha_6, ha_7, hacc_tail]
    rw [hacc_all]; rfl
  · rw [dataBytes_eq_filter]
    have hacc_tail : evs.flatMap Event.accesses = [] := by
      rw [List.flatMap_eq_nil_iff]; intro ev hev; exact (hev_tail ev hev).2.1
    have hacc_all : (ev0 :: ev1 :: ev2 :: ev3 :: ev4 :: ev5 :: ev6 :: ev7 :: evs).flatMap Event.accesses =
        [⟨false, addr (a.a + 8 * 0), 8⟩, ⟨false, addr (a.b + 8 * 0), 8⟩] := by
      simp [List.flatMap_cons, ha_0, ha_1, ha_2, ha_3, ha_4, ha_5, ha_6, ha_7, hacc_tail]
    rw [hacc_all, filter_rd_pair]
    simp only [limbsReadsFrom, Nat.mul_zero, Nat.add_zero, acc8Addrs, List.filter_append]
  · have hlt' : ¬(u64At m a.a < u64At m a.b) := by simpa using hlt
    have hgt' : ¬(u64At m a.b < u64At m a.a) := by simpa using hgt
    simp [hlen_tail, limbsStepsFrom, hlt', hgt']

private theorem eval_iter_eq_succ (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hText : e.textBytes = 40) (hBaseAlign : e.base.toNat % 4 = 0)
    (hWinCode : RAMWindow e.base 40) (hImgRead : ∀ p, image e p → e.canRead p 1 = true)
    (hCanReadWin : ∀ p, e.canRead p 1 = true → RAMWindow p 1)
    (hEnt : spec.entry m a)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (m' : Nat) (hm' : m' + 1 ≤ 3)
    (m0 : SailMachine) (s0 : CPU)
    (hb0 : ScalarBoard m0) (hv0 : StateAgrees e.canRead m0 s0)
    (hpc0 : s0.pc = e.base + BitVec.ofNat 64 2)
    (hcode0 : ∀ i < 40, s0.mem (e.base + BitVec.ofNat 64 i) = linkedByte i)
    (hmem0 : s0.mem = m)
    (ha0 : s0.reg 10#5 = addr a.a) (ha1 : s0.reg 11#5 = addr a.b)
    (ha4 : s0.reg 14#5 = BitVec.ofNat 64 (8 * (m' + 1)))
    (hra0 : s0.reg 1#5 = e.cpu.reg 1#5) (hsp0 : s0.reg 2#5 = e.cpu.reg 2#5)
    (hpres0 : ∀ r ∈ lp64dPreservedRegs, s0.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hlt : ¬u64At m (a.a + 8 * (m' + 1)) < u64At m (a.b + 8 * (m' + 1)))
    (hgt : ¬u64At m (a.b + 8 * (m' + 1)) < u64At m (a.a + 8 * (m' + 1)))
    (hrec : ∀ (m's : SailMachine) (s' : CPU),
      ScalarBoard m's → StateAgrees e.canRead m's s' →
      s'.pc = e.base + BitVec.ofNat 64 2 →
      (∀ i < 40, s'.mem (e.base + BitVec.ofNat 64 i) = linkedByte i) →
      s'.mem = m → s'.reg 10#5 = addr a.a → s'.reg 11#5 = addr a.b →
      s'.reg 14#5 = BitVec.ofNat 64 (8 * m') →
      s'.reg 1#5 = e.cpu.reg 1#5 → s'.reg 2#5 = e.cpu.reg 2#5 →
      (∀ r ∈ lp64dPreservedRegs, s'.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
      ∃ mf f evs, SailWalk e.canRead m's s' mf f evs ∧
        (f.reg 10#5).toNat = (if limbsLoFrom m' m a then 1 else 0) ∧
        f.mem = m ∧ Returned e ⟨mf, f⟩ ∧
        (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
        (∀ ev ∈ evs, ev.target = none) ∧
        Contract.dataBytes e true evs = [] ∧
        Contract.dataBytes e false evs = (limbsReadsFrom m' m a).filter (nonStackImageFilter e) ∧
        evs.length = limbsStepsFrom m' m a) :
    ∃ mf f evs, SailWalk e.canRead m0 s0 mf f evs ∧
      (f.reg 10#5).toNat = (if limbsLoFrom (m' + 1) m a then 1 else 0) ∧
      f.mem = m ∧ Returned e ⟨mf, f⟩ ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
      (∀ ev ∈ evs, ev.target = none) ∧
      Contract.dataBytes e true evs = [] ∧
      Contract.dataBytes e false evs = (limbsReadsFrom (m' + 1) m a).filter (nonStackImageFilter e) ∧
      evs.length = limbsStepsFrom (m' + 1) m a := by
  obtain ⟨m4, s4, ev0, ev1, ev2, ev3, hpre, hb4, hv4, hpc4, hcode4, hmem4,
    ht0_4, ht1_4, ha0_4, ha1_4, ha4_4, hra4, hsp4, hpres4,
    hl0, hl1, hl2, hl3, ht0, ht1, ht2, ht3, ha_0, ha_1, ha_2, ha_3⟩ :=
    eval_cmp_prefix e m a hText hBaseAlign hWinCode hImgRead hCanReadWin hEnt hAdm
      (8 * (m' + 1)) (by omega) (by omega) m0 s0 hb0 hv0 hpc0 hcode0 hmem0 ha0 ha1 ha4 hra0 hsp0 hpres0
  have hk_disj : 8 * (m' + 1) = 0 ∨ 8 * (m' + 1) = 8 ∨ 8 * (m' + 1) = 16 ∨ 8 * (m' + 1) = 24 := by
    omega
  obtain ⟨m8, s8, ev4, ev5, ev6, ev7, hmid, hb8, hv8, hpc8, hcode8, hmem8,
    ha0_8, ha1_8, ha4_8, hra8, hsp8, hpres8, hl4, hl5, hl6, hl7, ht4, ht5, ht6, ht7,
    ha_4, ha_5, ha_6, ha_7⟩ :=
    eval_branch_tail e m a hText hBaseAlign hWinCode hImgRead m4 s4 hb4 hv4 hpc4 hcode4 hmem4
      ht0_4 ht1_4 ha0_4 ha1_4 ha4_4 hra4 hsp4 hpres4 hk_disj hlt hgt
  have heq_limb : u64At m (a.a + 8 * (m' + 1)) = u64At m (a.b + 8 * (m' + 1)) := by omega
  have hne0 : 8 * (m' + 1) ≠ 0 := by omega
  have hpc8' : s8.pc = e.base + BitVec.ofNat 64 2 := by simpa [hne0] using hpc8
  have ha4_8' : s8.reg 14#5 = BitVec.ofNat 64 (8 * m') := by
    rw [ha4_8]
    rcases (by omega : m' = 0 ∨ m' = 1 ∨ m' = 2) with rfl | rfl | rfl <;> decide
  obtain ⟨mf, f, evs, hwalk_tail, hfa0, hfmem, hret, hsp_tail, hcall_tail, hwr_tail, hrd_tail, hlen_tail⟩ :=
    hrec m8 s8 hb8 hv8 hpc8' hcode8 hmem8 ha0_8 ha1_8 ha4_8' hra8 hsp8 hpres8
  refine ⟨mf, f, ev0 :: ev1 :: ev2 :: ev3 :: ev4 :: ev5 :: ev6 :: ev7 :: evs,
    hpre _ _ _ (hmid _ _ _ hwalk_tail), ?_, hfmem, hret, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfa0]; simp [limbsLoFrom, heq_limb]
  · intro ev hev; simp only [List.mem_cons] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hev
    · exact hl0
    · exact hl1
    · exact hl2
    · exact hl3
    · exact hl4
    · exact hl5
    · exact hl6
    · exact hl7
    · exact hsp_tail ev hev
  · intro ev hev; simp only [List.mem_cons] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hev
    · exact ht0
    · exact ht1
    · exact ht2
    · exact ht3
    · exact ht4
    · exact ht5
    · exact ht6
    · exact ht7
    · exact hcall_tail ev hev
  · rw [dataBytes_eq_filter] at hwr_tail ⊢
    have hwr_pre : (ev0 :: ev1 :: ev2 :: ev3 :: ev4 :: ev5 :: ev6 :: ev7 :: evs).flatMap Event.accesses =
        [⟨false, addr (a.a + 8 * (m' + 1)), 8⟩, ⟨false, addr (a.b + 8 * (m' + 1)), 8⟩] ++ evs.flatMap Event.accesses := by
      simp [List.flatMap_cons, ha_0, ha_1, ha_2, ha_3, ha_4, ha_5, ha_6, ha_7]
    rw [hwr_pre, List.filter_append]
    change List.filter (nonStackImageFilter e)
        ([] ++ (List.filter (fun a => a.write == true) (evs.flatMap Event.accesses)).flatMap DataAccess.addresses) = []
    rw [List.nil_append]
    exact hwr_tail
  · rw [dataBytes_eq_filter] at hrd_tail ⊢
    have hrd_pre : (ev0 :: ev1 :: ev2 :: ev3 :: ev4 :: ev5 :: ev6 :: ev7 :: evs).flatMap Event.accesses =
        [⟨false, addr (a.a + 8 * (m' + 1)), 8⟩, ⟨false, addr (a.b + 8 * (m' + 1)), 8⟩] ++ evs.flatMap Event.accesses := by
      simp [List.flatMap_cons, ha_0, ha_1, ha_2, ha_3, ha_4, ha_5, ha_6, ha_7]
    rw [hrd_pre, List.filter_append, List.flatMap_append, List.filter_append, hrd_tail, filter_rd_pair]
    simp only [limbsReadsFrom, heq_limb, ↓reduceIte, List.filter_append, acc8Addrs]
  · simp [hlen_tail, limbsStepsFrom, heq_limb]; omega

private theorem eval_iter (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hText : e.textBytes = 40) (hBaseAlign : e.base.toNat % 4 = 0)
    (hWinCode : RAMWindow e.base 40) (hImgRead : ∀ p, image e p → e.canRead p 1 = true)
    (hCanReadWin : ∀ p, e.canRead p 1 = true → RAMWindow p 1)
    (hEnt : spec.entry m a)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∀ (n : Nat) (_hn : n ≤ 3) (m0 : SailMachine) (s0 : CPU),
      ScalarBoard m0 → StateAgrees e.canRead m0 s0 →
      s0.pc = e.base + BitVec.ofNat 64 2 →
      (∀ i < 40, s0.mem (e.base + BitVec.ofNat 64 i) = linkedByte i) →
      s0.mem = m → s0.reg 10#5 = addr a.a → s0.reg 11#5 = addr a.b →
      s0.reg 14#5 = BitVec.ofNat 64 (8 * n) →
      s0.reg 1#5 = e.cpu.reg 1#5 → s0.reg 2#5 = e.cpu.reg 2#5 →
      (∀ r ∈ lp64dPreservedRegs, s0.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
      ∃ mf f evs, SailWalk e.canRead m0 s0 mf f evs ∧
        (f.reg 10#5).toNat = (if limbsLoFrom n m a then 1 else 0) ∧
        f.mem = m ∧ Returned e ⟨mf, f⟩ ∧
        (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) ∧
        (∀ ev ∈ evs, ev.target = none) ∧
        Contract.dataBytes e true evs = [] ∧
        Contract.dataBytes e false evs = (limbsReadsFrom n m a).filter (nonStackImageFilter e) ∧
        evs.length = limbsStepsFrom n m a
  | 0, hn, m0, s0, hb0, hv0, hpc0, hcode0, hmem0, ha0, ha1, ha4, hra0, hsp0, hpres0 => by
    by_cases hlt : u64At m (a.a + 8 * 0) < u64At m (a.b + 8 * 0)
    · exact eval_iter_lt e m a hText hBaseAlign hWinCode hImgRead hCanReadWin hEnt hAdm
        0 hn m0 s0 hb0 hv0 hpc0 hcode0 hmem0 ha0 ha1 ha4 hra0 hsp0 hpres0 hlt
    · by_cases hgt : u64At m (a.b + 8 * 0) < u64At m (a.a + 8 * 0)
      · exact eval_iter_gt e m a hText hBaseAlign hWinCode hImgRead hCanReadWin hEnt hAdm
          0 hn m0 s0 hb0 hv0 hpc0 hcode0 hmem0 ha0 ha1 ha4 hra0 hsp0 hpres0 hlt hgt
      · exact eval_iter_eq_zero e m a hText hBaseAlign hWinCode hImgRead hCanReadWin hEnt hAdm
          m0 s0 hb0 hv0 hpc0 hcode0 hmem0 ha0 ha1 ha4 hra0 hsp0 hpres0 hlt hgt
  | m' + 1, hn, m0, s0, hb0, hv0, hpc0, hcode0, hmem0, ha0, ha1, ha4, hra0, hsp0, hpres0 => by
    by_cases hlt : u64At m (a.a + 8 * (m' + 1)) < u64At m (a.b + 8 * (m' + 1))
    · exact eval_iter_lt e m a hText hBaseAlign hWinCode hImgRead hCanReadWin hEnt hAdm
        (m' + 1) hn m0 s0 hb0 hv0 hpc0 hcode0 hmem0 ha0 ha1 ha4 hra0 hsp0 hpres0 hlt
    · by_cases hgt : u64At m (a.b + 8 * (m' + 1)) < u64At m (a.a + 8 * (m' + 1))
      · exact eval_iter_gt e m a hText hBaseAlign hWinCode hImgRead hCanReadWin hEnt hAdm
          (m' + 1) hn m0 s0 hb0 hv0 hpc0 hcode0 hmem0 ha0 ha1 ha4 hra0 hsp0 hpres0 hlt hgt
      · exact eval_iter_eq_succ e m a hText hBaseAlign hWinCode hImgRead hCanReadWin hEnt hAdm
          m' hn m0 s0 hb0 hv0 hpc0 hcode0 hmem0 ha0 ha1 ha4 hra0 hsp0 hpres0 hlt hgt
          (fun ms' s' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
            eval_iter e m a hText hBaseAlign hWinCode hImgRead hCanReadWin hEnt hAdm
              m' (by omega) ms' s' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11)

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hFix : fixEnv e)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ mf f evs, e.execRun e.sail e.cpu mf f evs ∧
      (f.reg 10#5).toNat = (if u256Lo m a then 1 else 0) ∧
      f.mem = m ∧ Returned e ⟨mf, f⟩ ∧
      (Contract.project e f evs).calls = [] ∧
      (Contract.project e f evs).stack = 0 ∧
      (Contract.project e f evs).writes = [] ∧
      (Contract.project e f evs).reads = (limbsReadsFrom 3 m a).filter (nonStackImageFilter e) ∧
      (Contract.project e f evs).effects = [] ∧
      (Contract.project e f evs).steps = 1 + limbsStepsFrom 3 m a ∧
      1 + limbsStepsFrom 3 m a ≤ stepBound m a ∧
      (∀ p ∈ (Contract.project e f evs).reads, spec.readable m a p) := by
  rcases hFix with ⟨_, _, hText, hEntOff, _, hBoardProp, hViewProp, hPlacedProp, hImgReadProp, hCanReadWin, hExecRun⟩
  have hBoard0 : ScalarBoard e.sail := hBoardProp ▸ hAdm.board
  have hView0 : StateAgrees e.canRead e.sail e.cpu := hViewProp ▸ hAdm.view
  obtain ⟨hWinCode, hBaseAlign, hCode0⟩ := hPlacedProp ▸ hAdm.placed
  have hImgRead : ∀ p, image e p → e.canRead p 1 = true := hImgReadProp ▸ hAdm.imageRead
  have hPc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by rw [hAdm.pc, hEntOff]
  have hMem0 : e.cpu.mem = m := funext hAdm.memory
  have hA0 : e.cpu.reg 10#5 = addr a.a := by
    simpa [argsList] using hAdm.argRegs 0 (by simp [argsList])
  have hA1 : e.cpu.reg 11#5 = addr a.b := by
    simpa [argsList] using hAdm.argRegs 1 (by simp [argsList])
  obtain ⟨m1, hs0, hb1, hv1⟩ :=
    step_00 e e.sail e.cpu hBoard0 hView0 hBaseAlign hWinCode hText hImgRead hPc0 hCode0
  let s1 := cpuStep e.cpu i00
  have hpc1 : s1.pc = e.base + BitVec.ofNat 64 2 := by
    change (cpuPut (cpuAdvance e.cpu 2) 14#5 _).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, hPc0, pc_add_eq e.base 40 0 2 hWinCode.noWrap (by decide)]
  have hcode1 : ∀ i < 40, s1.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
    simpa [s1, cpuStep, i00] using hCode0
  have hmem1 : s1.mem = m := by simpa [s1, cpuStep, i00] using hMem0
  have ha0_1 : s1.reg 10#5 = addr a.a := by
    change (cpuPut (cpuAdvance e.cpu 2) 14#5 _).reg 10#5 = _
    rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, hA0]
  have ha1_1 : s1.reg 11#5 = addr a.b := by
    change (cpuPut (cpuAdvance e.cpu 2) 14#5 _).reg 11#5 = _
    rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg, hA1]
  have ha4_1 : s1.reg 14#5 = BitVec.ofNat 64 (8 * 3) := by
    change (cpuPut (cpuAdvance e.cpu 2) 14#5 ((24#6 : BitVec 6).signExtend 64)).reg 14#5 = _
    rw [cpuPut_reg_self _ (by decide)]; decide
  have hra1 : s1.reg 1#5 = e.cpu.reg 1#5 := by
    change (cpuPut (cpuAdvance e.cpu 2) 14#5 _).reg 1#5 = _
    rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg]
  have hsp1 : s1.reg 2#5 = e.cpu.reg 2#5 := by
    change (cpuPut (cpuAdvance e.cpu 2) 14#5 _).reg 2#5 = _
    rw [cpuPut_reg_other _ (by decide), cpuAdvance_reg]
  have hpres1 : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; have ⟨_, _, _, hne14⟩ := lp64dPreserved_ne_5_6_10_14 hr
    change (cpuPut (cpuAdvance e.cpu 2) 14#5 _).reg (BitVec.ofNat 5 r) = _
    rw [cpuPut_reg_other _ hne14, cpuAdvance_reg]
  obtain ⟨mf, f, evs, hwalk, hfa0, hfmem, hret, hsp_tail, hcall_tail, hwr_tail, hrd_tail, hlen_tail⟩ :=
    eval_iter e m a hText hBaseAlign hWinCode hImgRead hCanReadWin hEnt hAdm
      3 (by decide) m1 s1 hb1 hv1 hpc1 hcode1 hmem1 ha0_1 ha1_1 ha4_1 hra1 hsp1 hpres1
  let ev0 : Event := ⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu i00, none⟩
  have hWalkFull : e.execRun e.sail e.cpu mf f (ev0 :: evs) := by
    rw [hExecRun]; exact .step i00 rfl hs0 hv1 hwalk
  have hrd_eq : (Contract.project e f (ev0 :: evs)).reads =
      (limbsReadsFrom 3 m a).filter (nonStackImageFilter e) := by
    have hacc0 : ev0.accesses = [] := rfl
    simpa [Contract.project, dataBytes_eq_filter, List.flatMap_cons, hacc0] using hrd_tail
  have hwr_eq : (Contract.project e f (ev0 :: evs)).writes = [] := by
    have hacc0 : ev0.accesses = [] := rfl
    simpa [Contract.project, dataBytes_eq_filter, List.flatMap_cons, hacc0] using hwr_tail
  refine ⟨mf, f, ev0 :: evs, hWalkFull, ?_, hfmem, hret, ?_, ?_, hwr_eq, hrd_eq, rfl, ?_, ?_, ?_⟩
  · rw [hfa0, limbsLoFrom_3_eq]
  · change Contract.calls e (ev0 :: evs) = []
    rw [Contract.calls, List.filterMap_eq_nil_iff]
    intro ev hev; simp only [List.mem_cons] at hev
    rcases hev with rfl | hev
    · rfl
    · simp [hcall_tail ev hev]
  · apply stackUse_eq_zero_of_sp
    intro ev hev; simp only [List.mem_cons] at hev
    rcases hev with rfl | hev
    · rfl
    · exact hsp_tail ev hev
  · simp [Contract.project, hlen_tail, Nat.add_comm]
  · have hle := limbsStepsFrom_le 3 m a
    simp [stepBound] at *; omega
  · intro p hp
    rw [hrd_eq, List.mem_filter] at hp
    exact limbsReadsFrom_readable 3 (by decide) m a hEnt p hp.1

/-! ## Top-Level Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hEnt ⟨hFix, hAdm⟩
  obtain ⟨mf, f, evs, hExec, hStat, hMem, hRet, hCl, hStk, hWr, _, hEff, hStp, hBnd, hRd⟩ :=
    eval_fn e m a hEnt hFix hAdm
  refine ⟨⟨⟨mf, f⟩, Contract.project e f evs, ⟨evs, hExec, rfl⟩⟩, ?_⟩
  rintro ⟨mf', f'⟩ run ⟨evs', hExec', rfl⟩
  rcases hFix with ⟨_, _, _, _, _, _, _, _, _, _, hExecRun⟩
  rw [hExecRun] at hExec hExec'
  obtain ⟨rfl, rfl, rfl⟩ := SailWalk.unique hExec hExec'
  refine ⟨?_, hRet⟩
  exact
    { result := ⟨fun p => by change f.mem p = m p; rw [hMem], hStat⟩
      writes := fun p hp => by rw [hWr] at hp; cases hp
      reads := fun p hp => Or.inl (hRd p hp)
      unchanged := fun p _ _ _ => by change f.mem p = m p; rw [hMem]
      rollback := fun _ p hst => False.elim hst
      noFailedEffects := fun _ => hEff
      calls := fun c hc => by rw [hCl] at hc; cases hc
      stack := by rw [hStk]; exact Nat.zero_le _
      steps := by rw [hStp]; exact hBnd
      effects := hEff }

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hEnt1 hEnt2
    ⟨hFix1, hAdm1⟩ ⟨hFix2, hAdm2⟩ hPub hMem hex1 hex2
  obtain ⟨mf1, f1', evs1, hEx1, _, _, _, hCl1, _, hWr1, hRd1, hEff1, hStp1, _, _⟩ :=
    eval_fn e₁ m₁ a hEnt1 hFix1 hAdm1
  obtain ⟨mf2, f2', evs2, hEx2, _, _, _, hCl2, _, hWr2, hRd2, hEff2, hStp2, _, _⟩ :=
    eval_fn e₂ m₂ a hEnt2 hFix2 hAdm2
  rcases hex1 with ⟨evs1', hEx1', rfl⟩
  rcases hex2 with ⟨evs2', hEx2', rfl⟩
  have hER1 : e₁.execRun = SailWalk e₁.canRead := by
    rcases hFix1 with ⟨_, _, _, _, _, _, _, _, _, _, h⟩; exact h
  have hER2 : e₂.execRun = SailWalk e₂.canRead := by
    rcases hFix2 with ⟨_, _, _, _, _, _, _, _, _, _, h⟩; exact h
  rw [hER1] at hEx1 hEx1'
  rw [hER2] at hEx2 hEx2'
  obtain ⟨rfl, rfl, rfl⟩ := SailWalk.unique hEx1 hEx1'
  obtain ⟨rfl, rfl, rfl⟩ := SailWalk.unique hEx2 hEx2'
  have hfilt : nonStackImageFilter e₁ = nonStackImageFilter e₂ :=
    nonStackImageFilter_eq e₁ e₂ hPub.1 hPub.2.1 hPub.2.2.2.1 hPub.2.2.2.2.2.2.1
  have hc := limbsFrom_congr 3 (by decide) hEnt1 (fun p hp => hMem p hp id)
  refine ⟨?_, ?_, hCl1.trans hCl2.symm, hEff1.trans hEff2.symm, ?_⟩
  · rw [hRd1, hRd2, hfilt, hc.1]
  · rw [hWr1, hWr2]
  · rw [hStp1, hStp2, hc.2]

namespace Witness

private def wBase : Addr := 0x80001000#64
private def wSp   : Addr := 0x80008000#64
private def wArgs : Args := ⟨0x80010000, 0x80020000⟩

private def wCanRead : Addr → Nat → Bool
  | p, 1 =>
      (0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001028) ||
      (0x80010000 ≤ p.toNat ∧ p.toNat < 0x80010020) ||
      (0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020020)
  | _, _ => false

private def wCanWrite : Addr → Nat → Bool
  | _, _ => false

private def wRefMem : Lantern.Reference.Memory := fun p =>
  if _h : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001028 then
    linkedByte (p.toNat - 0x80001000)
  else 0#8

private def insertCode (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => m
  | n + 1 => (insertCode m base n).insert (base + n) (linkedByte n)

private def insertZeros (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => m
  | n + 1 => (insertZeros m base n).insert (base + n) 0#8

private def wInitMem : Std.ExtHashMap Nat (BitVec 8) :=
  insertZeros (insertZeros (insertCode {} 0x80001000 40) 0x80010000 32) 0x80020000 32

private theorem insertCode_get (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    ∀ n k, (insertCode m base n)[k]? =
      if base ≤ k ∧ k < base + n then some (linkedByte (k - base)) else m[k]?
  | 0, k => by
    simp only [insertCode]; split; · omega
    · rfl
  | n + 1, k => by
    simp only [insertCode, Std.ExtHashMap.getElem?_insert, insertCode_get m base n k]
    by_cases hk : base + n = k
    · have h1 : base ≤ k ∧ k < base + (n + 1) := by omega
      have h2 : k - base = n := by omega
      simp [hk, h1, h2]
    · have hiff : (base ≤ k ∧ k < base + (n + 1)) ↔ (base ≤ k ∧ k < base + n) := by omega
      simp [hk, hiff]

private theorem insertZeros_get (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    ∀ n k, (insertZeros m base n)[k]? =
      if base ≤ k ∧ k < base + n then some 0#8 else m[k]?
  | 0, k => by
    simp only [insertZeros]; split; · omega
    · rfl
  | n + 1, k => by
    simp only [insertZeros, Std.ExtHashMap.getElem?_insert, insertZeros_get m base n k]
    by_cases hk : base + n = k
    · have h1 : base ≤ k ∧ k < base + (n + 1) := by omega
      simp [hk, h1]
    · have hiff : (base ≤ k ∧ k < base + (n + 1)) ↔ (base ≤ k ∧ k < base + n) := by omega
      simp [hk, hiff]

private theorem wInitMem_get (p : Addr) (hp : wCanRead p 1 = true) :
    wInitMem.get? p.toNat = some (wRefMem p) := by
  change wInitMem[p.toNat]? = some (wRefMem p)
  simp only [wInitMem, insertZeros_get, insertCode_get]
  simp only [wCanRead, Bool.or_eq_true, decide_eq_true_eq] at hp
  rcases hp with (hCode | hA) | hB
  · have hRef : wRefMem p = linkedByte (p.toNat - 0x80001000) := by
      simp [wRefMem, hCode]
    rw [hRef]
    have h1 : ¬(0x80010000 ≤ p.toNat ∧ p.toNat < 0x80010000 + 32) := by omega
    have h2 : ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + 32) := by omega
    simp [hCode, h1, h2]
  · have hRef : wRefMem p = 0#8 := by
      have hn : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001028) := by omega
      simp [wRefMem, hn]
    rw [hRef]
    have h2 : ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + 32) := by omega
    simp [hA, h2]
  · have hRef : wRefMem p = 0#8 := by
      have hn : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001028) := by omega
      simp [wRefMem, hn]
    rw [hRef]
    simp [hB]

private def wRegFn (r : Reg) : Addr :=
  if r = 10#5 then addr wArgs.a
  else if r = 11#5 then addr wArgs.b
  else if r = 1#5 then 0x80004000#64
  else if r = 2#5 then wSp
  else 0#64

private def wCPU : CPU :=
  { pc := wBase
    regs := fun r => if r = 0#5 then 0#64 else wRegFn r
    mem := wRefMem }

private def wSail : SailMachine := scalarStateInit wCPU.pc wCPU.reg wInitMem

private def wEnv : Env :=
  { sail := wSail
    cpu := wCPU
    base := wBase
    textBytes := 40
    entryOffset := 0
    bound := 0
    canRead := wCanRead
    canWrite := wCanWrite
    calleeName := fun _ => ""
    board := ScalarBoard wSail
    view := StateAgrees wCanRead wSail wCPU
    placed := RAMWindow wBase 40 ∧ wBase.toNat % 4 = 0 ∧
      ∀ i < 40, wCPU.mem (wBase + BitVec.ofNat 64 i) = linkedByte i
    imageRead := ∀ p, Within wBase.toNat 40 p → wCanRead p 1 = true
    execRun := SailWalk wCanRead }

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hBoardW : ScalarBoard wSail := scalarStateInit_board wCPU.pc wCPU.reg wInitMem
  have hRegsW : RegistersAgree wSail wCPU := scalarStateInit_regsAgree wCPU wInitMem
  have hRamW : RAMAgrees wCanRead wRefMem wSail := by
    intro p hp; have hMemEq : wSail.mem = wInitMem := rfl; rw [hMemEq]; exact wInitMem_get p hp
  have hViewW : StateAgrees wCanRead wSail wCPU := ⟨hRegsW, hRamW⟩
  have hPlacedW : RAMWindow wBase 40 ∧ wBase.toNat % 4 = 0 ∧
      ∀ i < 40, wCPU.mem (wBase + BitVec.ofNat 64 i) = linkedByte i := by
    refine ⟨⟨by decide, by decide⟩, by decide, fun i hi => ?_⟩
    have hBaseN : (wBase + BitVec.ofNat 64 i).toNat = 0x80001000 + i := by
      have hb : wBase.toNat = 0x80001000 := by decide
      rw [BitVec.toNat_add, hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    dsimp only [wCPU, wRefMem]
    have hRange : 0x80001000 ≤ 0x80001000 + i ∧ 0x80001000 + i < 0x80001028 := by omega
    simp only [hBaseN, hRange, and_self, ↓reduceDIte, Nat.add_sub_cancel_left]
  have hImgReadW : ∀ p, image wEnv p → wCanRead p 1 = true := by
    intro p hp
    unfold image Within at hp
    have hwb : wBase.toNat = 0x80001000 := by decide
    simp only [wEnv] at hp; rw [hwb] at hp
    simp only [wCanRead, Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inl (Or.inl ⟨hp.1, by omega⟩)
  have hv0 : ⟨none, .mainnet, some .bellatrix, 0⟩ ∈ variants := by decide
  have hHasImW : HasImage wEnv ⟨none, .mainnet, some .bellatrix, 0⟩ :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp [wEnv, image], fun p hp => by
      simp only [wEnv, wCanRead, Bool.or_eq_true, decide_eq_true_eq] at hp
      rcases hp with (h | h) | h <;> exact ⟨by omega, by omega⟩, rfl⟩
  have hFixW : fixEnv wEnv := ⟨⟨none, .mainnet, some .bellatrix, 0⟩, hv0, hHasImW⟩
  refine ⟨wEnv, wRefMem, wArgs, ?_, ⟨hFixW, ?_⟩⟩
  · exact ⟨by decide, by unfold Fits; simp [wArgs], by decide, by unfold Fits; simp [wArgs]⟩
  · refine ⟨hBoardW, hViewW, hPlacedW, hImgReadW, fun _ => rfl, rfl, by decide, ?_, ?_,
      by simp [wEnv, wCPU, CPU.reg, wRegFn, wSp], rfl,
      ⟨by have hsb : spec.stackBound .riscv64 wRefMem wArgs = 0 := rfl; simp [hsb, wEnv, wCPU, CPU.reg, wRegFn, wSp], by simp [wEnv, wCPU, CPU.reg, wRegFn, wSp]⟩,
      by simp [wEnv, wCPU, CPU.reg, wRegFn], ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      simp only [argsList, List.length_cons, List.length_nil] at hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        simp [wEnv, wCPU, CPU.reg, wRegFn, argsList, wArgs]
    · intro x hx
      simp only [argsList, wArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> decide
    · intro p hp
      exfalso; simp only [stack, wEnv, wCPU, CPU.reg, wRegFn, wSp] at hp; omega
    · intro p hp _; simp only [spec] at hp
    · intro p hp
      exfalso; simp only [stack, wEnv, wCPU, CPU.reg, wRegFn, wSp] at hp; omega
    · intro p hp
      simp only [wEnv, wCanRead, Bool.or_eq_true, decide_eq_true_eq]
      change readable wRefMem wArgs p at hp
      unfold readable Within at hp
      simp only [wArgs] at hp
      rcases hp with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · intro p hp; simp only [spec] at hp

end Witness

end Lantern.Proofs.RISCV64.lantern_u256_lo

namespace Lantern.RISCV64.lantern_u256_lo

abbrev machine : Lantern.Contract.Machine Lantern.Reference.U256Lo.Args :=
  Lantern.Proofs.RISCV64.lantern_u256_lo.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.U256Lo.Args → Nat :=
  Lantern.Proofs.RISCV64.lantern_u256_lo.stepBound

theorem equal :
    Lantern.Reference.U256Lo.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_u256_lo.equal

theorem publicTrace :
    Lantern.Reference.U256Lo.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_u256_lo.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.U256Lo.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_u256_lo.Witness.nonVacuity

end Lantern.RISCV64.lantern_u256_lo
end
