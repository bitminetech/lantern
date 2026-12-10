import LanternReference.ComputeForkVersion
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_compute_fork_versionImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers

/-!
Formal verification of `lantern_compute_fork_version` on RISC-V (`RV64GC`, LP64D)
against `Lantern.Reference.ComputeForkVersion.spec`, covering all 8 forks (`phase0..gloas`)
and both presets (`mainnet`, `minimal`) over the pinned `LeanRV64D` Sail model (`stepScalar`).
-/
noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_compute_fork_version

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_compute_fork_version
open Lantern.Reference
open Lantern.Reference.ComputeForkVersion
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev spec := Lantern.Reference.ComputeForkVersion.spec
abbrev argsList := Lantern.Reference.ComputeForkVersion.argsList

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 50

/-! ### Fork Images & Linked Bytes -/

def forkShift (fk : Lantern.Models.Fork) : Nat :=
  if fk.number ≤ 1 then 0 else 2

def forkTextBytes (fk : Lantern.Models.Fork) : Nat :=
  34 + forkShift fk

def forkBytes : Lantern.Models.Fork → ByteArray
  | .phase0 => bytes0
  | .altair => bytes1
  | .bellatrix => bytes2
  | .capella => bytes3
  | .deneb => bytes4
  | .electra => bytes5
  | .fulu => bytes6
  | .gloas => bytes7

/-- Linked byte at offset `i` for fork `fk`, resolving the 3 local relocations:
    - `+(0x4 + s)` `R_RISCV_RVC_JUMP` -> `.local+(0x16 + s)`: `0xc301` → `0xcb09` (`c.beqz a4, +18`)
    - `+(0xc + s)` `R_RISCV_BRANCH` -> `.local+(0x14 + s)`: `0x00f6f063` → `0x00f6f463` (`bgeu a3, a5, +8`)
    - `+(0x12 + s)` `R_RISCV_RVC_BRANCH` -> `.local+(0x4 + s)`: `0xa001` → `0xbfcd` (`c.j -14`) -/
def linkedByte (fk : Lantern.Models.Fork) (i : Nat) : BitVec 8 :=
  let bs := forkBytes fk
  let s := forkShift fk
  let raw : UInt8 := if h : i < bs.size then bs[i] else 0
  let patched : UInt8 :=
    if i = 4 + s then 0x09
    else if i = 5 + s then 0xcb
    else if i = 13 + s then 0xf4
    else if i = 18 + s then 0xcd
    else if i = 19 + s then 0xbf
    else raw
  BitVec.ofNat 8 patched.toNat

private def halfAt (fk : Lantern.Models.Fork) (off : Nat) : BitVec 16 :=
  (linkedByte fk (off + 1)).append (linkedByte fk off)

private def wordAt (fk : Lantern.Models.Fork) (off : Nat) : BitVec 32 :=
  (((linkedByte fk (off + 3)).append (linkedByte fk (off + 2))).append
    (linkedByte fk (off + 1))).append (linkedByte fk off)

private theorem lh_00 (fk : Lantern.Models.Fork) : halfAt fk 0 = 0x6114#16 := by
  cases fk <;> decide
private theorem lh_02_phase0 : halfAt .phase0 2 = 0x4701#16 := by decide
private theorem lh_02_altair : halfAt .altair 2 = 0x4741#16 := by decide
private theorem lw_02_ge2 (fk : Lantern.Models.Fork) (h : 2 ≤ fk.number) :
    wordAt fk 2 = BitVec.ofNat 32 (0x00000713 + 0x01000000 * fk.number) := by
  cases fk <;> first | exact absurd h (by decide) | decide
private theorem nrvc_02_ge2 (fk : Lantern.Models.Fork) (h : 2 ≤ fk.number) :
    isRVC (halfAt fk 2) = false := by
  cases fk <;> first | exact absurd h (by decide) | decide
private theorem lh_beqz (fk : Lantern.Models.Fork) : halfAt fk (4 + forkShift fk) = 0xcb09#16 := by
  cases fk <;> decide
private theorem lw_add_loop (fk : Lantern.Models.Fork) : wordAt fk (6 + forkShift fk) = 0x00e587b3#32 := by
  cases fk <;> decide
private theorem nrvc_add_loop (fk : Lantern.Models.Fork) : isRVC (halfAt fk (6 + forkShift fk)) = false := by
  cases fk <;> decide
private theorem lh_ld (fk : Lantern.Models.Fork) : halfAt fk (10 + forkShift fk) = 0x639c#16 := by
  cases fk <;> decide
private theorem lw_bgeu (fk : Lantern.Models.Fork) : wordAt fk (12 + forkShift fk) = 0x00f6f463#32 := by
  cases fk <;> decide
private theorem nrvc_bgeu (fk : Lantern.Models.Fork) : isRVC (halfAt fk (12 + forkShift fk)) = false := by
  cases fk <;> decide
private theorem lh_sub16 (fk : Lantern.Models.Fork) : halfAt fk (16 + forkShift fk) = 0x1741#16 := by
  cases fk <;> decide
private theorem lh_jump (fk : Lantern.Models.Fork) : halfAt fk (18 + forkShift fk) = 0xbfcd#16 := by
  cases fk <;> decide
private theorem lh_sub8 (fk : Lantern.Models.Fork) : halfAt fk (20 + forkShift fk) = 0x1761#16 := by
  cases fk <;> decide
private theorem lw_add_epi (fk : Lantern.Models.Fork) : wordAt fk (22 + forkShift fk) = 0x00e587b3#32 := by
  cases fk <;> decide
private theorem nrvc_add_epi (fk : Lantern.Models.Fork) : isRVC (halfAt fk (22 + forkShift fk)) = false := by
  cases fk <;> decide
private theorem lh_lw (fk : Lantern.Models.Fork) : halfAt fk (26 + forkShift fk) = 0x439c#16 := by
  cases fk <;> decide
private theorem lh_sw (fk : Lantern.Models.Fork) : halfAt fk (28 + forkShift fk) = 0xc21c#16 := by
  cases fk <;> decide
private theorem lh_ret0 (fk : Lantern.Models.Fork) : halfAt fk (30 + forkShift fk) = 0x4501#16 := by
  cases fk <;> decide
private theorem lh_ret (fk : Lantern.Models.Fork) : halfAt fk (32 + forkShift fk) = 0x8082#16 := by
  cases fk <;> decide

/-! ### Decoded Instructions & Decode Theorems -/

private abbrev i00    : instruction := .Make_instruction_C (.C_LD (0#5, .Cregidx 2#3, .Cregidx 5#3))
private def i02 (fk : Lantern.Models.Fork) : instruction :=
  if fk.number = 0 then .Make_instruction_C (.C_LI (0#6, .Regidx 14#5))
  else if fk.number = 1 then .Make_instruction_C (.C_LI (16#6, .Regidx 14#5))
  else .Make_instruction_I (.ITYPE (BitVec.ofNat 12 (16 * fk.number), .Regidx 0#5, .Regidx 14#5, .ADDI))
private abbrev iBeqz  : instruction := .Make_instruction_C (.C_BEQZ (9#8, .Cregidx 6#3))
private abbrev iAdd   : instruction := .Make_instruction_R (.RTYPE (.Regidx 14#5, .Regidx 11#5, .Regidx 15#5, .ADD))
private abbrev iLd    : instruction := .Make_instruction_C (.C_LD (0#5, .Cregidx 7#3, .Cregidx 7#3))
private abbrev iBgeu  : instruction := .Make_instruction_B (.BTYPE (8#13, .Regidx 15#5, .Regidx 13#5, .BGEU))
private abbrev iSub16 : instruction := .Make_instruction_C (.C_ADDI (0x30#6, .Regidx 14#5))
private abbrev iJump  : instruction := .Make_instruction_C (.C_J 0x7f9#11)
private abbrev iSub8  : instruction := .Make_instruction_C (.C_ADDI (0x38#6, .Regidx 14#5))
private abbrev iLw    : instruction := .Make_instruction_C (.C_LW (0#5, .Cregidx 7#3, .Cregidx 7#3))
private abbrev iSw    : instruction := .Make_instruction_C (.C_SW (0#5, .Cregidx 4#3, .Cregidx 7#3))
private abbrev iRet0  : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev iRet   : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

private theorem dec_00 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x6114#16).run m = .ok i00 m := by
  unfold ext_decode_compressed encdec_compressed_backwards i00
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_02_phase0 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4701#16).run m = .ok (i02 .phase0) m := by
  unfold ext_decode_compressed encdec_compressed_backwards i02
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_02_altair (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4741#16).run m = .ok (i02 .altair) m := by
  unfold ext_decode_compressed encdec_compressed_backwards i02
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_02_ge2 (fk : Lantern.Models.Fork) (hge : 2 ≤ fk.number)
    (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode (BitVec.ofNat 32 (0x00000713 + 0x01000000 * fk.number))).run m =
      .ok (i02 fk) m := by
  cases fk
  · exact absurd hge (by decide)
  · exact absurd hge (by decide)
  all_goals
    unfold ext_decode encdec_backwards i02
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
      run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
    rfl

private theorem dec_beqz (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xcb09#16).run m = .ok iBeqz m := by
  unfold ext_decode_compressed encdec_compressed_backwards iBeqz
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_add (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00e587b3#32).run m = .ok iAdd m := by
  unfold ext_decode encdec_backwards iAdd
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_ld (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x639c#16).run m = .ok iLd m := by
  unfold ext_decode_compressed encdec_compressed_backwards iLd
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bgeu (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00f6f463#32).run m = .ok iBgeu m := by
  unfold ext_decode encdec_backwards iBgeu
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_sub16 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x1741#16).run m = .ok iSub16 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iSub16
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_jump (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xbfcd#16).run m = .ok iJump m := by
  unfold ext_decode_compressed encdec_compressed_backwards iJump
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_sub8 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x1761#16).run m = .ok iSub8 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iSub8
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_lw (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x439c#16).run m = .ok iLw m := by
  unfold ext_decode_compressed encdec_compressed_backwards iLw
  simp (config := {decide := true}) [encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_sw (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0xc21c#16).run m = .ok iSw m := by
  unfold ext_decode_compressed encdec_compressed_backwards iSw
  simp (config := {decide := true}) [encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_ret0 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x4501#16).run m = .ok iRet0 m := by
  unfold ext_decode_compressed encdec_compressed_backwards iRet0
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare]

private theorem dec_ret (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed 0x8082#16).run m = .ok iRet m := by
  unfold ext_decode_compressed encdec_compressed_backwards iRet
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, zero_extend,
    Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_zca_ok m b.bare]

/-! ### 4-Byte Data Memory Helpers (`c.lw` / `c.sw`) -/

private theorem addr_toNat_of_lt {n : Nat} (hn : n < 2 ^ 64) : (addr n).toNat = n := by
  simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

def store32Mem (m : Lantern.Reference.Memory) (a : Addr) (v : BitVec 32) :
    Lantern.Reference.Memory := fun p =>
  if p = a + 3#64 then v.extractLsb' 24 8
  else if p = a + 2#64 then v.extractLsb' 16 8
  else if p = a + 1#64 then v.extractLsb' 8 8
  else if p = a then v.extractLsb' 0 8
  else m p

private theorem write32Mem_eq_byteList (m : Lantern.Reference.Memory) (a : Addr) (v : BitVec 32) :
    ∀ p, writeByteList m (storeBytes (n := 4) a v) p = store32Mem m a v p := by
  intro p
  have ha (i : Nat) : BitVec.ofNat 64 (a.toNat + i) = a + BitVec.ofNat 64 i := by
    simp [BitVec.ofNat_add]
  simp [writeByteList, storeBytes, List.ofFn_succ, writeMem1, ha, store32Mem]

private theorem write32Mem_agrees {canRead : Addr → Nat → Bool} (m : Lantern.Reference.Memory)
    (s : SailMachine) (a : Addr) (v : BitVec 32) (agree : RAMAgrees canRead m s)
    (within : a.toNat + 4 ≤ 2 ^ 64) :
    RAMAgrees canRead (store32Mem m a v) (putByteList s (storeBytes (n := 4) a v)) := by
  intro p hp
  rw [← write32Mem_eq_byteList m a v p]
  exact storeBytes_agrees m s a 4 v agree within p hp

private theorem addr_within_sub4 {base off j len : Nat} (hFits : base + len ≤ 2 ^ 64)
    (hOff : off + 4 ≤ len) (hj : j < 4) :
    Within base len (addr (base + off) + BitVec.ofNat 64 j) := by
  have hEq : addr (base + off) + BitVec.ofNat 64 j = addr (base + off + j) := by
    apply BitVec.eq_of_toNat_eq
    simp [addr, BitVec.toNat_add, Nat.mod_add_mod, Nat.add_assoc]
  rw [hEq]
  simp only [Within, addr, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem store32Mem_outside (m : Lantern.Reference.Memory) (base : Nat) (v : BitVec 32)
    (hfit : Fits base 4) (p : Address) (hnot : ¬Within base 4 p) :
    store32Mem m (addr base) v p = m p := by
  have heq : ∀ j < 4, p ≠ addr base + BitVec.ofNat 64 j := fun j hj heqp => by
    apply hnot
    rw [heqp]
    simpa only [Nat.add_zero] using addr_within_sub4 hfit (off := 0) (by omega) hj
  have h0 := heq 0 (by omega); have h1 := heq 1 (by omega)
  have h2 := heq 2 (by omega); have h3 := heq 3 (by omega)
  simp only [BitVec.add_zero] at h0
  simp [store32Mem, h0, h1, h2, h3]

private theorem store32Mem_byte (m : Lantern.Reference.Memory) (base : Nat) (v : BitVec 32)
    (hfit : Fits base 4) (j : Nat) (hj : j < 4) :
    store32Mem m (addr base) v (addr (base + j)) = v.extractLsb' (8 * j) 8 := by
  have hnat : ∀ k < 4, (addr base + BitVec.ofNat 64 k).toNat = base + k := fun k hk => by
    rw [addr_add_nat base k (by unfold Fits at hfit; omega)]
    exact addr_toNat_of_lt (by unfold Fits at hfit; omega)
  have hne : ∀ k < 4, k ≠ j → addr (base + j) ≠ addr base + BitVec.ofNat 64 k := by
    intro k hk hkj heq
    have h1 := congrArg BitVec.toNat heq
    rw [hnat k hk, addr_toNat_of_lt (by unfold Fits at hfit; omega)] at h1
    omega
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · have h3 := hne 3 (by omega) (by omega)
    have h2 := hne 2 (by omega) (by omega)
    have h1 := hne 1 (by omega) (by omega)
    have ha0 : addr (base + 0) = addr base := by simp
    rw [ha0] at h3 h2 h1 ⊢
    simp only [store32Mem, h3, h2, h1, ↓reduceIte]
  · have h3 := hne 3 (by omega) (by omega)
    have h2 := hne 2 (by omega) (by omega)
    have ha1 : addr (base + 1) = addr base + 1#64 := (addr_add_nat base 1 (by unfold Fits at hfit; omega)).symm
    rw [ha1] at h3 h2 ⊢
    simp only [store32Mem, h3, h2, ↓reduceIte]
  · have h3 := hne 3 (by omega) (by omega)
    have ha2 : addr (base + 2) = addr base + 2#64 := (addr_add_nat base 2 (by unfold Fits at hfit; omega)).symm
    rw [ha2] at h3 ⊢
    simp only [store32Mem, h3, ↓reduceIte]
  · have ha3 : addr (base + 3) = addr base + 3#64 := (addr_add_nat base 3 (by unfold Fits at hfit; omega)).symm
    rw [ha3]
    simp only [store32Mem, ↓reduceIte]

private theorem extractLsb_read32Mem (m : Lantern.Reference.Memory) (src : Nat) (hfit : Fits src 4)
    (j : Nat) (hj : j < 4) :
    (read32Mem m (addr src)).extractLsb' (8 * j) 8 = m (addr (src + j)) := by
  have hAddr : ∀ k < 4, addr src + BitVec.ofNat 64 k = addr (src + k) := fun k hk =>
    addr_add_nat src k (by unfold Fits at hfit; omega)
  simp only [read32Mem]
  rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, hAddr 1 (by omega),
    show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, hAddr 2 (by omega),
    show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, hAddr 3 (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [BitVec.append_eq, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · simp [hb]
  · simp [hb, show ¬(8 + b < 8) by omega]
  · simp [hb, show ¬(16 + b < 8) by omega, show ¬(16 + b - 8 < 8) by omega,
      show 16 + b - 8 - 8 = b by omega]
  · simp [hb, show ¬(24 + b < 8) by omega, show ¬(24 + b - 8 < 8) by omega,
      show ¬(24 + b - 8 - 8 < 8) by omega, show 24 + b - 8 - 8 - 8 = b by omega]

private theorem pageMask_toNat4 (a : Addr) :
    (a &&& 0xfffffffffffff000#64).toNat = a.toNat / 4096 * 4096 := by
  rw [BitVec.toNat_and]
  change a.toNat &&& 0xfffffffffffff000 = _
  have hi := Nat.and_div_two_pow (a := a.toNat) (b := 0xfffffffffffff000) (n := 12)
  have lo := Nat.and_mod_two_pow (a := a.toNat) (b := 0xfffffffffffff000) (n := 12)
  have bound : a.toNat / 4096 < 2 ^ 52 := by have h := a.isLt; omega
  change (a.toNat &&& 0xfffffffffffff000) / 4096 = a.toNat / 4096 &&& (2 ^ 52 - 1) at hi
  rw [Nat.and_two_pow_sub_one_of_lt_two_pow bound] at hi
  change (a.toNat &&& 0xfffffffffffff000) % 4096 = a.toNat % 4096 &&& 0 at lo
  rw [Nat.and_zero] at lo
  omega

private theorem scalarDataRAM4_of_aligned (s : SailMachine) (a : Addr)
    (mask : s.regs.get? Register.mseccfg = some 0) (alignment : a.toNat % 4 = 0) :
    ScalarDataRAM s a 4 := by
  refine ⟨mask, ?_, ?_⟩
  · simp only [is_aligned_vaddr, Sail.BitVec.toNatInt]
    have ht : (Int.ofNat a.toNat).tmod (↑(4 : Nat) : Int) = Int.ofNat (a.toNat % 4) :=
      Int.ofNat_tmod a.toNat 4
    rw [ht, alignment]; rfl
  · have unshift : a + BitVec.ofNat 64 4 - 1 = a + BitVec.ofNat 64 3 := by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
    have bound := a.isLt
    have page : a &&& 0xfffffffffffff000#64 = (a + BitVec.ofNat 64 4 - 1) &&& 0xfffffffffffff000#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [unshift, pageMask_toNat4, pageMask_toNat4, BitVec.toNat_add, BitVec.toNat_ofNat]
      have lower : (a.toNat % 4096) % 4 = 0 := by
        rw [Nat.mod_mod_of_dvd _ (by decide)]; exact alignment
      omega
    have sameWidth : Sail.BitVec.addInt a ↑(4 : Nat) = a + BitVec.ofNat 64 4 := by simp [Sail.BitVec.addInt]
    have minusOne (x : Addr) : Sail.BitVec.subInt x 1 = x - 1 := rfl
    have inPage : ((a &&& 0xfffffffffffff000#64) == ((a + BitVec.ofNat 64 4 - 1) &&& 0xfffffffffffff000#64)) = true :=
      beq_iff_eq.mpr page
    simp only [split_on_page_boundary, Functions.pagesize_bits, sameWidth, minusOne]
    have expectedMask : Sail.BitVec.updateSubrange (ones (n := 64)) ((12 - 1 : Int).toNat) 0 (zeros (n := 12)) = 0xfffffffffffff000#64 := rfl
    change (if (a &&& Sail.BitVec.updateSubrange (ones (n := 64)) ((12 - 1 : Int).toNat) 0 (zeros (n := 12))) ==
        ((a + BitVec.ofNat 64 4 - 1) &&& Sail.BitVec.updateSubrange (ones (n := 64)) ((12 - 1 : Int).toNat) 0 (zeros (n := 12)))
      then pure (↑(4 : Nat), 0) else _ : SailM (Int × Int)).run s = _
    rw [expectedMask, inPage]
    rfl

private theorem vmem_read_addr_4_RAM {canRead : Addr → Nat → Bool} (m : Lantern.Reference.Memory)
    (s : SailMachine) (a : Addr) (board : ScalarBoard s) (win : RAMWindow a 4)
    (aligned : a.toNat % 4 = 0)
    (agree : RAMAgrees canRead m s) (allowed : canReadSpan canRead a 4 = true) :
    (vmem_read_addr (.Virtaddr a) 4 (.Load .Data) false false false).run s =
      .ok (.Ok (read32Mem m a)) s := by
  have hStatus := board.status
  have hPriv := board.privilege
  have hMprv : _get_Mstatus_MPRV 0#64 = 0#1 := rfl
  have dataRAM := scalarDataRAM4_of_aligned s a board.security aligned
  have page := dataRAM.singlePage
  have halign := dataRAM.aligned
  have addr := translateAddr_bare s a (.Load .Data) (Or.inl rfl) board
  have ram := scalarPhysicalRAM s a 4 (.Load .Data) board win aligned (Or.inl rfl)
  have ordinary := (ordinary_mmio s a 4 board win).1
  have rd := mem_read_RAM m s a 4 (.Load .Data) (by decide) board ram ordinary agree allowed
  rw [readValue_four] at rd
  simp only [EStateM.run] at page addr rd
  simp [vmem_read_addr, translate_and_read_value, SailME.run, PreSailME.run, ExceptT.run,
    ExceptT.mk, ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg, get, MonadState.get,
    getThe, MonadStateOf.get, EStateM.get, effectivePrivilege, translationMode, Functions.not,
    show (Privilege.Machine == .Machine) = true from rfl,
    hStatus, hMprv, hPriv, page, halign, addr, rd, sys_misaligned_order_decreasing,
    bits_of_virtaddr, PreSail.sail_assert, LeanRV64D.sail_assert,
    Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', BitVec.zeroExtend]

private theorem execute_LOAD4_RAM {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base dst : Reg) (imm : BitVec 12) (board : ScalarBoard m) (regs : RegistersAgree m s)
    (agree : RAMAgrees canRead s.mem m) :
    let a := s.reg base + imm.signExtend 64
    RAMWindow a 4 → a.toNat % 4 = 0 → canReadSpan canRead a 4 = true →
    (executeSupported (.Make_instruction_L (.LOAD (imm, .Regidx base, .Regidx dst, false, 4)))).run m =
      .ok (.Retire_Success ()) (writeGpr m dst ((read32Mem s.mem a).signExtend 64)) := by
  intro a win aligned allowed
  have readBase := run_readGpr m s regs base
  have tf := transformDataAddress_bare m a (.Load .Data) (Or.inl rfl) board
  have vr := vmem_read_addr_4_RAM s.mem m a board win aligned agree allowed
  have wr := run_writeGpr m dst ((read32Mem s.mem a).signExtend 64)
  have hwidth : (4 : Int) ≤ ↑Functions.xlen_bytes := by decide
  simp only [EStateM.run] at readBase tf vr wr
  change (execute_LOAD imm (.Regidx base) (.Regidx dst) false 4).run m = _
  unfold execute_LOAD
  simp [SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    PreSail.sail_assert, LeanRV64D.sail_assert, hwidth, sign_extend,
    Sail.BitVec.signExtend, get_transformed_data_addr, ext_data_get_addr, vmem_read,
    readBase, tf, vr, extend_value, wr, RETIRE_SUCCESS, a]

private theorem addInt_zero_local (x : Addr) : Sail.BitVec.addInt x 0 = x := by
  simp [Sail.BitVec.addInt]

private theorem setWidth_extractLsb_4 (v : BitVec 32) :
    BitVec.setWidth 32 (Sail.BitVec.extractLsb v 31 0) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]

private theorem mem_write_ea_RAM4 (s : SailMachine) (a : Addr)
    (board : ScalarBoard s) (win : RAMWindow a 4) (aligned : a.toNat % 4 = 0) :
    (mem_write_ea (.Physaddr a) 4 (.Store .Data) .PBMT_PMA false false false).run s =
      .ok (.Ok ()) s := by
  have hStatus := board.status
  have hPriv := board.privilege
  have hMprv : _get_Mstatus_MPRV 0#64 = 0#1 := rfl
  have ram := scalarPhysicalRAM s a 4 (.Store .Data) board win aligned (Or.inr (Or.inl rfl))
  have pma := physicalRAM_pma s a 4 (.Store .Data) ram
  have pmp := ram.protection
  simp only [EStateM.run] at pma pmp
  simp [mem_write_ea, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, pma, pmp, Functions.split_misaligned, Functions.bits_of_physaddr,
    Functions.misaligned_order, sys_misaligned_order_decreasing, write_kind_of_flags,
    untilFuelM, untilFuelM.go, PreSail.sail_assert, LeanRV64D.sail_assert,
    addInt_zero_local, show (Splittability.CannotSplit == .CannotSplit) = true from rfl,
    write_ram_ea, effectivePrivilege, PreSail.readReg, get, MonadState.get, getThe,
    MonadStateOf.get, EStateM.get, hStatus, hMprv, hPriv]

private theorem mem_write_value_RAM4 (s : SailMachine) (a : Addr) (v : BitVec 32)
    (board : ScalarBoard s) (win : RAMWindow a 4) (aligned : a.toNat % 4 = 0) :
    (mem_write_value (.Physaddr a) 4 v (.Store .Data) .PBMT_PMA false false false).run s =
      .ok (.Ok true) (putByteList s (storeBytes (n := 4) a v)) := by
  have hStatus := board.status
  have hPriv := board.privilege
  have hMprv : _get_Mstatus_MPRV 0#64 = 0#1 := rfl
  have ram := scalarPhysicalRAM s a 4 (.Store .Data) board win aligned (Or.inr (Or.inl rfl))
  have pma := physicalRAM_pma s a 4 (.Store .Data) ram
  have pmp := ram.protection
  have ordinary := (ordinary_mmio s a 4 board win).2
  have wr := write_ram_plain s a 4 v
  have hslice : Sail.BitVec.extractLsb v 31 0 = v := by
    simp [Sail.BitVec.extractLsb, BitVec.extractLsb]
  simp only [EStateM.run] at pma pmp ordinary wr
  simp [mem_write_value, mem_write_value_meta, mem_write_value_priv_meta, default_meta,
    checked_mem_write, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, effectivePrivilege, PreSail.readReg, get, MonadState.get, getThe,
    MonadStateOf.get, EStateM.get, hStatus, hMprv, hPriv, pma, pmp, ordinary, hslice, wr,
    Functions.split_misaligned, Functions.bits_of_physaddr, Functions.misaligned_order,
    sys_misaligned_order_decreasing, write_kind_of_flags, untilFuelM, untilFuelM.go,
    PreSail.sail_assert, LeanRV64D.sail_assert, addInt_zero_local,
    show (Splittability.CannotSplit == .CannotSplit) = true from rfl]

private theorem vmem_write_addr_RAM4 (m : SailMachine) (a : Addr) (v : BitVec 32)
    (board : ScalarBoard m) (win : RAMWindow a 4) (aligned : a.toNat % 4 = 0) :
    (vmem_write_addr (.Virtaddr a) 4 v (.Store .Data) false false false).run m =
      .ok (.Ok true) (putByteList m (storeBytes (n := 4) a v)) := by
  have hStatus := board.status
  have hPriv := board.privilege
  have hMprv : _get_Mstatus_MPRV 0#64 = 0#1 := rfl
  have dataRAM := scalarDataRAM4_of_aligned m a board.security aligned
  have page := dataRAM.singlePage
  have halign := dataRAM.aligned
  have addr := translateAddr_bare m a (.Store .Data) (Or.inr (Or.inl rfl)) board
  have ea := mem_write_ea_RAM4 m a board win aligned
  have wr := mem_write_value_RAM4 m a v board win aligned
  have hslice : Sail.BitVec.extractLsb v 31 0 = v := by
    simp [Sail.BitVec.extractLsb, BitVec.extractLsb]
  simp only [EStateM.run] at page addr ea wr
  simp [vmem_write_addr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
    EStateM.get, effectivePrivilege, translationMode, Functions.not,
    show (Privilege.Machine == .Machine) = true from rfl,
    hStatus, hMprv, hPriv, page, halign, addr, ea, wr, sys_misaligned_order_decreasing,
    bits_of_virtaddr, is_store_conditional, PreSail.sail_assert,
    LeanRV64D.sail_assert, hslice]

private theorem execute_STORE4_RAM {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (src base : Reg) (imm : BitVec 12) (board : ScalarBoard m) (regs : RegistersAgree m s)
    (agree : RAMAgrees canRead s.mem m) :
    let a := s.reg base + imm.signExtend 64
    let v := (s.reg src).setWidth 32
    RAMWindow a 4 → a.toNat % 4 = 0 →
    ∃ m', (executeSupported (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 4)))).run m =
        .ok (.Retire_Success ()) m' ∧
      m'.regs = m.regs ∧
      RAMAgrees canRead (store32Mem s.mem a v) m' := by
  intro a v win aligned
  have readBase := run_readGpr m s regs base
  have readSrc := run_readGpr m s regs src
  have tf := transformDataAddress_bare m a (.Store .Data) (Or.inr rfl) board
  have vw := vmem_write_addr_RAM4 m a v board win aligned
  have hwidth : (4 : Int) ≤ ↑Functions.xlen_bytes := by decide
  have hslice : Sail.BitVec.extractLsb (s.reg src) 31 0 = v := by
    simp [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.setWidth_eq_extractLsb', v]
  simp only [EStateM.run] at readBase readSrc tf vw
  refine ⟨putByteList m (storeBytes (n := 4) a v), ?_, putByteList_regs _ _,
    write32Mem_agrees s.mem m a v agree win.noWrap⟩
  change (execute_STORE imm (.Regidx src) (.Regidx base) 4).run m = _
  unfold execute_STORE
  simp [SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    PreSail.sail_assert, LeanRV64D.sail_assert, hwidth, sign_extend,
    Sail.BitVec.signExtend, get_transformed_data_addr, ext_data_get_addr, vmem_write,
    readBase, readSrc, tf, vw, hslice, RETIRE_SUCCESS, a, v]

private theorem retire_store_4_expanded {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i : instruction) (src base : Reg) (imm : BitVec 12)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 4))))
        (setNextPC m (cpuAdvance s bytes).pc))
    (win : RAMWindow (s.reg base + imm.signExtend 64) 4)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 4 = 0) :
    let a := s.reg base + imm.signExtend 64
    let v := (s.reg src).setWidth 32
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' { s with pc := (cpuAdvance s bytes).pc, mem := store32Mem s.mem a v } := by
  intro a v
  let pc := (cpuAdvance s bytes).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  obtain ⟨written, hexec, hregs, hram'⟩ :=
    execute_STORE4_RAM next s src base imm boardNext regsNext ramNext win aligned
  refine ⟨setPC written pc, ?_, ?_, ⟨?_, ?_⟩⟩
  · dsimp only [next, pc] at hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexpand, run_bind, hexec, run_pure]
    dsimp only [pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [hregs]; exact lookup_setNextPC m _)]
  · exact (boardNext.of_regs_eq hregs).of_system (SystemRegistersAgree.setPC written pc)
  · exact ⟨((SailData.RegistersAgree.of_regs_eq regsNext hregs).setPC pc).pc,
      ((SailData.RegistersAgree.of_regs_eq regsNext hregs).setPC pc).gprs⟩
  · exact hram'.of_mem_eq rfl

/-! ### Contract Machine Setup -/

def Board (_base : Addr) (m : SailMachine) : Prop :=
  ScalarBoard m

def Placed (fk : Lantern.Models.Fork) (base : Addr) (s : CPU) : Prop :=
  RAMWindow base 36 ∧ base.toNat % 4 = 0 ∧
  ∀ i < forkTextBytes fk, s.mem (base + BitVec.ofNat 64 i) = linkedByte fk i

def instRet : instruction → Bool
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) => true
  | _ => false

def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 2#3, _)) =>
      [{ write := false, address := s.reg 10#5, bytes := 8 }]
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 7#3, _)) =>
      [{ write := false, address := s.reg 15#5, bytes := 8 }]
  | .Make_instruction_C (.C_LW (0#5, .Cregidx 7#3, _)) =>
      [{ write := false, address := s.reg 15#5, bytes := 4 }]
  | .Make_instruction_C (.C_SW (0#5, .Cregidx 4#3, _)) =>
      [{ write := true, address := s.reg 12#5, bytes := 4 }]
  | _ => []

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 2#3, .Cregidx 5#3)) =>
      cpuPut (cpuAdvance s 2) 13#5 (read64Mem s.mem (s.reg 10#5))
  | .Make_instruction_C (.C_LI (0#6, .Regidx 14#5)) =>
      cpuPut (cpuAdvance s 2) 14#5 0#64
  | .Make_instruction_C (.C_LI (16#6, .Regidx 14#5)) =>
      cpuPut (cpuAdvance s 2) 14#5 16#64
  | .Make_instruction_I (.ITYPE (imm, .Regidx 0#5, .Regidx 14#5, .ADDI)) =>
      cpuPut (cpuAdvance s 4) 14#5 (imm.signExtend 64)
  | .Make_instruction_C (.C_BEQZ (9#8, .Cregidx 6#3)) =>
      { s with pc := if s.reg 14#5 = 0#64 then s.pc + 18#64 else (cpuAdvance s 2).pc }
  | .Make_instruction_R (.RTYPE (.Regidx 14#5, .Regidx 11#5, .Regidx 15#5, .ADD)) =>
      cpuPut (cpuAdvance s 4) 15#5 (s.reg 11#5 + s.reg 14#5)
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 7#3, .Cregidx 7#3)) =>
      cpuPut (cpuAdvance s 2) 15#5 (read64Mem s.mem (s.reg 15#5))
  | .Make_instruction_B (.BTYPE (8#13, .Regidx 15#5, .Regidx 13#5, .BGEU)) =>
      { s with pc := if (s.reg 15#5).toNat ≤ (s.reg 13#5).toNat then s.pc + 8#64 else (cpuAdvance s 4).pc }
  | .Make_instruction_C (.C_ADDI (0x30#6, .Regidx 14#5)) =>
      cpuPut (cpuAdvance s 2) 14#5 (s.reg 14#5 + 0xfffffffffffffff0#64)
  | .Make_instruction_C (.C_J 0x7f9#11) =>
      { s with pc := s.pc + 0xfffffffffffffff2#64 }
  | .Make_instruction_C (.C_ADDI (0x38#6, .Regidx 14#5)) =>
      cpuPut (cpuAdvance s 2) 14#5 (s.reg 14#5 + 0xfffffffffffffff8#64)
  | .Make_instruction_C (.C_LW (0#5, .Cregidx 7#3, .Cregidx 7#3)) =>
      cpuPut (cpuAdvance s 2) 15#5 ((read32Mem s.mem (s.reg 15#5)).signExtend 64)
  | .Make_instruction_C (.C_SW (0#5, .Cregidx 4#3, .Cregidx 7#3)) =>
      { cpuAdvance s 2 with mem := store32Mem s.mem (s.reg 12#5) ((s.reg 15#5).setWidth 32) }
  | .Make_instruction_C (.C_LI (0#6, .Regidx 10#5)) =>
      cpuPut (cpuAdvance s 2) 10#5 0#64
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 }
  | _ => s

abbrev SailWalk := GenericSailWalk instRet dataAccessesAt cpuStep

private theorem SailWalk.unique {canRead : Addr → Nat → Bool}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : SailWalk canRead m s m₁' s₁' evs₁)
    (w₂ : SailWalk canRead m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ :=
  GenericSailWalk.unique w₁ w₂

def HasImage (e : Env) (_v : Variant) (fk : Lantern.Models.Fork) : Prop :=
  e.textBytes = forkTextBytes fk ∧
  e.entryOffset = 0 ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.board = Board e.base e.sail ∧
  e.placed = (Placed fk e.base e.cpu ∧
    e.canRead (e.base + 34#64) 1 = true ∧ e.canRead (e.base + 35#64) 1 = true) ∧
  e.imageRead = (∀ p, Within e.base.toNat (forkTextBytes fk) p → e.canRead p 1 = true) ∧
  (∀ a, e.canRead a 1 = true → RAMWindow a 1) ∧
  e.execRun = SailWalk e.canRead

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ variants, ∃ fk, v.fork = some fk ∧ HasImage e v fk

def VariantMatch (e : Env) (p : Lantern.Models.Preset) (fk : Lantern.Models.Fork) : Prop :=
  ∃ v ∈ variants, v.preset = p ∧ v.fork = some fk ∧ HasImage e v fk

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ VariantMatch e a.preset a.fork }

/-! ### Generic Execution & Memory Helpers -/

private theorem canReadSpan_of {canRead : Addr → Nat → Bool} {a : Addr} :
    ∀ n : Nat, (∀ j < n, canRead (a + BitVec.ofNat 64 j) 1 = true) →
      canReadSpan canRead a n = true
  | 0, _ => rfl
  | n + 1, h => by
    simp only [canReadSpan, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), canReadSpan_of n fun j hj => ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 j]
    exact h (j + 1) (by omega)

private theorem ramWindow_of_read {canRead : Addr → Nat → Bool} {a : Addr} {n : Nat}
    (hn : 0 < n) (hNoWrap : a.toNat + n ≤ 2 ^ 64)
    (hrw : ∀ p, canRead p 1 = true → RAMWindow p 1)
    (hc : ∀ j < n, canRead (a + BitVec.ofNat 64 j) 1 = true) :
    RAMWindow a n := by
  have w0 := hrw (a + 0#64) (hc 0 hn)
  have wLast := hrw (a + BitVec.ofNat 64 (n - 1)) (hc (n - 1) (by omega))
  rw [BitVec.add_zero] at w0
  have hLast : (a + BitVec.ofNat 64 (n - 1)).toNat = a.toNat + (n - 1) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  unfold RAMWindow at w0 wLast ⊢
  rw [hLast] at wLast
  omega

private theorem codeSpan_ok {canRead : Addr → Nat → Bool} {fk : Lantern.Models.Fork} {base : Addr}
    (hWin : RAMWindow base 36)
    (hImgRead : ∀ p, Within base.toNat (forkTextBytes fk) p → canRead p 1 = true)
    (hPad34 : canRead (base + 34#64) 1 = true)
    (hPad35 : canRead (base + 35#64) 1 = true)
    (off k : Nat) (hk : off + k ≤ 36) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) k = true := by
  apply canReadSpan_of
  intro j hj
  have hAdd : base + BitVec.ofNat 64 off + BitVec.ofNat 64 j =
      base + BitVec.ofNat 64 (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hAdd]
  by_cases hlt : off + j < forkTextBytes fk
  · apply hImgRead
    unfold Within
    have hNoWrap := hWin.noWrap
    have htb : forkTextBytes fk ≤ 36 := by cases fk <;> decide
    have h1 : off + j < 2 ^ 64 := by omega
    have h2 : base.toNat + (off + j) < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
    omega
  · have htb : 34 ≤ forkTextBytes fk := by cases fk <;> decide
    rcases (by omega : off + j = 34 ∨ off + j = 35) with heq | heq <;>
      · rw [heq]; first | exact hPad34 | exact hPad35

private theorem pc_align4_iff (base : Addr) (hBase4 : base.toNat % 4 = 0)
    (hWin : RAMWindow base 36) (off : Nat) (hoff : off < 36) :
    is_aligned_vaddr (.Virtaddr (base + BitVec.ofNat 64 off)) 4 = decide (off % 4 = 0) := by
  have hNoWrap := hWin.noWrap
  have hPcNat : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  simp only [is_aligned_vaddr, Sail.BitVec.toNatInt, hPcNat]
  have ht : (Int.ofNat (base.toNat + off)).tmod (↑(4 : Nat) : Int) = Int.ofNat ((base.toNat + off) % 4) := rfl
  rw [ht]
  have hpc_mod : (base.toNat + off) % 4 = off % 4 := by omega
  rw [hpc_mod]
  by_cases h : off % 4 = 0
  · simp [h]
  · simp [h]; omega

private theorem pc_mod2_at (base : Addr) (hBase4 : base.toNat % 4 = 0)
    (hWin : RAMWindow base 36) (off : Nat) (hoff : off < 36) (heven : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hNoWrap := hWin.noWrap
  have h1 : off < 2 ^ 64 := by omega
  have h2 : base.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  omega

private theorem halfAt_eq_readValue {fk : Lantern.Models.Fork} {s : CPU} {base : Addr}
    (hMem : ∀ i < forkTextBytes fk, s.mem (base + BitVec.ofNat 64 i) = linkedByte fk i)
    (off : Nat) (hoff : off + 2 ≤ forkTextBytes fk) :
    readValue s.mem (base + BitVec.ofNat 64 off) 2 = halfAt fk off := by
  rw [readValue_code_2 s base (forkTextBytes fk) (linkedByte fk) off (by omega) hMem]
  rfl

private theorem wordAt_eq_readValue {fk : Lantern.Models.Fork} {s : CPU} {base : Addr}
    (hMem : ∀ i < forkTextBytes fk, s.mem (base + BitVec.ofNat 64 i) = linkedByte fk i)
    (off : Nat) (hoff : off + 4 ≤ forkTextBytes fk) :
    readValue s.mem (base + BitVec.ofNat 64 off) 4 = wordAt fk off := by
  rw [readValue_code_4 s base (forkTextBytes fk) (linkedByte fk) off (by omega) hMem]
  rfl

/-! ### Per-Instruction Step Theorems -/

private theorem step_00 (canRead : Addr → Nat → Bool) (fk : Lantern.Models.Fork)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed fk base s)
    (hImgRead : ∀ p, Within base.toNat (forkTextBytes fk) p → canRead p 1 = true)
    (hPad34 : canRead (base + 34#64) 1 = true) (hPad35 : canRead (base + 35#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0)
    (hwinE : RAMWindow (s.reg 10#5) 8)
    (halE : (s.reg 10#5).toNat % 8 = 0)
    (hmapE : canReadSpan canRead (s.reg 10#5) 8 = true) :
    let s1 := cpuStep s i00
    ∃ m1, stepScalar.run m = .ok (some i00) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  let exp : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 10#5, .Regidx 13#5, false, 8))
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hBase4 hWin 0 (by decide) (by decide)
  have htb : 2 ≤ forkTextBytes fk := by cases fk <;> decide
  have hread2 : readValue s.mem s.pc 2 = 0x6114#16 := by
    rw [hpc, halfAt_eq_readValue hMem 0 htb, lh_00]
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported i00).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, i00, exp]
    simp [creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 13#5 (read64Mem s.mem (s.reg 10#5))) := by
    have hb1 := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have hram1 := hagree.ram.of_mem_eq (after := next) rfl
    have h0 : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
    simpa [exp, h0, BitVec.add_zero] using
      execute_LOAD8_RAM next s 10#5 13#5 0#12 hb1 hr1 hram1
        (by simpa [h0, BitVec.add_zero] using hwinE)
        (by simpa [h0, BitVec.add_zero] using halE)
        (by simpa [h0, BitVec.add_zero] using hmapE)
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_gpr_expanded m s hagree hboard 2 i00 exp 13#5 (read64Mem s.mem (s.reg 10#5)) hexpand hexec
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := 0) (size := 2) (by decide))
    (fun _ => by rw [hpc]; exact hWin.offset (k := 0) (size := 4) (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad34 hPad35 0 2 (by decide))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad34 hPad35 0 4 (by decide))
    0x6114#16 hread2 (by decide) i00 (dec_00 m hboard) hret
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem step_02 (canRead : Addr → Nat → Bool) (fk : Lantern.Models.Fork)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed fk base s)
    (hImgRead : ∀ p, Within base.toNat (forkTextBytes fk) p → canRead p 1 = true)
    (hPad34 : canRead (base + 34#64) 1 = true) (hPad35 : canRead (base + 35#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 2) :
    let s1 := cpuStep s (i02 fk)
    ∃ m1, stepScalar.run m = .ok (some (i02 fk)) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hBase4 hWin 2 (by decide) (by decide)
  have hnaligned : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
    rw [hpc, pc_align4_iff base hBase4 hWin 2 (by decide)]; decide
  by_cases h0 : fk = .phase0
  · subst h0
    have htb : 4 ≤ forkTextBytes .phase0 := by decide
    have hread2 : readValue s.mem s.pc 2 = 0x4701#16 := by
      rw [hpc, halfAt_eq_readValue hMem 2 htb, lh_02_phase0]
    let exp : instruction := .Make_instruction_I (.ITYPE (0#12, zreg, .Regidx 14#5, .ADDI))
    let next := setNextPC m (cpuAdvance s 2).pc
    have hexpand : (executeSupported (i02 .phase0)).run next = .ok (.ExecuteAs exp) next := by
      dsimp only [executeSupported, executeScalar, i02, Lantern.Models.Fork.number, exp]
      simp [sign_extend, Sail.BitVec.signExtend]
    have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 14#5 0#64) := by
      have hr1 := hagree.regs.next (cpuAdvance s 2).pc
      have hz : zreg = .Regidx 0#5 := rfl
      have h0r : s.reg 0#5 = 0#64 := by simp [CPU.reg]
      simpa [exp, hz, h0r] using exec_ITYPE next s hr1 0#12 0#5 14#5 .ADDI
    obtain ⟨m1, hret, hboard1, hagree1⟩ :=
      retire_gpr_expanded m s hagree hboard 2 (i02 .phase0) exp 14#5 0#64 hexpand hexec
    have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
      (by rw [hpc]; exact hWin.offset (k := 2) (size := 2) (by decide))
      (fun ha => by exfalso; rw [hnaligned] at ha; exact Bool.false_ne_true ha)
      (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad34 hPad35 2 2 (by decide))
      (fun ha => by exfalso; rw [hnaligned] at ha; exact Bool.false_ne_true ha)
      0x4701#16 hread2 (by decide) (i02 .phase0) (dec_02_phase0 m hboard) hret
    exact ⟨m1, hstep, hboard1, hagree1⟩
  · by_cases h1 : fk = .altair
    · subst h1
      have htb : 4 ≤ forkTextBytes .altair := by decide
      have hread2 : readValue s.mem s.pc 2 = 0x4741#16 := by
        rw [hpc, halfAt_eq_readValue hMem 2 htb, lh_02_altair]
      let exp : instruction := .Make_instruction_I (.ITYPE (16#12, zreg, .Regidx 14#5, .ADDI))
      let next := setNextPC m (cpuAdvance s 2).pc
      have hexpand : (executeSupported (i02 .altair)).run next = .ok (.ExecuteAs exp) next := by
        dsimp only [executeSupported, executeScalar, i02, Lantern.Models.Fork.number, exp]
        simp [sign_extend, Sail.BitVec.signExtend]
      have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 14#5 16#64) := by
        have hr1 := hagree.regs.next (cpuAdvance s 2).pc
        have hz : zreg = .Regidx 0#5 := rfl
        have h0r : s.reg 0#5 = 0#64 := by simp [CPU.reg]
        simpa [exp, hz, h0r] using exec_ITYPE next s hr1 16#12 0#5 14#5 .ADDI
      obtain ⟨m1, hret, hboard1, hagree1⟩ :=
        retire_gpr_expanded m s hagree hboard 2 (i02 .altair) exp 14#5 16#64 hexpand hexec
      have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
        (by rw [hpc]; exact hWin.offset (k := 2) (size := 2) (by decide))
        (fun ha => by exfalso; rw [hnaligned] at ha; exact Bool.false_ne_true ha)
        (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad34 hPad35 2 2 (by decide))
        (fun ha => by exfalso; rw [hnaligned] at ha; exact Bool.false_ne_true ha)
        0x4741#16 hread2 (by decide) (i02 .altair) (dec_02_altair m hboard) hret
      exact ⟨m1, hstep, hboard1, hagree1⟩
    · have hge : 2 ≤ fk.number := by
        cases fk <;> first | exact absurd rfl h0 | exact absurd rfl h1 | decide
      have htb6 : 6 ≤ forkTextBytes fk := by cases fk <;> decide
      have hread4 : readValue s.mem s.pc 4 = BitVec.ofNat 32 (0x00000713 + 0x01000000 * fk.number) := by
        rw [hpc, wordAt_eq_readValue hMem 2 htb6, lw_02_ge2 fk hge]
      have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
        rw [hpc, halfAt_eq_readValue hMem 2 (by omega), nrvc_02_ge2 fk hge]
      let next := setNextPC m (cpuAdvance s 4).pc
      have hexec : (executeSupported (i02 fk)).run next =
          .ok (.Retire_Success ()) (writeGpr next 14#5 ((BitVec.ofNat 12 (16 * fk.number)).signExtend 64)) := by
        have hr1 := hagree.regs.next (cpuAdvance s 4).pc
        have h0r : s.reg 0#5 = 0#64 := by simp [CPU.reg]
        have hi02 : i02 fk = .Make_instruction_I (.ITYPE (BitVec.ofNat 12 (16 * fk.number), .Regidx 0#5, .Regidx 14#5, .ADDI)) := by
          cases fk <;> first | exact absurd rfl h0 | exact absurd rfl h1 | rfl
        rw [hi02]
        simpa [h0r] using exec_ITYPE next s hr1 (BitVec.ofNat 12 (16 * fk.number)) 0#5 14#5 .ADDI
      obtain ⟨m1, hret, hboard1, hagree1⟩ :=
        retire_gpr m s hagree hboard 4 (i02 fk) 14#5 ((BitVec.ofNat 12 (16 * fk.number)).signExtend 64) hexec
      have hstep := stepScalar_base m m1 s hagree hboard hpc2
        (by rw [hpc]; exact hWin.offset (k := 2) (size := 4) (by decide))
        (fun ha => by exfalso; rw [hnaligned] at ha; exact Bool.false_ne_true ha)
        (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad34 hPad35 2 2 (by decide))
        (fun _ => by
          rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
          exact codeSpan_ok hWin hImgRead hPad34 hPad35 4 2 (by decide))
        (BitVec.ofNat 32 (0x00000713 + 0x01000000 * fk.number)) hread4 hnrvc (i02 fk) (dec_02_ge2 fk hge m hboard) hret
      have hcpu : cpuPut (cpuAdvance s 4) 14#5 ((BitVec.ofNat 12 (16 * fk.number)).signExtend 64) =
          cpuStep s (i02 fk) := by
        cases fk <;> first | exact absurd rfl h0 | exact absurd rfl h1 | rfl
      rw [hcpu] at hagree1
      exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem step_beqz (canRead : Addr → Nat → Bool) (fk : Lantern.Models.Fork)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed fk base s)
    (hImgRead : ∀ p, Within base.toNat (forkTextBytes fk) p → canRead p 1 = true)
    (hPad34 : canRead (base + 34#64) 1 = true) (hPad35 : canRead (base + 35#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 + forkShift fk)) :
    let s1 := cpuStep s iBeqz
    ∃ m1, stepScalar.run m = .ok (some iBeqz) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  let off := 4 + forkShift fk
  have hoff36 : off + 4 ≤ 36 := by cases fk <;> decide
  have htb : off + 2 ≤ forkTextBytes fk := by cases fk <;> decide
  let exp : instruction := .Make_instruction_B (.BTYPE (18#13, zreg, .Regidx 14#5, .BEQ))
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hBase4 hWin off (by omega) (by cases fk <;> decide)
  have hread2 : readValue s.mem s.pc 2 = 0xcb09#16 := by
    rw [hpc, halfAt_eq_readValue hMem off htb, lh_beqz]
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported iBeqz).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, iBeqz, exp]
    simp [creg2reg_idx, sign_extend, Sail.BitVec.signExtend]
    rfl
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ())
      (if decide (s.reg 14#5 = 0#64) then setNextPC next (s.pc + 18#64) else next) := by
    have hb1 := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have he := run_BTYPE_BEQ next s hr1 hb1 14#5 0#5 18#13 (by decide) hpc2
    have h0 : s.reg 0#5 = 0#64 := by simp [CPU.reg]
    have h18 : (18#13 : BitVec 13).signExtend 64 = 18#64 := by decide
    have hz : zreg = .Regidx 0#5 := rfl
    simp only [exp, hz]
    rw [h18] at he
    have heq_cond : (s.reg 14#5 = s.reg 0#5) ↔ (s.reg 14#5 = 0#64) := by rw [h0]
    by_cases hc : s.reg 14#5 = 0#64
    · simp only [hc, decide_true, ↓reduceIte]
      simpa [heq_cond.mpr hc] using he
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hc0 : ¬(s.reg 14#5 = s.reg 0#5) := mt heq_cond.mp hc
      simpa [hc0] using he
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_branch_expanded m s hagree hboard 2 iBeqz exp (decide (s.reg 14#5 = 0#64)) (s.pc + 18#64)
      hexpand hexec
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := off) (size := 2) (by omega))
    (fun _ => by rw [hpc]; exact hWin.offset (k := off) (size := 4) hoff36)
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad34 hPad35 off 2 (by omega))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad34 hPad35 off 4 hoff36)
    0xcb09#16 hread2 (by decide) iBeqz (dec_beqz m hboard) hret
  have hcpu : { s with pc := if decide (s.reg 14#5 = 0#64) = true then s.pc + 18#64 else (cpuAdvance s 2).pc } =
      cpuStep s iBeqz := by
    simp [cpuStep]
  rw [hcpu] at hagree1
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem step_add (canRead : Addr → Nat → Bool) (fk : Lantern.Models.Fork)
    (m : SailMachine) (s : CPU) (base : Addr) (off : Nat)
    (hoff : off = 6 + forkShift fk ∨ off = 22 + forkShift fk)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed fk base s)
    (hImgRead : ∀ p, Within base.toNat (forkTextBytes fk) p → canRead p 1 = true)
    (hPad34 : canRead (base + 34#64) 1 = true) (hPad35 : canRead (base + 35#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let s1 := cpuStep s iAdd
    ∃ m1, stepScalar.run m = .ok (some iAdd) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  have hoff36 : off + 4 ≤ 36 := by
    rcases hoff with rfl | rfl <;> cases fk <;> decide
  have htb : off + 4 ≤ forkTextBytes fk := by
    rcases hoff with rfl | rfl <;> cases fk <;> decide
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hBase4 hWin off (by omega) (by rcases hoff with rfl | rfl <;> cases fk <;> decide)
  have hread4 : readValue s.mem s.pc 4 = 0x00e587b3#32 := by
    rw [hpc, wordAt_eq_readValue hMem off htb]
    rcases hoff with rfl | rfl
    · exact lw_add_loop fk
    · exact lw_add_epi fk
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, halfAt_eq_readValue hMem off (by omega)]
    rcases hoff with rfl | rfl
    · exact nrvc_add_loop fk
    · exact nrvc_add_epi fk
  let next := setNextPC m (cpuAdvance s 4).pc
  have hexec : (executeSupported iAdd).run next =
      .ok (.Retire_Success ()) (writeGpr next 15#5 (s.reg 11#5 + s.reg 14#5)) := by
    have hr1 := hagree.regs.next (cpuAdvance s 4).pc
    exact exec_RTYPE next s hr1 14#5 11#5 15#5 .ADD
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_gpr m s hagree hboard 4 iAdd 15#5 (s.reg 11#5 + s.reg 14#5) hexec
  have hstep := stepScalar_base m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := off) (size := 4) hoff36)
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad34 hPad35 off 4 hoff36)
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad34 hPad35 off 2 (by omega))
    (fun _ => by
      rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact codeSpan_ok hWin hImgRead hPad34 hPad35 (off + 2) 2 (by omega))
    0x00e587b3#32 hread4 hnrvc iAdd (dec_add m hboard) hret
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem step_ld (canRead : Addr → Nat → Bool) (fk : Lantern.Models.Fork)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed fk base s)
    (hImgRead : ∀ p, Within base.toNat (forkTextBytes fk) p → canRead p 1 = true)
    (hPad34 : canRead (base + 34#64) 1 = true) (hPad35 : canRead (base + 35#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (10 + forkShift fk))
    (hwinC : RAMWindow (s.reg 15#5) 8)
    (halC : (s.reg 15#5).toNat % 8 = 0)
    (hmapC : canReadSpan canRead (s.reg 15#5) 8 = true) :
    let s1 := cpuStep s iLd
    ∃ m1, stepScalar.run m = .ok (some iLd) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  let off := 10 + forkShift fk
  have hoff36 : off + 4 ≤ 36 := by cases fk <;> decide
  have htb : off + 2 ≤ forkTextBytes fk := by cases fk <;> decide
  let exp : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 15#5, .Regidx 15#5, false, 8))
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hBase4 hWin off (by omega) (by cases fk <;> decide)
  have hread2 : readValue s.mem s.pc 2 = 0x639c#16 := by
    rw [hpc, halfAt_eq_readValue hMem off htb, lh_ld]
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported iLd).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, iLd, exp]
    simp [creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 15#5 (read64Mem s.mem (s.reg 15#5))) := by
    have hb1 := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have hram1 := hagree.ram.of_mem_eq (after := next) rfl
    have h0 : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
    simpa [exp, h0, BitVec.add_zero] using
      execute_LOAD8_RAM next s 15#5 15#5 0#12 hb1 hr1 hram1
        (by simpa [h0, BitVec.add_zero] using hwinC)
        (by simpa [h0, BitVec.add_zero] using halC)
        (by simpa [h0, BitVec.add_zero] using hmapC)
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_gpr_expanded m s hagree hboard 2 iLd exp 15#5 (read64Mem s.mem (s.reg 15#5)) hexpand hexec
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := off) (size := 2) (by omega))
    (fun _ => by rw [hpc]; exact hWin.offset (k := off) (size := 4) hoff36)
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad34 hPad35 off 2 (by omega))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad34 hPad35 off 4 hoff36)
    0x639c#16 hread2 (by decide) iLd (dec_ld m hboard) hret
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem step_bgeu (canRead : Addr → Nat → Bool) (fk : Lantern.Models.Fork)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed fk base s)
    (hImgRead : ∀ p, Within base.toNat (forkTextBytes fk) p → canRead p 1 = true)
    (hPad34 : canRead (base + 34#64) 1 = true) (hPad35 : canRead (base + 35#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (12 + forkShift fk)) :
    let s1 := cpuStep s iBgeu
    ∃ m1, stepScalar.run m = .ok (some iBgeu) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  let off := 12 + forkShift fk
  have hoff36 : off + 4 ≤ 36 := by cases fk <;> decide
  have htb : off + 4 ≤ forkTextBytes fk := by cases fk <;> decide
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hBase4 hWin off (by omega) (by cases fk <;> decide)
  have hread4 : readValue s.mem s.pc 4 = 0x00f6f463#32 := by
    rw [hpc, wordAt_eq_readValue hMem off htb, lw_bgeu]
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, halfAt_eq_readValue hMem off (by omega), nrvc_bgeu]
  let next := setNextPC m (cpuAdvance s 4).pc
  have hexec : (executeSupported iBgeu).run next = .ok (.Retire_Success ())
      (if decide ((s.reg 15#5).toNat ≤ (s.reg 13#5).toNat) then setNextPC next (s.pc + 8#64) else next) := by
    have hb1 := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
    have hr1 := hagree.regs.next (cpuAdvance s 4).pc
    have he := run_BTYPE_BGEU next s hr1 hb1 13#5 15#5 8#13 (by decide) hpc2
    have h8 : (8#13 : BitVec 13).signExtend 64 = 8#64 := by decide
    rw [h8] at he
    by_cases hc : (s.reg 15#5).toNat ≤ (s.reg 13#5).toNat
    · simp only [hc, decide_true, ↓reduceIte]
      simpa [iBgeu, hc] using he
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
      simpa [iBgeu, hc] using he
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_branch m s hagree hboard 4 iBgeu (decide ((s.reg 15#5).toNat ≤ (s.reg 13#5).toNat))
      (s.pc + 8#64) hexec
  have hstep := stepScalar_base m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := off) (size := 4) hoff36)
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad34 hPad35 off 4 hoff36)
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad34 hPad35 off 2 (by omega))
    (fun _ => by
      rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact codeSpan_ok hWin hImgRead hPad34 hPad35 (off + 2) 2 (by omega))
    0x00f6f463#32 hread4 hnrvc iBgeu (dec_bgeu m hboard) hret
  have hcpu : { s with pc := if decide ((s.reg 15#5).toNat ≤ (s.reg 13#5).toNat) = true then s.pc + 8#64 else (cpuAdvance s 4).pc } =
      cpuStep s iBgeu := by
    simp [cpuStep]
  rw [hcpu] at hagree1
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem step_sub16 (canRead : Addr → Nat → Bool) (fk : Lantern.Models.Fork)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed fk base s)
    (hImgRead : ∀ p, Within base.toNat (forkTextBytes fk) p → canRead p 1 = true)
    (hPad34 : canRead (base + 34#64) 1 = true) (hPad35 : canRead (base + 35#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (16 + forkShift fk)) :
    let s1 := cpuStep s iSub16
    ∃ m1, stepScalar.run m = .ok (some iSub16) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  let off := 16 + forkShift fk
  have hoff36 : off + 4 ≤ 36 := by cases fk <;> decide
  have htb : off + 2 ≤ forkTextBytes fk := by cases fk <;> decide
  let exp : instruction := .Make_instruction_I (.ITYPE (0xff0#12, .Regidx 14#5, .Regidx 14#5, .ADDI))
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hBase4 hWin off (by omega) (by cases fk <;> decide)
  have hread2 : readValue s.mem s.pc 2 = 0x1741#16 := by
    rw [hpc, halfAt_eq_readValue hMem off htb, lh_sub16]
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported iSub16).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, iSub16, exp]
    simp [sign_extend, Sail.BitVec.signExtend]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 14#5 (s.reg 14#5 + 0xfffffffffffffff0#64)) := by
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have hse : (0xff0#12 : BitVec 12).signExtend 64 = 0xfffffffffffffff0#64 := by decide
    simpa [exp, hse] using exec_ITYPE next s hr1 0xff0#12 14#5 14#5 .ADDI
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_gpr_expanded m s hagree hboard 2 iSub16 exp 14#5 (s.reg 14#5 + 0xfffffffffffffff0#64) hexpand hexec
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := off) (size := 2) (by omega))
    (fun _ => by rw [hpc]; exact hWin.offset (k := off) (size := 4) hoff36)
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad34 hPad35 off 2 (by omega))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad34 hPad35 off 4 hoff36)
    0x1741#16 hread2 (by decide) iSub16 (dec_sub16 m hboard) hret
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem step_jump (canRead : Addr → Nat → Bool) (fk : Lantern.Models.Fork)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed fk base s)
    (hImgRead : ∀ p, Within base.toNat (forkTextBytes fk) p → canRead p 1 = true)
    (hPad34 : canRead (base + 34#64) 1 = true) (hPad35 : canRead (base + 35#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (18 + forkShift fk)) :
    let s1 := cpuStep s iJump
    ∃ m1, stepScalar.run m = .ok (some iJump) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  let off := 18 + forkShift fk
  have hoff36 : off + 4 ≤ 36 := by cases fk <;> decide
  have htb : off + 2 ≤ forkTextBytes fk := by cases fk <;> decide
  let exp : instruction := .Make_instruction_J (.JAL (-14#21, zreg))
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hBase4 hWin off (by omega) (by cases fk <;> decide)
  have hread2 : readValue s.mem s.pc 2 = 0xbfcd#16 := by
    rw [hpc, halfAt_eq_readValue hMem off htb, lh_jump]
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported iJump).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, iJump, exp]
    simp [sign_extend, Sail.BitVec.signExtend]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC next (s.pc + 0xfffffffffffffff2#64)) 0#5 (cpuAdvance s 2).pc) := by
    have hb1 := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have hlink : next.regs.get? .nextPC = some (cpuAdvance s 2).pc :=
      lookup_setNextPC m (cpuAdvance s 2).pc
    have hse : (-14#21 : BitVec 21).signExtend 64 = 0xfffffffffffffff2#64 := by decide
    have he := run_JAL next s hr1 hb1 0#5 (-14#21) (cpuAdvance s 2).pc hlink (by decide) hpc2
    have hz : zreg = .Regidx 0#5 := rfl
    simpa [exp, hz, hse] using he
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_jump_expanded m s hagree hboard 2 iJump exp (s.pc + 0xfffffffffffffff2#64) hexpand hexec
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := off) (size := 2) (by omega))
    (fun _ => by rw [hpc]; exact hWin.offset (k := off) (size := 4) hoff36)
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad34 hPad35 off 2 (by omega))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad34 hPad35 off 4 hoff36)
    0xbfcd#16 hread2 (by decide) iJump (dec_jump m hboard) hret
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem step_sub8 (canRead : Addr → Nat → Bool) (fk : Lantern.Models.Fork)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed fk base s)
    (hImgRead : ∀ p, Within base.toNat (forkTextBytes fk) p → canRead p 1 = true)
    (hPad34 : canRead (base + 34#64) 1 = true) (hPad35 : canRead (base + 35#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (20 + forkShift fk)) :
    let s1 := cpuStep s iSub8
    ∃ m1, stepScalar.run m = .ok (some iSub8) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  let off := 20 + forkShift fk
  have hoff36 : off + 4 ≤ 36 := by cases fk <;> decide
  have htb : off + 2 ≤ forkTextBytes fk := by cases fk <;> decide
  let exp : instruction := .Make_instruction_I (.ITYPE (0xff8#12, .Regidx 14#5, .Regidx 14#5, .ADDI))
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hBase4 hWin off (by omega) (by cases fk <;> decide)
  have hread2 : readValue s.mem s.pc 2 = 0x1761#16 := by
    rw [hpc, halfAt_eq_readValue hMem off htb, lh_sub8]
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported iSub8).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, iSub8, exp]
    simp [sign_extend, Sail.BitVec.signExtend]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 14#5 (s.reg 14#5 + 0xfffffffffffffff8#64)) := by
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have hse : (0xff8#12 : BitVec 12).signExtend 64 = 0xfffffffffffffff8#64 := by decide
    simpa [exp, hse] using exec_ITYPE next s hr1 0xff8#12 14#5 14#5 .ADDI
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_gpr_expanded m s hagree hboard 2 iSub8 exp 14#5 (s.reg 14#5 + 0xfffffffffffffff8#64) hexpand hexec
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := off) (size := 2) (by omega))
    (fun _ => by rw [hpc]; exact hWin.offset (k := off) (size := 4) hoff36)
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad34 hPad35 off 2 (by omega))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad34 hPad35 off 4 hoff36)
    0x1761#16 hread2 (by decide) iSub8 (dec_sub8 m hboard) hret
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem step_lw (canRead : Addr → Nat → Bool) (fk : Lantern.Models.Fork)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed fk base s)
    (hImgRead : ∀ p, Within base.toNat (forkTextBytes fk) p → canRead p 1 = true)
    (hPad34 : canRead (base + 34#64) 1 = true) (hPad35 : canRead (base + 35#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (26 + forkShift fk))
    (hwinV : RAMWindow (s.reg 15#5) 4)
    (halV : (s.reg 15#5).toNat % 4 = 0)
    (hmapV : canReadSpan canRead (s.reg 15#5) 4 = true) :
    let s1 := cpuStep s iLw
    ∃ m1, stepScalar.run m = .ok (some iLw) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  let off := 26 + forkShift fk
  have hoff36 : off + 4 ≤ 36 := by cases fk <;> decide
  have htb : off + 2 ≤ forkTextBytes fk := by cases fk <;> decide
  let exp : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 15#5, .Regidx 15#5, false, 4))
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hBase4 hWin off (by omega) (by cases fk <;> decide)
  have hread2 : readValue s.mem s.pc 2 = 0x439c#16 := by
    rw [hpc, halfAt_eq_readValue hMem off htb, lh_lw]
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported iLw).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, iLw, exp]
    simp [creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 15#5 ((read32Mem s.mem (s.reg 15#5)).signExtend 64)) := by
    have hb1 := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have hram1 := hagree.ram.of_mem_eq (after := next) rfl
    have h0 : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
    simpa [exp, h0, BitVec.add_zero] using
      execute_LOAD4_RAM next s 15#5 15#5 0#12 hb1 hr1 hram1
        (by simpa [h0, BitVec.add_zero] using hwinV)
        (by simpa [h0, BitVec.add_zero] using halV)
        (by simpa [h0, BitVec.add_zero] using hmapV)
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_gpr_expanded m s hagree hboard 2 iLw exp 15#5
      ((read32Mem s.mem (s.reg 15#5)).signExtend 64) hexpand hexec
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := off) (size := 2) (by omega))
    (fun _ => by rw [hpc]; exact hWin.offset (k := off) (size := 4) hoff36)
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad34 hPad35 off 2 (by omega))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad34 hPad35 off 4 hoff36)
    0x439c#16 hread2 (by decide) iLw (dec_lw m hboard) hret
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem step_sw (canRead : Addr → Nat → Bool) (fk : Lantern.Models.Fork)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed fk base s)
    (hImgRead : ∀ p, Within base.toNat (forkTextBytes fk) p → canRead p 1 = true)
    (hPad34 : canRead (base + 34#64) 1 = true) (hPad35 : canRead (base + 35#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (28 + forkShift fk))
    (hwinO : RAMWindow (s.reg 12#5) 4)
    (halO : (s.reg 12#5).toNat % 4 = 0) :
    let s1 := cpuStep s iSw
    ∃ m1, stepScalar.run m = .ok (some iSw) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  let off := 28 + forkShift fk
  have hoff36 : off + 4 ≤ 36 := by cases fk <;> decide
  have htb : off + 2 ≤ forkTextBytes fk := by cases fk <;> decide
  let exp : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 15#5, .Regidx 12#5, 4))
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hBase4 hWin off (by omega) (by cases fk <;> decide)
  have hread2 : readValue s.mem s.pc 2 = 0xc21c#16 := by
    rw [hpc, halfAt_eq_readValue hMem off htb, lh_sw]
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported iSw).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, iSw, exp]
    simp [creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend]
  have h0 : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_store_4_expanded m s hagree hboard 2 iSw 15#5 12#5 0#12 hexpand
      (by simpa [h0, BitVec.add_zero] using hwinO)
      (by simpa [h0, BitVec.add_zero] using halO)
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := off) (size := 2) (by omega))
    (fun _ => by rw [hpc]; exact hWin.offset (k := off) (size := 4) hoff36)
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad34 hPad35 off 2 (by omega))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad34 hPad35 off 4 hoff36)
    0xc21c#16 hread2 (by decide) iSw (dec_sw m hboard) hret
  have hcpu_eq : CPU.mk (cpuAdvance s 2).pc s.regs
      (store32Mem s.mem (s.reg 12#5 + (0#12 : BitVec 12).signExtend 64) ((s.reg 15#5).setWidth 32)) =
      cpuStep s iSw := by
    simp only [h0, BitVec.add_zero]
    rfl
  rw [hcpu_eq] at hagree1
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem step_ret0 (canRead : Addr → Nat → Bool) (fk : Lantern.Models.Fork)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed fk base s)
    (hImgRead : ∀ p, Within base.toNat (forkTextBytes fk) p → canRead p 1 = true)
    (hPad34 : canRead (base + 34#64) 1 = true) (hPad35 : canRead (base + 35#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (30 + forkShift fk)) :
    let s1 := cpuStep s iRet0
    ∃ m1, stepScalar.run m = .ok (some iRet0) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  let off := 30 + forkShift fk
  have hoff36 : off + 4 ≤ 36 := by cases fk <;> decide
  have htb : off + 2 ≤ forkTextBytes fk := by cases fk <;> decide
  let exp : instruction := .Make_instruction_I (.ITYPE (0#12, zreg, .Regidx 10#5, .ADDI))
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hBase4 hWin off (by omega) (by cases fk <;> decide)
  have hread2 : readValue s.mem s.pc 2 = 0x4501#16 := by
    rw [hpc, halfAt_eq_readValue hMem off htb, lh_ret0]
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported iRet0).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, iRet0, exp]
    simp [sign_extend, Sail.BitVec.signExtend]
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 10#5 0#64) := by
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have hz : zreg = .Regidx 0#5 := rfl
    have h0 : s.reg 0#5 = 0#64 := by simp [CPU.reg]
    simpa [exp, hz, h0] using exec_ITYPE next s hr1 0#12 0#5 10#5 .ADDI
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_gpr_expanded m s hagree hboard 2 iRet0 exp 10#5 0#64 hexpand hexec
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := off) (size := 2) (by omega))
    (fun _ => by rw [hpc]; exact hWin.offset (k := off) (size := 4) hoff36)
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad34 hPad35 off 2 (by omega))
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad34 hPad35 off 4 hoff36)
    0x4501#16 hread2 (by decide) iRet0 (dec_ret0 m hboard) hret
  exact ⟨m1, hstep, hboard1, hagree1⟩

private theorem step_ret (canRead : Addr → Nat → Bool) (fk : Lantern.Models.Fork)
    (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : StateAgrees canRead m s) (hboard : ScalarBoard m)
    (hplaced : Placed fk base s)
    (hImgRead : ∀ p, Within base.toNat (forkTextBytes fk) p → canRead p 1 = true)
    (hPad34 : canRead (base + 34#64) 1 = true) (hPad35 : canRead (base + 35#64) 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 (32 + forkShift fk))
    (hra : (s.reg 1#5).toNat % 2 = 0) :
    let s1 := cpuStep s iRet
    ∃ m1, stepScalar.run m = .ok (some iRet) m1 ∧
      ScalarBoard m1 ∧ StateAgrees canRead m1 s1 := by
  have hWin := hplaced.1
  have hBase4 := hplaced.2.1
  have hMem := hplaced.2.2
  let off := 32 + forkShift fk
  have hoff36 : off + 4 ≤ 36 ∨ off = 34 := by cases fk <;> decide
  have htb : off + 2 ≤ forkTextBytes fk := by cases fk <;> decide
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, zreg))
  have hpc2 : s.pc.toNat % 2 = 0 := by
    rw [hpc]; exact pc_mod2_at base hBase4 hWin off (by omega) (by cases fk <;> decide)
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hpc, halfAt_eq_readValue hMem off htb, lh_ret]
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported iRet).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [executeSupported, executeScalar, iRet, exp]
    simp [zeros]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC next (s.reg 1#5)) 0#5 (cpuAdvance s 2).pc) := by
    have hb1 := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
    have hr1 := hagree.regs.next (cpuAdvance s 2).pc
    have hlink : next.regs.get? .nextPC = some (cpuAdvance s 2).pc :=
      lookup_setNextPC m (cpuAdvance s 2).pc
    have hz : zreg = .Regidx 0#5 := rfl
    simpa [exp, hz] using run_JALR_zero next s hr1 hb1 1#5 0#5 (cpuAdvance s 2).pc hlink hra
  obtain ⟨m1, hret, hboard1, hagree1⟩ :=
    retire_jump_expanded m s hagree hboard 2 iRet exp (s.reg 1#5) hexpand hexec
  have hstep := stepScalar_rvc m m1 s hagree hboard hpc2
    (by rw [hpc]; exact hWin.offset (k := off) (size := 2) (by omega))
    (fun ha => by
      rcases hoff36 with h4 | h34
      · rw [hpc]; exact hWin.offset (k := off) (size := 4) h4
      · exfalso
        have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
          rw [hpc, pc_align4_iff base hBase4 hWin off (by omega), h34]; decide
        rw [hna] at ha; exact Bool.false_ne_true ha)
    (fun _ => by rw [hpc]; exact codeSpan_ok hWin hImgRead hPad34 hPad35 off 2 (by omega))
    (fun ha => by
      rcases hoff36 with h4 | h34
      · rw [hpc]; exact codeSpan_ok hWin hImgRead hPad34 hPad35 off 4 h4
      · exfalso
        have hna : is_aligned_vaddr (.Virtaddr s.pc) 4 = false := by
          rw [hpc, pc_align4_iff base hBase4 hWin off (by omega), h34]; decide
        rw [hna] at ha; exact Bool.false_ne_true ha)
    0x8082#16 hread2 (by decide) iRet (dec_ret m hboard) hret
  exact ⟨m1, hstep, hboard1, hagree1⟩

/-! ### Symbolic `cpuStep` Simplification & Epilogue/Loop Proof -/

private theorem cpuPut_reg_ne (s : CPU) (d r : Reg) (v : Addr) (hne : r ≠ d) :
    (cpuPut s d v).reg r = s.reg r := by
  rw [cpuPut_reg]
  by_cases hr0 : r = 0#5
  · subst hr0; simp [CPU.reg]
  · simp [hr0, hne]

private theorem cpuStep_i00 (s : CPU) :
    cpuStep s i00 = cpuPut (cpuAdvance s 2) 13#5 (read64Mem s.mem (s.reg 10#5)) := rfl
private theorem cpuStep_i02 (s : CPU) (fk : Lantern.Models.Fork) :
    cpuStep s (i02 fk) = cpuPut (cpuAdvance s (if fk.number ≤ 1 then 2 else 4)) 14#5
      (BitVec.ofNat 64 (16 * fk.number)) := by
  cases fk <;> rfl
private theorem cpuStep_beqz (s : CPU) :
    cpuStep s iBeqz = { s with pc := if s.reg 14#5 = 0#64 then s.pc + 18#64 else (cpuAdvance s 2).pc } := rfl
private theorem cpuStep_add (s : CPU) :
    cpuStep s iAdd = cpuPut (cpuAdvance s 4) 15#5 (s.reg 11#5 + s.reg 14#5) := rfl
private theorem cpuStep_ld (s : CPU) :
    cpuStep s iLd = cpuPut (cpuAdvance s 2) 15#5 (read64Mem s.mem (s.reg 15#5)) := rfl
private theorem cpuStep_bgeu (s : CPU) :
    cpuStep s iBgeu = { s with pc := if (s.reg 15#5).toNat ≤ (s.reg 13#5).toNat then s.pc + 8#64 else (cpuAdvance s 4).pc } := rfl
private theorem cpuStep_sub16 (s : CPU) :
    cpuStep s iSub16 = cpuPut (cpuAdvance s 2) 14#5 (s.reg 14#5 + 0xfffffffffffffff0#64) := rfl
private theorem cpuStep_jump (s : CPU) :
    cpuStep s iJump = { s with pc := s.pc + 0xfffffffffffffff2#64 } := rfl
private theorem cpuStep_sub8 (s : CPU) :
    cpuStep s iSub8 = cpuPut (cpuAdvance s 2) 14#5 (s.reg 14#5 + 0xfffffffffffffff8#64) := rfl
private theorem cpuStep_lw (s : CPU) :
    cpuStep s iLw = cpuPut (cpuAdvance s 2) 15#5 ((read32Mem s.mem (s.reg 15#5)).signExtend 64) := rfl
private theorem cpuStep_sw (s : CPU) :
    cpuStep s iSw = { cpuAdvance s 2 with mem := store32Mem s.mem (s.reg 12#5) ((s.reg 15#5).setWidth 32) } := rfl
private theorem cpuStep_ret0 (s : CPU) :
    cpuStep s iRet0 = cpuPut (cpuAdvance s 2) 10#5 0#64 := rfl
private theorem cpuStep_ret (s : CPU) :
    cpuStep s iRet = { s with pc := s.reg 1#5 } := rfl

private theorem lp64dPreserved_ne10 (r : Nat) (hr : r ∈ lp64dPreservedRegs) :
    BitVec.ofNat 5 r ≠ 10#5 := by
  simp [lp64dPreservedRegs] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
private theorem lp64dPreserved_ne13 (r : Nat) (hr : r ∈ lp64dPreservedRegs) :
    BitVec.ofNat 5 r ≠ 13#5 := by
  simp [lp64dPreservedRegs] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
private theorem lp64dPreserved_ne14 (r : Nat) (hr : r ∈ lp64dPreservedRegs) :
    BitVec.ofNat 5 r ≠ 14#5 := by
  simp [lp64dPreservedRegs] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
private theorem lp64dPreserved_ne15 (r : Nat) (hr : r ∈ lp64dPreservedRegs) :
    BitVec.ofNat 5 r ≠ 15#5 := by
  simp [lp64dPreservedRegs] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Reference trace of data accesses generated by the loop from fork index `rem`. -/
def loopAccesses (m : Lantern.Reference.Memory) (a : Args) : Nat → List DataAccess
  | 0 => []
  | k + 1 =>
    let epochVal := u64At m a.epoch
    let forkEp := u64At m (a.config + 16 * (k + 1))
    if forkEp ≤ epochVal then
      [⟨false, addr (a.config + 16 * (k + 1)), 8⟩]
    else
      [⟨false, addr (a.config + 16 * (k + 1)), 8⟩] ++ loopAccesses m a k

private theorem loopAccesses_succ (m : Lantern.Reference.Memory) (a : Args) (k : Nat) :
    loopAccesses m a (k + 1) =
      if u64At m (a.config + 16 * (k + 1)) ≤ u64At m a.epoch then
        [⟨false, addr (a.config + 16 * (k + 1)), 8⟩]
      else
        [⟨false, addr (a.config + 16 * (k + 1)), 8⟩] ++ loopAccesses m a k := rfl

/-- Reference count of loop + epilogue instructions starting from `c.beqz` at fork index `rem`. -/
def loopSteps (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat
  | 0 => 6
  | k + 1 =>
    if u64At m (a.config + 16 * (k + 1)) ≤ u64At m a.epoch then 10
    else 6 + loopSteps m a k

private theorem loopSteps_succ (m : Lantern.Reference.Memory) (a : Args) (k : Nat) :
    loopSteps m a (k + 1) =
      if u64At m (a.config + 16 * (k + 1)) ≤ u64At m a.epoch then 10
      else 6 + loopSteps m a k := rfl

private theorem loopSteps_le (m : Lantern.Reference.Memory) (a : Args) :
    ∀ k, loopSteps m a k ≤ 6 * k + 6
  | 0 => by simp [loopSteps]
  | k + 1 => by
    rw [loopSteps_succ]
    split
    · omega
    · have ih := loopSteps_le m a k; omega

private theorem setWidth32_signExtend (v : BitVec 32) :
    (v.signExtend 64).setWidth 32 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    BitVec.getLsbD_signExtend, show i < 64 by omega, ↓reduceIte]

private theorem eval_epilogue (canRead : Addr → Nat → Bool) (fk : Lantern.Models.Fork)
    (eBase : Addr) (mRef : Lantern.Reference.Memory) (a : Args) (verOff : Nat)
    (hverOff_le : verOff ≤ 112) (hverOff_dvd : verOff % 8 = 0)
    (hent : spec.entry mRef a)
    (hrw : ∀ p, canRead p 1 = true → RAMWindow p 1)
    (hreadPerm : ∀ p, spec.readable mRef a p → canRead p 1 = true)
    (hwritePerm : ∀ p, spec.writable mRef a p → canRead p 1 = true)
    (hdataApart : ∀ p, spec.writable mRef a p → ¬Within eBase.toNat (forkTextBytes fk) p)
    (hImgRead : ∀ p, Within eBase.toNat (forkTextBytes fk) p → canRead p 1 = true)
    (hPad34 : canRead (eBase + 34#64) 1 = true) (hPad35 : canRead (eBase + 35#64) 1 = true)
    (mE : SailMachine) (sE : CPU) (s0 : CPU)
    (hagreeE : StateAgrees canRead mE sE) (hboardE : ScalarBoard mE)
    (hplacedE : Placed fk eBase sE)
    (hmemE : ∀ p, sE.mem p = mRef p)
    (hpcE : sE.pc = eBase + BitVec.ofNat 64 (22 + forkShift fk))
    (ha1 : sE.reg 11#5 = addr a.config)
    (ha2 : sE.reg 12#5 = addr a.out)
    (ha4 : sE.reg 14#5 = BitVec.ofNat 64 verOff)
    (hraE : sE.reg 1#5 = s0.reg 1#5)
    (hra0 : (s0.reg 1#5).toNat % 2 = 0)
    (hpresE : ∀ r ∈ lp64dPreservedRegs, sE.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r))
    (hspE : sE.reg 2#5 = s0.reg 2#5) :
    ∃ fSail fCpu evs,
      SailWalk canRead mE sE fSail fCpu evs ∧
      evs.flatMap Contract.Event.accesses =
        [⟨false, addr (a.config + verOff), 4⟩, ⟨true, addr a.out, 4⟩] ∧
      evs.length = 5 ∧
      (∀ ev ∈ evs, ev.sp = s0.reg 2#5) ∧
      (∀ ev ∈ evs, ev.target = none) ∧
      fCpu.pc = s0.reg 1#5 ∧
      (fCpu.reg 10).toNat = 0 ∧
      fCpu.mem = store32Mem mRef (addr a.out) (read32Mem mRef (addr (a.config + verOff))) ∧
      (∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r)) := by
  have hfit_c : Fits a.config configSize := hent.2.2.2.1
  have hc8 : a.config % 8 = 0 := hent.2.2.1
  have hfit_o : Fits a.out 4 := hent.2.2.2.2.2.1
  have ho4 : a.out % 4 = 0 := hent.2.2.2.2.1
  have hfit_v : Fits (a.config + verOff) 4 := by
    unfold Fits at hfit_c ⊢; unfold configSize at hfit_c; omega
  have hmapV : canReadSpan canRead (addr (a.config + verOff)) 4 = true :=
    canReadSpan_of 4 fun j hj => hreadPerm _ (Or.inr (by
      rw [addr_add_nat _ j (by unfold Fits at hfit_v; omega)]
      unfold Within; unfold configSize; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_v; omega)]
      omega))
  have hwinV : RAMWindow (addr (a.config + verOff)) 4 :=
    ramWindow_of_read (by decide) (by unfold Fits at hfit_v; simp [addr]; omega) hrw fun j hj =>
      hreadPerm _ (Or.inr (by
        rw [addr_add_nat _ j (by unfold Fits at hfit_v; omega)]
        unfold Within; unfold configSize; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_v; omega)]
        omega))
  have halV : (addr (a.config + verOff)).toNat % 4 = 0 := by
    rw [addr_toNat_of_lt (by unfold Fits at hfit_v; omega)]
    omega
  have hwinO : RAMWindow (addr a.out) 4 :=
    ramWindow_of_read (by decide) (by unfold Fits at hfit_o; simp [addr]; omega) hrw fun j hj =>
      hwritePerm _ (by
        dsimp only [spec, ComputeForkVersion.spec, writable]
        rw [addr_add_nat _ j (by unfold Fits at hfit_o; omega)]
        unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_o; omega)]
        omega)
  have halO : (addr a.out).toNat % 4 = 0 := by
    rw [addr_toNat_of_lt (by unfold Fits at hfit_o; omega)]
    exact ho4

  -- Step E1: add a5, a1, a4 at +(22 + s)
  obtain ⟨m1, hstep1, hboard1, hagree1_0⟩ :=
    step_add canRead fk mE sE eBase (22 + forkShift fk) (Or.inr rfl)
      hagreeE hboardE hplacedE hImgRead hPad34 hPad35 hpcE
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep sE iAdd := ⟨_, rfl⟩
  have hagree1 : StateAgrees canRead m1 s1 := hs1_eq ▸ hagree1_0
  have hs1_def : s1 = cpuPut (cpuAdvance sE 4) 15#5 (sE.reg 11#5 + sE.reg 14#5) := by
    rw [hs1_eq, cpuStep_add]
  have hs1_pc : s1.pc = eBase + BitVec.ofNat 64 (26 + forkShift fk) := by
    rw [hs1_def, cpuPut_pc]; simp only [cpuAdvance, hpcE, BitVec.add_assoc]
    rw [← BitVec.ofNat_add, show 22 + forkShift fk + 4 = 26 + forkShift fk by omega]
  have hs1_mem : ∀ p, s1.mem p = mRef p := fun p => by
    rw [hs1_def, cpuPut_mem, cpuAdvance_mem]; exact hmemE p
  have hs1_placed : Placed fk eBase s1 :=
    ⟨hplacedE.1, hplacedE.2.1, fun i hi => by rw [hs1_mem, ← hmemE]; exact hplacedE.2.2 i hi⟩
  have hs1_a5 : s1.reg 15#5 = addr (a.config + verOff) := by
    rw [hs1_def, cpuPut_reg]
    simp only [show ¬((15#5 : Reg) = 0) by decide, ↓reduceIte, ha1, ha4, addr, ← BitVec.ofNat_add]
  have hs1_reg_ne : ∀ r : Reg, r ≠ 15#5 → s1.reg r = sE.reg r := fun r hr => by
    rw [hs1_def, cpuPut_reg_ne _ _ _ _ hr]; rfl
  have hs1_a2 : s1.reg 12#5 = addr a.out := by rw [hs1_reg_ne 12#5 (by decide), ha2]
  have hs1_sp : s1.reg 2#5 = s0.reg 2#5 := by rw [hs1_reg_ne 2#5 (by decide), hspE]

  -- Step E2: c.lw a5, 0(a5) at +(26 + s)
  obtain ⟨m2, hstep2, hboard2, hagree2_0⟩ :=
    step_lw canRead fk m1 s1 eBase hagree1 hboard1 hs1_placed hImgRead hPad34 hPad35 hs1_pc
      (by rw [hs1_a5]; exact hwinV) (by rw [hs1_a5]; exact halV) (by rw [hs1_a5]; exact hmapV)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : CPU, s2 = cpuStep s1 iLw := ⟨_, rfl⟩
  have hagree2 : StateAgrees canRead m2 s2 := hs2_eq ▸ hagree2_0
  have hs2_def : s2 = cpuPut (cpuAdvance s1 2) 15#5 ((read32Mem s1.mem (s1.reg 15#5)).signExtend 64) := by
    rw [hs2_eq, cpuStep_lw]
  have hs2_pc : s2.pc = eBase + BitVec.ofNat 64 (28 + forkShift fk) := by
    rw [hs2_def, cpuPut_pc]; simp only [cpuAdvance, hs1_pc, BitVec.add_assoc]
    rw [← BitVec.ofNat_add, show 26 + forkShift fk + 2 = 28 + forkShift fk by omega]
  have hs2_mem : ∀ p, s2.mem p = mRef p := fun p => by
    rw [hs2_def, cpuPut_mem, cpuAdvance_mem]; exact hs1_mem p
  have hs2_placed : Placed fk eBase s2 :=
    ⟨hplacedE.1, hplacedE.2.1, fun i hi => by rw [hs2_mem, ← hmemE]; exact hplacedE.2.2 i hi⟩
  have hs2_a5 : s2.reg 15#5 = (read32Mem mRef (addr (a.config + verOff))).signExtend 64 := by
    rw [hs2_def, cpuPut_reg]
    simp only [show ¬((15#5 : Reg) = 0) by decide, ↓reduceIte, hs1_a5,
      show s1.mem = mRef from funext hs1_mem]
  have hs2_reg_ne : ∀ r : Reg, r ≠ 15#5 → s2.reg r = s1.reg r := fun r hr => by
    rw [hs2_def, cpuPut_reg_ne _ _ _ _ hr]; rfl
  have hs2_a2 : s2.reg 12#5 = addr a.out := by rw [hs2_reg_ne 12#5 (by decide), hs1_a2]
  have hs2_sp : s2.reg 2#5 = s0.reg 2#5 := by rw [hs2_reg_ne 2#5 (by decide), hs1_sp]

  -- Step E3: c.sw a5, 0(a2) at +(28 + s)
  obtain ⟨m3, hstep3, hboard3, hagree3_0⟩ :=
    step_sw canRead fk m2 s2 eBase hagree2 hboard2 hs2_placed hImgRead hPad34 hPad35 hs2_pc
      (by rw [hs2_a2]; exact hwinO) (by rw [hs2_a2]; exact halO)
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : CPU, s3 = cpuStep s2 iSw := ⟨_, rfl⟩
  have hagree3 : StateAgrees canRead m3 s3 := hs3_eq ▸ hagree3_0
  have hs3_def : s3 = { cpuAdvance s2 2 with mem := store32Mem s2.mem (s2.reg 12#5) ((s2.reg 15#5).setWidth 32) } := by
    rw [hs3_eq, cpuStep_sw]
  have hs3_pc : s3.pc = eBase + BitVec.ofNat 64 (30 + forkShift fk) := by
    rw [hs3_def]; simp only [cpuAdvance, hs2_pc, BitVec.add_assoc]
    rw [← BitVec.ofNat_add, show 28 + forkShift fk + 2 = 30 + forkShift fk by omega]
  have hs3_mem : s3.mem = store32Mem mRef (addr a.out) (read32Mem mRef (addr (a.config + verOff))) := by
    rw [hs3_def, hs2_a2, hs2_a5, setWidth32_signExtend, show s2.mem = mRef from funext hs2_mem]
  have hs3_placed : Placed fk eBase s3 := by
    refine ⟨hplacedE.1, hplacedE.2.1, fun i hi => ?_⟩
    rw [hs3_mem, store32Mem_outside mRef a.out _ hfit_o _ (fun hw => by
      apply hdataApart _ hw
      unfold Within
      have hnw := hplacedE.1.noWrap
      have htb : forkTextBytes fk ≤ 36 := by cases fk <;> decide
      have hlt64 : i < 2 ^ 64 := by omega
      have hsum : eBase.toNat + i < 2 ^ 64 := by omega
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt hsum]
      omega)]
    rw [← hmemE]; exact hplacedE.2.2 i hi
  have hs3_reg : ∀ r : Reg, s3.reg r = s2.reg r := fun _ => by rw [hs3_def]; rfl
  have hs3_sp : s3.reg 2#5 = s0.reg 2#5 := by rw [hs3_reg, hs2_sp]

  -- Step E4: c.li a0, 0 at +(30 + s)
  obtain ⟨m4, hstep4, hboard4, hagree4_0⟩ :=
    step_ret0 canRead fk m3 s3 eBase hagree3 hboard3 hs3_placed hImgRead hPad34 hPad35 hs3_pc
  obtain ⟨s4, hs4_eq⟩ : ∃ s4 : CPU, s4 = cpuStep s3 iRet0 := ⟨_, rfl⟩
  have hagree4 : StateAgrees canRead m4 s4 := hs4_eq ▸ hagree4_0
  have hs4_def : s4 = cpuPut (cpuAdvance s3 2) 10#5 0#64 := by rw [hs4_eq, cpuStep_ret0]
  have hs4_pc : s4.pc = eBase + BitVec.ofNat 64 (32 + forkShift fk) := by
    rw [hs4_def, cpuPut_pc]; simp only [cpuAdvance, hs3_pc, BitVec.add_assoc]
    rw [← BitVec.ofNat_add, show 30 + forkShift fk + 2 = 32 + forkShift fk by omega]
  have hs4_mem : s4.mem = s3.mem := by rw [hs4_def, cpuPut_mem, cpuAdvance_mem]
  have hs4_placed : Placed fk eBase s4 :=
    ⟨hs3_placed.1, hs3_placed.2.1, fun i hi => by rw [hs4_mem]; exact hs3_placed.2.2 i hi⟩
  have hs4_a0 : s4.reg 10#5 = 0#64 := by
    rw [hs4_def, cpuPut_reg]; simp
  have hs4_reg_ne : ∀ r : Reg, r ≠ 10#5 → s4.reg r = s3.reg r := fun r hr => by
    rw [hs4_def, cpuPut_reg_ne _ _ _ _ hr]; rfl
  have hs4_sp : s4.reg 2#5 = s0.reg 2#5 := by rw [hs4_reg_ne 2#5 (by decide), hs3_sp]
  have hs4_ra_eq : s4.reg 1#5 = sE.reg 1#5 := by
    rw [hs4_reg_ne 1#5 (by decide), hs3_reg, hs2_reg_ne 1#5 (by decide), hs1_reg_ne 1#5 (by decide)]
  have hs4_ra : (s4.reg 1#5).toNat % 2 = 0 := by rw [hs4_ra_eq, hraE]; exact hra0

  -- Step E5: c.jr ra at +(32 + s)
  obtain ⟨fSail, hstep5, _hboard5, hagree5_0⟩ :=
    step_ret canRead fk m4 s4 eBase hagree4 hboard4 hs4_placed hImgRead hPad34 hPad35 hs4_pc hs4_ra
  obtain ⟨fCpu, hfCpu_eq⟩ : ∃ fCpu : CPU, fCpu = cpuStep s4 iRet := ⟨_, rfl⟩
  have hagree5 : StateAgrees canRead fSail fCpu := hfCpu_eq ▸ hagree5_0
  have hfCpu_def : fCpu = { s4 with pc := s4.reg 1#5 } := by rw [hfCpu_eq, cpuStep_ret]

  let evs : List Contract.Event :=
    [⟨sE.pc, sE.reg 2#5, dataAccessesAt sE iAdd, none⟩,
     ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 iLw, none⟩,
     ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iSw, none⟩,
     ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 iRet0, none⟩,
     ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 iRet, none⟩]
  have hwalk : SailWalk canRead mE sE fSail fCpu evs :=
    .step rfl hstep1 hs1_eq hagree1
      (.step rfl hstep2 hs2_eq hagree2
        (.step rfl hstep3 hs3_eq hagree3
          (.step rfl hstep4 hs4_eq hagree4
            (.last rfl hstep5 hfCpu_eq hagree5))))
  have hacc : evs.flatMap Contract.Event.accesses =
      [⟨false, addr (a.config + verOff), 4⟩, ⟨true, addr a.out, 4⟩] := by
    dsimp only [evs]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, dataAccessesAt,
      hs1_a5, hs2_a2, List.nil_append, List.cons_append]
  have hlen : evs.length = 5 := rfl
  have hsp : ∀ ev ∈ evs, ev.sp = s0.reg 2#5 := by
    intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl
    · exact hspE
    · exact hs1_sp
    · exact hs2_sp
    · exact hs3_sp
    · exact hs4_sp
  have htgt : ∀ ev ∈ evs, ev.target = none := by
    intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl <;> rfl
  have hf_pc : fCpu.pc = s0.reg 1#5 := by
    rw [hfCpu_def, hs4_ra_eq, hraE]
  have hf_a0 : (fCpu.reg 10).toNat = 0 := by
    rw [hfCpu_def]; change (s4.reg 10#5).toNat = 0; rw [hs4_a0]; rfl
  have hf_mem : fCpu.mem = store32Mem mRef (addr a.out) (read32Mem mRef (addr (a.config + verOff))) := by
    rw [hfCpu_def]; exact hs4_mem.trans hs3_mem
  have hf_pres : ∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r) := by
    intro r hr
    rw [hfCpu_def]
    change s4.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r)
    rw [hs4_reg_ne _ (lp64dPreserved_ne10 r hr), hs3_reg,
      hs2_reg_ne _ (lp64dPreserved_ne15 r hr), hs1_reg_ne _ (lp64dPreserved_ne15 r hr)]
    exact hpresE r hr
  exact ⟨fSail, fCpu, evs, hwalk, hacc, hlen, hsp, htgt, hf_pc, hf_a0, hf_mem, hf_pres⟩

private theorem loopStep (canRead : Addr → Nat → Bool) (fk : Lantern.Models.Fork)
    (eBase : Addr) (mRef : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry mRef a)
    (hrw : ∀ p, canRead p 1 = true → RAMWindow p 1)
    (hreadPerm : ∀ p, spec.readable mRef a p → canRead p 1 = true)
    (hwritePerm : ∀ p, spec.writable mRef a p → canRead p 1 = true)
    (hdataApart : ∀ p, spec.writable mRef a p → ¬Within eBase.toNat (forkTextBytes fk) p)
    (hImgRead : ∀ p, Within eBase.toNat (forkTextBytes fk) p → canRead p 1 = true)
    (hPad34 : canRead (eBase + 34#64) 1 = true) (hPad35 : canRead (eBase + 35#64) 1 = true)
    (s0 : CPU) :
    ∀ rem : Nat, rem ≤ fk.number →
    ∀ (mL : SailMachine) (sL : CPU),
      StateAgrees canRead mL sL → ScalarBoard mL → Placed fk eBase sL →
      (∀ p, sL.mem p = mRef p) →
      sL.pc = eBase + BitVec.ofNat 64 (4 + forkShift fk) →
      sL.reg 11#5 = addr a.config →
      sL.reg 12#5 = addr a.out →
      sL.reg 13#5 = BitVec.ofNat 64 (u64At mRef a.epoch) →
      sL.reg 14#5 = BitVec.ofNat 64 (16 * rem) →
      sL.reg 1#5 = s0.reg 1#5 →
      (s0.reg 1#5).toNat % 2 = 0 →
      (∀ r ∈ lp64dPreservedRegs, sL.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r)) →
      sL.reg 2#5 = s0.reg 2#5 →
      ∃ fSail fCpu evs,
        SailWalk canRead mL sL fSail fCpu evs ∧
        evs.flatMap Contract.Event.accesses =
          loopAccesses mRef a rem ++
          [⟨false, addr (a.config + selectedVersionOffset mRef a.config (u64At mRef a.epoch) rem), 4⟩,
           ⟨true, addr a.out, 4⟩] ∧
        evs.length = loopSteps mRef a rem ∧
        (∀ ev ∈ evs, ev.sp = s0.reg 2#5) ∧
        (∀ ev ∈ evs, ev.target = none) ∧
        fCpu.pc = s0.reg 1#5 ∧
        (fCpu.reg 10).toNat = 0 ∧
        fCpu.mem = store32Mem mRef (addr a.out)
          (read32Mem mRef (addr (a.config + selectedVersionOffset mRef a.config (u64At mRef a.epoch) rem))) ∧
        (∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r))
  | 0, _, mL, sL, hagreeL, hboardL, hplacedL, hmemL, hpcL, ha1, ha2, _ha3, ha4, hraL, hra0, hpresL, hspL => by
    obtain ⟨m1, hstep1, hboard1, hagree1_0⟩ :=
      step_beqz canRead fk mL sL eBase hagreeL hboardL hplacedL hImgRead hPad34 hPad35 hpcL
    obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep sL iBeqz := ⟨_, rfl⟩
    have hagree1 : StateAgrees canRead m1 s1 := hs1_eq ▸ hagree1_0
    have hs1_def : s1 = { sL with pc := if sL.reg 14#5 = 0#64 then sL.pc + 18#64 else (cpuAdvance sL 2).pc } := by
      rw [hs1_eq, cpuStep_beqz]
    have ha4z : sL.reg 14#5 = 0#64 := by rw [ha4]
    have hs1_pc : s1.pc = eBase + BitVec.ofNat 64 (22 + forkShift fk) := by
      rw [hs1_def]; simp only [ha4z, ↓reduceIte, hpcL, BitVec.add_assoc]
      rw [← BitVec.ofNat_add, show 4 + forkShift fk + 18 = 22 + forkShift fk by omega]
    have hs1_mem : ∀ p, s1.mem p = mRef p := fun p => by rw [hs1_def]; exact hmemL p
    have hs1_placed : Placed fk eBase s1 :=
      ⟨hplacedL.1, hplacedL.2.1, fun i hi => by rw [hs1_mem, ← hmemL]; exact hplacedL.2.2 i hi⟩
    have hs1_reg : ∀ r : Reg, s1.reg r = sL.reg r := fun _ => by rw [hs1_def]; rfl
    obtain ⟨fSail, fCpu, evsE, hwalkE, haccE, hlenE, hspE, htgtE, hpcE, ha0E, hmemE, hpresE⟩ :=
      eval_epilogue canRead fk eBase mRef a 0 (by omega) (by decide) hent
        hrw hreadPerm hwritePerm hdataApart hImgRead hPad34 hPad35 m1 s1 s0
        hagree1 hboard1 hs1_placed hs1_mem hs1_pc
        (by rw [hs1_reg]; exact ha1) (by rw [hs1_reg]; exact ha2)
        (by rw [hs1_reg]; exact ha4) (by rw [hs1_reg]; exact hraL) hra0
        (fun r hr => by rw [hs1_reg]; exact hpresL r hr) (by rw [hs1_reg]; exact hspL)
    have hwalk : SailWalk canRead mL sL fSail fCpu (⟨sL.pc, sL.reg 2#5, dataAccessesAt sL iBeqz, none⟩ :: evsE) :=
      .step rfl hstep1 hs1_eq hagree1 hwalkE
    refine ⟨fSail, fCpu, _, hwalk, ?_, ?_, ?_, ?_, hpcE, ha0E, ?_, hpresE⟩
    · simp only [List.flatMap_cons, dataAccessesAt, List.nil_append, loopAccesses, selectedVersionOffset]
      exact haccE
    · simp only [List.length_cons, hlenE, loopSteps]
    · intro ev hev
      simp only [List.mem_cons] at hev
      rcases hev with rfl | hev
      · exact hspL
      · exact hspE ev hev
    · intro ev hev
      simp only [List.mem_cons] at hev
      rcases hev with rfl | hev
      · rfl
      · exact htgtE ev hev
    · simpa [selectedVersionOffset] using hmemE
  | rem + 1, hrem, mL, sL, hagreeL, hboardL, hplacedL, hmemL, hpcL, ha1, ha2, ha3, ha4, hraL, hra0, hpresL, hspL => by
    have hfk7 : fk.number ≤ 7 := by cases fk <;> decide
    have hrem_pos : 16 * (rem + 1) ≠ 0 := by omega
    have hrem_lt : 16 * (rem + 1) < 2 ^ 64 := by omega
    have hfit_c : Fits a.config configSize := hent.2.2.2.1
    have hc8 : a.config % 8 = 0 := hent.2.2.1
    have hfit_k : Fits (a.config + 16 * (rem + 1)) 8 := by
      unfold Fits at hfit_c ⊢; unfold configSize at hfit_c; omega
    have hmapC : canReadSpan canRead (addr (a.config + 16 * (rem + 1))) 8 = true :=
      canReadSpan_of 8 fun j hj => hreadPerm _ (Or.inr (by
        rw [addr_add_nat _ j (by unfold Fits at hfit_k; omega)]
        unfold Within; unfold configSize; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_k; omega)]
        omega))
    have hwinC : RAMWindow (addr (a.config + 16 * (rem + 1))) 8 :=
      ramWindow_of_read (by decide) (by unfold Fits at hfit_k; simp [addr]; omega) hrw fun j hj =>
        hreadPerm _ (Or.inr (by
          rw [addr_add_nat _ j (by unfold Fits at hfit_k; omega)]
          unfold Within; unfold configSize; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_k; omega)]
          omega))
    have halC : (addr (a.config + 16 * (rem + 1))).toNat % 8 = 0 := by
      rw [addr_toNat_of_lt (by unfold Fits at hfit_k; omega)]
      omega

    -- Step L1: c.beqz a4, +18
    obtain ⟨m1, hstep1, hboard1, hagree1_0⟩ :=
      step_beqz canRead fk mL sL eBase hagreeL hboardL hplacedL hImgRead hPad34 hPad35 hpcL
    obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep sL iBeqz := ⟨_, rfl⟩
    have hagree1 : StateAgrees canRead m1 s1 := hs1_eq ▸ hagree1_0
    have hs1_def : s1 = { sL with pc := if sL.reg 14#5 = 0#64 then sL.pc + 18#64 else (cpuAdvance sL 2).pc } := by
      rw [hs1_eq, cpuStep_beqz]
    have ha4_nz : sL.reg 14#5 ≠ 0#64 := by
      rw [ha4]; intro h0
      have := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt] at this
      omega
    have hs1_pc : s1.pc = eBase + BitVec.ofNat 64 (6 + forkShift fk) := by
      rw [hs1_def]; simp only [ha4_nz, ↓reduceIte, cpuAdvance, hpcL, BitVec.add_assoc]
      rw [← BitVec.ofNat_add, show 4 + forkShift fk + 2 = 6 + forkShift fk by omega]
    have hs1_mem : ∀ p, s1.mem p = mRef p := fun p => by rw [hs1_def]; exact hmemL p
    have hs1_placed : Placed fk eBase s1 :=
      ⟨hplacedL.1, hplacedL.2.1, fun i hi => by rw [hs1_mem, ← hmemL]; exact hplacedL.2.2 i hi⟩
    have hs1_reg : ∀ r : Reg, s1.reg r = sL.reg r := fun _ => by rw [hs1_def]; rfl

    -- Step L2: add a5, a1, a4
    obtain ⟨m2, hstep2, hboard2, hagree2_0⟩ :=
      step_add canRead fk m1 s1 eBase (6 + forkShift fk) (Or.inl rfl)
        hagree1 hboard1 hs1_placed hImgRead hPad34 hPad35 hs1_pc
    obtain ⟨s2, hs2_eq⟩ : ∃ s2 : CPU, s2 = cpuStep s1 iAdd := ⟨_, rfl⟩
    have hagree2 : StateAgrees canRead m2 s2 := hs2_eq ▸ hagree2_0
    have hs2_def : s2 = cpuPut (cpuAdvance s1 4) 15#5 (s1.reg 11#5 + s1.reg 14#5) := by
      rw [hs2_eq, cpuStep_add]
    have hs2_pc : s2.pc = eBase + BitVec.ofNat 64 (10 + forkShift fk) := by
      rw [hs2_def, cpuPut_pc]; simp only [cpuAdvance, hs1_pc, BitVec.add_assoc]
      rw [← BitVec.ofNat_add, show 6 + forkShift fk + 4 = 10 + forkShift fk by omega]
    have hs2_mem : ∀ p, s2.mem p = mRef p := fun p => by
      rw [hs2_def, cpuPut_mem, cpuAdvance_mem]; exact hs1_mem p
    have hs2_placed : Placed fk eBase s2 :=
      ⟨hplacedL.1, hplacedL.2.1, fun i hi => by rw [hs2_mem, ← hmemL]; exact hplacedL.2.2 i hi⟩
    have hs2_a5 : s2.reg 15#5 = addr (a.config + 16 * (rem + 1)) := by
      rw [hs2_def, cpuPut_reg]
      simp only [show ¬((15#5 : Reg) = 0) by decide, ↓reduceIte, hs1_reg, ha1, ha4, addr, ← BitVec.ofNat_add]
    have hs2_reg_ne : ∀ r : Reg, r ≠ 15#5 → s2.reg r = s1.reg r := fun r hr => by
      rw [hs2_def, cpuPut_reg_ne _ _ _ _ hr]; rfl

    -- Step L3: c.ld a5, 0(a5)
    obtain ⟨m3, hstep3, hboard3, hagree3_0⟩ :=
      step_ld canRead fk m2 s2 eBase hagree2 hboard2 hs2_placed hImgRead hPad34 hPad35 hs2_pc
        (by rw [hs2_a5]; exact hwinC) (by rw [hs2_a5]; exact halC) (by rw [hs2_a5]; exact hmapC)
    obtain ⟨s3, hs3_eq⟩ : ∃ s3 : CPU, s3 = cpuStep s2 iLd := ⟨_, rfl⟩
    have hagree3 : StateAgrees canRead m3 s3 := hs3_eq ▸ hagree3_0
    have hs3_def : s3 = cpuPut (cpuAdvance s2 2) 15#5 (read64Mem s2.mem (s2.reg 15#5)) := by
      rw [hs3_eq, cpuStep_ld]
    have hs3_pc : s3.pc = eBase + BitVec.ofNat 64 (12 + forkShift fk) := by
      rw [hs3_def, cpuPut_pc]; simp only [cpuAdvance, hs2_pc, BitVec.add_assoc]
      rw [← BitVec.ofNat_add, show 10 + forkShift fk + 2 = 12 + forkShift fk by omega]
    have hs3_mem : ∀ p, s3.mem p = mRef p := fun p => by
      rw [hs3_def, cpuPut_mem, cpuAdvance_mem]; exact hs2_mem p
    have hs3_placed : Placed fk eBase s3 :=
      ⟨hplacedL.1, hplacedL.2.1, fun i hi => by rw [hs3_mem, ← hmemL]; exact hplacedL.2.2 i hi⟩
    have hs3_a5 : s3.reg 15#5 = BitVec.ofNat 64 (u64At mRef (a.config + 16 * (rem + 1))) := by
      rw [hs3_def, cpuPut_reg]
      simp only [show ¬((15#5 : Reg) = 0) by decide, ↓reduceIte, hs2_a5,
        show s2.mem = mRef from funext hs2_mem]
      exact read64Mem_eq_ofNat_u64At mRef (a.config + 16 * (rem + 1)) hfit_k
    have hs3_reg_ne : ∀ r : Reg, r ≠ 15#5 → s3.reg r = s2.reg r := fun r hr => by
      rw [hs3_def, cpuPut_reg_ne _ _ _ _ hr]; rfl
    have hs3_a3 : s3.reg 13#5 = BitVec.ofNat 64 (u64At mRef a.epoch) := by
      rw [hs3_reg_ne 13#5 (by decide), hs2_reg_ne 13#5 (by decide), hs1_reg]; exact ha3
    have hs3_a4 : s3.reg 14#5 = BitVec.ofNat 64 (16 * (rem + 1)) := by
      rw [hs3_reg_ne 14#5 (by decide), hs2_reg_ne 14#5 (by decide), hs1_reg]; exact ha4
    have hs3_a1 : s3.reg 11#5 = addr a.config := by
      rw [hs3_reg_ne 11#5 (by decide), hs2_reg_ne 11#5 (by decide), hs1_reg]; exact ha1
    have hs3_a2 : s3.reg 12#5 = addr a.out := by
      rw [hs3_reg_ne 12#5 (by decide), hs2_reg_ne 12#5 (by decide), hs1_reg]; exact ha2
    have hs3_sp : s3.reg 2#5 = s0.reg 2#5 := by
      rw [hs3_reg_ne 2#5 (by decide), hs2_reg_ne 2#5 (by decide), hs1_reg]; exact hspL
    have hs3_ra : s3.reg 1#5 = s0.reg 1#5 := by
      rw [hs3_reg_ne 1#5 (by decide), hs2_reg_ne 1#5 (by decide), hs1_reg]; exact hraL
    have hs3_pres : ∀ r ∈ lp64dPreservedRegs, s3.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r) := fun r hr => by
      rw [hs3_reg_ne _ (lp64dPreserved_ne15 r hr), hs2_reg_ne _ (lp64dPreserved_ne15 r hr), hs1_reg]
      exact hpresL r hr

    -- Step L4: bgeu a3, a5, +8
    obtain ⟨m4, hstep4, hboard4, hagree4_0⟩ :=
      step_bgeu canRead fk m3 s3 eBase hagree3 hboard3 hs3_placed hImgRead hPad34 hPad35 hs3_pc
    obtain ⟨s4, hs4_eq⟩ : ∃ s4 : CPU, s4 = cpuStep s3 iBgeu := ⟨_, rfl⟩
    have hagree4 : StateAgrees canRead m4 s4 := hs4_eq ▸ hagree4_0
    have hs4_def : s4 = { s3 with pc := if (s3.reg 15#5).toNat ≤ (s3.reg 13#5).toNat then s3.pc + 8#64 else (cpuAdvance s3 4).pc } := by
      rw [hs4_eq, cpuStep_bgeu]
    have hs4_mem : ∀ p, s4.mem p = mRef p := fun p => by rw [hs4_def]; exact hs3_mem p
    have hs4_placed : Placed fk eBase s4 :=
      ⟨hplacedL.1, hplacedL.2.1, fun i hi => by rw [hs4_mem, ← hmemL]; exact hplacedL.2.2 i hi⟩
    have hs4_reg : ∀ r : Reg, s4.reg r = s3.reg r := fun _ => by rw [hs4_def]; rfl
    have hcmp_iff : (s3.reg 15#5).toNat ≤ (s3.reg 13#5).toNat ↔
        u64At mRef (a.config + 16 * (rem + 1)) ≤ u64At mRef a.epoch := by
      rw [hs3_a5, hs3_a3, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (ComputeForkVersion.u64At_lt mRef (a.config + 16 * (rem + 1))),
        Nat.mod_eq_of_lt (ComputeForkVersion.u64At_lt mRef a.epoch)]

    by_cases hle : u64At mRef (a.config + 16 * (rem + 1)) ≤ u64At mRef a.epoch
    · have hcmp : (s3.reg 15#5).toNat ≤ (s3.reg 13#5).toNat := hcmp_iff.mpr hle
      have hs4_pc : s4.pc = eBase + BitVec.ofNat 64 (20 + forkShift fk) := by
        rw [hs4_def]; simp only [hcmp, ↓reduceIte, hs3_pc, BitVec.add_assoc]
        rw [← BitVec.ofNat_add, show 12 + forkShift fk + 8 = 20 + forkShift fk by omega]
      obtain ⟨m5, hstep5, hboard5, hagree5_0⟩ :=
        step_sub8 canRead fk m4 s4 eBase hagree4 hboard4 hs4_placed hImgRead hPad34 hPad35 hs4_pc
      obtain ⟨s5, hs5_eq⟩ : ∃ s5 : CPU, s5 = cpuStep s4 iSub8 := ⟨_, rfl⟩
      have hagree5 : StateAgrees canRead m5 s5 := hs5_eq ▸ hagree5_0
      have hs5_def : s5 = cpuPut (cpuAdvance s4 2) 14#5 (s4.reg 14#5 + 0xfffffffffffffff8#64) := by
        rw [hs5_eq, cpuStep_sub8]
      have hs5_pc : s5.pc = eBase + BitVec.ofNat 64 (22 + forkShift fk) := by
        rw [hs5_def, cpuPut_pc]; simp only [cpuAdvance, hs4_pc, BitVec.add_assoc]
        rw [← BitVec.ofNat_add, show 20 + forkShift fk + 2 = 22 + forkShift fk by omega]
      have hs5_mem : ∀ p, s5.mem p = mRef p := fun p => by
        rw [hs5_def, cpuPut_mem, cpuAdvance_mem]; exact hs4_mem p
      have hs5_placed : Placed fk eBase s5 :=
        ⟨hplacedL.1, hplacedL.2.1, fun i hi => by rw [hs5_mem, ← hmemL]; exact hplacedL.2.2 i hi⟩
      have hs5_a4 : s5.reg 14#5 = BitVec.ofNat 64 (16 * (rem + 1) - 8) := by
        rw [hs5_def, cpuPut_reg]
        simp only [show ¬((14#5 : Reg) = 0) by decide, ↓reduceIte, hs4_reg, hs3_a4]
        have hneg8 : (0xfffffffffffffff8#64 : BitVec 64).toNat = 2 ^ 64 - 8 := rfl
        have hlt8 : 16 * (rem + 1) - 8 < 2 ^ 64 := by omega
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, hneg8, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hrem_lt, Nat.mod_eq_of_lt hlt8]
        omega
      have hs5_reg_ne : ∀ r : Reg, r ≠ 14#5 → s5.reg r = s4.reg r := fun r hr => by
        rw [hs5_def, cpuPut_reg_ne _ _ _ _ hr]; rfl
      obtain ⟨fSail, fCpu, evsE, hwalkE, haccE, hlenE, hspE, htgtE, hpcE, ha0E, hmemE, hpresE⟩ :=
        eval_epilogue canRead fk eBase mRef a (16 * (rem + 1) - 8) (by omega) (by omega) hent
          hrw hreadPerm hwritePerm hdataApart hImgRead hPad34 hPad35 m5 s5 s0
          hagree5 hboard5 hs5_placed hs5_mem hs5_pc
          (by rw [hs5_reg_ne 11#5 (by decide), hs4_reg]; exact hs3_a1)
          (by rw [hs5_reg_ne 12#5 (by decide), hs4_reg]; exact hs3_a2)
          hs5_a4
          (by rw [hs5_reg_ne 1#5 (by decide), hs4_reg]; exact hs3_ra) hra0
          (fun r hr => by rw [hs5_reg_ne _ (lp64dPreserved_ne14 r hr), hs4_reg]; exact hs3_pres r hr)
          (by rw [hs5_reg_ne 2#5 (by decide), hs4_reg]; exact hs3_sp)
      have hwalk : SailWalk canRead mL sL fSail fCpu
          (⟨sL.pc, sL.reg 2#5, dataAccessesAt sL iBeqz, none⟩ ::
           ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 iAdd, none⟩ ::
           ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iLd, none⟩ ::
           ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 iBgeu, none⟩ ::
           ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 iSub8, none⟩ :: evsE) :=
        .step rfl hstep1 hs1_eq hagree1
          (.step rfl hstep2 hs2_eq hagree2
            (.step rfl hstep3 hs3_eq hagree3
              (.step rfl hstep4 hs4_eq hagree4
                (.step rfl hstep5 hs5_eq hagree5 hwalkE))))
      have hsel : selectedVersionOffset mRef a.config (u64At mRef a.epoch) (rem + 1) = 16 * (rem + 1) - 8 := by
        simp [selectedVersionOffset, hle]
      refine ⟨fSail, fCpu, _, hwalk, ?_, ?_, ?_, ?_, hpcE, ha0E, ?_, hpresE⟩
      · simp only [List.flatMap_cons, dataAccessesAt, hs2_a5, List.nil_append, List.cons_append]
        rw [loopAccesses_succ]; simp only [hle, ↓reduceIte, hsel]
        simpa using haccE
      · simp only [List.length_cons, hlenE]
        rw [loopSteps_succ]; simp only [hle, ↓reduceIte]
      · intro ev hev
        simp only [List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | hev
        · exact hspL
        · rw [hs1_reg]; exact hspL
        · rw [hs2_reg_ne 2#5 (by decide), hs1_reg]; exact hspL
        · exact hs3_sp
        · rw [hs4_reg]; exact hs3_sp
        · exact hspE ev hev
      · intro ev hev
        simp only [List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | hev
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · exact htgtE ev hev
      · rw [hsel]; exact hmemE
    · have hcmp : ¬((s3.reg 15#5).toNat ≤ (s3.reg 13#5).toNat) := mt hcmp_iff.mp hle
      have hs4_pc : s4.pc = eBase + BitVec.ofNat 64 (16 + forkShift fk) := by
        rw [hs4_def]; simp only [hcmp, ↓reduceIte, cpuAdvance, hs3_pc, BitVec.add_assoc]
        rw [← BitVec.ofNat_add, show 12 + forkShift fk + 4 = 16 + forkShift fk by omega]
      obtain ⟨m5, hstep5, hboard5, hagree5_0⟩ :=
        step_sub16 canRead fk m4 s4 eBase hagree4 hboard4 hs4_placed hImgRead hPad34 hPad35 hs4_pc
      obtain ⟨s5, hs5_eq⟩ : ∃ s5 : CPU, s5 = cpuStep s4 iSub16 := ⟨_, rfl⟩
      have hagree5 : StateAgrees canRead m5 s5 := hs5_eq ▸ hagree5_0
      have hs5_def : s5 = cpuPut (cpuAdvance s4 2) 14#5 (s4.reg 14#5 + 0xfffffffffffffff0#64) := by
        rw [hs5_eq, cpuStep_sub16]
      have hs5_pc : s5.pc = eBase + BitVec.ofNat 64 (18 + forkShift fk) := by
        rw [hs5_def, cpuPut_pc]; simp only [cpuAdvance, hs4_pc, BitVec.add_assoc]
        rw [← BitVec.ofNat_add, show 16 + forkShift fk + 2 = 18 + forkShift fk by omega]
      have hs5_mem : ∀ p, s5.mem p = mRef p := fun p => by
        rw [hs5_def, cpuPut_mem, cpuAdvance_mem]; exact hs4_mem p
      have hs5_placed : Placed fk eBase s5 :=
        ⟨hplacedL.1, hplacedL.2.1, fun i hi => by rw [hs5_mem, ← hmemL]; exact hplacedL.2.2 i hi⟩
      have hs5_a4 : s5.reg 14#5 = BitVec.ofNat 64 (16 * rem) := by
        rw [hs5_def, cpuPut_reg]
        simp only [show ¬((14#5 : Reg) = 0) by decide, ↓reduceIte, hs4_reg, hs3_a4]
        have hneg16 : (0xfffffffffffffff0#64 : BitVec 64).toNat = 2 ^ 64 - 16 := rfl
        have hlt16 : 16 * rem < 2 ^ 64 := by omega
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, hneg16, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hrem_lt, Nat.mod_eq_of_lt hlt16]
        omega
      have hs5_reg_ne : ∀ r : Reg, r ≠ 14#5 → s5.reg r = s4.reg r := fun r hr => by
        rw [hs5_def, cpuPut_reg_ne _ _ _ _ hr]; rfl

      obtain ⟨m6, hstep6, hboard6, hagree6_0⟩ :=
        step_jump canRead fk m5 s5 eBase hagree5 hboard5 hs5_placed hImgRead hPad34 hPad35 hs5_pc
      obtain ⟨s6, hs6_eq⟩ : ∃ s6 : CPU, s6 = cpuStep s5 iJump := ⟨_, rfl⟩
      have hagree6 : StateAgrees canRead m6 s6 := hs6_eq ▸ hagree6_0
      have hs6_def : s6 = { s5 with pc := s5.pc + 0xfffffffffffffff2#64 } := by
        rw [hs6_eq, cpuStep_jump]
      have hs6_pc : s6.pc = eBase + BitVec.ofNat 64 (4 + forkShift fk) := by
        have hstepOff : BitVec.ofNat 64 (18 + forkShift fk) + 0xfffffffffffffff2#64 =
            BitVec.ofNat 64 (4 + forkShift fk) := by
          cases fk <;> decide
        rw [hs6_def]; simp only [hs5_pc, BitVec.add_assoc, hstepOff]
      have hs6_mem : ∀ p, s6.mem p = mRef p := fun p => by rw [hs6_def]; exact hs5_mem p
      have hs6_placed : Placed fk eBase s6 :=
        ⟨hplacedL.1, hplacedL.2.1, fun i hi => by rw [hs6_mem, ← hmemL]; exact hplacedL.2.2 i hi⟩
      have hs6_reg : ∀ r : Reg, s6.reg r = s5.reg r := fun r => by rw [hs6_def]; simp only [CPU.reg]

      have hrec := loopStep canRead fk eBase mRef a hent hrw hreadPerm hwritePerm hdataApart hImgRead hPad34 hPad35
          s0 rem (by omega) m6 s6 hagree6 hboard6 hs6_placed hs6_mem hs6_pc
          (by rw [hs6_reg, hs5_reg_ne 11#5 (by decide), hs4_reg]; exact hs3_a1)
          (by rw [hs6_reg, hs5_reg_ne 12#5 (by decide), hs4_reg]; exact hs3_a2)
          (by rw [hs6_reg, hs5_reg_ne 13#5 (by decide), hs4_reg]; exact hs3_a3)
          (by rw [hs6_reg]; exact hs5_a4)
          (by rw [hs6_reg, hs5_reg_ne 1#5 (by decide), hs4_reg]; exact hs3_ra) hra0
          (fun r hr => by rw [hs6_reg, hs5_reg_ne _ (lp64dPreserved_ne14 r hr), hs4_reg]; exact hs3_pres r hr)
          (by rw [hs6_reg, hs5_reg_ne 2#5 (by decide), hs4_reg]; exact hs3_sp)
      rcases hrec with ⟨fSail, fCpu, evsR, hwalkR, haccR, hlenR, hspR, htgtR, hpcR, ha0R, hmemR, hpresR⟩
      have hwalk : SailWalk canRead mL sL fSail fCpu
          (⟨sL.pc, sL.reg 2#5, dataAccessesAt sL iBeqz, none⟩ ::
           ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 iAdd, none⟩ ::
           ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 iLd, none⟩ ::
           ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 iBgeu, none⟩ ::
           ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 iSub16, none⟩ ::
           ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 iJump, none⟩ :: evsR) :=
        .step rfl hstep1 hs1_eq hagree1
          (.step rfl hstep2 hs2_eq hagree2
            (.step rfl hstep3 hs3_eq hagree3
              (.step rfl hstep4 hs4_eq hagree4
                (.step rfl hstep5 hs5_eq hagree5
                  (.step rfl hstep6 hs6_eq hagree6 hwalkR)))))
      have hsel : selectedVersionOffset mRef a.config (u64At mRef a.epoch) (rem + 1) =
          selectedVersionOffset mRef a.config (u64At mRef a.epoch) rem := by
        simp [selectedVersionOffset, hle]
      refine ⟨fSail, fCpu, _, hwalk, ?_, ?_, ?_, ?_, hpcR, ha0R, ?_, hpresR⟩
      · simp only [List.flatMap_cons, dataAccessesAt, hs2_a5, List.nil_append, List.cons_append]
        rw [loopAccesses_succ]; simp only [hle, ↓reduceIte, hsel]
        simpa using haccR
      · simp only [List.length_cons, hlenR]
        rw [loopSteps_succ]; simp only [hle, ↓reduceIte]; omega
      · intro ev hev
        simp only [List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | hev
        · exact hspL
        · rw [hs1_reg]; exact hspL
        · rw [hs2_reg_ne 2#5 (by decide), hs1_reg]; exact hspL
        · exact hs3_sp
        · rw [hs4_reg]; exact hs3_sp
        · rw [hs5_reg_ne 2#5 (by decide), hs4_reg]; exact hs3_sp
        · exact hspR ev hev
      · intro ev hev
        simp only [List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | hev
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · exact htgtR ev hev
      · rw [hsel]; exact hmemR

/-! ### Main Evaluation Theorem (`eval_fn`) -/

private theorem mem_dataBytes_iff (e : Contract.Env) (write : Bool) (evs : List Contract.Event)
    (p : BitVec 64) :
    p ∈ Contract.dataBytes e write evs →
      ∃ acc ∈ evs.flatMap Contract.Event.accesses,
        acc.write = write ∧ p ∈ DataAccess.addresses acc := by
  intro hp
  unfold Contract.dataBytes at hp
  rw [List.mem_filter, List.mem_flatMap] at hp
  rcases hp with ⟨⟨acc, hmem, hp_acc⟩, _⟩
  rw [List.mem_filter] at hmem
  exact ⟨acc, hmem.1, beq_iff_eq.mp hmem.2, hp_acc⟩

private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hvm : VariantMatch e a.preset a.fork)
    (hadm : Contract.Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ fSail fCpu evs,
      SailWalk e.canRead e.sail e.cpu fSail fCpu evs ∧
      evs.flatMap Contract.Event.accesses =
        [⟨false, addr a.epoch, 8⟩] ++ loopAccesses m a a.fork.number ++
        [⟨false, addr (a.config + selectedVersionOffset m a.config (u64At m a.epoch) a.fork.number), 4⟩,
         ⟨true, addr a.out, 4⟩] ∧
      evs.length = 2 + loopSteps m a a.fork.number ∧
      evs.length ≤ stepBound m a ∧
      (∀ ev ∈ evs, ev.target = none) ∧
      Contract.calls e evs = [] ∧
      Contract.stackUse e evs = 0 ∧
      (fCpu.reg 10).toNat = 0 ∧
      fCpu.mem = store32Mem m (addr a.out)
        (read32Mem m (addr (a.config + selectedVersionOffset m a.config (u64At m a.epoch) a.fork.number))) ∧
      (∀ p, ¬spec.writable m a p → fCpu.mem p = m p) ∧
      (∀ p, p ∈ Contract.dataBytes e false evs → spec.readable m a p) ∧
      (∀ p, p ∈ Contract.dataBytes e true evs → spec.writable m a p) ∧
      Contract.Returned e ⟨fSail, fCpu⟩ := by
  rcases hvm with ⟨v, _hv, _hp, hfk_v, htb_eq, heoff_eq, hview_eq, hboard_eq, hplaced_eq,
    hImgRead_eq, hrw, hexec_eq⟩
  have hboard0 : Board e.base e.sail := hboard_eq ▸ hadm.board
  have hagree0 : StateAgrees e.canRead e.sail e.cpu := hview_eq ▸ hadm.view
  have hplaced_pair : Placed a.fork e.base e.cpu ∧
      e.canRead (e.base + 34#64) 1 = true ∧ e.canRead (e.base + 35#64) 1 = true :=
    hplaced_eq ▸ hadm.placed
  have hplaced0 : Placed a.fork e.base e.cpu := hplaced_pair.1
  have hPad34 : e.canRead (e.base + 34#64) 1 = true := hplaced_pair.2.1
  have hPad35 : e.canRead (e.base + 35#64) 1 = true := hplaced_pair.2.2
  have hImgRead : ∀ p, Within e.base.toNat (forkTextBytes a.fork) p → e.canRead p 1 = true :=
    hImgRead_eq ▸ hadm.imageRead
  have himg_eq : ∀ p, Contract.image e p ↔ Within e.base.toNat (forkTextBytes a.fork) p := by
    intro p; simp only [Contract.image, htb_eq]
  have hdataApart : ∀ p, spec.writable m a p → ¬Within e.base.toNat (forkTextBytes a.fork) p := by
    intro p hwp him
    exact hadm.dataApart p hwp ((himg_eq p).mpr him)

  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by
    rw [hadm.pc, heoff_eq]
  have ha0_0 : e.cpu.reg 10#5 = addr a.epoch := by
    simpa [argsList, ComputeForkVersion.argsList, addr] using
      hadm.argRegs 0 (by simp [argsList, ComputeForkVersion.argsList])
  have ha1_0 : e.cpu.reg 11#5 = addr a.config := by
    simpa [argsList, ComputeForkVersion.argsList, addr] using
      hadm.argRegs 1 (by simp [argsList, ComputeForkVersion.argsList])
  have ha2_0 : e.cpu.reg 12#5 = addr a.out := by
    simpa [argsList, ComputeForkVersion.argsList, addr] using
      hadm.argRegs 2 (by simp [argsList, ComputeForkVersion.argsList])
  have hra0 : (e.cpu.reg 1#5).toNat % 2 = 0 := hadm.raEven

  have hfit_e : Fits a.epoch 8 := hent.2.1
  have he8 : a.epoch % 8 = 0 := hent.1
  have hfit_c : Fits a.config configSize := hent.2.2.2.1
  have hmapE : canReadSpan e.canRead (addr a.epoch) 8 = true :=
    canReadSpan_of 8 fun j hj => hadm.readPerm _ (Or.inl (by
      rw [addr_add_nat _ j (by unfold Fits at hfit_e; omega)]
      unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_e; omega)]
      omega))
  have hwinE : RAMWindow (addr a.epoch) 8 :=
    ramWindow_of_read (by decide) (by unfold Fits at hfit_e; simp [addr]; omega) hrw fun j hj =>
      hadm.readPerm _ (Or.inl (by
        rw [addr_add_nat _ j (by unfold Fits at hfit_e; omega)]
        unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_e; omega)]
        omega))
  have halE : (addr a.epoch).toNat % 8 = 0 := by
    rw [addr_toNat_of_lt (by unfold Fits at hfit_e; omega)]
    exact he8

  -- Step P1: c.ld a3, 0(a0)
  obtain ⟨m1, hstep1, hboard1, hagree1_0⟩ :=
    step_00 e.canRead a.fork e.sail e.cpu e.base hagree0 hboard0 hplaced0 hImgRead hPad34 hPad35 hpc0
      (by rw [ha0_0]; exact hwinE) (by rw [ha0_0]; exact halE) (by rw [ha0_0]; exact hmapE)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep e.cpu i00 := ⟨_, rfl⟩
  have hagree1 : StateAgrees e.canRead m1 s1 := hs1_eq ▸ hagree1_0
  have hs1_def : s1 = cpuPut (cpuAdvance e.cpu 2) 13#5 (read64Mem e.cpu.mem (e.cpu.reg 10#5)) := by
    rw [hs1_eq, cpuStep_i00]
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 2 := by
    rw [hs1_def, cpuPut_pc]; simp only [cpuAdvance, hpc0, BitVec.add_assoc]; rfl
  have hs1_mem : ∀ p, s1.mem p = m p := fun p => by
    rw [hs1_def, cpuPut_mem, cpuAdvance_mem]; exact hadm.memory p
  have hs1_placed : Placed a.fork e.base s1 :=
    ⟨hplaced0.1, hplaced0.2.1, fun i hi => by rw [hs1_mem, ← hadm.memory]; exact hplaced0.2.2 i hi⟩
  have hs1_a3 : s1.reg 13#5 = BitVec.ofNat 64 (u64At m a.epoch) := by
    rw [hs1_def, cpuPut_reg]
    simp only [show ¬((13#5 : Reg) = 0) by decide, ↓reduceIte, ha0_0,
      show e.cpu.mem = m from funext hadm.memory]
    exact read64Mem_eq_ofNat_u64At m a.epoch hfit_e
  have hs1_reg_ne : ∀ r : Reg, r ≠ 13#5 → s1.reg r = e.cpu.reg r := fun r hr => by
    rw [hs1_def, cpuPut_reg_ne _ _ _ _ hr]; rfl

  -- Step P2: initialize a4 = 16 * a.fork.number
  obtain ⟨m2, hstep2, hboard2, hagree2_0⟩ :=
    step_02 e.canRead a.fork m1 s1 e.base hagree1 hboard1 hs1_placed hImgRead hPad34 hPad35 hs1_pc
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : CPU, s2 = cpuStep s1 (i02 a.fork) := ⟨_, rfl⟩
  have hagree2 : StateAgrees e.canRead m2 s2 := hs2_eq ▸ hagree2_0
  have hs2_def : s2 = cpuPut (cpuAdvance s1 (if a.fork.number ≤ 1 then 2 else 4)) 14#5
      (BitVec.ofNat 64 (16 * a.fork.number)) := by
    rw [hs2_eq, cpuStep_i02]
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 + forkShift a.fork) := by
    rw [hs2_def, cpuPut_pc]; simp only [cpuAdvance, hs1_pc, BitVec.add_assoc]
    cases a.fork <;> rfl
  have hs2_mem : ∀ p, s2.mem p = m p := fun p => by
    rw [hs2_def, cpuPut_mem, cpuAdvance_mem]; exact hs1_mem p
  have hs2_placed : Placed a.fork e.base s2 :=
    ⟨hplaced0.1, hplaced0.2.1, fun i hi => by rw [hs2_mem, ← hadm.memory]; exact hplaced0.2.2 i hi⟩
  have hs2_a4 : s2.reg 14#5 = BitVec.ofNat 64 (16 * a.fork.number) := by
    rw [hs2_def, cpuPut_reg]; simp
  have hs2_reg_ne : ∀ r : Reg, r ≠ 14#5 → s2.reg r = s1.reg r := fun r hr => by
    rw [hs2_def, cpuPut_reg_ne _ _ _ _ hr]; rfl

  -- Loop + Epilogue
  obtain ⟨fSail, fCpu, evsL, hwalkL, haccL, hlenL, hspL, htgtL, hpcF, ha0F, hmemF, hpresF⟩ :=
    loopStep e.canRead a.fork e.base m a hent hrw hadm.readPerm (fun p hp => (hadm.writePerm p hp).1)
      hdataApart hImgRead hPad34 hPad35 e.cpu a.fork.number (Nat.le_refl _)
      m2 s2 hagree2 hboard2 hs2_placed hs2_mem hs2_pc
      (by rw [hs2_reg_ne 11#5 (by decide), hs1_reg_ne 11#5 (by decide)]; exact ha1_0)
      (by rw [hs2_reg_ne 12#5 (by decide), hs1_reg_ne 12#5 (by decide)]; exact ha2_0)
      (by rw [hs2_reg_ne 13#5 (by decide)]; exact hs1_a3)
      hs2_a4
      (by rw [hs2_reg_ne 1#5 (by decide), hs1_reg_ne 1#5 (by decide)]) hra0
      (fun r hr => by
        rw [hs2_reg_ne _ (lp64dPreserved_ne14 r hr), hs1_reg_ne _ (lp64dPreserved_ne13 r hr)])
      (by rw [hs2_reg_ne 2#5 (by decide), hs1_reg_ne 2#5 (by decide)])

  let evs : List Contract.Event :=
    ⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu i00, none⟩ ::
    ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 (i02 a.fork), none⟩ :: evsL
  have hwalk : SailWalk e.canRead e.sail e.cpu fSail fCpu evs :=
    .step rfl hstep1 hs1_eq hagree1 (.step (by cases a.fork <;> rfl) hstep2 hs2_eq hagree2 hwalkL)
  have hi02_acc : dataAccessesAt s1 (i02 a.fork) = [] := by cases a.fork <;> rfl
  have hacc : evs.flatMap Contract.Event.accesses =
      [⟨false, addr a.epoch, 8⟩] ++ loopAccesses m a a.fork.number ++
      [⟨false, addr (a.config + selectedVersionOffset m a.config (u64At m a.epoch) a.fork.number), 4⟩,
       ⟨true, addr a.out, 4⟩] := by
    dsimp only [evs]
    rw [List.flatMap_cons, List.flatMap_cons, hi02_acc, haccL]
    simp only [dataAccessesAt, ha0_0, List.nil_append, List.cons_append]
  have hlen : evs.length = 2 + loopSteps m a a.fork.number := by
    simp only [evs, List.length_cons, hlenL]; omega
  have hbound : evs.length ≤ stepBound m a := by
    rw [hlen]
    have hl := loopSteps_le m a a.fork.number
    have hfk7 : a.fork.number ≤ 7 := by cases a.fork <;> decide
    dsimp only [stepBound]; omega
  have htgt : ∀ ev ∈ evs, ev.target = none := by
    intro ev hev
    simp only [evs, List.mem_cons] at hev
    rcases hev with rfl | rfl | hev
    · rfl
    · rfl
    · exact htgtL ev hev
  have hcalls : Contract.calls e evs = [] := by
    unfold Contract.calls
    have hfm : ∀ ls : List Contract.Event, (∀ ev ∈ ls, ev.target = none) →
        ls.filterMap (fun ev => ev.target.map e.calleeName) = [] := by
      intro ls hls
      induction ls with
      | nil => rfl
      | cons x xs ih =>
        have hx := hls x (by simp)
        simp only [List.filterMap_cons, hx, Option.map_none]
        exact ih (fun y hy => hls y (by simp [hy]))
    exact hfm evs htgt
  have hstk : Contract.stackUse e evs = 0 := by
    unfold Contract.stackUse
    have hsp_ev : ∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 := by
      intro ev hev
      simp only [evs, List.mem_cons] at hev
      rcases hev with rfl | rfl | hev
      · rfl
      · exact hs1_reg_ne 2#5 (by decide)
      · exact hspL ev hev
    have hfold : ∀ ls : List Contract.Event, (∀ ev ∈ ls, ev.sp = e.cpu.reg 2#5) →
        ∀ acc, acc = 0 → (ls.map fun ev => (e.cpu.reg 2 - ev.sp).toNat).foldl max acc = 0 := by
      intro ls
      induction ls with
      | nil => intro _ acc hacc0; simp [hacc0]
      | cons x xs ih =>
        intro hls' acc hacc0
        subst hacc0
        have hx := hls' x (by simp)
        have hsp_zero : (e.cpu.reg 2 - x.sp).toNat = 0 := by
          rw [hx]; change (e.cpu.reg 2#5 - e.cpu.reg 2#5).toNat = 0; simp
        simp only [List.map_cons, List.foldl_cons, hsp_zero, Nat.max_self]
        exact ih (fun y hy => hls' y (by simp [hy])) 0 rfl
    exact hfold evs hsp_ev 0 rfl
  have hfit_o : Fits a.out 4 := hent.2.2.2.2.2.1
  have hnw : ∀ p, ¬spec.writable m a p → fCpu.mem p = m p := fun p hnp => by
    rw [hmemF]; exact store32Mem_outside m a.out _ hfit_o p hnp
  have hr_ok : ∀ p, p ∈ Contract.dataBytes e false evs → spec.readable m a p := by
    intro p hp
    obtain ⟨acc, hmem_acc, hwr_f, hp_acc⟩ := mem_dataBytes_iff e false evs p hp
    rw [hacc] at hmem_acc
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem_acc
    rcases hmem_acc with (rfl | hloop) | (rfl | rfl)
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
      obtain ⟨j, hj, rfl⟩ := hp_acc
      left; exact addr_within_sub hfit_e (off := 0) (by omega) hj
    · have hloop_acc : ∀ k ≤ 7, acc ∈ loopAccesses m a k →
          ∃ j ≤ 7, acc = ⟨false, addr (a.config + 16 * j), 8⟩ := by
        intro k hk hacc_k
        induction k with
        | zero => simp [loopAccesses] at hacc_k
        | succ k ih =>
          rw [loopAccesses_succ] at hacc_k
          split at hacc_k
          · simp only [List.mem_singleton] at hacc_k
            exact ⟨k + 1, hk, hacc_k⟩
          · simp only [List.cons_append, List.nil_append, List.mem_cons] at hacc_k
            rcases hacc_k with rfl | hrest
            · exact ⟨k + 1, hk, rfl⟩
            · exact ih (by omega) hrest
      obtain ⟨j, hj, rfl⟩ := hloop_acc a.fork.number (by cases a.fork <;> decide) hloop
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
      obtain ⟨b, hb, rfl⟩ := hp_acc
      right
      exact addr_within_sub hfit_c (off := 16 * j) (by unfold configSize; omega) hb
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
      obtain ⟨j, hj, rfl⟩ := hp_acc
      right
      have hver_le := selectedVersionOffset_le m a.config (u64At m a.epoch) a.fork.number
      have hfk7 : a.fork.number ≤ 7 := by cases a.fork <;> decide
      exact addr_within_sub4 hfit_c
        (off := selectedVersionOffset m a.config (u64At m a.epoch) a.fork.number)
        (by unfold configSize; omega) hj
    · simp at hwr_f
  have hw_ok : ∀ p, p ∈ Contract.dataBytes e true evs → spec.writable m a p := by
    intro p hp
    obtain ⟨acc, hmem_acc, hwr_t, hp_acc⟩ := mem_dataBytes_iff e true evs p hp
    rw [hacc] at hmem_acc
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem_acc
    rcases hmem_acc with (rfl | hloop) | (rfl | rfl)
    · simp at hwr_t
    · have hloop_f : ∀ k, acc ∈ loopAccesses m a k → acc.write = false := by
        intro k hacc_k
        induction k with
        | zero => simp [loopAccesses] at hacc_k
        | succ k ih =>
          rw [loopAccesses_succ] at hacc_k
          split at hacc_k
          · simp only [List.mem_singleton] at hacc_k; rw [hacc_k]
          · simp only [List.cons_append, List.nil_append, List.mem_cons] at hacc_k
            rcases hacc_k with rfl | hrest
            · rfl
            · exact ih hrest
      have hwf := hloop_f a.fork.number hloop
      rw [hwf] at hwr_t; cases hwr_t
    · simp at hwr_t
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
      obtain ⟨j, hj, rfl⟩ := hp_acc
      exact addr_within_sub4 hfit_o (off := 0) (by omega) hj
  exact ⟨fSail, fCpu, evs, hwalk, hacc, hlen, hbound, htgt, hcalls, hstk, ha0F, hmemF, hnw, hr_ok, hw_ok, hpcF, hpresF⟩

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent ⟨⟨hfix, hadm⟩, hvm⟩
  obtain ⟨fSail, fCpu, evs, hwalk, _hacc, _hlen, hbound, _htgt, hcalls, hstk, ha0, hmemF, hnw, hr_ok, hw_ok, hret⟩ :=
    eval_fn e m a hent hvm hadm
  have hexec_eq : e.execRun = SailWalk e.canRead := by
    rcases hvm with ⟨v, _hv, _hp, _hfk, _htb, _heoff, _hview, _hboard, _hplaced, _himg, _hrw, hexec⟩
    exact hexec
  refine ⟨⟨⟨fSail, fCpu⟩, Contract.project e fCpu evs, evs, ?_, rfl⟩, ?_⟩
  · rw [hexec_eq]; exact hwalk
  · intro f' run' ⟨evs', hw', hproj'⟩
    rw [hexec_eq] at hw'
    obtain ⟨rfl, hcpu, rfl⟩ := SailWalk.unique hwalk hw'
    rw [hproj', ← hcpu]
    refine ⟨{
      result := by
        dsimp only [spec, ComputeForkVersion.spec]
        rw [ComputeForkVersion.result_iff_offset]
        refine ⟨by dsimp only [Contract.project]; exact ha0, ?_⟩
        intro j
        dsimp only [Contract.project]
        rw [hmemF]
        unfold byteAt
        have hfit_o : Fits a.out 4 := hent.2.2.2.2.2.1
        rw [store32Mem_byte m a.out _ hfit_o j.val j.isLt]
        have hfit_c : Fits a.config configSize := hent.2.2.2.1
        have hver_le := selectedVersionOffset_le m a.config (u64At m a.epoch) a.fork.number
        have hfk7 : a.fork.number ≤ 7 := by cases a.fork <;> decide
        have hfit_v : Fits (a.config + selectedVersionOffset m a.config (u64At m a.epoch) a.fork.number) 4 := by
          unfold Fits at hfit_c ⊢; unfold configSize at hfit_c; omega
        rw [extractLsb_read32Mem m _ hfit_v j.val j.isLt]
        unfold ComputeForkVersion.versionAt Lantern.Reference.byteAt
        simp only [Vector.getElem_ofFn, Fin.getElem_fin]
      writes := fun p hp => Or.inl (hw_ok p hp)
      reads := fun p hp => Or.inl (hr_ok p hp)
      unchanged := fun p hnw_p _ _ => hnw p hnw_p
      rollback := fun hne _ _ => by exfalso; exact hne (by dsimp only [Contract.project]; exact ha0)
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by dsimp only [Contract.project] at hc; rw [hcalls] at hc; simp at hc
      stack := by
        dsimp only [spec, ComputeForkVersion.spec, stackBytes, Contract.project]
        rw [hstk]
        exact Nat.le_refl 0
      steps := by dsimp only [Contract.project]; exact hbound
      effects := rfl
    }, ?_⟩
    rcases f' with ⟨fSail', fCpu'⟩; dsimp at hcpu; subst hcpu; exact hret

/-! ### Public Trace Theorem (`publicTrace`) -/

private theorem readLE_agree (m₁ m₂ : Lantern.Reference.Memory) (p : Nat) :
    ∀ w, (∀ i, i < w → byteAt m₁ (p + i) = byteAt m₂ (p + i)) →
      readLE m₁ p w = readLE m₂ p w
  | 0, _ => rfl
  | w + 1, h => by
    unfold readLE
    have h0 : byteAt m₁ p = byteAt m₂ p := by simpa using h 0 (by omega)
    have htail : readLE m₁ (p + 1) w = readLE m₂ (p + 1) w :=
      readLE_agree m₁ m₂ (p + 1) w fun i hi => by
        have := h (i + 1) (by omega)
        rwa [show p + (i + 1) = p + 1 + i by omega] at this
    rw [h0, htail]

private theorem u64At_eq_of_readable {m₁ m₂ : Lantern.Reference.Memory} {a : Nat}
    (hagree : ∀ p, Within a 8 p → m₁ p = m₂ p) (hfit : Fits a 8) :
    u64At m₁ a = u64At m₂ a := by
  unfold u64At
  apply readLE_agree
  intro i hi
  unfold byteAt
  congr 1
  apply hagree
  unfold Within
  unfold Fits at hfit
  rw [addr_toNat_of_lt (by omega)]
  omega

private theorem loopAccesses_eq_of_agree (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (heq_ep : u64At m₁ a.epoch = u64At m₂ a.epoch)
    (heq_cfg : ∀ j, j ≤ 7 → u64At m₁ (a.config + 16 * j) = u64At m₂ (a.config + 16 * j)) :
    ∀ k, k ≤ 7 → loopAccesses m₁ a k = loopAccesses m₂ a k
  | 0, _ => rfl
  | k + 1, hk => by
    rw [loopAccesses_succ, loopAccesses_succ, heq_ep, heq_cfg (k + 1) hk]
    split
    · rfl
    · congr 1; exact loopAccesses_eq_of_agree m₁ m₂ a heq_ep heq_cfg k (by omega)

private theorem loopSteps_eq_of_agree (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (heq_ep : u64At m₁ a.epoch = u64At m₂ a.epoch)
    (heq_cfg : ∀ j, j ≤ 7 → u64At m₁ (a.config + 16 * j) = u64At m₂ (a.config + 16 * j)) :
    ∀ k, k ≤ 7 → loopSteps m₁ a k = loopSteps m₂ a k
  | 0, _ => rfl
  | k + 1, hk => by
    rw [loopSteps_succ, loopSteps_succ, heq_ep, heq_cfg (k + 1) hk]
    split
    · rfl
    · congr 1; exact loopSteps_eq_of_agree m₁ m₂ a heq_ep heq_cfg k (by omega)

private theorem selectedVersionOffset_succ (m : Lantern.Reference.Memory) (cfg ep k : Nat) :
    selectedVersionOffset m cfg ep (k + 1) =
      if u64At m (cfg + 16 * (k + 1)) ≤ ep then 16 * (k + 1) - 8
      else selectedVersionOffset m cfg ep k := rfl

private theorem selectedVersionOffset_eq_of_agree (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (heq_ep : u64At m₁ a.epoch = u64At m₂ a.epoch)
    (heq_cfg : ∀ j, j ≤ 7 → u64At m₁ (a.config + 16 * j) = u64At m₂ (a.config + 16 * j)) :
    ∀ k, k ≤ 7 →
      selectedVersionOffset m₁ a.config (u64At m₁ a.epoch) k =
        selectedVersionOffset m₂ a.config (u64At m₂ a.epoch) k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [selectedVersionOffset_succ, selectedVersionOffset_succ]
    by_cases hc₁ : u64At m₁ (a.config + 16 * (k + 1)) ≤ u64At m₁ a.epoch
    · have hc₂ : u64At m₂ (a.config + 16 * (k + 1)) ≤ u64At m₂ a.epoch := by
        rw [← heq_ep, ← heq_cfg (k + 1) hk]; exact hc₁
      simp only [hc₁, hc₂, ↓reduceIte]
    · have hc₂ : ¬(u64At m₂ (a.config + 16 * (k + 1)) ≤ u64At m₂ a.epoch) := by
        rw [← heq_ep, ← heq_cfg (k + 1) hk]; exact hc₁
      simp only [hc₁, hc₂, ↓reduceIte]
      exact ih (by omega)

private theorem dataBytes_eq_of_accesses (e₁ e₂ : Contract.Env) (write : Bool)
    (evs1 evs2 : List Contract.Event)
    (hacc : evs1.flatMap Contract.Event.accesses = evs2.flatMap Contract.Event.accesses)
    (hbase : e₁.base = e₂.base) (htb : e₁.textBytes = e₂.textBytes)
    (hbnd : e₁.bound = e₂.bound) (hsp : e₁.cpu.reg 2 = e₂.cpu.reg 2) :
    Contract.dataBytes e₁ write evs1 = Contract.dataBytes e₂ write evs2 := by
  have himg : ∀ p, Contract.image e₁ p ↔ Contract.image e₂ p := fun p => by
    simp only [Contract.image, hbase, htb]
  have hstk : ∀ p, Contract.stack e₁ p ↔ Contract.stack e₂ p := fun p => by
    simp only [Contract.stack, hsp, hbnd]
  unfold Contract.dataBytes
  rw [hacc]
  refine congrArg (List.filter · _) (funext fun p => ?_)
  have hs : decide (Contract.stack e₁ p) = decide (Contract.stack e₂ p) :=
    decide_eq_decide.mpr (hstk p)
  have hi : decide (Contract.image e₁ p) = decide (Contract.image e₂ p) :=
    decide_eq_decide.mpr (himg p)
  rw [hs, hi]

private theorem publicTrace_aux (e₁ e₂ : Contract.Env) (m₁ m₂ : Lantern.Reference.Memory)
    (a : Args) (f₁ f₂ : Contract.Final) (r₁ r₂ : Lantern.Contract.Run)
    (hent₁ : spec.entry m₁ a) (hent₂ : spec.entry m₂ a)
    (hadm₁ : machine.admissible e₁ m₁ a) (hadm₂ : machine.admissible e₂ m₂ a)
    (hpub : Contract.SamePublic e₁ e₂)
    (hnonsec : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p)
    (hex₁ : Contract.Exec e₁ f₁ r₁) (hex₂ : Contract.Exec e₂ f₂ r₂) :
    r₁.reads = r₂.reads ∧ r₁.writes = r₂.writes ∧ r₁.calls = r₂.calls ∧
      r₁.effects = r₂.effects ∧ r₁.steps = r₂.steps := by
  rcases hadm₁ with ⟨⟨_hfix1, hadm1⟩, hvm1⟩
  rcases hadm₂ with ⟨⟨_hfix2, hadm2⟩, hvm2⟩
  rcases hex₁ with ⟨evs1', hw1', rfl⟩
  rcases hex₂ with ⟨evs2', hw2', rfl⟩
  obtain ⟨hbase, htb, _heoff, hsb, _hpc, _hra, hsp, _hreg⟩ := hpub
  have hexec1 : e₁.execRun = SailWalk e₁.canRead := by
    rcases hvm1 with ⟨v, _, _, _, _, _, _, _, _, _, _, he⟩; exact he
  have hexec2 : e₂.execRun = SailWalk e₂.canRead := by
    rcases hvm2 with ⟨v, _, _, _, _, _, _, _, _, _, _, he⟩; exact he
  rw [hexec1] at hw1'
  rw [hexec2] at hw2'
  obtain ⟨fSail1, fCpu1, evs1, hwalk1, hacc1, hlen1, _hb1, _ht1, hcalls1, _hstk1, _, _, _, _, _, _⟩ :=
    eval_fn e₁ m₁ a hent₁ hvm1 hadm1
  obtain ⟨fSail2, fCpu2, evs2, hwalk2, hacc2, hlen2, _hb2, _ht2, hcalls2, _hstk2, _, _, _, _, _, _⟩ :=
    eval_fn e₂ m₂ a hent₂ hvm2 hadm2
  obtain ⟨rfl, rfl, rfl⟩ := SailWalk.unique hwalk1 hw1'
  obtain ⟨rfl, rfl, rfl⟩ := SailWalk.unique hwalk2 hw2'

  have heq_ep : u64At m₁ a.epoch = u64At m₂ a.epoch :=
    u64At_eq_of_readable (fun p hp => hnonsec p (Or.inl hp) False.elim) hent₁.2.1
  have heq_cfg : ∀ j, j ≤ 7 → u64At m₁ (a.config + 16 * j) = u64At m₂ (a.config + 16 * j) := by
    intro j hj
    have hfit_c : Fits a.config configSize := hent₁.2.2.2.1
    have hfit_j : Fits (a.config + 16 * j) 8 := by
      unfold Fits at hfit_c ⊢; unfold configSize at hfit_c; omega
    exact u64At_eq_of_readable (fun p hp => by
      apply hnonsec p
      · right; unfold Within at hp ⊢; unfold configSize; omega
      · exact False.elim) hfit_j

  have hfk7 : a.fork.number ≤ 7 := by cases a.fork <;> decide
  have hacc_eq : evs1.flatMap Contract.Event.accesses = evs2.flatMap Contract.Event.accesses := by
    rw [hacc1, hacc2,
      loopAccesses_eq_of_agree m₁ m₂ a heq_ep heq_cfg a.fork.number hfk7,
      selectedVersionOffset_eq_of_agree m₁ m₂ a heq_ep heq_cfg a.fork.number hfk7]
  have hdb : ∀ b, Contract.dataBytes e₁ b evs1 = Contract.dataBytes e₂ b evs2 := fun b =>
    dataBytes_eq_of_accesses e₁ e₂ b evs1 evs2 hacc_eq hbase htb hsb hsp
  have hlen_eq : evs1.length = evs2.length := by
    rw [hlen1, hlen2, loopSteps_eq_of_agree m₁ m₂ a heq_ep heq_cfg a.fork.number hfk7]
  dsimp only [Contract.project]
  exact ⟨hdb false, hdb true, by rw [hcalls1, hcalls2], rfl, hlen_eq⟩

theorem publicTrace : spec.PublicTrace machine := publicTrace_aux

/-! ### Non-Vacuity Witness (`nonVacuity`) -/

section Witness

private def wBase : Addr := 0x80001000#64
private def wSp : Addr := 0x80010000#64
private def wArgs : Args := ⟨.mainnet, .phase0, 0x80020000, 0x80030000, 0x80040000⟩

private def wRefMem : Lantern.Reference.Memory := fun p =>
  if 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 34 then
    linkedByte .phase0 (p.toNat - 0x80001000)
  else 0#8

private def wRegFn : Reg → Addr
  | 1#5  => 0x80002000#64
  | 2#5  => wSp
  | 10#5 => 0x80020000#64
  | 11#5 => 0x80030000#64
  | 12#5 => 0x80040000#64
  | _    => 0#64

private def wCPU : CPU := { pc := wBase, regs := wRegFn, mem := wRefMem }

private def wCanRead : Addr → Nat → Bool := fun p n =>
  n == 1 &&
  (((0x80001000 ≤ p.toNat && p.toNat < 0x80001000 + 36) ||
    (0x80020000 ≤ p.toNat && p.toNat < 0x80020000 + 8) ||
    (0x80030000 ≤ p.toNat && p.toNat < 0x80030000 + configSize)) ||
   (0x80040000 ≤ p.toNat && p.toNat < 0x80040000 + 4))

private def wCanWrite : Addr → Nat → Bool := fun p n =>
  n == 1 && (0x80040000 ≤ p.toNat && p.toNat < 0x80040000 + 4)

private def insertCode (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => m
  | n + 1 => (insertCode m base n).insert (base + n) (linkedByte .phase0 n)

private def insertZeros (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => m
  | n + 1 => (insertZeros m base n).insert (base + n) 0#8

private theorem insertCode_get (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    ∀ n k, (insertCode m base n).get? k =
      if base ≤ k ∧ k < base + n then some (linkedByte .phase0 (k - base)) else m.get? k
  | 0, k => by
    simp only [insertCode]
    split
    · omega
    · rfl
  | n + 1, k => by
    simp only [insertCode]
    change ((insertCode m base n).insert (base + n) (linkedByte .phase0 n))[k]? = _
    rw [Std.ExtHashMap.getElem?_insert]
    change (if base + n == k then some (linkedByte .phase0 n)
      else (insertCode m base n).get? k) = _
    rw [insertCode_get m base n k]
    by_cases hk : base + n = k
    · have h1 : base ≤ k ∧ k < base + (n + 1) := by omega
      have h2 : k - base = n := by omega
      simp [hk, h1, h2]
    · have hiff : (base ≤ k ∧ k < base + (n + 1)) ↔ (base ≤ k ∧ k < base + n) := by omega
      simp [hk, hiff]

private theorem insertZeros_get (m : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    ∀ n k, (insertZeros m base n).get? k =
      if base ≤ k ∧ k < base + n then some 0#8 else m.get? k
  | 0, k => by
    simp only [insertZeros]
    split
    · omega
    · rfl
  | n + 1, k => by
    simp only [insertZeros]
    change ((insertZeros m base n).insert (base + n) 0#8)[k]? = _
    rw [Std.ExtHashMap.getElem?_insert]
    change (if base + n == k then some 0#8 else (insertZeros m base n).get? k) = _
    rw [insertZeros_get m base n k]
    by_cases hk : base + n = k
    · have h1 : base ≤ k ∧ k < base + (n + 1) := by omega
      simp [hk, h1]
    · have hiff : (base ≤ k ∧ k < base + (n + 1)) ↔ (base ≤ k ∧ k < base + n) := by omega
      simp [hk, hiff]

private def wInitMem : Std.ExtHashMap Nat (BitVec 8) :=
  insertZeros (insertZeros (insertZeros (insertZeros
    (insertCode ∅ 0x80001000 34) 0x80001022 2) 0x80020000 8) 0x80030000 configSize) 0x80040000 4

private theorem wInitMem_get (p : Addr) (hp : wCanRead p 1 = true) :
    wInitMem.get? p.toNat = some (wRefMem p) := by
  simp only [wInitMem, insertZeros_get, insertCode_get]
  simp only [wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq] at hp
  rcases hp with ((hCode | hB) | hC) | hO
  · by_cases hlt : p.toNat < 0x80001022
    · have hRef : wRefMem p = linkedByte .phase0 (p.toNat - 0x80001000) := by
        have hR : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 34 := ⟨hCode.1, by omega⟩
        dsimp only [wRefMem]; simp [hR]
      rw [hRef]
      have hc : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 34 := ⟨hCode.1, by omega⟩
      have hpad : ¬(0x80001022 ≤ p.toNat ∧ p.toNat < 0x80001022 + 2) := by omega
      have hb : ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + 8) := by omega
      have hcf : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + configSize) := by
        dsimp [configSize]; omega
      have ho : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 4) := by omega
      simp [hc, hpad, hb, hcf, ho]
    · have hRef : wRefMem p = 0#8 := by
        have hR : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 34) := by omega
        dsimp only [wRefMem]; simp [hR]
      rw [hRef]
      have hpad : 0x80001022 ≤ p.toNat ∧ p.toNat < 0x80001022 + 2 := ⟨by omega, by omega⟩
      have hb : ¬(0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + 8) := by omega
      have hcf : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + configSize) := by
        dsimp [configSize]; omega
      have ho : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 4) := by omega
      simp [hpad, hb, hcf, ho]
  · have hRef : wRefMem p = 0#8 := by
      have hR : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 34) := by omega
      dsimp only [wRefMem]; simp [hR]
    rw [hRef]
    have hcf : ¬(0x80030000 ≤ p.toNat ∧ p.toNat < 0x80030000 + configSize) := by
      dsimp [configSize]; omega
    have ho : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 4) := by omega
    simp [hB, hcf, ho]
  · have hRef : wRefMem p = 0#8 := by
      have hR : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 34) := by
        dsimp [configSize] at hC; omega
      dsimp only [wRefMem]; simp [hR]
    rw [hRef]
    have ho : ¬(0x80040000 ≤ p.toNat ∧ p.toNat < 0x80040000 + 4) := by
      dsimp [configSize] at hC; omega
    simp [hC, ho]
  · have hRef : wRefMem p = 0#8 := by
      have hR : ¬(0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 34) := by omega
      dsimp only [wRefMem]; simp [hR]
    rw [hRef]
    simp [hO]

private def wSail : SailMachine := scalarStateInit wCPU.pc wCPU.reg wInitMem

private def wEnv : Contract.Env where
  sail := wSail
  cpu := wCPU
  base := wBase
  textBytes := 34
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees wCanRead wSail wCPU
  board := Board wBase wSail
  placed := Placed .phase0 wBase wCPU ∧
    wCanRead (wBase + 34#64) 1 = true ∧ wCanRead (wBase + 35#64) 1 = true
  imageRead := ∀ p, Within wBase.toNat 34 p → wCanRead p 1 = true
  canRead := wCanRead
  canWrite := wCanWrite
  execRun := SailWalk wCanRead

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hBoardW : Board wBase wSail := scalarStateInit_board wCPU.pc wCPU.reg wInitMem
  have hRegsW : RegistersAgree wSail wCPU := scalarStateInit_regsAgree wCPU wInitMem
  have hRamW : RAMAgrees wCanRead wRefMem wSail := fun p hp => wInitMem_get p hp
  have hViewW : StateAgrees wCanRead wSail wCPU := ⟨hRegsW, hRamW⟩
  have hPlacedW : Placed .phase0 wBase wCPU ∧
      wCanRead (wBase + 34#64) 1 = true ∧ wCanRead (wBase + 35#64) 1 = true := by
    refine ⟨⟨⟨by decide, by decide⟩, by decide, fun i hi => ?_⟩, by decide, by decide⟩
    have hBaseN : (wBase + BitVec.ofNat 64 i).toNat = 0x80001000 + i := by
      have hb : wBase.toNat = 0x80001000 := by decide
      have htb : forkTextBytes .phase0 = 34 := rfl
      rw [htb] at hi
      rw [BitVec.toNat_add, hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    dsimp only [wCPU, wRefMem]
    have htb : forkTextBytes .phase0 = 34 := rfl
    rw [htb] at hi
    have hRange : 0x80001000 ≤ 0x80001000 + i ∧ 0x80001000 + i < 0x80001000 + 34 := by omega
    simp only [hBaseN, hRange, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
  have hImgReadW : ∀ p, Within wBase.toNat 34 p → wCanRead p 1 = true := by
    intro p hp
    unfold Within at hp
    have hwb : wBase.toNat = 0x80001000 := by decide
    rw [hwb] at hp
    simp only [wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq]
    exact Or.inl (Or.inl (Or.inl ⟨hp.1, by omega⟩))
  have hHasImW : HasImage wEnv ⟨none, .mainnet, some .phase0, 0⟩ .phase0 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun p hp => by
      simp only [wEnv, wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq] at hp
      rcases hp with ((h | h) | h) | h <;> exact ⟨by omega, by dsimp [configSize] at *; omega⟩, rfl⟩
  have hFixW : fixEnv wEnv :=
    ⟨⟨none, .mainnet, some .phase0, 0⟩, by simp [variants], .phase0, rfl, hHasImW⟩
  have hVMW : VariantMatch wEnv wArgs.preset wArgs.fork :=
    ⟨⟨none, .mainnet, some .phase0, 0⟩, by simp [variants], rfl, rfl, hHasImW⟩
  refine ⟨wEnv, wRefMem, wArgs, ?_, ⟨⟨hFixW, ?_⟩, hVMW⟩⟩
  · refine ⟨by decide, by unfold Fits; decide, by decide, by unfold Fits configSize; decide,
      by decide, by unfold Fits; decide, by unfold Apart; dsimp [wArgs]; omega,
      by unfold Apart configSize; dsimp [wArgs]; omega⟩
  · refine ⟨hBoardW, hViewW, hPlacedW, hImgReadW, fun _ => rfl, rfl, by decide, ?_, ?_,
      by decide, rfl, ⟨by decide, by decide⟩, by decide, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      simp only [argsList, ComputeForkVersion.argsList, List.length_cons, List.length_nil] at hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        simp [wEnv, wCPU, CPU.reg, wRegFn, argsList, ComputeForkVersion.argsList, wArgs]
    · intro x hx
      simp only [argsList, ComputeForkVersion.argsList, wArgs, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> decide
    · intro p hp
      exfalso
      simp only [stack, wEnv, wCPU, CPU.reg, wRegFn, wSp] at hp
      omega
    · intro p hp hImg
      change writable wRefMem wArgs p at hp
      unfold writable Within at hp
      simp only [wArgs] at hp
      unfold image Within at hImg
      have hwb : wBase.toNat = 0x80001000 := by decide
      simp only [wEnv] at hImg
      rw [hwb] at hImg
      omega
    · intro p hp
      exfalso
      simp only [stack, wEnv, wCPU, CPU.reg, wRegFn, wSp] at hp
      omega
    · intro p hp
      simp only [wEnv, wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq]
      change readable wRefMem wArgs p at hp
      unfold readable Within at hp
      simp only [wArgs] at hp
      rcases hp with hb | hc
      · exact Or.inl (Or.inl (Or.inr hb))
      · exact Or.inl (Or.inr hc)
    · intro p hp
      change writable wRefMem wArgs p at hp
      unfold writable Within at hp
      simp only [wArgs] at hp
      refine ⟨?_, ?_⟩
      · simp only [wEnv, wCanRead, beq_self_eq_true, Bool.true_and, Bool.or_eq_true,
          Bool.and_eq_true, decide_eq_true_eq]
        exact Or.inr hp
      · simp only [wEnv, wCanWrite, beq_self_eq_true, Bool.true_and,
          Bool.and_eq_true, decide_eq_true_eq]
        exact hp

end Witness

end Lantern.Proofs.RISCV64.lantern_compute_fork_version

namespace Lantern.RISCV64.lantern_compute_fork_version

abbrev machine : Lantern.Contract.Machine Lantern.Reference.ComputeForkVersion.Args :=
  Lantern.Proofs.RISCV64.lantern_compute_fork_version.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.ComputeForkVersion.Args → Nat :=
  Lantern.Proofs.RISCV64.lantern_compute_fork_version.stepBound

theorem equal :
    Lantern.Reference.ComputeForkVersion.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_compute_fork_version.equal

theorem publicTrace :
    Lantern.Reference.ComputeForkVersion.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_compute_fork_version.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.ComputeForkVersion.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_compute_fork_version.nonVacuity

end Lantern.RISCV64.lantern_compute_fork_version

end
