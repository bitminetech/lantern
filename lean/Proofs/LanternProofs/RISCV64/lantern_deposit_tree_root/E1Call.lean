import LanternProofs.RISCV64.lantern_deposit_tree_root.Steps

/-!
Sail replay of the E1 hash-pair callee and its relocated call into pinned
SHA-256. Each root call supplies the published E1 argument contract. The E1
replay supports common inputs and requires a disjoint output.
-/
namespace Lantern.RISCV64.lantern_deposit_tree_root

open LeanRV64D
open LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1
open Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Reference
open Lantern.Reference.ExternalBridge
open Lantern.Proofs.RISCV64.CryptoCall

set_option maxRecDepth 16384

open LinkedImage

variable {shaOffset : Nat}

def shaEntry (base : Addr) (shaOffset : Nat) : Addr :=
  base + BitVec.ofNat 64 shaOffset

/-- Start of the existing crypto permission map. It covers the actual SHA image
    and 112 bytes before it. The execution proof reads code only in the SHA image. -/
def cryptoPermStart (base : Addr) (shaOffset : Nat) : Addr :=
  shaEntry base shaOffset - 112#64

private theorem shaEntry_toNat {base : Addr} (hplaced : CodePlaced base shaOffset) :
    (shaEntry base shaOffset).toNat = base.toNat + shaOffset := by
  have hh := hplaced.full.noWrap
  change base.toNat + (shaOffset + 1344) ≤ 2^64 at hh
  unfold shaEntry
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

private theorem shaEntry_mod8 {base : Addr} (hplaced : CodePlaced base shaOffset) (hbase : base.toNat % 8 = 0) :
    (shaEntry base shaOffset).toNat % 8 = 0 := by
  rw [shaEntry_toNat hplaced]
  have hh := hplaced.link.2.1
  omega

private theorem validShaDistance {base : Addr} (hplaced : CodePlaced base shaOffset) :
    shaDistance shaOffset < 0x7ffff800#64 := by
  have h := hplaced.link.2.2
  change (shaDistance shaOffset).toNat < 0x7ffff800
  unfold shaDistance
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact h

private theorem shaDistance_add {base : Addr} (hplaced : CodePlaced base shaOffset) :
    base + 306#64 + shaDistance shaOffset = shaEntry base shaOffset := by
  have hm := hplaced.link.1
  have hi : 306 + (shaOffset - (e1Offset + 98)) = shaOffset := by
    unfold e1Offset e1Size at hm
    unfold e1Offset
    omega
  rw [shaDistance, shaEntry, BitVec.add_assoc,
    ← BitVec.ofNat_add, hi]

private theorem imageAddress_nat {base : Addr} {off : Nat}
    (hplaced : CodePlaced base shaOffset) (hfit : off < textSize shaOffset) :
    (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
  have hno := hplaced.full.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

private abbrev E1_expectedHalf := Lantern.RISCV64.lantern_e1_hash2.expectedHalfAt
private abbrev E1_expectedWord := Lantern.RISCV64.lantern_e1_hash2.expectedWordAt

/-! ### Section 1: Code Image Bridging to `lantern_e1_hash2` & `crypto_sha256` -/

private theorem getSetOther (bs : List (BitVec 8)) (k j : Nat) (b : BitVec 8) (h : k ≠ j) :
    (bs.set k b)[j]! = bs[j]! := by
  rw [getElem!_def, getElem!_def, List.getElem?_set_ne h]

private theorem patch32Other (bs : List (BitVec 8)) (k j : Nat) (w : BitVec 32)
    (outside : j < k ∨ k + 4 ≤ j) :
    (patch32 bs k w)[j]! = bs[j]! := by
  unfold patch32
  rw [getSetOther _ _ _ _ (by omega), getSetOther _ _ _ _ (by omega),
    getSetOther _ _ _ _ (by omega), getSetOther _ _ _ _ (by omega)]

private theorem byteAtImg_e1 {off : Nat} (hoff : off < e1Size)
    (outsideCall : off < 98 ∨ 106 ≤ off) :
    byteAtFront shaOffset (e1Offset + off) =
      Lantern.RISCV64.lantern_e1_hash2.patchedCallerBytes[off]! := by
  rw [byteAtFront_e1 hoff]
  change (patch32 (patch32 rawE1Bytes 98 (Lantern.RISCV64.lantern_deposit_tree_root.Relocation.auipc (shaDistance shaOffset)))
    102 (Lantern.RISCV64.lantern_deposit_tree_root.Relocation.jalr (shaDistance shaOffset)))[off]! =
    (patch32 (patch32 rawE1Bytes 98 0x00000097#32) 102 0x00e080e7#32)[off]!
  rw [patch32Other _ 102 off _ (by omega), patch32Other _ 98 off _ (by omega),
    patch32Other _ 102 off _ (by omega), patch32Other _ 98 off _ (by omega)]

private theorem img_e1_half (off tot : Nat) (htot : tot = 208 + off) (hoff : off + 1 < 112)
    (outsideCall : off + 1 < 98 ∨ 106 ≤ off) :
    halfAtFront shaOffset tot = Lantern.RISCV64.lantern_e1_hash2.expectedHalfAt off := by
  subst tot
  simp only [halfAtFront, Lantern.RISCV64.lantern_e1_hash2.expectedHalfAt,
    Nat.add_assoc, ← show e1Offset = 208 from rfl]
  rw [byteAtImg_e1 (by unfold e1Size; omega) (by omega),
    byteAtImg_e1 (by unfold e1Size; omega) (by omega)]

private theorem img_e1_word (off tot : Nat) (htot : tot = 208 + off) (hoff : off + 3 < 112)
    (outsideCall : off + 3 < 98 ∨ 106 ≤ off) :
    wordAtFront shaOffset tot = Lantern.RISCV64.lantern_e1_hash2.expectedWordAt off := by
  subst tot
  simp only [wordAtFront, Lantern.RISCV64.lantern_e1_hash2.expectedWordAt,
    Nat.add_assoc, ← show e1Offset = 208 from rfl]
  rw [byteAtImg_e1 (by unfold e1Size; omega) (by omega),
    byteAtImg_e1 (by unfold e1Size; omega) (by omega),
    byteAtImg_e1 (by unfold e1Size; omega) (by omega),
    byteAtImg_e1 (by unfold e1Size; omega) (by omega)]
  rfl

set_option maxRecDepth 16384 in
private theorem sha_image_size : Crypto.RISCV64.image.size = shaImageSize := by decide
private theorem sha_code_end : Crypto.RISCV64.codeEnd = 0x416 := rfl

private theorem e1_and_not_one_eq_self (v : Addr) (hv : v.toNat % 2 = 0) :
    v &&& (~~~1#64) = v := by
  have h0 : v[0] = false := by rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [hv]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  by_cases hne : i = 0
  · subst hne; simp [h0]
  · have hmaskBit : (18446744073709551614#64 : BitVec 64)[i] = true := by revert hi hne; revert i; decide
    simp [hmaskBit]

private theorem e1_half_00 : E1_expectedHalf 0x00 = 0x7159#16 := by decide
private theorem e1_half_02 : E1_expectedHalf 0x02 = 0xf086#16 := by decide
private theorem e1_half_04 : E1_expectedHalf 0x04 = 0xe032#16 := by decide
private theorem e1_half_0a : E1_expectedHalf 0x0a = 0xe416#16 := by decide
private theorem e1_half_0c : E1_expectedHalf 0x0c = 0x42e1#16 := by decide
private theorem e1_half_0e : E1_expectedHalf 0x0e = 0xe816#16 := by decide
private theorem e1_half_14 : E1_expectedHalf 0x14 = 0xec16#16 := by decide
private theorem e1_half_5e : E1_expectedHalf 0x5e = 0x0028#16 := by decide
private theorem e1_half_60 : E1_expectedHalf 0x60 = 0x6582#16 := by decide
private theorem e1_half_6a : E1_expectedHalf 0x6a = 0x7086#16 := by decide
private theorem e1_half_6c : E1_expectedHalf 0x6c = 0x6165#16 := by decide
private theorem e1_half_6e : E1_expectedHalf 0x6e = 0x8082#16 := by decide

private theorem e1_word_06 : E1_expectedWord 0x06 = 0x05800293#32 := by decide
private theorem e1_word_10 : E1_expectedWord 0x10 = 0x04000293#32 := by decide
private theorem e1_word_16 : E1_expectedWord 0x16 = 0x02010293#32 := by decide
private theorem e1_word_1a : E1_expectedWord 0x1a = 0x00053803#32 := by decide
private theorem e1_word_1e : E1_expectedWord 0x1e = 0x00853883#32 := by decide
private theorem e1_word_22 : E1_expectedWord 0x22 = 0x0102b023#32 := by decide
private theorem e1_word_26 : E1_expectedWord 0x26 = 0x0112b423#32 := by decide
private theorem e1_word_2a : E1_expectedWord 0x2a = 0x01053803#32 := by decide
private theorem e1_word_2e : E1_expectedWord 0x2e = 0x01853883#32 := by decide
private theorem e1_word_32 : E1_expectedWord 0x32 = 0x0102b823#32 := by decide
private theorem e1_word_36 : E1_expectedWord 0x36 = 0x0112bc23#32 := by decide
private theorem e1_word_3a : E1_expectedWord 0x3a = 0x04010293#32 := by decide
private theorem e1_word_3e : E1_expectedWord 0x3e = 0x0005b803#32 := by decide
private theorem e1_word_42 : E1_expectedWord 0x42 = 0x0085b883#32 := by decide
private theorem e1_word_46 : E1_expectedWord 0x46 = 0x0102b023#32 := by decide
private theorem e1_word_4a : E1_expectedWord 0x4a = 0x0112b423#32 := by decide
private theorem e1_word_4e : E1_expectedWord 0x4e = 0x0105b803#32 := by decide
private theorem e1_word_52 : E1_expectedWord 0x52 = 0x0185b883#32 := by decide
private theorem e1_word_56 : E1_expectedWord 0x56 = 0x0102b823#32 := by decide
private theorem e1_word_5a : E1_expectedWord 0x5a = 0x0112bc23#32 := by decide
private theorem e1_word_62 : E1_expectedWord 0x62 = 0x00000097#32 := by decide
private theorem e1_word_66 : E1_expectedWord 0x66 = 0x00e080e7#32 := by decide

private theorem e1_rvc_true (w : BitVec 16)
    (h : w = 0x7159#16 ∨ w = 0xf086#16 ∨ w = 0xe032#16 ∨ w = 0xe416#16 ∨
         w = 0x42e1#16 ∨ w = 0xe816#16 ∨ w = 0xec16#16 ∨ w = 0x0028#16 ∨
         w = 0x6582#16 ∨ w = 0x7086#16 ∨ w = 0x6165#16 ∨ w = 0x8082#16) :
    isRVC w = true := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem e1_hbase_06 : isRVC (E1_expectedHalf 0x06) = false := by decide
private theorem e1_hbase_10 : isRVC (E1_expectedHalf 0x10) = false := by decide
private theorem e1_hbase_16 : isRVC (E1_expectedHalf 0x16) = false := by decide
private theorem e1_hbase_1a : isRVC (E1_expectedHalf 0x1a) = false := by decide
private theorem e1_hbase_1e : isRVC (E1_expectedHalf 0x1e) = false := by decide
private theorem e1_hbase_22 : isRVC (E1_expectedHalf 0x22) = false := by decide
private theorem e1_hbase_26 : isRVC (E1_expectedHalf 0x26) = false := by decide
private theorem e1_hbase_2a : isRVC (E1_expectedHalf 0x2a) = false := by decide
private theorem e1_hbase_2e : isRVC (E1_expectedHalf 0x2e) = false := by decide
private theorem e1_hbase_32 : isRVC (E1_expectedHalf 0x32) = false := by decide
private theorem e1_hbase_36 : isRVC (E1_expectedHalf 0x36) = false := by decide
private theorem e1_hbase_3a : isRVC (E1_expectedHalf 0x3a) = false := by decide
private theorem e1_hbase_3e : isRVC (E1_expectedHalf 0x3e) = false := by decide
private theorem e1_hbase_42 : isRVC (E1_expectedHalf 0x42) = false := by decide
private theorem e1_hbase_46 : isRVC (E1_expectedHalf 0x46) = false := by decide
private theorem e1_hbase_4a : isRVC (E1_expectedHalf 0x4a) = false := by decide
private theorem e1_hbase_4e : isRVC (E1_expectedHalf 0x4e) = false := by decide
private theorem e1_hbase_52 : isRVC (E1_expectedHalf 0x52) = false := by decide
private theorem e1_hbase_56 : isRVC (E1_expectedHalf 0x56) = false := by decide
private theorem e1_hbase_5a : isRVC (E1_expectedHalf 0x5a) = false := by decide
private theorem e1_hbase_62 : isRVC (E1_expectedHalf 0x62) = false := by decide
private theorem e1_hbase_66 : isRVC (E1_expectedHalf 0x66) = false := by decide

private theorem run_encdec_reg_ok' (w : BitVec 5) (m : SailMachine) :
    (encdec_reg_backwards w).run m = .ok (.Regidx (Sail.BitVec.extractLsb w 4 0)) m := rfl

private theorem run_pause_ok' (m : SailMachine) :
    (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp [currentlyEnabled, hartSupports]

private theorem run_zca_ok' (m : SailMachine) (hb : BareMachine m) :
    (currentlyEnabled .Ext_Zca).run m = .ok true m := by
  obtain ⟨mv, hmv, hmc⟩ := hb.misa
  have hc : (currentlyEnabled .Ext_C).run m = .ok true m := by
    rw [currentlyEnabled.eq_def]
    simp [hartSupports, run_map, run_andM, Functions.xlen, Functions.not, run_readRegister m hmv, hmc]
  rw [currentlyEnabled.eq_def]
  simp [hc, hartSupports, run_andM, run_map]

private theorem run_zicfilp_off' (m : SailMachine) (hb : BareMachine m) :
    (currentlyEnabled .Ext_Zicfilp).run m = .ok false m := by
  have hcsr : (currentlyEnabled .Ext_Zicsr).run m = .ok true m := by
    rw [currentlyEnabled.eq_def]; simp [hartSupports]
  have hlpe : (get_xLPE .Machine).run m = .ok false m := by
    rw [get_xLPE.eq_def]
    simp only [run_bind, run_readRegister m hb.security, run_pure]
    rfl
  rw [currentlyEnabled.eq_def]
  simp [hcsr, hlpe, run_readRegister m hb.privilege, hartSupports, run_andM]

private theorem regidx_bne' (r q : BitVec 5) : ((.Regidx r : regidx) != .Regidx q) = (r != q) := rfl

set_option maxRecDepth 1000000 in
set_option linter.unusedSimpArgs false in
private theorem e1_dec16_a (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x7159#16).run m = .ok Lantern.RISCV64.lantern_e1_hash2.i00 m ∧
    (ext_decode_compressed 0xf086#16).run m = .ok Lantern.RISCV64.lantern_e1_hash2.i02 m ∧
    (ext_decode_compressed 0xe032#16).run m = .ok Lantern.RISCV64.lantern_e1_hash2.i04 m ∧
    (ext_decode_compressed 0xe416#16).run m = .ok Lantern.RISCV64.lantern_e1_hash2.i0a m ∧
    (ext_decode_compressed 0x42e1#16).run m = .ok Lantern.RISCV64.lantern_e1_hash2.i0c m ∧
    (ext_decode_compressed 0xe816#16).run m = .ok Lantern.RISCV64.lantern_e1_hash2.i0e m := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    unfold ext_decode_compressed encdec_compressed_backwards
    simp (config := {decide := true}) [run_andM, run_encdec_reg_ok', zreg, LeanRV64D.Functions.xlen,
      LeanRV64D.zero_extend, Sail.BitVec.zeroExtend, BitVec.zeroExtend, regidx_bne',
      encdec_creg_backwards, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok' m hb])

set_option maxRecDepth 1000000 in
set_option linter.unusedSimpArgs false in
private theorem e1_dec16_b (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0xec16#16).run m = .ok Lantern.RISCV64.lantern_e1_hash2.i14 m ∧
    (ext_decode_compressed 0x0028#16).run m = .ok Lantern.RISCV64.lantern_e1_hash2.i5e m ∧
    (ext_decode_compressed 0x6582#16).run m = .ok Lantern.RISCV64.lantern_e1_hash2.i60 m ∧
    (ext_decode_compressed 0x7086#16).run m = .ok Lantern.RISCV64.lantern_e1_hash2.i6a m ∧
    (ext_decode_compressed 0x6165#16).run m = .ok Lantern.RISCV64.lantern_e1_hash2.i6c m ∧
    (ext_decode_compressed 0x8082#16).run m = .ok Lantern.RISCV64.lantern_e1_hash2.i6e m := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    unfold ext_decode_compressed encdec_compressed_backwards
    simp (config := {decide := true}) [run_andM, run_encdec_reg_ok', zreg, LeanRV64D.Functions.xlen,
      LeanRV64D.zero_extend, Sail.BitVec.zeroExtend, BitVec.zeroExtend, regidx_bne',
      encdec_creg_backwards, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok' m hb])

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem e1_dec32_a (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x05800293#32).run m = .ok Lantern.RISCV64.lantern_e1_hash2.i06 m ∧
    (ext_decode 0x04000293#32).run m = .ok Lantern.RISCV64.lantern_e1_hash2.i10 m ∧
    (ext_decode 0x02010293#32).run m = .ok Lantern.RISCV64.lantern_e1_hash2.i16 m ∧
    (ext_decode 0x00053803#32).run m = .ok Lantern.RISCV64.lantern_e1_hash2.i1a m ∧
    (ext_decode 0x00853883#32).run m = .ok Lantern.RISCV64.lantern_e1_hash2.i1e m ∧
    (ext_decode 0x0102b023#32).run m = .ok Lantern.RISCV64.lantern_e1_hash2.i22 m := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    unfold ext_decode encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok', run_pause_ok',
      run_zicfilp_off' m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
    rfl)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem e1_dec32_b (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x0112b423#32).run m = .ok Lantern.RISCV64.lantern_e1_hash2.i26 m ∧
    (ext_decode 0x01053803#32).run m = .ok Lantern.RISCV64.lantern_e1_hash2.i2a m ∧
    (ext_decode 0x01853883#32).run m = .ok Lantern.RISCV64.lantern_e1_hash2.i2e m ∧
    (ext_decode 0x0102b823#32).run m = .ok Lantern.RISCV64.lantern_e1_hash2.i32 m ∧
    (ext_decode 0x0112bc23#32).run m = .ok Lantern.RISCV64.lantern_e1_hash2.i36 m ∧
    (ext_decode 0x04010293#32).run m = .ok Lantern.RISCV64.lantern_e1_hash2.i3a m := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    unfold ext_decode encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok', run_pause_ok',
      run_zicfilp_off' m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
    rfl)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem e1_dec32_c (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x0005b803#32).run m = .ok Lantern.RISCV64.lantern_e1_hash2.i3e m ∧
    (ext_decode 0x0085b883#32).run m = .ok Lantern.RISCV64.lantern_e1_hash2.i42 m ∧
    (ext_decode 0x0105b803#32).run m = .ok Lantern.RISCV64.lantern_e1_hash2.i4e m ∧
    (ext_decode 0x0185b883#32).run m = .ok Lantern.RISCV64.lantern_e1_hash2.i52 m ∧
    (ext_decode 0x00000097#32).run m = .ok Lantern.RISCV64.lantern_e1_hash2.i62 m ∧
    (ext_decode 0x00e080e7#32).run m = .ok Lantern.RISCV64.lantern_e1_hash2.i66 m := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    unfold ext_decode encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok', run_pause_ok',
      run_zicfilp_off' m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
    rfl)

/-! ### Section 2: Address, Memory & Stack Frame Helpers -/

theorem bv_ofNat_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

theorem stack_sub_toNat (sp0 : Addr) (k : Nat) (hk : k ≤ sp0.toNat) :
    (sp0 - BitVec.ofNat 64 k).toNat = sp0.toNat - k := by
  have hlt := sp0.isLt
  have hklt : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
  have hle : BitVec.ofNat 64 k ≤ sp0 := by
    simp only [BitVec.le_def, BitVec.toNat_ofNat, hklt]; exact hk
  rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem stack_sub_add_toNat (sp0 : Addr) (k off : Nat)
    (hk : k ≤ sp0.toNat) (hoff : off ≤ k) :
    (sp0 - BitVec.ofNat 64 k + BitVec.ofNat 64 off).toNat = sp0.toNat - k + off := by
  have hlt := sp0.isLt
  rw [BitVec.toNat_add, stack_sub_toNat sp0 k hk, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem addr_sub_add_eq (sp0 : Addr) (k off : Nat)
    (hk : k ≤ sp0.toNat) (hoff : off ≤ k) :
    sp0 - BitVec.ofNat 64 k + BitVec.ofNat 64 off = addr (sp0.toNat - k + off) := by
  apply BitVec.eq_of_toNat_eq
  rw [stack_sub_add_toNat sp0 k off hk hoff]
  unfold addr
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := sp0.isLt; omega)]

theorem ramWindow_of_bounds {a : Addr} {n : Nat}
    (h1 : 0x80000000 ≤ a.toNat) (h2 : a.toNat + n ≤ 0x100000000) : RAMWindow a n :=
  ⟨h1, h2⟩

theorem store64Mem_outside_sub (mem : Lantern.Reference.Memory) (sp0 : Addr) (d k : Nat)
    (hlo : d ≤ sp0.toNat) (hk : k + 8 ≤ d) (v : BitVec 64)
    (p : Addr) (hp : ∀ j : Nat, j < 8 → sp0 - BitVec.ofNat 64 d + BitVec.ofNat 64 (k + j) ≠ p) :
    store64Mem mem (sp0 - BitVec.ofNat 64 d + BitVec.ofNat 64 k) v p = mem p := by
  rw [addr_sub_add_eq sp0 d k hlo (by omega)]
  apply store64Mem_outside
  · have := sp0.isLt; unfold Fits; omega
  · intro hw
    rcases hw with ⟨h1, h2⟩
    have hj : p.toNat - (sp0.toNat - d + k) < 8 := by omega
    apply hp (p.toNat - (sp0.toNat - d + k)) hj
    apply BitVec.eq_of_toNat_eq
    rw [stack_sub_add_toNat sp0 d (k + (p.toNat - (sp0.toNat - d + k))) hlo (by omega)]
    omega

theorem outside_within_store64Mem (mem m : Lantern.Reference.Memory) (sp0 : Addr) (d bound : Nat)
    (hlo : bound ≤ sp0.toNat) (hd : d ≤ bound)
    (hout : ∀ p, ¬Within (sp0 - BitVec.ofNat 64 bound).toNat bound p → mem p = m p)
    (k : Nat) (hk : k + 8 ≤ d) (v : BitVec 64) :
    ∀ p, ¬Within (sp0 - BitVec.ofNat 64 bound).toNat bound p →
      store64Mem mem (sp0 - BitVec.ofNat 64 d + BitVec.ofNat 64 k) v p = m p := by
  intro p hnp
  have _ := hlo
  rw [store64Mem_outside_sub mem sp0 d k (by omega) hk v p]
  · exact hout p hnp
  · intro j hj heq
    apply hnp
    unfold Within
    rw [← heq, stack_sub_toNat sp0 bound hlo, stack_sub_add_toNat sp0 d (k + j) (by omega) (by omega)]
    omega

theorem codeLoaded_write64_sub {base sp0 : Addr} {mem : Lantern.Reference.Memory}
    (hload : CodeLoaded base shaOffset mem) (hlo : 592 ≤ sp0.toNat)
    (hstkApart : ∀ p, Within (sp0 - 592#64).toNat 592 p → ¬Within base.toNat (textSize shaOffset) p)
    (hplaced : CodePlaced base shaOffset) (k : Nat) (hk : k + 8 ≤ 112) (v : BitVec 64) :
    CodeLoaded base shaOffset (store64Mem mem (sp0 - 112#64 + BitVec.ofNat 64 k) v) := by
  apply CodeLoaded.congr hload _ hplaced.link
  intro i hi
  rw [show (112#64 : Addr) = BitVec.ofNat 64 112 from rfl,
      store64Mem_outside_sub mem sp0 112 k (by omega) hk v]
  intro j hj heq
  have hmem_to := imageAddress_nat hplaced hi
  apply hstkApart (base + BitVec.ofNat 64 i) _ (by unfold Within; rw [hmem_to]; omega)
  unfold Within
  rw [show (592#64 : Addr) = BitVec.ofNat 64 592 from rfl, stack_sub_toNat sp0 592 hlo,
      ← heq, stack_sub_add_toNat sp0 112 (k + j) (by omega) (by omega)]
  omega

theorem read64Mem_store64Mem_hit (mem : Lantern.Reference.Memory) (a : Addr)
    (hwin : RAMWindow a 8) (v : BitVec 64) :
    read64Mem (store64Mem mem a v) a = v := by
  have hfit : Fits a.toNat 8 := hwin.noWrap
  have ha : addr a.toNat = a := by simp [addr]
  have hbyte (j : Nat) (hj : j < 8) :
      store64Mem mem a v (a + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8 := by
    have h1 := store64Mem_byte mem a.toNat v hfit j hj
    rw [ha, ← addr_add_nat a.toNat j (by unfold Fits at hfit; omega), ha] at h1
    exact h1
  have b0 := hbyte 0 (by omega); have b1 := hbyte 1 (by omega)
  have b2 := hbyte 2 (by omega); have b3 := hbyte 3 (by omega)
  have b4 := hbyte 4 (by omega); have b5 := hbyte 5 (by omega)
  have b6 := hbyte 6 (by omega); have b7 := hbyte 7 (by omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at b0
  simp only [read64Mem]
  rw [b7, b6, b5, b4, b3, b2, b1, b0]
  apply BitVec.eq_of_getElem_eq
  intro k hk
  change (((((((v.extractLsb' 56 8 ++ v.extractLsb' 48 8) ++ v.extractLsb' 40 8) ++
    v.extractLsb' 32 8) ++ v.extractLsb' 24 8) ++ v.extractLsb' 16 8) ++
    v.extractLsb' 8 8) ++ v.extractLsb' 0 8)[k] = v[k]
  simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
  repeat (first | split | (rw [BitVec.getLsbD_eq_getElem (by omega)]; congr 1; omega))

theorem read64Mem_store64Mem_disjoint_sub (mem : Lantern.Reference.Memory) (sp0 : Addr)
    (d k1 k2 : Nat) (hlo : d ≤ sp0.toNat) (hk1 : k1 + 8 ≤ d) (hk2 : k2 + 8 ≤ d)
    (hdisj : k1 + 8 ≤ k2 ∨ k2 + 8 ≤ k1) (v : BitVec 64) :
    read64Mem (store64Mem mem (sp0 - BitVec.ofNat 64 d + BitVec.ofNat 64 k1) v)
      (sp0 - BitVec.ofNat 64 d + BitVec.ofNat 64 k2) =
      read64Mem mem (sp0 - BitVec.ofNat 64 d + BitVec.ofNat 64 k2) := by
  have hbyte (j : Nat) (hj : j < 8) :
      store64Mem mem (sp0 - BitVec.ofNat 64 d + BitVec.ofNat 64 k1) v
        (sp0 - BitVec.ofNat 64 d + BitVec.ofNat 64 k2 + BitVec.ofNat 64 j) =
      mem (sp0 - BitVec.ofNat 64 d + BitVec.ofNat 64 k2 + BitVec.ofNat 64 j) := by
    apply store64Mem_outside_sub mem sp0 d k1 hlo hk1 v
    intro i hi heq
    have hto := congrArg BitVec.toNat heq
    rw [BitVec.add_assoc, bv_ofNat_add,
        stack_sub_add_toNat sp0 d (k1 + i) hlo (by omega),
        stack_sub_add_toNat sp0 d (k2 + j) hlo (by omega)] at hto
    omega
  have b0 := hbyte 0 (by omega); have b1 := hbyte 1 (by omega)
  have b2 := hbyte 2 (by omega); have b3 := hbyte 3 (by omega)
  have b4 := hbyte 4 (by omega); have b5 := hbyte 5 (by omega)
  have b6 := hbyte 6 (by omega); have b7 := hbyte 7 (by omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at b0
  simp only [read64Mem]
  rw [b7, b6, b5, b4, b3, b2, b1, b0]

private theorem read64Mem_outside_buf {mem m : Lantern.Reference.Memory} {sp0 : Addr} {ptr off : Nat}
    (hout : ∀ p, ¬Within (sp0 - 592#64).toNat 592 p → mem p = m p)
    (_hlo : 592 ≤ sp0.toNat) (hfit : Fits ptr 32) (hoff : off + 8 ≤ 32)
    (hnstk : ∀ p, Within ptr 32 p → ¬Within (sp0 - 592#64).toNat 592 p) :
    read64Mem mem (addr ptr + BitVec.ofNat 64 off) =
      read64Mem m (addr ptr + BitVec.ofNat 64 off) := by
  have hbyte (j : Nat) (hj : j < 8) :
      mem (addr ptr + BitVec.ofNat 64 off + BitVec.ofNat 64 j) =
        m (addr ptr + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    apply hout
    apply hnstk
    rw [BitVec.add_assoc, bv_ofNat_add, addr_add_nat ptr (off + j) (by unfold Fits at hfit; omega)]
    unfold Within addr
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
    omega
  have b0 := hbyte 0 (by omega); have b1 := hbyte 1 (by omega)
  have b2 := hbyte 2 (by omega); have b3 := hbyte 3 (by omega)
  have b4 := hbyte 4 (by omega); have b5 := hbyte 5 (by omega)
  have b6 := hbyte 6 (by omega); have b7 := hbyte 7 (by omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at b0
  simp only [read64Mem]
  rw [b7, b6, b5, b4, b3, b2, b1, b0]

private theorem read64Mem_extractLsb_eq' (mem : Lantern.Reference.Memory) (p : Addr)
    (j : Nat) (hj : j < 8) :
    (read64Mem mem p).extractLsb' (8 * j) 8 = mem (p + BitVec.ofNat 64 j) := by
  apply BitVec.eq_of_getElem_eq
  intro k hk
  change ((((((((mem (p + 7#64) ++ mem (p + 6#64)) ++ mem (p + 5#64)) ++
    mem (p + 4#64)) ++ mem (p + 3#64)) ++ mem (p + 2#64)) ++
    mem (p + 1#64)) ++ mem p).extractLsb' (8 * j) 8)[k] = (mem (p + BitVec.ofNat 64 j))[k]
  simp only [BitVec.getElem_extractLsb']
  rw [BitVec.getLsbD_eq_getElem (by omega)]
  simp only [BitVec.getElem_append]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  repeat (first | split | (exfalso; omega) | (simp [BitVec.add_zero]; (congr 1; omega)))

private theorem read64Mem_byte_eq' (m1 m2 : Lantern.Reference.Memory) (p1 p2 : Addr)
    (h : read64Mem m1 p1 = read64Mem m2 p2) (j : Nat) (hj : j < 8) :
    m1 (p1 + BitVec.ofNat 64 j) = m2 (p2 + BitVec.ofNat 64 j) := by
  rw [← read64Mem_extractLsb_eq' m1 p1 j hj, ← read64Mem_extractLsb_eq' m2 p2 j hj, h]

private theorem ne_shaBase_lt {base : Addr} (hplaced : CodePlaced base shaOffset)
    {off : Nat} (hoff : off < 112) :
    base + BitVec.ofNat 64 (208 + off) ≠ shaEntry base shaOffset := by
  have hl := hplaced.link.1
  have hfit : 208 + off < textSize shaOffset := by
    unfold e1Offset e1Size at hl
    unfold textSize
    omega
  intro heq
  have hn := congrArg BitVec.toNat heq
  rw [imageAddress_nat hplaced hfit, shaEntry_toNat hplaced] at hn
  unfold e1Offset e1Size at hl
  omega

private theorem bytesAt_get!_local' (m : Lantern.Reference.Memory) (b n i : Nat) (hi : i < n) :
    (bytesAt m b n).get! i = byteAt m (b + i) := by
  have hsz : i < (bytesAt m b n).data.size := by
    change i < (bytesAt m b n).size; rw [bytesAt_size]; exact hi
  change (bytesAt m b n).data[i]! = byteAt m (b + i)
  rw [getElem!_pos (bytesAt m b n).data i hsz]
  change (List.map (fun j => byteAt m (b + j)) (List.range n)).toArray[i]'(by simp [hi]) = byteAt m (b + i)
  simp

private theorem shaPerm_isSome_iff (e1Base p : Addr) :
    (Lantern.RISCV64.lantern_e1_hash2.shaPerm e1Base p).isSome = ramWindowPred p 1 := by
  unfold Lantern.RISCV64.lantern_e1_hash2.shaPerm ramWindowPred
  by_cases h : RAMWindow p 1
  · simp [h]; split_ifs <;> rfl
  · simp [h]

private theorem perm_rwx_rx : Arm64.Perm.rx.rwx = Arm64.Perm.rx := rfl
private theorem perm_rwx_rw : Arm64.Perm.rw.rwx = Arm64.Perm.rw := rfl

private theorem shaPerm_mem_perm_rx (e1Base : Addr) (s : CPU) (p : Addr)
    (hw : RAMWindow p 1)
    (hin : e1Base.toNat ≤ p.toNat ∧ p.toNat < e1Base.toNat + 1456) :
    (toCryptoCPU s (Lantern.RISCV64.lantern_e1_hash2.shaPerm e1Base)).mem.perm p =
      some Arm64.Perm.rx := by
  have hts : Lantern.RISCV64.lantern_e1_hash2.textSize = 1456 := rfl
  simp [toCryptoCPU, Arm64.Memory.perm, Arm64.Memory.ofFn,
    Lantern.RISCV64.lantern_e1_hash2.shaPerm, hw, hts, hin, perm_rwx_rx]

private theorem crypto_to_scalarBoard {m : SailMachine}
    (bc : Crypto.RISCV64.SailPort.ScalarBoard m) : ScalarBoard m :=
  ⟨bc.misa, bc.privilege, bc.status, bc.security, bc.pmpConfig, bc.pmpAddresses, bc.htif, bc.pma⟩

private theorem sailRunToReturn_det : ∀ (k1 k2 : Nat) (m m1 m2 : SailMachine),
    (sailRunToReturn k1).run m = .ok true m1 →
    (sailRunToReturn k2).run m = .ok true m2 →
    m1 = m2
  | 0, _, _, _, _, h1, _ => by simp [sailRunToReturn] at h1
  | _, 0, _, _, _, _, h2 => by simp [sailRunToReturn] at h2
  | k1 + 1, k2 + 1, m, m1, m2, h1, h2 => by
    unfold sailRunToReturn at h1 h2
    rw [run_bind] at h1 h2
    cases hs : Lantern.Models.RISCV64.stepScalar.run m with
    | error _ _ => rw [hs] at h1; cases h1
    | ok opt mMid =>
      rw [hs] at h1 h2
      dsimp only at h1 h2
      cases opt with
      | none => simp at h1
      | some ast =>
        by_cases hret : Crypto.RISCV64.SailPort.scalarOp ast = some .ret
        · simp only [hret, ↓reduceIte, run_pure, EStateM.Result.ok.injEq] at h1 h2
          exact h1.2.symm.trans h2.2
        · simp only [hret, ↓reduceIte] at h1 h2
          exact sailRunToReturn_det k1 k2 mMid m1 m2 h1 h2

private theorem step_perm (i : Crypto.RISCV64.Instruction) (s : Crypto.RISCV64.CPU) (p : Addr) :
    (i.step s).mem.perm p = s.mem.perm p := by
  unfold Crypto.RISCV64.Instruction.step
  cases i.op with
  | store w _ _ _ =>
    cases w <;> simp [Crypto.RISCV64.Width.store, Crypto.RISCV64.CPU.write, Arm64.Memory.write32, Arm64.Memory.write64]
  | branch test lhs rhs _ =>
    dsimp only
    cases test.taken (s.reg lhs) (s.reg rhs) <;> rfl
  | _ => rfl

private theorem run_perm (code : List Crypto.RISCV64.Instruction) (s : Crypto.RISCV64.CPU) (p : Addr) :
    (Crypto.RISCV64.run code s).mem.perm p = s.mem.perm p := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih => exact (ih (i.step s)).trans (step_perm i s p)

/-! ### Section 3: Straight-line Replay of `lantern_e1_hash2` at `base + 208#64` -/

structure E1PhaseAPost (base sp0 ra0 : Addr) (shaOffset : Nat) (leftPtr rightPtr outPtr : Nat)
    (s0 s : CPU) : Prop where
  pc : s.pc = base + 234#64
  ra : s.reg 1#5 = ra0
  sp : s.reg 2#5 = sp0 - 112#64
  t0 : s.reg 5#5 = sp0 - 112#64 + 32#64
  a0 : s.reg 10#5 = addr leftPtr
  a1 : s.reg 11#5 = addr rightPtr
  pres : ∀ r ∈ lp64dPreservedRegs, s.reg (BitVec.ofNat 5 r) =
    if r = 2 then sp0 - 112#64 else s0.reg (BitVec.ofNat 5 r)
  loaded : CodeLoaded base shaOffset s.mem
  outside : ∀ p, ¬Within (sp0 - 592#64).toNat 592 p → s.mem p = s0.mem p
  slotRa : read64Mem s.mem (sp0 - 112#64 + 96#64) = ra0
  slotOut : read64Mem s.mem (sp0 - 112#64 + 0#64) = addr outPtr
  slotSize : read64Mem s.mem (sp0 - 112#64 + 8#64) = 88#64
  slotOff : read64Mem s.mem (sp0 - 112#64 + 16#64) = 24#64
  slotCnt : read64Mem s.mem (sp0 - 112#64 + 24#64) = 64#64

structure E1PhaseBPost (base sp0 ra0 : Addr) (shaOffset : Nat) (leftPtr rightPtr outPtr : Nat)
    (s0 s : CPU) : Prop where
  pc : s.pc = base + 270#64
  ra : s.reg 1#5 = ra0
  sp : s.reg 2#5 = sp0 - 112#64
  t0 : s.reg 5#5 = sp0 - 112#64 + 64#64
  a1 : s.reg 11#5 = addr rightPtr
  pres : ∀ r ∈ lp64dPreservedRegs, s.reg (BitVec.ofNat 5 r) =
    if r = 2 then sp0 - 112#64 else s0.reg (BitVec.ofNat 5 r)
  loaded : CodeLoaded base shaOffset s.mem
  outside : ∀ p, ¬Within (sp0 - 592#64).toNat 592 p → s.mem p = s0.mem p
  slotRa : read64Mem s.mem (sp0 - 112#64 + 96#64) = ra0
  slotOut : read64Mem s.mem (sp0 - 112#64 + 0#64) = addr outPtr
  slotSize : read64Mem s.mem (sp0 - 112#64 + 8#64) = 88#64
  slotOff : read64Mem s.mem (sp0 - 112#64 + 16#64) = 24#64
  slotCnt : read64Mem s.mem (sp0 - 112#64 + 24#64) = 64#64
  left0 : read64Mem s.mem (sp0 - 112#64 + 32#64) = read64Mem s0.mem (addr leftPtr + 0#64)
  left1 : read64Mem s.mem (sp0 - 112#64 + 40#64) = read64Mem s0.mem (addr leftPtr + 8#64)
  left2 : read64Mem s.mem (sp0 - 112#64 + 48#64) = read64Mem s0.mem (addr leftPtr + 16#64)
  left3 : read64Mem s.mem (sp0 - 112#64 + 56#64) = read64Mem s0.mem (addr leftPtr + 24#64)

structure E1ShaEntry (base sp0 ra0 : Addr) (shaOffset : Nat) (leftPtr rightPtr outPtr : Nat)
    (s0 s : CPU) : Prop where
  pc : s.pc = shaEntry base shaOffset
  ra : s.reg 1#5 = base + 314#64
  sp : s.reg 2#5 = sp0 - 112#64
  a0 : s.reg 10#5 = sp0 - 112#64 + 8#64
  a1 : s.reg 11#5 = addr outPtr
  pres : ∀ r ∈ lp64dPreservedRegs, s.reg (BitVec.ofNat 5 r) =
    if r = 2 then sp0 - 112#64 else s0.reg (BitVec.ofNat 5 r)
  loaded : CodeLoaded base shaOffset s.mem
  outside : ∀ p, ¬Within (sp0 - 592#64).toNat 592 p → s.mem p = s0.mem p
  slotRa : read64Mem s.mem (sp0 - 112#64 + 96#64) = ra0
  slotSize : read64Mem s.mem (sp0 - 112#64 + 8#64) = 88#64
  slotOff : read64Mem s.mem (sp0 - 112#64 + 16#64) = 24#64
  slotCnt : read64Mem s.mem (sp0 - 112#64 + 24#64) = 64#64
  left0 : read64Mem s.mem (sp0 - 112#64 + 32#64) = read64Mem s0.mem (addr leftPtr + 0#64)
  left1 : read64Mem s.mem (sp0 - 112#64 + 40#64) = read64Mem s0.mem (addr leftPtr + 8#64)
  left2 : read64Mem s.mem (sp0 - 112#64 + 48#64) = read64Mem s0.mem (addr leftPtr + 16#64)
  left3 : read64Mem s.mem (sp0 - 112#64 + 56#64) = read64Mem s0.mem (addr leftPtr + 24#64)
  right0 : read64Mem s.mem (sp0 - 112#64 + 64#64) = read64Mem s0.mem (addr rightPtr + 0#64)
  right1 : read64Mem s.mem (sp0 - 112#64 + 72#64) = read64Mem s0.mem (addr rightPtr + 8#64)
  right2 : read64Mem s.mem (sp0 - 112#64 + 80#64) = read64Mem s0.mem (addr rightPtr + 16#64)
  right3 : read64Mem s.mem (sp0 - 112#64 + 88#64) = read64Mem s0.mem (addr rightPtr + 24#64)

structure E1ShaExit (base sp0 ra0 : Addr) (shaOffset : Nat) (leftPtr rightPtr outPtr : Nat)
    (s0 s : CPU) : Prop where
  pc : s.pc = base + 314#64
  sp : s.reg 2#5 = sp0 - 112#64
  a0 : s.reg 10#5 = 0#64
  pres : ∀ r ∈ lp64dPreservedRegs, s.reg (BitVec.ofNat 5 r) =
    if r = 2 then sp0 - 112#64 else s0.reg (BitVec.ofNat 5 r)
  loaded : CodeLoaded base shaOffset s.mem
  slotRa : read64Mem s.mem (sp0 - 112#64 + 96#64) = ra0
  digest : HoldsBytes s.mem outPtr
    (Lantern.Reference.DepositTreeRoot.hashPairBytes (bytesAt s0.mem leftPtr 32) (bytesAt s0.mem rightPtr 32))
  outside : ∀ p, ¬Within outPtr 32 p → ¬Within (sp0 - 592#64).toNat 592 p → s.mem p = s0.mem p

private theorem stk112_win {sp0 : Addr} (hlo : 0x80000000 + 592 ≤ sp0.toNat) (hhi : sp0.toNat ≤ 0x100000000)
    (k sz : Nat) (hk : k + sz ≤ 112) :
    RAMWindow (sp0 - 112#64 + BitVec.ofNat 64 k) sz := by
  unfold RAMWindow
  rw [show (112#64 : Addr) = BitVec.ofNat 64 112 from rfl,
      stack_sub_add_toNat sp0 112 k (by omega) (by omega)]
  omega

private theorem stk112_align {sp0 : Addr} (hal16 : sp0.toNat % 16 = 0)
    (hlo : 592 ≤ sp0.toNat) (k : Nat) (hk : k ≤ 112) (hk8 : k % 8 = 0) :
    (sp0 - 112#64 + BitVec.ofNat 64 k).toNat % 8 = 0 := by
  rw [show (112#64 : Addr) = BitVec.ofNat 64 112 from rfl,
      stack_sub_add_toNat sp0 112 k (by omega) hk]
  omega

private theorem buf_win_sub {ptr : Nat} (hram : RAMWindow (addr ptr) 32) (hfit : Fits ptr 32)
    (off : Nat) (hoff : off + 8 ≤ 32) :
    RAMWindow (addr ptr + BitVec.ofNat 64 off) 8 := by
  rw [addr_add_nat ptr off (by unfold Fits at hfit; omega)]
  unfold RAMWindow addr at hram ⊢
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)] at hram ⊢
  omega

private theorem buf_align_sub {ptr : Nat} (h8 : ptr % 8 = 0) (hfit : Fits ptr 32)
    (off : Nat) (hoff : off + 8 ≤ 32) (hoff8 : off % 8 = 0) :
    (addr ptr + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  unfold Fits at hfit
  have hlt : ptr + off < 2 ^ 64 := by omega
  rw [addr_add_nat ptr off hlt, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

private theorem buf_addr_eq (ptr off : Nat) :
    BitVec.ofNat 64 ptr + BitVec.ofNat 64 off = addr ptr + BitVec.ofNat 64 off := rfl




private theorem cpuPut_pc (s : CPU) (r : Reg) (v : Addr) :
    (cpuPut s r v).pc = s.pc := by
  unfold cpuPut writeRegCpu; split <;> rfl

private theorem cpuPut_mem (s : CPU) (r : Reg) (v : Addr) :
    (cpuPut s r v).mem = s.mem := by
  unfold cpuPut writeRegCpu; split <;> rfl

private theorem cpuStep_utype (s : CPU) (imm : BitVec 20) (rd : Reg) :
    cpuStep s (.Make_instruction_U (.UTYPE (imm, .Regidx rd, .AUIPC))) =
      cpuPut (cpuAdvance s 4) rd (s.pc + (imm ++ 0#12).signExtend 64) := rfl
private theorem cpuStep_itype (s : CPU) (imm : BitVec 12) (rs1 rd : Reg) :
    cpuStep s (.Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ADDI))) =
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + imm.signExtend 64) := rfl
private theorem cpuStep_jalr (s : CPU) (imm : BitVec 12) (rs1 rd : Reg) :
    cpuStep s (.Make_instruction_J (.JALR (imm, .Regidx rs1, .Regidx rd))) =
      cpuPut { s with pc := (s.reg rs1 + imm.signExtend 64) &&& (~~~1#64) } rd (cpuAdvance s 4).pc := rfl
private theorem cpuStep_load8 (s : CPU) (imm : BitVec 12) (rs1 rd : Reg) :
    cpuStep s (.Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 8))) =
      cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg rs1 + imm.signExtend 64)) := rfl
private theorem cpuStep_store8 (s : CPU) (imm : BitVec 12) (rs2 rs1 : Reg) :
    cpuStep s (.Make_instruction_S (.STORE (imm, .Regidx rs2, .Regidx rs1, 8))) =
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg rs1 + imm.signExtend 64) (s.reg rs2) } := rfl
private theorem cpuStep_c_addi16sp (s : CPU) (nzimm : BitVec 6) :
    cpuStep s (.Make_instruction_C (.C_ADDI16SP nzimm)) =
      cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + (nzimm +++ 0#4).signExtend 64) := rfl
private theorem cpuStep_c_addi4spn (s : CPU) (c : BitVec 3) (imm : BitVec 8) :
    cpuStep s (.Make_instruction_C (.C_ADDI4SPN (cregidx.Cregidx c, imm))) =
      cpuPut (cpuAdvance s 2) (BitVec.ofNat 5 (8 + c.toNat)) (s.reg 2#5 + (0#2 +++ (imm +++ 0#2)).zeroExtend 64) := rfl
private theorem cpuStep_c_li (s : CPU) (imm : BitVec 6) (rd : Reg) :
    cpuStep s (.Make_instruction_C (.C_LI (imm, .Regidx rd))) =
      cpuPut (cpuAdvance s 2) rd (imm.signExtend 64) := rfl
private theorem cpuStep_c_ldsp (s : CPU) (imm : BitVec 6) (rd : Reg) :
    cpuStep s (.Make_instruction_C (.C_LDSP (imm, .Regidx rd))) =
      cpuPut (cpuAdvance s 2) rd (read64Mem s.mem (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64)) := rfl
private theorem cpuStep_c_sdsp (s : CPU) (imm : BitVec 6) (rs2 : Reg) :
    cpuStep s (.Make_instruction_C (.C_SDSP (imm, .Regidx rs2))) =
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64) (s.reg rs2) } := rfl
private theorem cpuStep_c_jr (s : CPU) (rs1 : Reg) :
    cpuStep s (.Make_instruction_C (.C_JR (.Regidx rs1))) = { s with pc := s.reg rs1 } := rfl

private theorem e1_cpuStep_eq (s : CPU) (i : instruction)
    (h : i = Lantern.RISCV64.lantern_e1_hash2.i00 ∨ i = Lantern.RISCV64.lantern_e1_hash2.i02 ∨
         i = Lantern.RISCV64.lantern_e1_hash2.i04 ∨ i = Lantern.RISCV64.lantern_e1_hash2.i06 ∨
         i = Lantern.RISCV64.lantern_e1_hash2.i0a ∨ i = Lantern.RISCV64.lantern_e1_hash2.i0c ∨
         i = Lantern.RISCV64.lantern_e1_hash2.i0e ∨ i = Lantern.RISCV64.lantern_e1_hash2.i10 ∨
         i = Lantern.RISCV64.lantern_e1_hash2.i14 ∨ i = Lantern.RISCV64.lantern_e1_hash2.i16 ∨
         i = Lantern.RISCV64.lantern_e1_hash2.i1a ∨ i = Lantern.RISCV64.lantern_e1_hash2.i1e ∨
         i = Lantern.RISCV64.lantern_e1_hash2.i22 ∨ i = Lantern.RISCV64.lantern_e1_hash2.i26 ∨
         i = Lantern.RISCV64.lantern_e1_hash2.i2a ∨ i = Lantern.RISCV64.lantern_e1_hash2.i2e ∨
         i = Lantern.RISCV64.lantern_e1_hash2.i32 ∨ i = Lantern.RISCV64.lantern_e1_hash2.i36 ∨
         i = Lantern.RISCV64.lantern_e1_hash2.i3a ∨ i = Lantern.RISCV64.lantern_e1_hash2.i3e ∨
         i = Lantern.RISCV64.lantern_e1_hash2.i42 ∨ i = Lantern.RISCV64.lantern_e1_hash2.i4e ∨
         i = Lantern.RISCV64.lantern_e1_hash2.i52 ∨ i = Lantern.RISCV64.lantern_e1_hash2.i5e ∨
         i = Lantern.RISCV64.lantern_e1_hash2.i60 ∨ i = Lantern.RISCV64.lantern_e1_hash2.i62 ∨
         i = Lantern.RISCV64.lantern_e1_hash2.i66 ∨ i = Lantern.RISCV64.lantern_e1_hash2.i6a ∨
         i = Lantern.RISCV64.lantern_e1_hash2.i6c ∨ i = Lantern.RISCV64.lantern_e1_hash2.i6e) :
    cpuStep s i = Lantern.RISCV64.lantern_e1_hash2.cpuStep s i := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem e1_step_walk_cons {base : Addr} (hplaced : CodePlaced base shaOffset)
    {off : Nat} (hoff : off < 112)
    {m m' mf : SailMachine} {s sf : CPU} {evs : List Event}
    (hpc : s.pc = base + BitVec.ofNat 64 (208 + off))
    (inst : instruction)
    (hs : stepScalar.run m = .ok (some inst) m')
    (hret : Lantern.RISCV64.lantern_e1_hash2.isRetInst inst = false)
    (hag : StateAgrees ramWindowPred m' (cpuStep s inst))
    (hcpu_eq : cpuStep s inst = Lantern.RISCV64.lantern_e1_hash2.cpuStep s inst)
    (hrest : Lantern.RISCV64.lantern_e1_hash2.SailWalk (cryptoPermStart base shaOffset) (shaEntry base shaOffset)
      m' (cpuStep s inst) mf sf evs) :
    Lantern.RISCV64.lantern_e1_hash2.SailWalk (cryptoPermStart base shaOffset) (shaEntry base shaOffset)
      m s mf sf (Lantern.RISCV64.lantern_e1_hash2.mkEvent s inst :: evs) := by
  have hne : s.pc ≠ shaEntry base shaOffset := by rw [hpc]; exact ne_shaBase_lt hplaced hoff
  rw [hcpu_eq] at hag hrest
  exact Lantern.RISCV64.lantern_e1_hash2.SailWalk.step hne hs hret hag hrest

private theorem e1_step_walk_cons' {base : Addr} (hplaced : CodePlaced base shaOffset)
    {off : Nat} (hoff : off < 112)
    {m m' mf : SailMachine} {s s1 sf : CPU} {evs : List Event}
    (hpc : s.pc = base + BitVec.ofNat 64 (208 + off))
    (inst : instruction)
    (hs : stepScalar.run m = .ok (some inst) m')
    (hret : Lantern.RISCV64.lantern_e1_hash2.isRetInst inst = false)
    (heq : s1 = cpuStep s inst)
    (hag : StateAgrees ramWindowPred m' s1)
    (hcpu_eq : cpuStep s inst = Lantern.RISCV64.lantern_e1_hash2.cpuStep s inst)
    (hrest : Lantern.RISCV64.lantern_e1_hash2.SailWalk (cryptoPermStart base shaOffset) (shaEntry base shaOffset) m' s1 mf sf evs) :
    Lantern.RISCV64.lantern_e1_hash2.SailWalk (cryptoPermStart base shaOffset) (shaEntry base shaOffset)
      m s mf sf (Lantern.RISCV64.lantern_e1_hash2.mkEvent s inst :: evs) := by
  subst heq
  exact e1_step_walk_cons hplaced hoff hpc inst hs hret hag hcpu_eq hrest

set_option maxHeartbeats 2400000 in
private theorem e1_phaseA {base sp0 ra0 : Addr} {leftPtr rightPtr outPtr : Nat}
    {m0 : SailMachine} {s0 : CPU}
    (hb0 : ScalarBoard m0) (hag0 : StateAgrees ramWindowPred m0 s0)
    (hplaced : CodePlaced base shaOffset) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base shaOffset s0.mem)
    (hpc : s0.pc = base + 208#64)
    (hra : s0.reg 1#5 = ra0)
    (hsp : s0.reg 2#5 = sp0)
    (hsp_al16 : sp0.toNat % 16 = 0)
    (hsp_ram : 0x80000000 + 592 ≤ sp0.toNat ∧ sp0.toNat ≤ 0x100000000)
    (ha0 : s0.reg 10#5 = addr leftPtr)
    (ha1 : s0.reg 11#5 = addr rightPtr)
    (ha2 : s0.reg 12#5 = addr outPtr)
    (hstkApart : ∀ p, Within (sp0 - 592#64).toNat 592 p → ¬Within base.toNat (textSize shaOffset) p) :
    ∃ m10 s10, ScalarBoard m10 ∧ StateAgrees ramWindowPred m10 s10 ∧
      E1PhaseAPost base sp0 ra0 shaOffset leftPtr rightPtr outPtr s0 s10 ∧
      ∀ mf sf evsTail,
        Lantern.RISCV64.lantern_e1_hash2.SailWalk (cryptoPermStart base shaOffset) (shaEntry base shaOffset) m10 s10 mf sf evsTail →
        Lantern.RISCV64.lantern_e1_hash2.SailWalk (cryptoPermStart base shaOffset) (shaEntry base shaOffset) m0 s0 mf sf
          (Lantern.RISCV64.lantern_e1_hash2.phaseAEvents (base + 208#64) sp0 ++ evsTail) := by
  have hts : textSize shaOffset = shaOffset + 1344 := rfl
  have hlink_min : 320 ≤ shaOffset := hplaced.link.1
  -- Step 0: i00 @ 208 + 0x00: c.addi16sp -112
  obtain ⟨m1, hs1, hb1, hag1⟩ := step_rvc_addi16sp hb0 hag0 hplaced hbase8 hload 208 hpc
    (by decide) (by decide) 0x7159#16 ((img_e1_half 0x00 208 rfl (by omega) (by decide)).trans e1_half_00)
    (e1_rvc_true _ (Or.inl rfl)) 0x39#6 (e1_dec16_a m0 hb0.bare).1
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = cpuStep s0 Lantern.RISCV64.lantern_e1_hash2.i00 := ⟨_, rfl⟩
  rw [← hs1_eq] at hag1
  have hs1_pc : s1.pc = base + 210#64 := by rw [hs1_eq, cpuStep_c_addi16sp, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hpc, BitVec.add_assoc]; rfl
  have hs1_sp : s1.reg 2#5 = sp0 - 112#64 := by
    rw [hs1_eq, cpuStep_c_addi16sp, cpuPut_reg_eq _ (by decide), hsp]
    rw [show ((0x39#6 : BitVec 6) +++ 0#4).signExtend 64 = -112#64 from by decide, ← BitVec.sub_eq_add_neg]
  have hs1_reg {r : Reg} (hr2 : r ≠ 2#5) : s1.reg r = s0.reg r := by
    rw [hs1_eq, cpuStep_c_addi16sp]; rw [cpuPut_reg_ne _ hr2]; rfl
  have hs1_mem : s1.mem = s0.mem := by rw [hs1_eq, cpuStep_c_addi16sp, cpuPut_mem]; rfl
  -- Step 1: i02 @ 208 + 0x02: c.sdsp ra, 96(sp)
  have hwin_96 : RAMWindow (s1.reg 2#5 + ((0x0c#6 : BitVec 6) +++ 0#3).zeroExtend 64) 8 := by
    rw [hs1_sp, show ((0x0c#6 : BitVec 6) +++ 0#3).zeroExtend 64 = BitVec.ofNat 64 96 from by decide]
    exact stk112_win hsp_ram.1 hsp_ram.2 96 8 (by omega)
  have hal_96 : (s1.reg 2#5 + ((0x0c#6 : BitVec 6) +++ 0#3).zeroExtend 64).toNat % 8 = 0 := by
    rw [hs1_sp, show ((0x0c#6 : BitVec 6) +++ 0#3).zeroExtend 64 = BitVec.ofNat 64 96 from by decide]
    exact stk112_align hsp_al16 (by omega) 96 (by omega) (by decide)
  obtain ⟨m2, hs2, hb2, hag2⟩ := step_rvc_sdsp hb1 hag1 hplaced hbase8 (hs1_mem ▸ hload) 210 hs1_pc
    (by decide) (by decide) 0xf086#16 ((img_e1_half 0x02 210 rfl (by omega) (by decide)).trans e1_half_02)
    (e1_rvc_true _ (Or.inr (Or.inl rfl))) 0x0c#6 1#5 (e1_dec16_a m1 hb1.bare).2.1 hwin_96 hal_96
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = cpuStep s1 Lantern.RISCV64.lantern_e1_hash2.i02 := ⟨_, rfl⟩
  rw [← hs2_eq] at hag2
  have hs2_pc : s2.pc = base + 212#64 := by rw [hs2_eq, cpuStep_c_sdsp]; dsimp only [cpuAdvance]; rw [hs1_pc, BitVec.add_assoc]; rfl
  have hs2_reg (r : Reg) : s2.reg r = s1.reg r := by rw [hs2_eq, cpuStep_c_sdsp]; rfl
  have hs2_mem : s2.mem = store64Mem s1.mem (sp0 - 112#64 + 96#64) ra0 := by
    rw [hs2_eq, cpuStep_c_sdsp]; rw [hs1_sp, hs1_reg (by decide), hra]; rfl
  have hs2_load : CodeLoaded base shaOffset s2.mem := by
    rw [hs2_mem]; exact codeLoaded_write64_sub (hs1_mem ▸ hload) (by omega) hstkApart hplaced 96 (by omega) _
  have hs2_out : ∀ p, ¬Within (sp0 - 592#64).toNat 592 p → s2.mem p = s0.mem p := by
    rw [hs2_mem]; exact outside_within_store64Mem s1.mem s0.mem sp0 112 592 (by omega) (by omega)
      (fun _ _ => by rw [hs1_mem]) 96 (by omega) _
  have hslot2_ra : read64Mem s2.mem (sp0 - 112#64 + 96#64) = ra0 := by
    rw [hs2_mem]; exact read64Mem_store64Mem_hit s1.mem _ (stk112_win hsp_ram.1 hsp_ram.2 96 8 (by omega)) _
  -- Step 2: i04 @ 208 + 0x04: c.sdsp a2, 0(sp)
  have hwin_0 : RAMWindow (s2.reg 2#5 + ((0x00#6 : BitVec 6) +++ 0#3).zeroExtend 64) 8 := by
    rw [hs2_reg, hs1_sp, show ((0x00#6 : BitVec 6) +++ 0#3).zeroExtend 64 = BitVec.ofNat 64 0 from rfl]
    exact stk112_win hsp_ram.1 hsp_ram.2 0 8 (by omega)
  have hal_0 : (s2.reg 2#5 + ((0x00#6 : BitVec 6) +++ 0#3).zeroExtend 64).toNat % 8 = 0 := by
    rw [hs2_reg, hs1_sp, show ((0x00#6 : BitVec 6) +++ 0#3).zeroExtend 64 = BitVec.ofNat 64 0 from rfl]
    exact stk112_align hsp_al16 (by omega) 0 (by omega) (by decide)
  obtain ⟨m3, hs3, hb3, hag3⟩ := step_rvc_sdsp hb2 hag2 hplaced hbase8 hs2_load 212 hs2_pc
    (by decide) (by decide) 0xe032#16 ((img_e1_half 0x04 212 rfl (by omega) (by decide)).trans e1_half_04)
    (e1_rvc_true _ (Or.inr (Or.inr (Or.inl rfl)))) 0x00#6 12#5 (e1_dec16_a m2 hb2.bare).2.2.1 hwin_0 hal_0
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = cpuStep s2 Lantern.RISCV64.lantern_e1_hash2.i04 := ⟨_, rfl⟩
  rw [← hs3_eq] at hag3
  have hs3_pc : s3.pc = base + 214#64 := by rw [hs3_eq, cpuStep_c_sdsp]; dsimp only [cpuAdvance]; rw [hs2_pc, BitVec.add_assoc]; rfl
  have hs3_reg (r : Reg) : s3.reg r = s2.reg r := by rw [hs3_eq, cpuStep_c_sdsp]; rfl
  have hs3_mem : s3.mem = store64Mem s2.mem (sp0 - 112#64 + 0#64) (addr outPtr) := by
    rw [hs3_eq, cpuStep_c_sdsp]; rw [hs2_reg, hs1_sp, hs2_reg, hs1_reg (by decide), ha2]; rfl
  have hs3_load : CodeLoaded base shaOffset s3.mem := by
    rw [hs3_mem]; exact codeLoaded_write64_sub hs2_load (by omega) hstkApart hplaced 0 (by omega) _
  have hs3_out : ∀ p, ¬Within (sp0 - 592#64).toNat 592 p → s3.mem p = s0.mem p := by
    rw [hs3_mem]; exact outside_within_store64Mem s2.mem s0.mem sp0 112 592 (by omega) (by omega)
      hs2_out 0 (by omega) _
  have hslot3_ra : read64Mem s3.mem (sp0 - 112#64 + 96#64) = ra0 := by
    rw [hs3_mem, read64Mem_store64Mem_disjoint_sub s2.mem sp0 112 0 96 (by omega) (by omega) (by omega) (by omega) _]
    exact hslot2_ra
  have hslot3_out : read64Mem s3.mem (sp0 - 112#64 + 0#64) = addr outPtr := by
    rw [hs3_mem]; exact read64Mem_store64Mem_hit s2.mem _ (stk112_win hsp_ram.1 hsp_ram.2 0 8 (by omega)) _
  -- Step 3: i06 @ 208 + 0x06: addi t0, zero, 88
  obtain ⟨m4, hs4, hb4, hag4⟩ := step_base_addi hb3 hag3 hplaced hbase8 hs3_load 214 hs3_pc
    (by decide) (by decide) 0x05800293#32 ((img_e1_word 0x06 214 rfl (by omega) (by decide)).trans e1_word_06)
    (by rw [img_e1_half 0x06 214 rfl (by omega) (by decide)]; exact e1_hbase_06) 0x058#12 0#5 5#5 (e1_dec32_a m3 hb3.bare).1
  obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = cpuStep s3 Lantern.RISCV64.lantern_e1_hash2.i06 := ⟨_, rfl⟩
  rw [← hs4_eq] at hag4
  have hs4_pc : s4.pc = base + 218#64 := by rw [hs4_eq, cpuStep_itype, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs3_pc, BitVec.add_assoc]; rfl
  have hs4_t0 : s4.reg 5#5 = 88#64 := by
    rw [hs4_eq, cpuStep_itype]; rw [cpuPut_reg_eq _ (by decide), show s3.reg 0#5 = 0#64 from rfl]; rfl
  have hs4_reg {r : Reg} (hr5 : r ≠ 5#5) : s4.reg r = s3.reg r := by
    rw [hs4_eq, cpuStep_itype]; rw [cpuPut_reg_ne _ hr5]; rfl
  have hs4_mem : s4.mem = s3.mem := by rw [hs4_eq, cpuStep_itype, cpuPut_mem]; rfl
  -- Step 4: i0a @ 208 + 0x0a: c.sdsp t0, 8(sp)
  have hwin_8 : RAMWindow (s4.reg 2#5 + ((0x01#6 : BitVec 6) +++ 0#3).zeroExtend 64) 8 := by
    rw [hs4_reg (by decide), hs3_reg, hs2_reg, hs1_sp,
        show ((0x01#6 : BitVec 6) +++ 0#3).zeroExtend 64 = BitVec.ofNat 64 8 from by decide]
    exact stk112_win hsp_ram.1 hsp_ram.2 8 8 (by omega)
  have hal_8 : (s4.reg 2#5 + ((0x01#6 : BitVec 6) +++ 0#3).zeroExtend 64).toNat % 8 = 0 := by
    rw [hs4_reg (by decide), hs3_reg, hs2_reg, hs1_sp,
        show ((0x01#6 : BitVec 6) +++ 0#3).zeroExtend 64 = BitVec.ofNat 64 8 from by decide]
    exact stk112_align hsp_al16 (by omega) 8 (by omega) (by decide)
  obtain ⟨m5, hs5, hb5, hag5⟩ := step_rvc_sdsp hb4 hag4 hplaced hbase8 (hs4_mem ▸ hs3_load) 218 hs4_pc
    (by decide) (by decide) 0xe416#16 ((img_e1_half 0x0a 218 rfl (by omega) (by decide)).trans e1_half_0a)
    (e1_rvc_true _ (by decide)) 0x01#6 5#5 (e1_dec16_a m4 hb4.bare).2.2.2.1 hwin_8 hal_8
  obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = cpuStep s4 Lantern.RISCV64.lantern_e1_hash2.i0a := ⟨_, rfl⟩
  rw [← hs5_eq] at hag5
  have hs5_pc : s5.pc = base + 220#64 := by rw [hs5_eq, cpuStep_c_sdsp]; dsimp only [cpuAdvance]; rw [hs4_pc, BitVec.add_assoc]; rfl
  have hs5_reg (r : Reg) : s5.reg r = s4.reg r := by rw [hs5_eq, cpuStep_c_sdsp]; rfl
  have hs5_mem : s5.mem = store64Mem s4.mem (sp0 - 112#64 + 8#64) 88#64 := by
    rw [hs5_eq, cpuStep_c_sdsp]; rw [hs4_reg (by decide), hs3_reg, hs2_reg, hs1_sp, hs4_t0]; rfl
  have hs5_load : CodeLoaded base shaOffset s5.mem := by
    rw [hs5_mem]; exact codeLoaded_write64_sub (hs4_mem ▸ hs3_load) (by omega) hstkApart hplaced 8 (by omega) _
  have hs5_out : ∀ p, ¬Within (sp0 - 592#64).toNat 592 p → s5.mem p = s0.mem p := by
    rw [hs5_mem]; exact outside_within_store64Mem s4.mem s0.mem sp0 112 592 (by omega) (by omega)
      (hs4_mem ▸ hs3_out) 8 (by omega) _
  have hslot5_ra : read64Mem s5.mem (sp0 - 112#64 + 96#64) = ra0 := by
    rw [hs5_mem, read64Mem_store64Mem_disjoint_sub s4.mem sp0 112 8 96 (by omega) (by omega) (by omega) (by omega) _]
    exact hs4_mem ▸ hslot3_ra
  have hslot5_out : read64Mem s5.mem (sp0 - 112#64 + 0#64) = addr outPtr := by
    rw [hs5_mem, read64Mem_store64Mem_disjoint_sub s4.mem sp0 112 8 0 (by omega) (by omega) (by omega) (by omega) _]
    exact hs4_mem ▸ hslot3_out
  have hslot5_sz : read64Mem s5.mem (sp0 - 112#64 + 8#64) = 88#64 := by
    rw [hs5_mem]; exact read64Mem_store64Mem_hit s4.mem _ (stk112_win hsp_ram.1 hsp_ram.2 8 8 (by omega)) _
  -- Step 5: i0c @ 208 + 0x0c: c.li t0, 24
  obtain ⟨m6, hs6, hb6, hag6⟩ := step_rvc_li hb5 hag5 hplaced hbase8 hs5_load 220 hs5_pc
    (by decide) (by decide) 0x42e1#16 ((img_e1_half 0x0c 220 rfl (by omega) (by decide)).trans e1_half_0c)
    (e1_rvc_true _ (by decide)) 0x18#6 5#5 (e1_dec16_a m5 hb5.bare).2.2.2.2.1
  obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = cpuStep s5 Lantern.RISCV64.lantern_e1_hash2.i0c := ⟨_, rfl⟩
  rw [← hs6_eq] at hag6
  have hs6_pc : s6.pc = base + 222#64 := by rw [hs6_eq]; dsimp only [cpuStep, cpuAdvance]; rw [hs5_pc, BitVec.add_assoc]; rfl
  have hs6_t0 : s6.reg 5#5 = 24#64 := by rw [hs6_eq]; dsimp only [cpuStep]; rw [cpuPut_reg_eq _ (by decide)]; rfl
  have hs6_reg {r : Reg} (hr5 : r ≠ 5#5) : s6.reg r = s5.reg r := by
    rw [hs6_eq]; dsimp only [cpuStep]; rw [cpuPut_reg_ne _ hr5]; rfl
  have hs6_mem : s6.mem = s5.mem := by rw [hs6_eq]; rfl
  -- Step 6: i0e @ 208 + 0x0e: c.sdsp t0, 16(sp)
  have hwin_16 : RAMWindow (s6.reg 2#5 + ((0x02#6 : BitVec 6) +++ 0#3).zeroExtend 64) 8 := by
    rw [hs6_reg (by decide), hs5_reg, hs4_reg (by decide), hs3_reg, hs2_reg, hs1_sp,
        show ((0x02#6 : BitVec 6) +++ 0#3).zeroExtend 64 = BitVec.ofNat 64 16 from by decide]
    exact stk112_win hsp_ram.1 hsp_ram.2 16 8 (by omega)
  have hal_16 : (s6.reg 2#5 + ((0x02#6 : BitVec 6) +++ 0#3).zeroExtend 64).toNat % 8 = 0 := by
    rw [hs6_reg (by decide), hs5_reg, hs4_reg (by decide), hs3_reg, hs2_reg, hs1_sp,
        show ((0x02#6 : BitVec 6) +++ 0#3).zeroExtend 64 = BitVec.ofNat 64 16 from by decide]
    exact stk112_align hsp_al16 (by omega) 16 (by omega) (by decide)
  obtain ⟨m7, hs7, hb7, hag7⟩ := step_rvc_sdsp hb6 hag6 hplaced hbase8 (hs6_mem ▸ hs5_load) 222 hs6_pc
    (by decide) (by decide) 0xe816#16 ((img_e1_half 0x0e 222 rfl (by omega) (by decide)).trans e1_half_0e)
    (e1_rvc_true _ (by decide)) 0x02#6 5#5 (e1_dec16_a m6 hb6.bare).2.2.2.2.2 hwin_16 hal_16
  obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = cpuStep s6 Lantern.RISCV64.lantern_e1_hash2.i0e := ⟨_, rfl⟩
  rw [← hs7_eq] at hag7
  have hs7_pc : s7.pc = base + 224#64 := by rw [hs7_eq, cpuStep_c_sdsp]; dsimp only [cpuAdvance]; rw [hs6_pc, BitVec.add_assoc]; rfl
  have hs7_reg (r : Reg) : s7.reg r = s6.reg r := by rw [hs7_eq, cpuStep_c_sdsp]; rfl
  have hs7_mem : s7.mem = store64Mem s6.mem (sp0 - 112#64 + 16#64) 24#64 := by
    rw [hs7_eq, cpuStep_c_sdsp]; rw [hs6_reg (by decide), hs5_reg, hs4_reg (by decide), hs3_reg, hs2_reg, hs1_sp, hs6_t0]; rfl
  have hs7_load : CodeLoaded base shaOffset s7.mem := by
    rw [hs7_mem]; exact codeLoaded_write64_sub (hs6_mem ▸ hs5_load) (by omega) hstkApart hplaced 16 (by omega) _
  have hs7_out : ∀ p, ¬Within (sp0 - 592#64).toNat 592 p → s7.mem p = s0.mem p := by
    rw [hs7_mem]; exact outside_within_store64Mem s6.mem s0.mem sp0 112 592 (by omega) (by omega)
      (hs6_mem ▸ hs5_out) 16 (by omega) _
  have hslot7_ra : read64Mem s7.mem (sp0 - 112#64 + 96#64) = ra0 := by
    rw [hs7_mem, read64Mem_store64Mem_disjoint_sub s6.mem sp0 112 16 96 (by omega) (by omega) (by omega) (by omega) _]
    exact hs6_mem ▸ hslot5_ra
  have hslot7_out : read64Mem s7.mem (sp0 - 112#64 + 0#64) = addr outPtr := by
    rw [hs7_mem, read64Mem_store64Mem_disjoint_sub s6.mem sp0 112 16 0 (by omega) (by omega) (by omega) (by omega) _]
    exact hs6_mem ▸ hslot5_out
  have hslot7_sz : read64Mem s7.mem (sp0 - 112#64 + 8#64) = 88#64 := by
    rw [hs7_mem, read64Mem_store64Mem_disjoint_sub s6.mem sp0 112 16 8 (by omega) (by omega) (by omega) (by omega) _]
    exact hs6_mem ▸ hslot5_sz
  have hslot7_off : read64Mem s7.mem (sp0 - 112#64 + 16#64) = 24#64 := by
    rw [hs7_mem]; exact read64Mem_store64Mem_hit s6.mem _ (stk112_win hsp_ram.1 hsp_ram.2 16 8 (by omega)) _
  -- Step 7: i10 @ 208 + 0x10: addi t0, zero, 64
  obtain ⟨m8, hs8, hb8, hag8⟩ := step_base_addi hb7 hag7 hplaced hbase8 hs7_load 224 hs7_pc
    (by decide) (by decide) 0x04000293#32 ((img_e1_word 0x10 224 rfl (by omega) (by decide)).trans e1_word_10)
    (by rw [img_e1_half 0x10 224 rfl (by omega) (by decide)]; exact e1_hbase_10) 0x040#12 0#5 5#5 (e1_dec32_a m7 hb7.bare).2.1
  obtain ⟨s8, hs8_eq⟩ : ∃ s8, s8 = cpuStep s7 Lantern.RISCV64.lantern_e1_hash2.i10 := ⟨_, rfl⟩
  rw [← hs8_eq] at hag8
  have hs8_pc : s8.pc = base + 228#64 := by rw [hs8_eq, cpuStep_itype, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs7_pc, BitVec.add_assoc]; rfl
  have hs8_t0 : s8.reg 5#5 = 64#64 := by
    rw [hs8_eq, cpuStep_itype]; rw [cpuPut_reg_eq _ (by decide), show s7.reg 0#5 = 0#64 from rfl]; rfl
  have hs8_reg {r : Reg} (hr5 : r ≠ 5#5) : s8.reg r = s7.reg r := by
    rw [hs8_eq, cpuStep_itype]; rw [cpuPut_reg_ne _ hr5]; rfl
  have hs8_mem : s8.mem = s7.mem := by rw [hs8_eq, cpuStep_itype, cpuPut_mem]; rfl
  -- Step 8: i14 @ 208 + 0x14: c.sdsp t0, 24(sp)
  have hwin_24 : RAMWindow (s8.reg 2#5 + ((0x03#6 : BitVec 6) +++ 0#3).zeroExtend 64) 8 := by
    rw [hs8_reg (by decide), hs7_reg, hs6_reg (by decide), hs5_reg, hs4_reg (by decide), hs3_reg, hs2_reg, hs1_sp,
        show ((0x03#6 : BitVec 6) +++ 0#3).zeroExtend 64 = BitVec.ofNat 64 24 from by decide]
    exact stk112_win hsp_ram.1 hsp_ram.2 24 8 (by omega)
  have hal_24 : (s8.reg 2#5 + ((0x03#6 : BitVec 6) +++ 0#3).zeroExtend 64).toNat % 8 = 0 := by
    rw [hs8_reg (by decide), hs7_reg, hs6_reg (by decide), hs5_reg, hs4_reg (by decide), hs3_reg, hs2_reg, hs1_sp,
        show ((0x03#6 : BitVec 6) +++ 0#3).zeroExtend 64 = BitVec.ofNat 64 24 from by decide]
    exact stk112_align hsp_al16 (by omega) 24 (by omega) (by decide)
  obtain ⟨m9, hs9, hb9, hag9⟩ := step_rvc_sdsp hb8 hag8 hplaced hbase8 (hs8_mem ▸ hs7_load) 228 hs8_pc
    (by decide) (by decide) 0xec16#16 ((img_e1_half 0x14 228 rfl (by omega) (by decide)).trans e1_half_14)
    (e1_rvc_true _ (by decide)) 0x03#6 5#5 (e1_dec16_b m8 hb8.bare).1 hwin_24 hal_24
  obtain ⟨s9, hs9_eq⟩ : ∃ s9, s9 = cpuStep s8 Lantern.RISCV64.lantern_e1_hash2.i14 := ⟨_, rfl⟩
  rw [← hs9_eq] at hag9
  have hs9_pc : s9.pc = base + 230#64 := by rw [hs9_eq, cpuStep_c_sdsp]; dsimp only [cpuAdvance]; rw [hs8_pc, BitVec.add_assoc]; rfl
  have hs9_reg (r : Reg) : s9.reg r = s8.reg r := by rw [hs9_eq, cpuStep_c_sdsp]; rfl
  have hs9_mem : s9.mem = store64Mem s8.mem (sp0 - 112#64 + 24#64) 64#64 := by
    rw [hs9_eq, cpuStep_c_sdsp]; rw [hs8_reg (by decide), hs7_reg, hs6_reg (by decide), hs5_reg, hs4_reg (by decide), hs3_reg, hs2_reg, hs1_sp, hs8_t0]; rfl
  have hs9_load : CodeLoaded base shaOffset s9.mem := by
    rw [hs9_mem]; exact codeLoaded_write64_sub (hs8_mem ▸ hs7_load) (by omega) hstkApart hplaced 24 (by omega) _
  have hs9_out : ∀ p, ¬Within (sp0 - 592#64).toNat 592 p → s9.mem p = s0.mem p := by
    rw [hs9_mem]; exact outside_within_store64Mem s8.mem s0.mem sp0 112 592 (by omega) (by omega)
      (hs8_mem ▸ hs7_out) 24 (by omega) _
  have hslot9_ra : read64Mem s9.mem (sp0 - 112#64 + 96#64) = ra0 := by
    rw [hs9_mem, read64Mem_store64Mem_disjoint_sub s8.mem sp0 112 24 96 (by omega) (by omega) (by omega) (by omega) _]
    exact hs8_mem ▸ hslot7_ra
  have hslot9_out : read64Mem s9.mem (sp0 - 112#64 + 0#64) = addr outPtr := by
    rw [hs9_mem, read64Mem_store64Mem_disjoint_sub s8.mem sp0 112 24 0 (by omega) (by omega) (by omega) (by omega) _]
    exact hs8_mem ▸ hslot7_out
  have hslot9_sz : read64Mem s9.mem (sp0 - 112#64 + 8#64) = 88#64 := by
    rw [hs9_mem, read64Mem_store64Mem_disjoint_sub s8.mem sp0 112 24 8 (by omega) (by omega) (by omega) (by omega) _]
    exact hs8_mem ▸ hslot7_sz
  have hslot9_off : read64Mem s9.mem (sp0 - 112#64 + 16#64) = 24#64 := by
    rw [hs9_mem, read64Mem_store64Mem_disjoint_sub s8.mem sp0 112 24 16 (by omega) (by omega) (by omega) (by omega) _]
    exact hs8_mem ▸ hslot7_off
  have hslot9_cnt : read64Mem s9.mem (sp0 - 112#64 + 24#64) = 64#64 := by
    rw [hs9_mem]; exact read64Mem_store64Mem_hit s8.mem _ (stk112_win hsp_ram.1 hsp_ram.2 24 8 (by omega)) _
  -- Step 9: i16 @ 208 + 0x16: addi t0, sp, 32
  obtain ⟨m10, hs10, hb10, hag10⟩ := step_base_addi hb9 hag9 hplaced hbase8 hs9_load 230 hs9_pc
    (by decide) (by decide) 0x02010293#32 ((img_e1_word 0x16 230 rfl (by omega) (by decide)).trans e1_word_16)
    (by rw [img_e1_half 0x16 230 rfl (by omega) (by decide)]; exact e1_hbase_16) 0x020#12 2#5 5#5 (e1_dec32_a m9 hb9.bare).2.2.1
  obtain ⟨s10, hs10_eq⟩ : ∃ s10, s10 = cpuStep s9 Lantern.RISCV64.lantern_e1_hash2.i16 := ⟨_, rfl⟩
  rw [← hs10_eq] at hag10
  have hs10_pc : s10.pc = base + 234#64 := by rw [hs10_eq, cpuStep_itype, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs9_pc, BitVec.add_assoc]; rfl
  have hs10_t0 : s10.reg 5#5 = sp0 - 112#64 + 32#64 := by
    rw [hs10_eq, cpuStep_itype]
    rw [cpuPut_reg_eq _ (by decide), hs9_reg, hs8_reg (by decide), hs7_reg, hs6_reg (by decide),
        hs5_reg, hs4_reg (by decide), hs3_reg, hs2_reg, hs1_sp]
    rfl
  have hs10_reg {r : Reg} (hr5 : r ≠ 5#5) : s10.reg r = s9.reg r := by
    rw [hs10_eq, cpuStep_itype]; rw [cpuPut_reg_ne _ hr5]; rfl
  have hs10_mem : s10.mem = s9.mem := by rw [hs10_eq, cpuStep_itype, cpuPut_mem]; rfl
  have hpost : E1PhaseAPost base sp0 ra0 shaOffset leftPtr rightPtr outPtr s0 s10 :=
    { pc := hs10_pc
      ra := by rw [hs10_reg (by decide), hs9_reg, hs8_reg (by decide), hs7_reg, hs6_reg (by decide), hs5_reg, hs4_reg (by decide), hs3_reg, hs2_reg, hs1_reg (by decide), hra]
      sp := by rw [hs10_reg (by decide), hs9_reg, hs8_reg (by decide), hs7_reg, hs6_reg (by decide), hs5_reg, hs4_reg (by decide), hs3_reg, hs2_reg, hs1_sp]
      t0 := hs10_t0
      a0 := by rw [hs10_reg (by decide), hs9_reg, hs8_reg (by decide), hs7_reg, hs6_reg (by decide), hs5_reg, hs4_reg (by decide), hs3_reg, hs2_reg, hs1_reg (by decide), ha0]
      a1 := by rw [hs10_reg (by decide), hs9_reg, hs8_reg (by decide), hs7_reg, hs6_reg (by decide), hs5_reg, hs4_reg (by decide), hs3_reg, hs2_reg, hs1_reg (by decide), ha1]
      pres := by
        intro r hr_mem
        have hr5 : BitVec.ofNat 5 r ≠ 5#5 := by
          simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr_mem
          rcases hr_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hs10_reg hr5, hs9_reg, hs8_reg hr5, hs7_reg, hs6_reg hr5, hs5_reg, hs4_reg hr5, hs3_reg, hs2_reg]
        by_cases h2 : r = 2
        · subst h2; simp [hs1_sp]
        · have hr2 : BitVec.ofNat 5 r ≠ 2#5 := by
            simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr_mem
            rcases hr_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              first | exact absurd rfl h2 | decide
          simp [h2, hs1_reg hr2]
      loaded := hs10_mem ▸ hs9_load
      outside := hs10_mem ▸ hs9_out
      slotRa := hs10_mem ▸ hslot9_ra
      slotOut := hs10_mem ▸ hslot9_out
      slotSize := hs10_mem ▸ hslot9_sz
      slotOff := hs10_mem ▸ hslot9_off
      slotCnt := hs10_mem ▸ hslot9_cnt }
  refine ⟨m10, s10, hb10, hag10, hpost, ?_⟩
  intro mf sf evsTail htail
  have hev0 : Lantern.RISCV64.lantern_e1_hash2.mkEvent s0 Lantern.RISCV64.lantern_e1_hash2.i00 =
      { pc := base + 208#64 + 0#64, sp := sp0, accesses := [], target := none } := by
    simp [Lantern.RISCV64.lantern_e1_hash2.mkEvent, Lantern.RISCV64.lantern_e1_hash2.instrAccesses,
      Lantern.RISCV64.lantern_e1_hash2.instrTarget, hpc, hsp]
  have hev1 : Lantern.RISCV64.lantern_e1_hash2.mkEvent s1 Lantern.RISCV64.lantern_e1_hash2.i02 =
      { pc := base + 208#64 + 2#64, sp := sp0 - 112#64, accesses := [⟨true, sp0 - 112#64 + 96#64, 8⟩], target := none } := by
    simp (discharger := decide) [Lantern.RISCV64.lantern_e1_hash2.mkEvent, Lantern.RISCV64.lantern_e1_hash2.instrAccesses,
      Lantern.RISCV64.lantern_e1_hash2.instrTarget, hs1_pc, hs1_sp,
      show base + 208#64 + 2#64 = base + 210#64 from by rw [BitVec.add_assoc]; rfl]
  have hev2 : Lantern.RISCV64.lantern_e1_hash2.mkEvent s2 Lantern.RISCV64.lantern_e1_hash2.i04 =
      { pc := base + 208#64 + 4#64, sp := sp0 - 112#64, accesses := [⟨true, sp0 - 112#64 + 0#64, 8⟩], target := none } := by
    simp [Lantern.RISCV64.lantern_e1_hash2.mkEvent, Lantern.RISCV64.lantern_e1_hash2.instrAccesses,
      Lantern.RISCV64.lantern_e1_hash2.instrTarget, hs2_pc, hs2_reg, hs1_sp,
      show base + 208#64 + 4#64 = base + 212#64 from by rw [BitVec.add_assoc]; rfl]
  have hev3 : Lantern.RISCV64.lantern_e1_hash2.mkEvent s3 Lantern.RISCV64.lantern_e1_hash2.i06 =
      { pc := base + 208#64 + 6#64, sp := sp0 - 112#64, accesses := [], target := none } := by
    simp [Lantern.RISCV64.lantern_e1_hash2.mkEvent, Lantern.RISCV64.lantern_e1_hash2.instrAccesses,
      Lantern.RISCV64.lantern_e1_hash2.instrTarget, hs3_pc, hs3_reg, hs2_reg, hs1_sp,
      show base + 208#64 + 6#64 = base + 214#64 from by rw [BitVec.add_assoc]; rfl]
  have hev4 : Lantern.RISCV64.lantern_e1_hash2.mkEvent s4 Lantern.RISCV64.lantern_e1_hash2.i0a =
      { pc := base + 208#64 + 10#64, sp := sp0 - 112#64, accesses := [⟨true, sp0 - 112#64 + 8#64, 8⟩], target := none } := by
    simp (discharger := decide) [Lantern.RISCV64.lantern_e1_hash2.mkEvent, Lantern.RISCV64.lantern_e1_hash2.instrAccesses,
      Lantern.RISCV64.lantern_e1_hash2.instrTarget, hs4_pc, hs4_reg, hs3_reg, hs2_reg, hs1_sp,
      show base + 208#64 + 10#64 = base + 218#64 from by rw [BitVec.add_assoc]; rfl]
  have hev5 : Lantern.RISCV64.lantern_e1_hash2.mkEvent s5 Lantern.RISCV64.lantern_e1_hash2.i0c =
      { pc := base + 208#64 + 12#64, sp := sp0 - 112#64, accesses := [], target := none } := by
    simp [Lantern.RISCV64.lantern_e1_hash2.mkEvent, Lantern.RISCV64.lantern_e1_hash2.instrAccesses,
      Lantern.RISCV64.lantern_e1_hash2.instrTarget, hs5_pc, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_sp,
      show base + 208#64 + 12#64 = base + 220#64 from by rw [BitVec.add_assoc]; rfl]
  have hev6 : Lantern.RISCV64.lantern_e1_hash2.mkEvent s6 Lantern.RISCV64.lantern_e1_hash2.i0e =
      { pc := base + 208#64 + 14#64, sp := sp0 - 112#64, accesses := [⟨true, sp0 - 112#64 + 16#64, 8⟩], target := none } := by
    simp (discharger := decide) [Lantern.RISCV64.lantern_e1_hash2.mkEvent, Lantern.RISCV64.lantern_e1_hash2.instrAccesses,
      Lantern.RISCV64.lantern_e1_hash2.instrTarget, hs6_pc, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_sp,
      show base + 208#64 + 14#64 = base + 222#64 from by rw [BitVec.add_assoc]; rfl]
  have hev7 : Lantern.RISCV64.lantern_e1_hash2.mkEvent s7 Lantern.RISCV64.lantern_e1_hash2.i10 =
      { pc := base + 208#64 + 16#64, sp := sp0 - 112#64, accesses := [], target := none } := by
    simp [Lantern.RISCV64.lantern_e1_hash2.mkEvent, Lantern.RISCV64.lantern_e1_hash2.instrAccesses,
      Lantern.RISCV64.lantern_e1_hash2.instrTarget, hs7_pc, hs7_reg, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_sp,
      show base + 208#64 + 16#64 = base + 224#64 from by rw [BitVec.add_assoc]; rfl]
  have hev8 : Lantern.RISCV64.lantern_e1_hash2.mkEvent s8 Lantern.RISCV64.lantern_e1_hash2.i14 =
      { pc := base + 208#64 + 20#64, sp := sp0 - 112#64, accesses := [⟨true, sp0 - 112#64 + 24#64, 8⟩], target := none } := by
    simp (discharger := decide) [Lantern.RISCV64.lantern_e1_hash2.mkEvent, Lantern.RISCV64.lantern_e1_hash2.instrAccesses,
      Lantern.RISCV64.lantern_e1_hash2.instrTarget, hs8_pc, hs8_reg, hs7_reg, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_sp,
      show base + 208#64 + 20#64 = base + 228#64 from by rw [BitVec.add_assoc]; rfl]
  have hev9 : Lantern.RISCV64.lantern_e1_hash2.mkEvent s9 Lantern.RISCV64.lantern_e1_hash2.i16 =
      { pc := base + 208#64 + 22#64, sp := sp0 - 112#64, accesses := [], target := none } := by
    simp [Lantern.RISCV64.lantern_e1_hash2.mkEvent, Lantern.RISCV64.lantern_e1_hash2.instrAccesses,
      Lantern.RISCV64.lantern_e1_hash2.instrTarget, hs9_pc, hs9_reg, hs8_reg, hs7_reg, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_sp,
      show base + 208#64 + 22#64 = base + 230#64 from by rw [BitVec.add_assoc]; rfl]
  simp only [Lantern.RISCV64.lantern_e1_hash2.phaseAEvents, List.cons_append, List.nil_append]
  rw [← hev0, ← hev1, ← hev2, ← hev3, ← hev4, ← hev5, ← hev6, ← hev7, ← hev8, ← hev9]
  refine e1_step_walk_cons' hplaced (off := 0) (by decide) hpc _ hs1 rfl hs1_eq hag1 rfl ?_
  refine e1_step_walk_cons' hplaced (off := 2) (by decide) hs1_pc _ hs2 rfl hs2_eq hag2 rfl ?_
  refine e1_step_walk_cons' hplaced (off := 4) (by decide) hs2_pc _ hs3 rfl hs3_eq hag3 rfl ?_
  refine e1_step_walk_cons' hplaced (off := 6) (by decide) hs3_pc _ hs4 rfl hs4_eq hag4 rfl ?_
  refine e1_step_walk_cons' hplaced (off := 10) (by decide) hs4_pc _ hs5 rfl hs5_eq hag5 rfl ?_
  refine e1_step_walk_cons' hplaced (off := 12) (by decide) hs5_pc _ hs6 rfl hs6_eq hag6 rfl ?_
  refine e1_step_walk_cons' hplaced (off := 14) (by decide) hs6_pc _ hs7 rfl hs7_eq hag7 rfl ?_
  refine e1_step_walk_cons' hplaced (off := 16) (by decide) hs7_pc _ hs8 rfl hs8_eq hag8 rfl ?_
  refine e1_step_walk_cons' hplaced (off := 20) (by decide) hs8_pc _ hs9 rfl hs9_eq hag9 rfl ?_
  exact e1_step_walk_cons' hplaced (off := 22) (by decide) hs9_pc _ hs10 rfl hs10_eq hag10 rfl htail

set_option maxHeartbeats 2400000 in
private theorem e1_phaseB {base sp0 ra0 : Addr} {leftPtr rightPtr outPtr : Nat}
    {s0 : CPU} {m0 : SailMachine} {s : CPU}
    (hb : ScalarBoard m0) (hag : StateAgrees ramWindowPred m0 s)
    (hplaced : CodePlaced base shaOffset) (hbase8 : base.toNat % 8 = 0)
    (hsp_al16 : sp0.toNat % 16 = 0)
    (hsp_ram : 0x80000000 + 592 ≤ sp0.toNat ∧ sp0.toNat ≤ 0x100000000)
    (hleft8 : leftPtr % 8 = 0) (hleft_fit : Fits leftPtr 32) (hleft_ram : RAMWindow (addr leftPtr) 32)
    (hstkApart : ∀ p, Within (sp0 - 592#64).toNat 592 p → ¬Within base.toNat (textSize shaOffset) p)
    (hleftApart : ∀ p, Within leftPtr 32 p → ¬Within (sp0 - 592#64).toNat 592 p)
    (hpa : E1PhaseAPost base sp0 ra0 shaOffset leftPtr rightPtr outPtr s0 s) :
    ∃ m9 s9, ScalarBoard m9 ∧ StateAgrees ramWindowPred m9 s9 ∧
      E1PhaseBPost base sp0 ra0 shaOffset leftPtr rightPtr outPtr s0 s9 ∧
      ∀ mf sf evsTail,
        Lantern.RISCV64.lantern_e1_hash2.SailWalk (cryptoPermStart base shaOffset) (shaEntry base shaOffset) m9 s9 mf sf evsTail →
        Lantern.RISCV64.lantern_e1_hash2.SailWalk (cryptoPermStart base shaOffset) (shaEntry base shaOffset) m0 s mf sf
          (Lantern.RISCV64.lantern_e1_hash2.phaseBEvents (base + 208#64) sp0 leftPtr ++ evsTail) := by
  have hts : textSize shaOffset = shaOffset + 1344 := rfl
  have hlink_min : 320 ≤ shaOffset := hplaced.link.1
  have hload := hpa.loaded
  -- Step 0: i1a @ 208 + 0x1a: ld a6, 0(a0)
  have hwinL0 : RAMWindow (s.reg 10#5 + (0x000#12 : BitVec 12).signExtend 64) 8 := by
    rw [hpa.a0, show (0x000#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 0 from rfl]
    exact buf_win_sub hleft_ram hleft_fit 0 (by omega)
  have halL0 : (s.reg 10#5 + (0x000#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hpa.a0, show (0x000#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 0 from rfl]
    exact buf_align_sub hleft8 hleft_fit 0 (by omega) (by decide)
  obtain ⟨m1, hs1, hb1, hag1⟩ := step_base_load8 hb hag hplaced hbase8 hload 234 hpa.pc
    (by decide) (by decide) 0x00053803#32 ((img_e1_word 0x1a 234 rfl (by omega) (by decide)).trans e1_word_1a)
    (by rw [img_e1_half 0x1a 234 rfl (by omega) (by decide)]; exact e1_hbase_1a) 0x000#12 10#5 16#5 (e1_dec32_a m0 hb.bare).2.2.2.1 hwinL0 halL0
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = cpuStep s Lantern.RISCV64.lantern_e1_hash2.i1a := ⟨_, rfl⟩
  rw [← hs1_eq] at hag1
  have hs1_pc : s1.pc = base + 238#64 := by rw [hs1_eq, cpuStep_load8, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hpa.pc, BitVec.add_assoc]; rfl
  have hs1_a6 : s1.reg 16#5 = read64Mem s0.mem (addr leftPtr + 0#64) := by
    rw [hs1_eq, cpuStep_load8, cpuPut_reg_eq _ (by decide), hpa.a0]
    rw [show (0x000#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 0 from rfl]
    exact read64Mem_outside_buf (off := 0) hpa.outside (by omega) hleft_fit (by omega) hleftApart
  have hs1_reg {r : Reg} (hr : r ≠ 16#5) : s1.reg r = s.reg r := by
    rw [hs1_eq, cpuStep_load8]; rw [cpuPut_reg_ne _ hr]; rfl
  have hs1_mem : s1.mem = s.mem := by rw [hs1_eq, cpuStep_load8, cpuPut_mem]; rfl
  -- Step 1: i1e @ 208 + 0x1e: ld a7, 8(a0)
  have hwinL8 : RAMWindow (s1.reg 10#5 + (0x008#12 : BitVec 12).signExtend 64) 8 := by
    rw [hs1_reg (by decide), hpa.a0, show (0x008#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 8 from rfl]
    exact buf_win_sub hleft_ram hleft_fit 8 (by omega)
  have halL8 : (s1.reg 10#5 + (0x008#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hs1_reg (by decide), hpa.a0, show (0x008#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 8 from rfl]
    exact buf_align_sub hleft8 hleft_fit 8 (by omega) (by decide)
  obtain ⟨m2, hs2, hb2, hag2⟩ := step_base_load8 hb1 hag1 hplaced hbase8 (hs1_mem ▸ hload) 238 hs1_pc
    (by decide) (by decide) 0x00853883#32 ((img_e1_word 0x1e 238 rfl (by omega) (by decide)).trans e1_word_1e)
    (by rw [img_e1_half 0x1e 238 rfl (by omega) (by decide)]; exact e1_hbase_1e) 0x008#12 10#5 17#5 (e1_dec32_a m1 hb1.bare).2.2.2.2.1 hwinL8 halL8
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = cpuStep s1 Lantern.RISCV64.lantern_e1_hash2.i1e := ⟨_, rfl⟩
  rw [← hs2_eq] at hag2
  have hs2_pc : s2.pc = base + 242#64 := by rw [hs2_eq, cpuStep_load8, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs1_pc, BitVec.add_assoc]; rfl
  have hs2_a7 : s2.reg 17#5 = read64Mem s0.mem (addr leftPtr + 8#64) := by
    rw [hs2_eq, cpuStep_load8, cpuPut_reg_eq _ (by decide), hs1_reg (by decide), hpa.a0, hs1_mem]
    rw [show (0x008#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 8 from rfl]
    exact read64Mem_outside_buf (off := 8) hpa.outside (by omega) hleft_fit (by omega) hleftApart
  have hs2_reg {r : Reg} (hr : r ≠ 17#5) : s2.reg r = s1.reg r := by
    rw [hs2_eq, cpuStep_load8]; rw [cpuPut_reg_ne _ hr]; rfl
  have hs2_mem : s2.mem = s.mem := by rw [hs2_eq, cpuStep_load8, cpuPut_mem]; exact hs1_mem
  -- Step 2: i22 @ 208 + 0x22: sd a6, 0(t0)
  have hwinS32 : RAMWindow (s2.reg 5#5 + (0x000#12 : BitVec 12).signExtend 64) 8 := by
    rw [hs2_reg (by decide), hs1_reg (by decide), hpa.t0, BitVec.add_assoc,
        show (32#64 : Addr) + (0x000#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 32 from rfl]
    exact stk112_win hsp_ram.1 hsp_ram.2 32 8 (by omega)
  have halS32 : (s2.reg 5#5 + (0x000#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hs2_reg (by decide), hs1_reg (by decide), hpa.t0, BitVec.add_assoc,
        show (32#64 : Addr) + (0x000#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 32 from rfl]
    exact stk112_align hsp_al16 (by omega) 32 (by omega) (by decide)
  obtain ⟨m3, hs3, hb3, hag3⟩ := step_base_store8 hb2 hag2 hplaced hbase8 (hs2_mem ▸ hload) 242 hs2_pc
    (by decide) (by decide) 0x0102b023#32 ((img_e1_word 0x22 242 rfl (by omega) (by decide)).trans e1_word_22)
    (by rw [img_e1_half 0x22 242 rfl (by omega) (by decide)]; exact e1_hbase_22) 0x000#12 16#5 5#5 (e1_dec32_a m2 hb2.bare).2.2.2.2.2 hwinS32 halS32
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = cpuStep s2 Lantern.RISCV64.lantern_e1_hash2.i22 := ⟨_, rfl⟩
  rw [← hs3_eq] at hag3
  have hs3_pc : s3.pc = base + 246#64 := by rw [hs3_eq, cpuStep_store8]; dsimp only [cpuAdvance]; rw [hs2_pc, BitVec.add_assoc]; rfl
  have hs3_reg (r : Reg) : s3.reg r = s2.reg r := by rw [hs3_eq, cpuStep_store8]; rfl
  have hs3_mem : s3.mem = store64Mem s.mem (sp0 - 112#64 + 32#64) (read64Mem s0.mem (addr leftPtr + 0#64)) := by
    rw [hs3_eq, cpuStep_store8, hs2_mem, hs2_reg (by decide), hs1_reg (by decide), hpa.t0, hs2_reg (by decide), hs1_a6,
      show (0x000#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  have hs3_load : CodeLoaded base shaOffset s3.mem := by
    rw [hs3_mem]; exact codeLoaded_write64_sub hload (by omega) hstkApart hplaced 32 (by omega) _
  have hs3_out : ∀ p, ¬Within (sp0 - 592#64).toNat 592 p → s3.mem p = s0.mem p := by
    rw [hs3_mem]; exact outside_within_store64Mem s.mem s0.mem sp0 112 592 (by omega) (by omega) hpa.outside 32 (by omega) _
  have hslot3_ra : read64Mem s3.mem (sp0 - 112#64 + 96#64) = ra0 := by
    rw [hs3_mem, read64Mem_store64Mem_disjoint_sub s.mem sp0 112 32 96 (by omega) (by omega) (by omega) (by omega) _]; exact hpa.slotRa
  have hslot3_out : read64Mem s3.mem (sp0 - 112#64 + 0#64) = addr outPtr := by
    rw [hs3_mem, read64Mem_store64Mem_disjoint_sub s.mem sp0 112 32 0 (by omega) (by omega) (by omega) (by omega) _]; exact hpa.slotOut
  have hslot3_sz : read64Mem s3.mem (sp0 - 112#64 + 8#64) = 88#64 := by
    rw [hs3_mem, read64Mem_store64Mem_disjoint_sub s.mem sp0 112 32 8 (by omega) (by omega) (by omega) (by omega) _]; exact hpa.slotSize
  have hslot3_off : read64Mem s3.mem (sp0 - 112#64 + 16#64) = 24#64 := by
    rw [hs3_mem, read64Mem_store64Mem_disjoint_sub s.mem sp0 112 32 16 (by omega) (by omega) (by omega) (by omega) _]; exact hpa.slotOff
  have hslot3_cnt : read64Mem s3.mem (sp0 - 112#64 + 24#64) = 64#64 := by
    rw [hs3_mem, read64Mem_store64Mem_disjoint_sub s.mem sp0 112 32 24 (by omega) (by omega) (by omega) (by omega) _]; exact hpa.slotCnt
  have hleft3_0 : read64Mem s3.mem (sp0 - 112#64 + 32#64) = read64Mem s0.mem (addr leftPtr + 0#64) := by
    rw [hs3_mem]; exact read64Mem_store64Mem_hit s.mem _ (stk112_win hsp_ram.1 hsp_ram.2 32 8 (by omega)) _
  -- Step 3: i26 @ 208 + 0x26: sd a7, 8(t0)
  have hwinS40 : RAMWindow (s3.reg 5#5 + (0x008#12 : BitVec 12).signExtend 64) 8 := by
    rw [hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hpa.t0, BitVec.add_assoc,
        show (32#64 : Addr) + (0x008#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 40 from rfl]
    exact stk112_win hsp_ram.1 hsp_ram.2 40 8 (by omega)
  have halS40 : (s3.reg 5#5 + (0x008#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hpa.t0, BitVec.add_assoc,
        show (32#64 : Addr) + (0x008#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 40 from rfl]
    exact stk112_align hsp_al16 (by omega) 40 (by omega) (by decide)
  obtain ⟨m4, hs4, hb4, hag4⟩ := step_base_store8 hb3 hag3 hplaced hbase8 hs3_load 246 hs3_pc
    (by decide) (by decide) 0x0112b423#32 ((img_e1_word 0x26 246 rfl (by omega) (by decide)).trans e1_word_26)
    (by rw [img_e1_half 0x26 246 rfl (by omega) (by decide)]; exact e1_hbase_26) 0x008#12 17#5 5#5 (e1_dec32_b m3 hb3.bare).1 hwinS40 halS40
  obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = cpuStep s3 Lantern.RISCV64.lantern_e1_hash2.i26 := ⟨_, rfl⟩
  rw [← hs4_eq] at hag4
  have hs4_pc : s4.pc = base + 250#64 := by rw [hs4_eq, cpuStep_store8]; dsimp only [cpuAdvance]; rw [hs3_pc, BitVec.add_assoc]; rfl
  have hs4_reg (r : Reg) : s4.reg r = s3.reg r := by rw [hs4_eq, cpuStep_store8]; rfl
  have hs4_mem : s4.mem = store64Mem s3.mem (sp0 - 112#64 + 40#64) (read64Mem s0.mem (addr leftPtr + 8#64)) := by
    rw [hs4_eq, cpuStep_store8]; rw [hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hpa.t0, hs3_reg, hs2_a7, BitVec.add_assoc]; rfl
  have hs4_load : CodeLoaded base shaOffset s4.mem := by
    rw [hs4_mem]; exact codeLoaded_write64_sub hs3_load (by omega) hstkApart hplaced 40 (by omega) _
  have hs4_out : ∀ p, ¬Within (sp0 - 592#64).toNat 592 p → s4.mem p = s0.mem p := by
    rw [hs4_mem]; exact outside_within_store64Mem s3.mem s0.mem sp0 112 592 (by omega) (by omega) hs3_out 40 (by omega) _
  have hslot4_ra : read64Mem s4.mem (sp0 - 112#64 + 96#64) = ra0 := by
    rw [hs4_mem, read64Mem_store64Mem_disjoint_sub s3.mem sp0 112 40 96 (by omega) (by omega) (by omega) (by omega) _]; exact hslot3_ra
  have hslot4_out : read64Mem s4.mem (sp0 - 112#64 + 0#64) = addr outPtr := by
    rw [hs4_mem, read64Mem_store64Mem_disjoint_sub s3.mem sp0 112 40 0 (by omega) (by omega) (by omega) (by omega) _]; exact hslot3_out
  have hslot4_sz : read64Mem s4.mem (sp0 - 112#64 + 8#64) = 88#64 := by
    rw [hs4_mem, read64Mem_store64Mem_disjoint_sub s3.mem sp0 112 40 8 (by omega) (by omega) (by omega) (by omega) _]; exact hslot3_sz
  have hslot4_off : read64Mem s4.mem (sp0 - 112#64 + 16#64) = 24#64 := by
    rw [hs4_mem, read64Mem_store64Mem_disjoint_sub s3.mem sp0 112 40 16 (by omega) (by omega) (by omega) (by omega) _]; exact hslot3_off
  have hslot4_cnt : read64Mem s4.mem (sp0 - 112#64 + 24#64) = 64#64 := by
    rw [hs4_mem, read64Mem_store64Mem_disjoint_sub s3.mem sp0 112 40 24 (by omega) (by omega) (by omega) (by omega) _]; exact hslot3_cnt
  have hleft4_0 : read64Mem s4.mem (sp0 - 112#64 + 32#64) = read64Mem s0.mem (addr leftPtr + 0#64) := by
    rw [hs4_mem, read64Mem_store64Mem_disjoint_sub s3.mem sp0 112 40 32 (by omega) (by omega) (by omega) (by omega) _]; exact hleft3_0
  have hleft4_1 : read64Mem s4.mem (sp0 - 112#64 + 40#64) = read64Mem s0.mem (addr leftPtr + 8#64) := by
    rw [hs4_mem]; exact read64Mem_store64Mem_hit s3.mem _ (stk112_win hsp_ram.1 hsp_ram.2 40 8 (by omega)) _
  -- Step 4: i2a @ 208 + 0x2a: ld a6, 16(a0)
  have hwinL16 : RAMWindow (s4.reg 10#5 + (0x010#12 : BitVec 12).signExtend 64) 8 := by
    rw [hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hpa.a0,
        show (0x010#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 16 from rfl]
    exact buf_win_sub hleft_ram hleft_fit 16 (by omega)
  have halL16 : (s4.reg 10#5 + (0x010#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hpa.a0,
        show (0x010#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 16 from rfl]
    exact buf_align_sub hleft8 hleft_fit 16 (by omega) (by decide)
  obtain ⟨m5, hs5, hb5, hag5⟩ := step_base_load8 hb4 hag4 hplaced hbase8 hs4_load 250 hs4_pc
    (by decide) (by decide) 0x01053803#32 ((img_e1_word 0x2a 250 rfl (by omega) (by decide)).trans e1_word_2a)
    (by rw [img_e1_half 0x2a 250 rfl (by omega) (by decide)]; exact e1_hbase_2a) 0x010#12 10#5 16#5 (e1_dec32_b m4 hb4.bare).2.1 hwinL16 halL16
  obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = cpuStep s4 Lantern.RISCV64.lantern_e1_hash2.i2a := ⟨_, rfl⟩
  rw [← hs5_eq] at hag5
  have hs5_pc : s5.pc = base + 254#64 := by rw [hs5_eq, cpuStep_load8, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs4_pc, BitVec.add_assoc]; rfl
  have hs5_a6 : s5.reg 16#5 = read64Mem s0.mem (addr leftPtr + 16#64) := by
    rw [hs5_eq, cpuStep_load8, cpuPut_reg_eq _ (by decide), hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hpa.a0]
    rw [show (0x010#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 16 from rfl]
    exact read64Mem_outside_buf (off := 16) hs4_out (by omega) hleft_fit (by omega) hleftApart
  have hs5_reg {r : Reg} (hr : r ≠ 16#5) : s5.reg r = s4.reg r := by
    rw [hs5_eq, cpuStep_load8]; rw [cpuPut_reg_ne _ hr]; rfl
  have hs5_mem : s5.mem = s4.mem := by rw [hs5_eq, cpuStep_load8, cpuPut_mem]; rfl
  -- Step 5: i2e @ 208 + 0x2e: ld a7, 24(a0)
  have hwinL24 : RAMWindow (s5.reg 10#5 + (0x018#12 : BitVec 12).signExtend 64) 8 := by
    rw [hs5_reg (by decide), hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hpa.a0,
        show (0x018#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 24 from rfl]
    exact buf_win_sub hleft_ram hleft_fit 24 (by omega)
  have halL24 : (s5.reg 10#5 + (0x018#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hs5_reg (by decide), hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hpa.a0,
        show (0x018#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 24 from rfl]
    exact buf_align_sub hleft8 hleft_fit 24 (by omega) (by decide)
  obtain ⟨m6, hs6, hb6, hag6⟩ := step_base_load8 hb5 hag5 hplaced hbase8 (hs5_mem ▸ hs4_load) 254 hs5_pc
    (by decide) (by decide) 0x01853883#32 ((img_e1_word 0x2e 254 rfl (by omega) (by decide)).trans e1_word_2e)
    (by rw [img_e1_half 0x2e 254 rfl (by omega) (by decide)]; exact e1_hbase_2e) 0x018#12 10#5 17#5 (e1_dec32_b m5 hb5.bare).2.2.1 hwinL24 halL24
  obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = cpuStep s5 Lantern.RISCV64.lantern_e1_hash2.i2e := ⟨_, rfl⟩
  rw [← hs6_eq] at hag6
  have hs6_pc : s6.pc = base + 258#64 := by rw [hs6_eq, cpuStep_load8, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs5_pc, BitVec.add_assoc]; rfl
  have hs6_a7 : s6.reg 17#5 = read64Mem s0.mem (addr leftPtr + 24#64) := by
    rw [hs6_eq, cpuStep_load8, cpuPut_reg_eq _ (by decide), hs5_reg (by decide), hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hpa.a0, hs5_mem]
    rw [show (0x018#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 24 from rfl]
    exact read64Mem_outside_buf (off := 24) hs4_out (by omega) hleft_fit (by omega) hleftApart
  have hs6_reg {r : Reg} (hr : r ≠ 17#5) : s6.reg r = s5.reg r := by
    rw [hs6_eq, cpuStep_load8]; rw [cpuPut_reg_ne _ hr]; rfl
  have hs6_mem : s6.mem = s4.mem := by rw [hs6_eq, cpuStep_load8, cpuPut_mem]; exact hs5_mem
  -- Step 6: i32 @ 208 + 0x32: sd a6, 16(t0)
  have hwinS48 : RAMWindow (s6.reg 5#5 + (0x010#12 : BitVec 12).signExtend 64) 8 := by
    rw [hs6_reg (by decide), hs5_reg (by decide), hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide),
        hpa.t0, BitVec.add_assoc, show (32#64 : Addr) + (0x010#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 48 from rfl]
    exact stk112_win hsp_ram.1 hsp_ram.2 48 8 (by omega)
  have halS48 : (s6.reg 5#5 + (0x010#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hs6_reg (by decide), hs5_reg (by decide), hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide),
        hpa.t0, BitVec.add_assoc, show (32#64 : Addr) + (0x010#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 48 from rfl]
    exact stk112_align hsp_al16 (by omega) 48 (by omega) (by decide)
  obtain ⟨m7, hs7, hb7, hag7⟩ := step_base_store8 hb6 hag6 hplaced hbase8 (hs6_mem ▸ hs4_load) 258 hs6_pc
    (by decide) (by decide) 0x0102b823#32 ((img_e1_word 0x32 258 rfl (by omega) (by decide)).trans e1_word_32)
    (by rw [img_e1_half 0x32 258 rfl (by omega) (by decide)]; exact e1_hbase_32) 0x010#12 16#5 5#5 (e1_dec32_b m6 hb6.bare).2.2.2.1 hwinS48 halS48
  obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = cpuStep s6 Lantern.RISCV64.lantern_e1_hash2.i32 := ⟨_, rfl⟩
  rw [← hs7_eq] at hag7
  have hs7_pc : s7.pc = base + 262#64 := by rw [hs7_eq, cpuStep_store8]; dsimp only [cpuAdvance]; rw [hs6_pc, BitVec.add_assoc]; rfl
  have hs7_reg (r : Reg) : s7.reg r = s6.reg r := by rw [hs7_eq, cpuStep_store8]; rfl
  have hs7_mem : s7.mem = store64Mem s4.mem (sp0 - 112#64 + 48#64) (read64Mem s0.mem (addr leftPtr + 16#64)) := by
    rw [hs7_eq, cpuStep_store8]; rw [hs6_mem, hs6_reg (by decide), hs5_reg (by decide), hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide),
      hpa.t0, hs6_reg (by decide), hs5_a6, BitVec.add_assoc]; rfl
  have hs7_load : CodeLoaded base shaOffset s7.mem := by
    rw [hs7_mem]; exact codeLoaded_write64_sub hs4_load (by omega) hstkApart hplaced 48 (by omega) _
  have hs7_out : ∀ p, ¬Within (sp0 - 592#64).toNat 592 p → s7.mem p = s0.mem p := by
    rw [hs7_mem]; exact outside_within_store64Mem s4.mem s0.mem sp0 112 592 (by omega) (by omega) hs4_out 48 (by omega) _
  have hslot7_ra : read64Mem s7.mem (sp0 - 112#64 + 96#64) = ra0 := by
    rw [hs7_mem, read64Mem_store64Mem_disjoint_sub s4.mem sp0 112 48 96 (by omega) (by omega) (by omega) (by omega) _]; exact hslot4_ra
  have hslot7_out : read64Mem s7.mem (sp0 - 112#64 + 0#64) = addr outPtr := by
    rw [hs7_mem, read64Mem_store64Mem_disjoint_sub s4.mem sp0 112 48 0 (by omega) (by omega) (by omega) (by omega) _]; exact hslot4_out
  have hslot7_sz : read64Mem s7.mem (sp0 - 112#64 + 8#64) = 88#64 := by
    rw [hs7_mem, read64Mem_store64Mem_disjoint_sub s4.mem sp0 112 48 8 (by omega) (by omega) (by omega) (by omega) _]; exact hslot4_sz
  have hslot7_off : read64Mem s7.mem (sp0 - 112#64 + 16#64) = 24#64 := by
    rw [hs7_mem, read64Mem_store64Mem_disjoint_sub s4.mem sp0 112 48 16 (by omega) (by omega) (by omega) (by omega) _]; exact hslot4_off
  have hslot7_cnt : read64Mem s7.mem (sp0 - 112#64 + 24#64) = 64#64 := by
    rw [hs7_mem, read64Mem_store64Mem_disjoint_sub s4.mem sp0 112 48 24 (by omega) (by omega) (by omega) (by omega) _]; exact hslot4_cnt
  have hleft7_0 : read64Mem s7.mem (sp0 - 112#64 + 32#64) = read64Mem s0.mem (addr leftPtr + 0#64) := by
    rw [hs7_mem, read64Mem_store64Mem_disjoint_sub s4.mem sp0 112 48 32 (by omega) (by omega) (by omega) (by omega) _]; exact hleft4_0
  have hleft7_1 : read64Mem s7.mem (sp0 - 112#64 + 40#64) = read64Mem s0.mem (addr leftPtr + 8#64) := by
    rw [hs7_mem, read64Mem_store64Mem_disjoint_sub s4.mem sp0 112 48 40 (by omega) (by omega) (by omega) (by omega) _]; exact hleft4_1
  have hleft7_2 : read64Mem s7.mem (sp0 - 112#64 + 48#64) = read64Mem s0.mem (addr leftPtr + 16#64) := by
    rw [hs7_mem]; exact read64Mem_store64Mem_hit s4.mem _ (stk112_win hsp_ram.1 hsp_ram.2 48 8 (by omega)) _
  -- Step 7: i36 @ 208 + 0x36: sd a7, 24(t0)
  have hwinS56 : RAMWindow (s7.reg 5#5 + (0x018#12 : BitVec 12).signExtend 64) 8 := by
    rw [hs7_reg, hs6_reg (by decide), hs5_reg (by decide), hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide),
        hpa.t0, BitVec.add_assoc, show (32#64 : Addr) + (0x018#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 56 from rfl]
    exact stk112_win hsp_ram.1 hsp_ram.2 56 8 (by omega)
  have halS56 : (s7.reg 5#5 + (0x018#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hs7_reg, hs6_reg (by decide), hs5_reg (by decide), hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide),
        hpa.t0, BitVec.add_assoc, show (32#64 : Addr) + (0x018#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 56 from rfl]
    exact stk112_align hsp_al16 (by omega) 56 (by omega) (by decide)
  obtain ⟨m8, hs8, hb8, hag8⟩ := step_base_store8 hb7 hag7 hplaced hbase8 hs7_load 262 hs7_pc
    (by decide) (by decide) 0x0112bc23#32 ((img_e1_word 0x36 262 rfl (by omega) (by decide)).trans e1_word_36)
    (by rw [img_e1_half 0x36 262 rfl (by omega) (by decide)]; exact e1_hbase_36) 0x018#12 17#5 5#5 (e1_dec32_b m7 hb7.bare).2.2.2.2.1 hwinS56 halS56
  obtain ⟨s8, hs8_eq⟩ : ∃ s8, s8 = cpuStep s7 Lantern.RISCV64.lantern_e1_hash2.i36 := ⟨_, rfl⟩
  rw [← hs8_eq] at hag8
  have hs8_pc : s8.pc = base + 266#64 := by rw [hs8_eq, cpuStep_store8]; dsimp only [cpuAdvance]; rw [hs7_pc, BitVec.add_assoc]; rfl
  have hs8_reg (r : Reg) : s8.reg r = s7.reg r := by rw [hs8_eq, cpuStep_store8]; rfl
  have hs8_mem : s8.mem = store64Mem s7.mem (sp0 - 112#64 + 56#64) (read64Mem s0.mem (addr leftPtr + 24#64)) := by
    rw [hs8_eq, cpuStep_store8]; rw [hs7_reg, hs6_reg (by decide), hs5_reg (by decide), hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide),
      hpa.t0, hs7_reg, hs6_a7, BitVec.add_assoc]; rfl
  have hs8_load : CodeLoaded base shaOffset s8.mem := by
    rw [hs8_mem]; exact codeLoaded_write64_sub hs7_load (by omega) hstkApart hplaced 56 (by omega) _
  have hs8_out : ∀ p, ¬Within (sp0 - 592#64).toNat 592 p → s8.mem p = s0.mem p := by
    rw [hs8_mem]; exact outside_within_store64Mem s7.mem s0.mem sp0 112 592 (by omega) (by omega) hs7_out 56 (by omega) _
  have hslot8_ra : read64Mem s8.mem (sp0 - 112#64 + 96#64) = ra0 := by
    rw [hs8_mem, read64Mem_store64Mem_disjoint_sub s7.mem sp0 112 56 96 (by omega) (by omega) (by omega) (by omega) _]; exact hslot7_ra
  have hslot8_out : read64Mem s8.mem (sp0 - 112#64 + 0#64) = addr outPtr := by
    rw [hs8_mem, read64Mem_store64Mem_disjoint_sub s7.mem sp0 112 56 0 (by omega) (by omega) (by omega) (by omega) _]; exact hslot7_out
  have hslot8_sz : read64Mem s8.mem (sp0 - 112#64 + 8#64) = 88#64 := by
    rw [hs8_mem, read64Mem_store64Mem_disjoint_sub s7.mem sp0 112 56 8 (by omega) (by omega) (by omega) (by omega) _]; exact hslot7_sz
  have hslot8_off : read64Mem s8.mem (sp0 - 112#64 + 16#64) = 24#64 := by
    rw [hs8_mem, read64Mem_store64Mem_disjoint_sub s7.mem sp0 112 56 16 (by omega) (by omega) (by omega) (by omega) _]; exact hslot7_off
  have hslot8_cnt : read64Mem s8.mem (sp0 - 112#64 + 24#64) = 64#64 := by
    rw [hs8_mem, read64Mem_store64Mem_disjoint_sub s7.mem sp0 112 56 24 (by omega) (by omega) (by omega) (by omega) _]; exact hslot7_cnt
  have hleft8_0 : read64Mem s8.mem (sp0 - 112#64 + 32#64) = read64Mem s0.mem (addr leftPtr + 0#64) := by
    rw [hs8_mem, read64Mem_store64Mem_disjoint_sub s7.mem sp0 112 56 32 (by omega) (by omega) (by omega) (by omega) _]; exact hleft7_0
  have hleft8_1 : read64Mem s8.mem (sp0 - 112#64 + 40#64) = read64Mem s0.mem (addr leftPtr + 8#64) := by
    rw [hs8_mem, read64Mem_store64Mem_disjoint_sub s7.mem sp0 112 56 40 (by omega) (by omega) (by omega) (by omega) _]; exact hleft7_1
  have hleft8_2 : read64Mem s8.mem (sp0 - 112#64 + 48#64) = read64Mem s0.mem (addr leftPtr + 16#64) := by
    rw [hs8_mem, read64Mem_store64Mem_disjoint_sub s7.mem sp0 112 56 48 (by omega) (by omega) (by omega) (by omega) _]; exact hleft7_2
  have hleft8_3 : read64Mem s8.mem (sp0 - 112#64 + 56#64) = read64Mem s0.mem (addr leftPtr + 24#64) := by
    rw [hs8_mem]; exact read64Mem_store64Mem_hit s7.mem _ (stk112_win hsp_ram.1 hsp_ram.2 56 8 (by omega)) _
  -- Step 8: i3a @ 208 + 0x3a: addi t0, sp, 64
  obtain ⟨m9, hs9, hb9, hag9⟩ := step_base_addi hb8 hag8 hplaced hbase8 hs8_load 266 hs8_pc
    (by decide) (by decide) 0x04010293#32 ((img_e1_word 0x3a 266 rfl (by omega) (by decide)).trans e1_word_3a)
    (by rw [img_e1_half 0x3a 266 rfl (by omega) (by decide)]; exact e1_hbase_3a) 0x040#12 2#5 5#5 (e1_dec32_b m8 hb8.bare).2.2.2.2.2
  obtain ⟨s9, hs9_eq⟩ : ∃ s9, s9 = cpuStep s8 Lantern.RISCV64.lantern_e1_hash2.i3a := ⟨_, rfl⟩
  rw [← hs9_eq] at hag9
  have hs9_pc : s9.pc = base + 270#64 := by rw [hs9_eq, cpuStep_itype, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs8_pc, BitVec.add_assoc]; rfl
  have hs9_t0 : s9.reg 5#5 = sp0 - 112#64 + 64#64 := by
    rw [hs9_eq, cpuStep_itype]; rw [cpuPut_reg_eq _ (by decide), hs8_reg, hs7_reg, hs6_reg (by decide),
      hs5_reg (by decide), hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hpa.sp]
    rfl
  have hs9_reg {r : Reg} (hr5 : r ≠ 5#5) : s9.reg r = s8.reg r := by
    rw [hs9_eq, cpuStep_itype]; rw [cpuPut_reg_ne _ hr5]; rfl
  have hs9_mem : s9.mem = s8.mem := by rw [hs9_eq, cpuStep_itype, cpuPut_mem]; rfl
  have hpost : E1PhaseBPost base sp0 ra0 shaOffset leftPtr rightPtr outPtr s0 s9 :=
    { pc := hs9_pc
      ra := by rw [hs9_reg (by decide), hs8_reg, hs7_reg, hs6_reg (by decide), hs5_reg (by decide), hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hpa.ra]
      sp := by rw [hs9_reg (by decide), hs8_reg, hs7_reg, hs6_reg (by decide), hs5_reg (by decide), hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hpa.sp]
      t0 := hs9_t0
      a1 := by rw [hs9_reg (by decide), hs8_reg, hs7_reg, hs6_reg (by decide), hs5_reg (by decide), hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hpa.a1]
      pres := by
        intro r hr_mem
        have hr5 : BitVec.ofNat 5 r ≠ 5#5 := by
          simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr_mem
          rcases hr_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hr16 : BitVec.ofNat 5 r ≠ 16#5 := by
          simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr_mem
          rcases hr_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hr17 : BitVec.ofNat 5 r ≠ 17#5 := by
          simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr_mem
          rcases hr_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hs9_reg hr5, hs8_reg, hs7_reg, hs6_reg hr17, hs5_reg hr16, hs4_reg, hs3_reg, hs2_reg hr17, hs1_reg hr16]
        exact hpa.pres r hr_mem
      loaded := hs9_mem ▸ hs8_load
      outside := hs9_mem ▸ hs8_out
      slotRa := hs9_mem ▸ hslot8_ra
      slotOut := hs9_mem ▸ hslot8_out
      slotSize := hs9_mem ▸ hslot8_sz
      slotOff := hs9_mem ▸ hslot8_off
      slotCnt := hs9_mem ▸ hslot8_cnt
      left0 := hs9_mem ▸ hleft8_0
      left1 := hs9_mem ▸ hleft8_1
      left2 := hs9_mem ▸ hleft8_2
      left3 := hs9_mem ▸ hleft8_3 }
  refine ⟨m9, s9, hb9, hag9, hpost, ?_⟩
  intro mf sf evsTail htail
  have hsp_cur : s.reg 2#5 = sp0 - 112#64 := hpa.sp
  have hpc0 : s.pc = base + 234#64 := hpa.pc
  have ha0_cur : s.reg 10#5 = addr leftPtr := hpa.a0
  have ht0_cur : s.reg 5#5 = sp0 - 112#64 + 32#64 := hpa.t0
  have hev0 : Lantern.RISCV64.lantern_e1_hash2.mkEvent s Lantern.RISCV64.lantern_e1_hash2.i1a =
      { pc := base + 208#64 + 26#64, sp := sp0 - 112#64, accesses := [⟨false, BitVec.ofNat 64 leftPtr, 8⟩], target := none } := by
    simp (discharger := decide) [Lantern.RISCV64.lantern_e1_hash2.mkEvent, Lantern.RISCV64.lantern_e1_hash2.instrAccesses,
      Lantern.RISCV64.lantern_e1_hash2.instrTarget, hpc0, hsp_cur, ha0_cur,
      show base + 208#64 + 26#64 = base + 234#64 from by rw [BitVec.add_assoc]; rfl, addr]
  have hev1 : Lantern.RISCV64.lantern_e1_hash2.mkEvent s1 Lantern.RISCV64.lantern_e1_hash2.i1e =
      { pc := base + 208#64 + 30#64, sp := sp0 - 112#64, accesses := [⟨false, BitVec.ofNat 64 leftPtr + 8#64, 8⟩], target := none } := by
    simp (discharger := decide) [Lantern.RISCV64.lantern_e1_hash2.mkEvent, Lantern.RISCV64.lantern_e1_hash2.instrAccesses,
      Lantern.RISCV64.lantern_e1_hash2.instrTarget, hs1_pc, hs1_reg, hsp_cur, ha0_cur,
      show base + 208#64 + 30#64 = base + 238#64 from by rw [BitVec.add_assoc]; rfl, addr]
  have hev2 : Lantern.RISCV64.lantern_e1_hash2.mkEvent s2 Lantern.RISCV64.lantern_e1_hash2.i22 =
      { pc := base + 208#64 + 34#64, sp := sp0 - 112#64, accesses := [⟨true, sp0 - 112#64 + 32#64, 8⟩], target := none } := by
    simp (discharger := decide) [Lantern.RISCV64.lantern_e1_hash2.mkEvent, Lantern.RISCV64.lantern_e1_hash2.instrAccesses,
      Lantern.RISCV64.lantern_e1_hash2.instrTarget, hs2_pc, hs2_reg, hs1_reg, hsp_cur, ht0_cur,
      show base + 208#64 + 34#64 = base + 242#64 from by rw [BitVec.add_assoc]; rfl]
  have hev3 : Lantern.RISCV64.lantern_e1_hash2.mkEvent s3 Lantern.RISCV64.lantern_e1_hash2.i26 =
      { pc := base + 208#64 + 38#64, sp := sp0 - 112#64, accesses := [⟨true, sp0 - 112#64 + 40#64, 8⟩], target := none } := by
    simp (discharger := decide) [Lantern.RISCV64.lantern_e1_hash2.mkEvent, Lantern.RISCV64.lantern_e1_hash2.instrAccesses,
      Lantern.RISCV64.lantern_e1_hash2.instrTarget, hs3_pc, hs3_reg, hs2_reg, hs1_reg, hsp_cur, ht0_cur,
      show base + 208#64 + 38#64 = base + 246#64 from by rw [BitVec.add_assoc]; rfl, BitVec.add_assoc]
  have hev4 : Lantern.RISCV64.lantern_e1_hash2.mkEvent s4 Lantern.RISCV64.lantern_e1_hash2.i2a =
      { pc := base + 208#64 + 42#64, sp := sp0 - 112#64, accesses := [⟨false, BitVec.ofNat 64 leftPtr + 16#64, 8⟩], target := none } := by
    simp (discharger := decide) [Lantern.RISCV64.lantern_e1_hash2.mkEvent, Lantern.RISCV64.lantern_e1_hash2.instrAccesses,
      Lantern.RISCV64.lantern_e1_hash2.instrTarget, hs4_pc, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hsp_cur, ha0_cur,
      show base + 208#64 + 42#64 = base + 250#64 from by rw [BitVec.add_assoc]; rfl, addr]
  have hev5 : Lantern.RISCV64.lantern_e1_hash2.mkEvent s5 Lantern.RISCV64.lantern_e1_hash2.i2e =
      { pc := base + 208#64 + 46#64, sp := sp0 - 112#64, accesses := [⟨false, BitVec.ofNat 64 leftPtr + 24#64, 8⟩], target := none } := by
    simp (discharger := decide) [Lantern.RISCV64.lantern_e1_hash2.mkEvent, Lantern.RISCV64.lantern_e1_hash2.instrAccesses,
      Lantern.RISCV64.lantern_e1_hash2.instrTarget, hs5_pc, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hsp_cur, ha0_cur,
      show base + 208#64 + 46#64 = base + 254#64 from by rw [BitVec.add_assoc]; rfl, addr]
  have hev6 : Lantern.RISCV64.lantern_e1_hash2.mkEvent s6 Lantern.RISCV64.lantern_e1_hash2.i32 =
      { pc := base + 208#64 + 50#64, sp := sp0 - 112#64, accesses := [⟨true, sp0 - 112#64 + 48#64, 8⟩], target := none } := by
    simp (discharger := decide) [Lantern.RISCV64.lantern_e1_hash2.mkEvent, Lantern.RISCV64.lantern_e1_hash2.instrAccesses,
      Lantern.RISCV64.lantern_e1_hash2.instrTarget, hs6_pc, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hsp_cur, ht0_cur,
      show base + 208#64 + 50#64 = base + 258#64 from by rw [BitVec.add_assoc]; rfl, BitVec.add_assoc]
  have hev7 : Lantern.RISCV64.lantern_e1_hash2.mkEvent s7 Lantern.RISCV64.lantern_e1_hash2.i36 =
      { pc := base + 208#64 + 54#64, sp := sp0 - 112#64, accesses := [⟨true, sp0 - 112#64 + 56#64, 8⟩], target := none } := by
    simp (discharger := decide) [Lantern.RISCV64.lantern_e1_hash2.mkEvent, Lantern.RISCV64.lantern_e1_hash2.instrAccesses,
      Lantern.RISCV64.lantern_e1_hash2.instrTarget, hs7_pc, hs7_reg, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hsp_cur, ht0_cur,
      show base + 208#64 + 54#64 = base + 262#64 from by rw [BitVec.add_assoc]; rfl, BitVec.add_assoc]
  have hev8 : Lantern.RISCV64.lantern_e1_hash2.mkEvent s8 Lantern.RISCV64.lantern_e1_hash2.i3a =
      { pc := base + 208#64 + 58#64, sp := sp0 - 112#64, accesses := [], target := none } := by
    simp (discharger := decide) [Lantern.RISCV64.lantern_e1_hash2.mkEvent, Lantern.RISCV64.lantern_e1_hash2.instrAccesses,
      Lantern.RISCV64.lantern_e1_hash2.instrTarget, hs8_pc, hs8_reg, hs7_reg, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hsp_cur,
      show base + 208#64 + 58#64 = base + 266#64 from by rw [BitVec.add_assoc]; rfl]
  simp only [Lantern.RISCV64.lantern_e1_hash2.phaseBEvents, List.cons_append, List.nil_append, BitVec.add_zero, addr]
  rw [show sp0 - 112#64 + 32#64 + 8#64 = sp0 - 112#64 + 40#64 from by rw [BitVec.add_assoc]; rfl,
    show sp0 - 112#64 + 32#64 + 16#64 = sp0 - 112#64 + 48#64 from by rw [BitVec.add_assoc]; rfl,
    show sp0 - 112#64 + 32#64 + 24#64 = sp0 - 112#64 + 56#64 from by rw [BitVec.add_assoc]; rfl]
  rw [← hev0, ← hev1, ← hev2, ← hev3, ← hev4, ← hev5, ← hev6, ← hev7, ← hev8]
  refine e1_step_walk_cons' hplaced (off := 26) (by decide) hpc0 _ hs1 rfl hs1_eq hag1 rfl ?_
  refine e1_step_walk_cons' hplaced (off := 30) (by decide) hs1_pc _ hs2 rfl hs2_eq hag2 rfl ?_
  refine e1_step_walk_cons' hplaced (off := 34) (by decide) hs2_pc _ hs3 rfl hs3_eq hag3 rfl ?_
  refine e1_step_walk_cons' hplaced (off := 38) (by decide) hs3_pc _ hs4 rfl hs4_eq hag4 rfl ?_
  refine e1_step_walk_cons' hplaced (off := 42) (by decide) hs4_pc _ hs5 rfl hs5_eq hag5 rfl ?_
  refine e1_step_walk_cons' hplaced (off := 46) (by decide) hs5_pc _ hs6 rfl hs6_eq hag6 rfl ?_
  refine e1_step_walk_cons' hplaced (off := 50) (by decide) hs6_pc _ hs7 rfl hs7_eq hag7 rfl ?_
  refine e1_step_walk_cons' hplaced (off := 54) (by decide) hs7_pc _ hs8 rfl hs8_eq hag8 rfl ?_
  exact e1_step_walk_cons' hplaced (off := 58) (by decide) hs8_pc _ hs9 rfl hs9_eq hag9 rfl htail

set_option maxHeartbeats 2400000 in
def phaseCEvents (base shaTarget sp0 : Addr) (rightPtr : Nat) : List Event :=
  let sp1 := sp0 - 112#64
  let rp := addr rightPtr
  [ { pc := base + 62#64,  sp := sp1, accesses := [⟨false, rp + 0#64, 8⟩], target := none },
    { pc := base + 66#64,  sp := sp1, accesses := [⟨false, rp + 8#64, 8⟩], target := none },
    { pc := base + 70#64,  sp := sp1, accesses := [⟨true, sp1 + 64#64 + 0#64, 8⟩], target := none },
    { pc := base + 74#64,  sp := sp1, accesses := [⟨true, sp1 + 64#64 + 8#64, 8⟩], target := none },
    { pc := base + 78#64,  sp := sp1, accesses := [⟨false, rp + 16#64, 8⟩], target := none },
    { pc := base + 82#64,  sp := sp1, accesses := [⟨false, rp + 24#64, 8⟩], target := none },
    { pc := base + 86#64,  sp := sp1, accesses := [⟨true, sp1 + 64#64 + 16#64, 8⟩], target := none },
    { pc := base + 90#64,  sp := sp1, accesses := [⟨true, sp1 + 64#64 + 24#64, 8⟩], target := none },
    { pc := base + 94#64,  sp := sp1, accesses := [], target := none },
    { pc := base + 96#64,  sp := sp1, accesses := [⟨false, sp1 + 0#64, 8⟩], target := none },
    { pc := base + 98#64,  sp := sp1, accesses := [], target := none },
    { pc := base + 102#64, sp := sp1, accesses := [], target := some shaTarget } ]

def preShaEvents (base shaTarget sp0 : Addr) (leftPtr rightPtr : Nat) : List Event :=
  Lantern.RISCV64.lantern_e1_hash2.phaseAEvents base sp0 ++
    Lantern.RISCV64.lantern_e1_hash2.phaseBEvents base sp0 leftPtr ++
    phaseCEvents base shaTarget sp0 rightPtr


private theorem nonRvc_frontWord {off : Nat}
    (opcode : (wordAtFront shaOffset off).extractLsb' 0 2 = 3#2) :
    isRVC (halfAtFront shaOffset off) = false := by
  change ((halfAtFront shaOffset off).extractLsb' 0 2 != 3#2) = false
  have hp :
      (halfAtFront shaOffset off).extractLsb' 0 2 = (wordAtFront shaOffset off).extractLsb' 0 2 := by
    unfold halfAtFront wordAtFront
    change ((byteAtFront shaOffset (off + 1) ++ byteAtFront shaOffset off).extractLsb' 0 2) =
      ((((byteAtFront shaOffset (off + 3) ++ byteAtFront shaOffset (off + 2)) ++
        byteAtFront shaOffset (off + 1)) ++ byteAtFront shaOffset off).extractLsb' 0 2)
    rw [BitVec.extractLsb'_append_eq_of_add_le (by decide),
      BitVec.extractLsb'_append_eq_of_add_le (by decide)]
  simp [hp, opcode]


private theorem e1_phaseC {base sp0 ra0 : Addr} {leftPtr rightPtr outPtr : Nat}
    {s0 : CPU} {m0 : SailMachine} {s : CPU}
    (hb : ScalarBoard m0) (hag : StateAgrees ramWindowPred m0 s)
    (hplaced : CodePlaced base shaOffset) (hbase8 : base.toNat % 8 = 0)
    (hsp_al16 : sp0.toNat % 16 = 0)
    (hsp_ram : 0x80000000 + 592 ≤ sp0.toNat ∧ sp0.toNat ≤ 0x100000000)
    (hright8 : rightPtr % 8 = 0) (hright_fit : Fits rightPtr 32) (hright_ram : RAMWindow (addr rightPtr) 32)
    (hstkApart : ∀ p, Within (sp0 - 592#64).toNat 592 p → ¬Within base.toNat (textSize shaOffset) p)
    (hrightApart : ∀ p, Within rightPtr 32 p → ¬Within (sp0 - 592#64).toNat 592 p)
    (hpb : E1PhaseBPost base sp0 ra0 shaOffset leftPtr rightPtr outPtr s0 s) :
    ∃ m12 s12, ScalarBoard m12 ∧ StateAgrees ramWindowPred m12 s12 ∧
      E1ShaEntry base sp0 ra0 shaOffset leftPtr rightPtr outPtr s0 s12 ∧
      ∀ mf sf evsTail,
        Lantern.RISCV64.lantern_e1_hash2.SailWalk (cryptoPermStart base shaOffset) (shaEntry base shaOffset) m12 s12 mf sf evsTail →
        Lantern.RISCV64.lantern_e1_hash2.SailWalk (cryptoPermStart base shaOffset) (shaEntry base shaOffset) m0 s mf sf
          (phaseCEvents (base + 208#64) (shaEntry base shaOffset) sp0 rightPtr ++ evsTail) := by
  have hts : textSize shaOffset = shaOffset + 1344 := rfl
  have hlink_min : 320 ≤ shaOffset := hplaced.link.1
  have hload := hpb.loaded
  -- Step 0: i3e @ 208 + 0x3e: ld a6, 0(a1)
  have hwinR0 : RAMWindow (s.reg 11#5 + (0x000#12 : BitVec 12).signExtend 64) 8 := by
    rw [hpb.a1, show (0x000#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 0 from rfl]
    exact buf_win_sub hright_ram hright_fit 0 (by omega)
  have halR0 : (s.reg 11#5 + (0x000#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hpb.a1, show (0x000#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 0 from rfl]
    exact buf_align_sub hright8 hright_fit 0 (by omega) (by decide)
  obtain ⟨m1, hs1, hb1, hag1⟩ := step_base_load8 hb hag hplaced hbase8 hload 270 hpb.pc
    (by decide) (by decide) 0x0005b803#32 ((img_e1_word 0x3e 270 rfl (by omega) (by decide)).trans e1_word_3e)
    (by rw [img_e1_half 0x3e 270 rfl (by omega) (by decide)]; exact e1_hbase_3e) 0x000#12 11#5 16#5 (e1_dec32_c m0 hb.bare).1 hwinR0 halR0
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = cpuStep s Lantern.RISCV64.lantern_e1_hash2.i3e := ⟨_, rfl⟩
  rw [← hs1_eq] at hag1
  have hs1_pc : s1.pc = base + 274#64 := by rw [hs1_eq, cpuStep_load8, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hpb.pc, BitVec.add_assoc]; rfl
  have hs1_a6 : s1.reg 16#5 = read64Mem s0.mem (addr rightPtr + 0#64) := by
    rw [hs1_eq, cpuStep_load8, cpuPut_reg_eq _ (by decide), hpb.a1]
    rw [show (0x000#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 0 from rfl]
    exact read64Mem_outside_buf (off := 0) hpb.outside (by omega) hright_fit (by omega) hrightApart
  have hs1_reg {r : Reg} (hr : r ≠ 16#5) : s1.reg r = s.reg r := by
    rw [hs1_eq, cpuStep_load8]; rw [cpuPut_reg_ne _ hr]; rfl
  have hs1_mem : s1.mem = s.mem := by rw [hs1_eq, cpuStep_load8, cpuPut_mem]; rfl
  -- Step 1: i42 @ 208 + 0x42: ld a7, 8(a1)
  have hwinR8 : RAMWindow (s1.reg 11#5 + (0x008#12 : BitVec 12).signExtend 64) 8 := by
    rw [hs1_reg (by decide), hpb.a1, show (0x008#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 8 from rfl]
    exact buf_win_sub hright_ram hright_fit 8 (by omega)
  have halR8 : (s1.reg 11#5 + (0x008#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hs1_reg (by decide), hpb.a1, show (0x008#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 8 from rfl]
    exact buf_align_sub hright8 hright_fit 8 (by omega) (by decide)
  obtain ⟨m2, hs2, hb2, hag2⟩ := step_base_load8 hb1 hag1 hplaced hbase8 (hs1_mem ▸ hload) 274 hs1_pc
    (by decide) (by decide) 0x0085b883#32 ((img_e1_word 0x42 274 rfl (by omega) (by decide)).trans e1_word_42)
    (by rw [img_e1_half 0x42 274 rfl (by omega) (by decide)]; exact e1_hbase_42) 0x008#12 11#5 17#5 (e1_dec32_c m1 hb1.bare).2.1 hwinR8 halR8
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = cpuStep s1 Lantern.RISCV64.lantern_e1_hash2.i42 := ⟨_, rfl⟩
  rw [← hs2_eq] at hag2
  have hs2_pc : s2.pc = base + 278#64 := by rw [hs2_eq, cpuStep_load8, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs1_pc, BitVec.add_assoc]; rfl
  have hs2_a7 : s2.reg 17#5 = read64Mem s0.mem (addr rightPtr + 8#64) := by
    rw [hs2_eq, cpuStep_load8, cpuPut_reg_eq _ (by decide), hs1_reg (by decide), hpb.a1, hs1_mem]
    rw [show (0x008#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 8 from rfl]
    exact read64Mem_outside_buf (off := 8) hpb.outside (by omega) hright_fit (by omega) hrightApart
  have hs2_reg {r : Reg} (hr : r ≠ 17#5) : s2.reg r = s1.reg r := by
    rw [hs2_eq, cpuStep_load8]; rw [cpuPut_reg_ne _ hr]; rfl
  have hs2_mem : s2.mem = s.mem := by rw [hs2_eq, cpuStep_load8, cpuPut_mem]; exact hs1_mem
  -- Step 2: i22 @ 208 + 0x46: sd a6, 0(t0)
  have hwinS64 : RAMWindow (s2.reg 5#5 + (0x000#12 : BitVec 12).signExtend 64) 8 := by
    rw [hs2_reg (by decide), hs1_reg (by decide), hpb.t0, BitVec.add_assoc,
        show (64#64 : Addr) + (0x000#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 64 from rfl]
    exact stk112_win hsp_ram.1 hsp_ram.2 64 8 (by omega)
  have halS64 : (s2.reg 5#5 + (0x000#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hs2_reg (by decide), hs1_reg (by decide), hpb.t0, BitVec.add_assoc,
        show (64#64 : Addr) + (0x000#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 64 from rfl]
    exact stk112_align hsp_al16 (by omega) 64 (by omega) (by decide)
  obtain ⟨m3, hs3, hb3, hag3⟩ := step_base_store8 hb2 hag2 hplaced hbase8 (hs2_mem ▸ hload) 278 hs2_pc
    (by decide) (by decide) 0x0102b023#32 ((img_e1_word 0x46 278 rfl (by omega) (by decide)).trans e1_word_46)
    (by rw [img_e1_half 0x46 278 rfl (by omega) (by decide)]; exact e1_hbase_46) 0x000#12 16#5 5#5 (e1_dec32_a m2 hb2.bare).2.2.2.2.2 hwinS64 halS64
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = cpuStep s2 Lantern.RISCV64.lantern_e1_hash2.i22 := ⟨_, rfl⟩
  rw [← hs3_eq] at hag3
  have hs3_pc : s3.pc = base + 282#64 := by rw [hs3_eq, cpuStep_store8]; dsimp only [cpuAdvance]; rw [hs2_pc, BitVec.add_assoc]; rfl
  have hs3_reg (r : Reg) : s3.reg r = s2.reg r := by rw [hs3_eq, cpuStep_store8]; rfl
  have hs3_mem : s3.mem = store64Mem s.mem (sp0 - 112#64 + 64#64) (read64Mem s0.mem (addr rightPtr + 0#64)) := by
    rw [hs3_eq, cpuStep_store8, hs2_mem, hs2_reg (by decide), hs1_reg (by decide), hpb.t0, hs2_reg (by decide), hs1_a6,
      show (0x000#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  have hs3_load : CodeLoaded base shaOffset s3.mem := by
    rw [hs3_mem]; exact codeLoaded_write64_sub hload (by omega) hstkApart hplaced 64 (by omega) _
  have hs3_out : ∀ p, ¬Within (sp0 - 592#64).toNat 592 p → s3.mem p = s0.mem p := by
    rw [hs3_mem]; exact outside_within_store64Mem s.mem s0.mem sp0 112 592 (by omega) (by omega) hpb.outside 64 (by omega) _
  have hslot3_ra : read64Mem s3.mem (sp0 - 112#64 + 96#64) = ra0 := by
    rw [hs3_mem, read64Mem_store64Mem_disjoint_sub s.mem sp0 112 64 96 (by omega) (by omega) (by omega) (by omega) _]; exact hpb.slotRa
  have hslot3_out : read64Mem s3.mem (sp0 - 112#64 + 0#64) = addr outPtr := by
    rw [hs3_mem, read64Mem_store64Mem_disjoint_sub s.mem sp0 112 64 0 (by omega) (by omega) (by omega) (by omega) _]; exact hpb.slotOut
  have hslot3_sz : read64Mem s3.mem (sp0 - 112#64 + 8#64) = 88#64 := by
    rw [hs3_mem, read64Mem_store64Mem_disjoint_sub s.mem sp0 112 64 8 (by omega) (by omega) (by omega) (by omega) _]; exact hpb.slotSize
  have hslot3_off : read64Mem s3.mem (sp0 - 112#64 + 16#64) = 24#64 := by
    rw [hs3_mem, read64Mem_store64Mem_disjoint_sub s.mem sp0 112 64 16 (by omega) (by omega) (by omega) (by omega) _]; exact hpb.slotOff
  have hslot3_cnt : read64Mem s3.mem (sp0 - 112#64 + 24#64) = 64#64 := by
    rw [hs3_mem, read64Mem_store64Mem_disjoint_sub s.mem sp0 112 64 24 (by omega) (by omega) (by omega) (by omega) _]; exact hpb.slotCnt
  have hleft3_0 : read64Mem s3.mem (sp0 - 112#64 + 32#64) = read64Mem s0.mem (addr leftPtr + 0#64) := by
    rw [hs3_mem, read64Mem_store64Mem_disjoint_sub s.mem sp0 112 64 32 (by omega) (by omega) (by omega) (by omega) _]; exact hpb.left0
  have hleft3_1 : read64Mem s3.mem (sp0 - 112#64 + 40#64) = read64Mem s0.mem (addr leftPtr + 8#64) := by
    rw [hs3_mem, read64Mem_store64Mem_disjoint_sub s.mem sp0 112 64 40 (by omega) (by omega) (by omega) (by omega) _]; exact hpb.left1
  have hleft3_2 : read64Mem s3.mem (sp0 - 112#64 + 48#64) = read64Mem s0.mem (addr leftPtr + 16#64) := by
    rw [hs3_mem, read64Mem_store64Mem_disjoint_sub s.mem sp0 112 64 48 (by omega) (by omega) (by omega) (by omega) _]; exact hpb.left2
  have hleft3_3 : read64Mem s3.mem (sp0 - 112#64 + 56#64) = read64Mem s0.mem (addr leftPtr + 24#64) := by
    rw [hs3_mem, read64Mem_store64Mem_disjoint_sub s.mem sp0 112 64 56 (by omega) (by omega) (by omega) (by omega) _]; exact hpb.left3
  have hright3_0 : read64Mem s3.mem (sp0 - 112#64 + 64#64) = read64Mem s0.mem (addr rightPtr + 0#64) := by
    rw [hs3_mem]; exact read64Mem_store64Mem_hit s.mem _ (stk112_win hsp_ram.1 hsp_ram.2 64 8 (by omega)) _
  -- Step 3: i26 @ 208 + 0x4a: sd a7, 8(t0)
  have hwinS72 : RAMWindow (s3.reg 5#5 + (0x008#12 : BitVec 12).signExtend 64) 8 := by
    rw [hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hpb.t0, BitVec.add_assoc,
        show (64#64 : Addr) + (0x008#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 72 from rfl]
    exact stk112_win hsp_ram.1 hsp_ram.2 72 8 (by omega)
  have halS72 : (s3.reg 5#5 + (0x008#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hpb.t0, BitVec.add_assoc,
        show (64#64 : Addr) + (0x008#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 72 from rfl]
    exact stk112_align hsp_al16 (by omega) 72 (by omega) (by decide)
  obtain ⟨m4, hs4, hb4, hag4⟩ := step_base_store8 hb3 hag3 hplaced hbase8 hs3_load 282 hs3_pc
    (by decide) (by decide) 0x0112b423#32 ((img_e1_word 0x4a 282 rfl (by omega) (by decide)).trans e1_word_4a)
    (by rw [img_e1_half 0x4a 282 rfl (by omega) (by decide)]; exact e1_hbase_4a) 0x008#12 17#5 5#5 (e1_dec32_b m3 hb3.bare).1 hwinS72 halS72
  obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = cpuStep s3 Lantern.RISCV64.lantern_e1_hash2.i26 := ⟨_, rfl⟩
  rw [← hs4_eq] at hag4
  have hs4_pc : s4.pc = base + 286#64 := by rw [hs4_eq, cpuStep_store8]; dsimp only [cpuAdvance]; rw [hs3_pc, BitVec.add_assoc]; rfl
  have hs4_reg (r : Reg) : s4.reg r = s3.reg r := by rw [hs4_eq, cpuStep_store8]; rfl
  have hs4_mem : s4.mem = store64Mem s3.mem (sp0 - 112#64 + 72#64) (read64Mem s0.mem (addr rightPtr + 8#64)) := by
    rw [hs4_eq, cpuStep_store8]; rw [hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hpb.t0, hs3_reg, hs2_a7, BitVec.add_assoc]; rfl
  have hs4_load : CodeLoaded base shaOffset s4.mem := by
    rw [hs4_mem]; exact codeLoaded_write64_sub hs3_load (by omega) hstkApart hplaced 72 (by omega) _
  have hs4_out : ∀ p, ¬Within (sp0 - 592#64).toNat 592 p → s4.mem p = s0.mem p := by
    rw [hs4_mem]; exact outside_within_store64Mem s3.mem s0.mem sp0 112 592 (by omega) (by omega) hs3_out 72 (by omega) _
  have hslot4_ra : read64Mem s4.mem (sp0 - 112#64 + 96#64) = ra0 := by
    rw [hs4_mem, read64Mem_store64Mem_disjoint_sub s3.mem sp0 112 72 96 (by omega) (by omega) (by omega) (by omega) _]; exact hslot3_ra
  have hslot4_out : read64Mem s4.mem (sp0 - 112#64 + 0#64) = addr outPtr := by
    rw [hs4_mem, read64Mem_store64Mem_disjoint_sub s3.mem sp0 112 72 0 (by omega) (by omega) (by omega) (by omega) _]; exact hslot3_out
  have hslot4_sz : read64Mem s4.mem (sp0 - 112#64 + 8#64) = 88#64 := by
    rw [hs4_mem, read64Mem_store64Mem_disjoint_sub s3.mem sp0 112 72 8 (by omega) (by omega) (by omega) (by omega) _]; exact hslot3_sz
  have hslot4_off : read64Mem s4.mem (sp0 - 112#64 + 16#64) = 24#64 := by
    rw [hs4_mem, read64Mem_store64Mem_disjoint_sub s3.mem sp0 112 72 16 (by omega) (by omega) (by omega) (by omega) _]; exact hslot3_off
  have hslot4_cnt : read64Mem s4.mem (sp0 - 112#64 + 24#64) = 64#64 := by
    rw [hs4_mem, read64Mem_store64Mem_disjoint_sub s3.mem sp0 112 72 24 (by omega) (by omega) (by omega) (by omega) _]; exact hslot3_cnt
  have hleft4_0 : read64Mem s4.mem (sp0 - 112#64 + 32#64) = read64Mem s0.mem (addr leftPtr + 0#64) := by
    rw [hs4_mem, read64Mem_store64Mem_disjoint_sub s3.mem sp0 112 72 32 (by omega) (by omega) (by omega) (by omega) _]; exact hleft3_0
  have hleft4_1 : read64Mem s4.mem (sp0 - 112#64 + 40#64) = read64Mem s0.mem (addr leftPtr + 8#64) := by
    rw [hs4_mem, read64Mem_store64Mem_disjoint_sub s3.mem sp0 112 72 40 (by omega) (by omega) (by omega) (by omega) _]; exact hleft3_1
  have hleft4_2 : read64Mem s4.mem (sp0 - 112#64 + 48#64) = read64Mem s0.mem (addr leftPtr + 16#64) := by
    rw [hs4_mem, read64Mem_store64Mem_disjoint_sub s3.mem sp0 112 72 48 (by omega) (by omega) (by omega) (by omega) _]; exact hleft3_2
  have hleft4_3 : read64Mem s4.mem (sp0 - 112#64 + 56#64) = read64Mem s0.mem (addr leftPtr + 24#64) := by
    rw [hs4_mem, read64Mem_store64Mem_disjoint_sub s3.mem sp0 112 72 56 (by omega) (by omega) (by omega) (by omega) _]; exact hleft3_3
  have hright4_0 : read64Mem s4.mem (sp0 - 112#64 + 64#64) = read64Mem s0.mem (addr rightPtr + 0#64) := by
    rw [hs4_mem, read64Mem_store64Mem_disjoint_sub s3.mem sp0 112 72 64 (by omega) (by omega) (by omega) (by omega) _]; exact hright3_0
  have hright4_1 : read64Mem s4.mem (sp0 - 112#64 + 72#64) = read64Mem s0.mem (addr rightPtr + 8#64) := by
    rw [hs4_mem]; exact read64Mem_store64Mem_hit s3.mem _ (stk112_win hsp_ram.1 hsp_ram.2 72 8 (by omega)) _
  -- Step 4: i4e @ 208 + 0x4e: ld a6, 16(a1)
  have hwinR16 : RAMWindow (s4.reg 11#5 + (0x010#12 : BitVec 12).signExtend 64) 8 := by
    rw [hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hpb.a1,
        show (0x010#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 16 from rfl]
    exact buf_win_sub hright_ram hright_fit 16 (by omega)
  have halR16 : (s4.reg 11#5 + (0x010#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hpb.a1,
        show (0x010#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 16 from rfl]
    exact buf_align_sub hright8 hright_fit 16 (by omega) (by decide)
  obtain ⟨m5, hs5, hb5, hag5⟩ := step_base_load8 hb4 hag4 hplaced hbase8 hs4_load 286 hs4_pc
    (by decide) (by decide) 0x0105b803#32 ((img_e1_word 0x4e 286 rfl (by omega) (by decide)).trans e1_word_4e)
    (by rw [img_e1_half 0x4e 286 rfl (by omega) (by decide)]; exact e1_hbase_4e) 0x010#12 11#5 16#5 (e1_dec32_c m4 hb4.bare).2.2.1 hwinR16 halR16
  obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = cpuStep s4 Lantern.RISCV64.lantern_e1_hash2.i4e := ⟨_, rfl⟩
  rw [← hs5_eq] at hag5
  have hs5_pc : s5.pc = base + 290#64 := by rw [hs5_eq, cpuStep_load8, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs4_pc, BitVec.add_assoc]; rfl
  have hs5_a6 : s5.reg 16#5 = read64Mem s0.mem (addr rightPtr + 16#64) := by
    rw [hs5_eq, cpuStep_load8, cpuPut_reg_eq _ (by decide), hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hpb.a1]
    rw [show (0x010#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 16 from rfl]
    exact read64Mem_outside_buf (off := 16) hs4_out (by omega) hright_fit (by omega) hrightApart
  have hs5_reg {r : Reg} (hr : r ≠ 16#5) : s5.reg r = s4.reg r := by
    rw [hs5_eq, cpuStep_load8]; rw [cpuPut_reg_ne _ hr]; rfl
  have hs5_mem : s5.mem = s4.mem := by rw [hs5_eq, cpuStep_load8, cpuPut_mem]; rfl
  -- Step 5: i52 @ 208 + 0x52: ld a7, 24(a1)
  have hwinR24 : RAMWindow (s5.reg 11#5 + (0x018#12 : BitVec 12).signExtend 64) 8 := by
    rw [hs5_reg (by decide), hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hpb.a1,
        show (0x018#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 24 from rfl]
    exact buf_win_sub hright_ram hright_fit 24 (by omega)
  have halR24 : (s5.reg 11#5 + (0x018#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hs5_reg (by decide), hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hpb.a1,
        show (0x018#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 24 from rfl]
    exact buf_align_sub hright8 hright_fit 24 (by omega) (by decide)
  obtain ⟨m6, hs6, hb6, hag6⟩ := step_base_load8 hb5 hag5 hplaced hbase8 (hs5_mem ▸ hs4_load) 290 hs5_pc
    (by decide) (by decide) 0x0185b883#32 ((img_e1_word 0x52 290 rfl (by omega) (by decide)).trans e1_word_52)
    (by rw [img_e1_half 0x52 290 rfl (by omega) (by decide)]; exact e1_hbase_52) 0x018#12 11#5 17#5 (e1_dec32_c m5 hb5.bare).2.2.2.1 hwinR24 halR24
  obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = cpuStep s5 Lantern.RISCV64.lantern_e1_hash2.i52 := ⟨_, rfl⟩
  rw [← hs6_eq] at hag6
  have hs6_pc : s6.pc = base + 294#64 := by rw [hs6_eq, cpuStep_load8, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs5_pc, BitVec.add_assoc]; rfl
  have hs6_a7 : s6.reg 17#5 = read64Mem s0.mem (addr rightPtr + 24#64) := by
    rw [hs6_eq, cpuStep_load8, cpuPut_reg_eq _ (by decide), hs5_reg (by decide), hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hpb.a1, hs5_mem]
    rw [show (0x018#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 24 from rfl]
    exact read64Mem_outside_buf (off := 24) hs4_out (by omega) hright_fit (by omega) hrightApart
  have hs6_reg {r : Reg} (hr : r ≠ 17#5) : s6.reg r = s5.reg r := by
    rw [hs6_eq, cpuStep_load8]; rw [cpuPut_reg_ne _ hr]; rfl
  have hs6_mem : s6.mem = s4.mem := by rw [hs6_eq, cpuStep_load8, cpuPut_mem]; exact hs5_mem
  -- Step 6: i32 @ 208 + 0x56: sd a6, 16(t0)
  have hwinS80 : RAMWindow (s6.reg 5#5 + (0x010#12 : BitVec 12).signExtend 64) 8 := by
    rw [hs6_reg (by decide), hs5_reg (by decide), hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide),
        hpb.t0, BitVec.add_assoc, show (64#64 : Addr) + (0x010#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 80 from rfl]
    exact stk112_win hsp_ram.1 hsp_ram.2 80 8 (by omega)
  have halS80 : (s6.reg 5#5 + (0x010#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hs6_reg (by decide), hs5_reg (by decide), hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide),
        hpb.t0, BitVec.add_assoc, show (64#64 : Addr) + (0x010#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 80 from rfl]
    exact stk112_align hsp_al16 (by omega) 80 (by omega) (by decide)
  obtain ⟨m7, hs7, hb7, hag7⟩ := step_base_store8 hb6 hag6 hplaced hbase8 (hs6_mem ▸ hs4_load) 294 hs6_pc
    (by decide) (by decide) 0x0102b823#32 ((img_e1_word 0x56 294 rfl (by omega) (by decide)).trans e1_word_56)
    (by rw [img_e1_half 0x56 294 rfl (by omega) (by decide)]; exact e1_hbase_56) 0x010#12 16#5 5#5 (e1_dec32_b m6 hb6.bare).2.2.2.1 hwinS80 halS80
  obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = cpuStep s6 Lantern.RISCV64.lantern_e1_hash2.i32 := ⟨_, rfl⟩
  rw [← hs7_eq] at hag7
  have hs7_pc : s7.pc = base + 298#64 := by rw [hs7_eq, cpuStep_store8]; dsimp only [cpuAdvance]; rw [hs6_pc, BitVec.add_assoc]; rfl
  have hs7_reg (r : Reg) : s7.reg r = s6.reg r := by rw [hs7_eq, cpuStep_store8]; rfl
  have hs7_mem : s7.mem = store64Mem s4.mem (sp0 - 112#64 + 80#64) (read64Mem s0.mem (addr rightPtr + 16#64)) := by
    rw [hs7_eq, cpuStep_store8]; rw [hs6_mem, hs6_reg (by decide), hs5_reg (by decide), hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide),
      hpb.t0, hs6_reg (by decide), hs5_a6, BitVec.add_assoc]; rfl
  have hs7_load : CodeLoaded base shaOffset s7.mem := by
    rw [hs7_mem]; exact codeLoaded_write64_sub hs4_load (by omega) hstkApart hplaced 80 (by omega) _
  have hs7_out : ∀ p, ¬Within (sp0 - 592#64).toNat 592 p → s7.mem p = s0.mem p := by
    rw [hs7_mem]; exact outside_within_store64Mem s4.mem s0.mem sp0 112 592 (by omega) (by omega) hs4_out 80 (by omega) _
  have hslot7_ra : read64Mem s7.mem (sp0 - 112#64 + 96#64) = ra0 := by
    rw [hs7_mem, read64Mem_store64Mem_disjoint_sub s4.mem sp0 112 80 96 (by omega) (by omega) (by omega) (by omega) _]; exact hslot4_ra
  have hslot7_out : read64Mem s7.mem (sp0 - 112#64 + 0#64) = addr outPtr := by
    rw [hs7_mem, read64Mem_store64Mem_disjoint_sub s4.mem sp0 112 80 0 (by omega) (by omega) (by omega) (by omega) _]; exact hslot4_out
  have hslot7_sz : read64Mem s7.mem (sp0 - 112#64 + 8#64) = 88#64 := by
    rw [hs7_mem, read64Mem_store64Mem_disjoint_sub s4.mem sp0 112 80 8 (by omega) (by omega) (by omega) (by omega) _]; exact hslot4_sz
  have hslot7_off : read64Mem s7.mem (sp0 - 112#64 + 16#64) = 24#64 := by
    rw [hs7_mem, read64Mem_store64Mem_disjoint_sub s4.mem sp0 112 80 16 (by omega) (by omega) (by omega) (by omega) _]; exact hslot4_off
  have hslot7_cnt : read64Mem s7.mem (sp0 - 112#64 + 24#64) = 64#64 := by
    rw [hs7_mem, read64Mem_store64Mem_disjoint_sub s4.mem sp0 112 80 24 (by omega) (by omega) (by omega) (by omega) _]; exact hslot4_cnt
  have hleft7_0 : read64Mem s7.mem (sp0 - 112#64 + 32#64) = read64Mem s0.mem (addr leftPtr + 0#64) := by
    rw [hs7_mem, read64Mem_store64Mem_disjoint_sub s4.mem sp0 112 80 32 (by omega) (by omega) (by omega) (by omega) _]; exact hleft4_0
  have hleft7_1 : read64Mem s7.mem (sp0 - 112#64 + 40#64) = read64Mem s0.mem (addr leftPtr + 8#64) := by
    rw [hs7_mem, read64Mem_store64Mem_disjoint_sub s4.mem sp0 112 80 40 (by omega) (by omega) (by omega) (by omega) _]; exact hleft4_1
  have hleft7_2 : read64Mem s7.mem (sp0 - 112#64 + 48#64) = read64Mem s0.mem (addr leftPtr + 16#64) := by
    rw [hs7_mem, read64Mem_store64Mem_disjoint_sub s4.mem sp0 112 80 48 (by omega) (by omega) (by omega) (by omega) _]; exact hleft4_2
  have hleft7_3 : read64Mem s7.mem (sp0 - 112#64 + 56#64) = read64Mem s0.mem (addr leftPtr + 24#64) := by
    rw [hs7_mem, read64Mem_store64Mem_disjoint_sub s4.mem sp0 112 80 56 (by omega) (by omega) (by omega) (by omega) _]; exact hleft4_3
  have hright7_0 : read64Mem s7.mem (sp0 - 112#64 + 64#64) = read64Mem s0.mem (addr rightPtr + 0#64) := by
    rw [hs7_mem, read64Mem_store64Mem_disjoint_sub s4.mem sp0 112 80 64 (by omega) (by omega) (by omega) (by omega) _]; exact hright4_0
  have hright7_1 : read64Mem s7.mem (sp0 - 112#64 + 72#64) = read64Mem s0.mem (addr rightPtr + 8#64) := by
    rw [hs7_mem, read64Mem_store64Mem_disjoint_sub s4.mem sp0 112 80 72 (by omega) (by omega) (by omega) (by omega) _]; exact hright4_1
  have hright7_2 : read64Mem s7.mem (sp0 - 112#64 + 80#64) = read64Mem s0.mem (addr rightPtr + 16#64) := by
    rw [hs7_mem]; exact read64Mem_store64Mem_hit s4.mem _ (stk112_win hsp_ram.1 hsp_ram.2 80 8 (by omega)) _
  -- Step 7: i36 @ 208 + 0x5a: sd a7, 24(t0)
  have hwinS88 : RAMWindow (s7.reg 5#5 + (0x018#12 : BitVec 12).signExtend 64) 8 := by
    rw [hs7_reg, hs6_reg (by decide), hs5_reg (by decide), hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide),
        hpb.t0, BitVec.add_assoc, show (64#64 : Addr) + (0x018#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 88 from rfl]
    exact stk112_win hsp_ram.1 hsp_ram.2 88 8 (by omega)
  have halS88 : (s7.reg 5#5 + (0x018#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hs7_reg, hs6_reg (by decide), hs5_reg (by decide), hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide),
        hpb.t0, BitVec.add_assoc, show (64#64 : Addr) + (0x018#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 88 from rfl]
    exact stk112_align hsp_al16 (by omega) 88 (by omega) (by decide)
  obtain ⟨m8, hs8, hb8, hag8⟩ := step_base_store8 hb7 hag7 hplaced hbase8 hs7_load 298 hs7_pc
    (by decide) (by decide) 0x0112bc23#32 ((img_e1_word 0x5a 298 rfl (by omega) (by decide)).trans e1_word_5a)
    (by rw [img_e1_half 0x5a 298 rfl (by omega) (by decide)]; exact e1_hbase_5a) 0x018#12 17#5 5#5 (e1_dec32_b m7 hb7.bare).2.2.2.2.1 hwinS88 halS88
  obtain ⟨s8, hs8_eq⟩ : ∃ s8, s8 = cpuStep s7 Lantern.RISCV64.lantern_e1_hash2.i36 := ⟨_, rfl⟩
  rw [← hs8_eq] at hag8
  have hs8_pc : s8.pc = base + 302#64 := by rw [hs8_eq, cpuStep_store8]; dsimp only [cpuAdvance]; rw [hs7_pc, BitVec.add_assoc]; rfl
  have hs8_reg (r : Reg) : s8.reg r = s7.reg r := by rw [hs8_eq, cpuStep_store8]; rfl
  have hs8_mem : s8.mem = store64Mem s7.mem (sp0 - 112#64 + 88#64) (read64Mem s0.mem (addr rightPtr + 24#64)) := by
    rw [hs8_eq, cpuStep_store8]; rw [hs7_reg, hs6_reg (by decide), hs5_reg (by decide), hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide),
      hpb.t0, hs7_reg, hs6_a7, BitVec.add_assoc]; rfl
  have hs8_load : CodeLoaded base shaOffset s8.mem := by
    rw [hs8_mem]; exact codeLoaded_write64_sub hs7_load (by omega) hstkApart hplaced 88 (by omega) _
  have hs8_out : ∀ p, ¬Within (sp0 - 592#64).toNat 592 p → s8.mem p = s0.mem p := by
    rw [hs8_mem]; exact outside_within_store64Mem s7.mem s0.mem sp0 112 592 (by omega) (by omega) hs7_out 88 (by omega) _
  have hslot8_ra : read64Mem s8.mem (sp0 - 112#64 + 96#64) = ra0 := by
    rw [hs8_mem, read64Mem_store64Mem_disjoint_sub s7.mem sp0 112 88 96 (by omega) (by omega) (by omega) (by omega) _]; exact hslot7_ra
  have hslot8_out : read64Mem s8.mem (sp0 - 112#64 + 0#64) = addr outPtr := by
    rw [hs8_mem, read64Mem_store64Mem_disjoint_sub s7.mem sp0 112 88 0 (by omega) (by omega) (by omega) (by omega) _]; exact hslot7_out
  have hslot8_sz : read64Mem s8.mem (sp0 - 112#64 + 8#64) = 88#64 := by
    rw [hs8_mem, read64Mem_store64Mem_disjoint_sub s7.mem sp0 112 88 8 (by omega) (by omega) (by omega) (by omega) _]; exact hslot7_sz
  have hslot8_off : read64Mem s8.mem (sp0 - 112#64 + 16#64) = 24#64 := by
    rw [hs8_mem, read64Mem_store64Mem_disjoint_sub s7.mem sp0 112 88 16 (by omega) (by omega) (by omega) (by omega) _]; exact hslot7_off
  have hslot8_cnt : read64Mem s8.mem (sp0 - 112#64 + 24#64) = 64#64 := by
    rw [hs8_mem, read64Mem_store64Mem_disjoint_sub s7.mem sp0 112 88 24 (by omega) (by omega) (by omega) (by omega) _]; exact hslot7_cnt
  have hleft8_0 : read64Mem s8.mem (sp0 - 112#64 + 32#64) = read64Mem s0.mem (addr leftPtr + 0#64) := by
    rw [hs8_mem, read64Mem_store64Mem_disjoint_sub s7.mem sp0 112 88 32 (by omega) (by omega) (by omega) (by omega) _]; exact hleft7_0
  have hleft8_1 : read64Mem s8.mem (sp0 - 112#64 + 40#64) = read64Mem s0.mem (addr leftPtr + 8#64) := by
    rw [hs8_mem, read64Mem_store64Mem_disjoint_sub s7.mem sp0 112 88 40 (by omega) (by omega) (by omega) (by omega) _]; exact hleft7_1
  have hleft8_2 : read64Mem s8.mem (sp0 - 112#64 + 48#64) = read64Mem s0.mem (addr leftPtr + 16#64) := by
    rw [hs8_mem, read64Mem_store64Mem_disjoint_sub s7.mem sp0 112 88 48 (by omega) (by omega) (by omega) (by omega) _]; exact hleft7_2
  have hleft8_3 : read64Mem s8.mem (sp0 - 112#64 + 56#64) = read64Mem s0.mem (addr leftPtr + 24#64) := by
    rw [hs8_mem, read64Mem_store64Mem_disjoint_sub s7.mem sp0 112 88 56 (by omega) (by omega) (by omega) (by omega) _]; exact hleft7_3
  have hright8_0 : read64Mem s8.mem (sp0 - 112#64 + 64#64) = read64Mem s0.mem (addr rightPtr + 0#64) := by
    rw [hs8_mem, read64Mem_store64Mem_disjoint_sub s7.mem sp0 112 88 64 (by omega) (by omega) (by omega) (by omega) _]; exact hright7_0
  have hright8_1 : read64Mem s8.mem (sp0 - 112#64 + 72#64) = read64Mem s0.mem (addr rightPtr + 8#64) := by
    rw [hs8_mem, read64Mem_store64Mem_disjoint_sub s7.mem sp0 112 88 72 (by omega) (by omega) (by omega) (by omega) _]; exact hright7_1
  have hright8_2 : read64Mem s8.mem (sp0 - 112#64 + 80#64) = read64Mem s0.mem (addr rightPtr + 16#64) := by
    rw [hs8_mem, read64Mem_store64Mem_disjoint_sub s7.mem sp0 112 88 80 (by omega) (by omega) (by omega) (by omega) _]; exact hright7_2
  have hright8_3 : read64Mem s8.mem (sp0 - 112#64 + 88#64) = read64Mem s0.mem (addr rightPtr + 24#64) := by
    rw [hs8_mem]; exact read64Mem_store64Mem_hit s7.mem _ (stk112_win hsp_ram.1 hsp_ram.2 88 8 (by omega)) _
  -- Step 8: i5e @ 208 + 0x5e: c.addi4spn a0, sp, 8
  obtain ⟨m9, hs9, hb9, hag9⟩ := step_rvc_addi4spn hb8 hag8 hplaced hbase8 hs8_load 302 hs8_pc
    (by decide) (by decide) 0x0028#16 ((img_e1_half 0x5e 302 rfl (by omega) (by decide)).trans e1_half_5e)
    (e1_rvc_true _ (by decide)) 2#3 0x02#8 (e1_dec16_b m8 hb8.bare).2.1
  obtain ⟨s9, hs9_eq⟩ : ∃ s9, s9 = cpuStep s8 Lantern.RISCV64.lantern_e1_hash2.i5e := ⟨_, rfl⟩
  rw [← hs9_eq] at hag9
  have hs9_pc : s9.pc = base + 304#64 := by rw [hs9_eq, cpuStep_c_addi4spn, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs8_pc, BitVec.add_assoc]; rfl
  have hs9_a0 : s9.reg 10#5 = sp0 - 112#64 + 8#64 := by
    rw [hs9_eq, cpuStep_c_addi4spn]
    rw [show BitVec.ofNat 5 (8 + (2#3 : BitVec 3).toNat) = 10#5 from rfl,
      cpuPut_reg_eq _ (by decide), hs8_reg, hs7_reg, hs6_reg (by decide), hs5_reg (by decide),
      hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hpb.sp]
    rfl
  have hs9_reg {r : Reg} (hr10 : r ≠ 10#5) : s9.reg r = s8.reg r := by
    rw [hs9_eq, cpuStep_c_addi4spn]
    rw [show BitVec.ofNat 5 (8 + (2#3 : BitVec 3).toNat) = 10#5 from rfl, cpuPut_reg_ne _ hr10]; rfl
  have hs9_mem : s9.mem = s8.mem := by rw [hs9_eq, cpuStep_c_addi4spn, cpuPut_mem]; rfl
  -- Step 9: i60 @ 208 + 0x60: c.ldsp a1, 0(sp)
  have hwin_0 : RAMWindow (s9.reg 2#5 + ((0x00#6 : BitVec 6) +++ 0#3).zeroExtend 64) 8 := by
    rw [hs9_reg (by decide), hs8_reg, hs7_reg, hs6_reg (by decide), hs5_reg (by decide), hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hpb.sp,
        show ((0x00#6 : BitVec 6) +++ 0#3).zeroExtend 64 = BitVec.ofNat 64 0 from rfl]
    exact stk112_win hsp_ram.1 hsp_ram.2 0 8 (by omega)
  have hal_0 : (s9.reg 2#5 + ((0x00#6 : BitVec 6) +++ 0#3).zeroExtend 64).toNat % 8 = 0 := by
    rw [hs9_reg (by decide), hs8_reg, hs7_reg, hs6_reg (by decide), hs5_reg (by decide), hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hpb.sp,
        show ((0x00#6 : BitVec 6) +++ 0#3).zeroExtend 64 = BitVec.ofNat 64 0 from rfl]
    exact stk112_align hsp_al16 (by omega) 0 (by omega) (by decide)
  obtain ⟨m10, hs10, hb10, hag10⟩ := step_rvc_ldsp hb9 hag9 hplaced hbase8 (hs9_mem ▸ hs8_load) 304 hs9_pc
    (by decide) (by decide) 0x6582#16 ((img_e1_half 0x60 304 rfl (by omega) (by decide)).trans e1_half_60)
    (e1_rvc_true _ (by decide)) 0x00#6 11#5 (e1_dec16_b m9 hb9.bare).2.2.1 hwin_0 hal_0
  obtain ⟨s10, hs10_eq⟩ : ∃ s10, s10 = cpuStep s9 Lantern.RISCV64.lantern_e1_hash2.i60 := ⟨_, rfl⟩
  rw [← hs10_eq] at hag10
  have hs10_pc : s10.pc = base + 306#64 := by rw [hs10_eq, cpuStep_c_ldsp, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs9_pc, BitVec.add_assoc]; rfl
  have hs10_a1 : s10.reg 11#5 = addr outPtr := by
    rw [hs10_eq, cpuStep_c_ldsp]
    rw [cpuPut_reg_eq _ (by decide), hs9_reg (by decide), hs8_reg, hs7_reg, hs6_reg (by decide), hs5_reg (by decide),
      hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hpb.sp, hs9_mem,
      show ((0x00#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 0#64 from rfl, hslot8_out]
  have hs10_reg {r : Reg} (hr11 : r ≠ 11#5) : s10.reg r = s9.reg r := by
    rw [hs10_eq, cpuStep_c_ldsp]; rw [cpuPut_reg_ne _ hr11]; rfl
  have hs10_mem : s10.mem = s8.mem := by rw [hs10_eq, cpuStep_c_ldsp, cpuPut_mem]; exact hs9_mem

  let disp := shaDistance shaOffset
  let hi := Lantern.RISCV64.lantern_deposit_tree_root.Relocation.high disp
  let lo := Lantern.RISCV64.lantern_deposit_tree_root.Relocation.low disp
  let iHi : instruction := .Make_instruction_U (.UTYPE (hi, .Regidx 1#5, .AUIPC))
  let iLo : instruction := .Make_instruction_J (.JALR (lo, .Regidx 1#5, .Regidx 1#5))
  have hwords := actualE1Calls shaOffset
  have hhi_op : isRVC (halfAtFront shaOffset 306) = false := by
    apply nonRvc_frontWord
    rw [show 306 = e1Offset + 98 from rfl, hwords.1]
    change (hi ++ 0x097#12).extractLsb' 0 2 = 3#2
    rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
    decide
  have hlo_op : isRVC (halfAtFront shaOffset 310) = false := by
    apply nonRvc_frontWord
    rw [show 310 = e1Offset + 102 from rfl, hwords.2]
    change (lo ++ 0x080e7#20).extractLsb' 0 2 = 3#2
    rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
    decide
  obtain ⟨m11, hs11, hb11, hag11⟩ := step_base_auipc hb10 hag10 hplaced hbase8 (hs10_mem ▸ hs8_load) 306 hs10_pc
    (by decide) (by decide) (Lantern.RISCV64.lantern_deposit_tree_root.Relocation.auipc disp) hwords.1 hhi_op hi 1#5
    (Lantern.RISCV64.lantern_deposit_tree_root.Relocation.decodeHigh hi m10 hb10.bare)
  obtain ⟨s11, hs11_eq⟩ : ∃ s11, s11 = cpuStep s10 iHi := ⟨_, rfl⟩
  rw [← hs11_eq] at hag11
  have hiHi : iHi = .Make_instruction_U (.UTYPE (hi, .Regidx 1#5, .AUIPC)) := rfl
  have hs11_pc : s11.pc = base + 310#64 := by
    rw [hs11_eq, hiHi, cpuStep_utype, cpuPut_pc]
    dsimp only [cpuAdvance]
    rw [hs10_pc, BitVec.add_assoc]
    rfl
  have hs11_ra : s11.reg 1#5 = base + 306#64 + (hi ++ 0#12).signExtend 64 := by
    rw [hs11_eq, hiHi, cpuStep_utype, cpuPut_reg_eq _ (by decide), hs10_pc]
  have hs11_reg {r : Reg} (hr1 : r ≠ 1#5) : s11.reg r = s10.reg r := by
    rw [hs11_eq, hiHi, cpuStep_utype, cpuPut_reg_ne _ hr1]
    rfl
  have hs11_mem : s11.mem = s8.mem := by
    rw [hs11_eq, hiHi, cpuStep_utype, cpuPut_mem]
    exact hs10_mem
  have hshaTarget : s11.reg 1#5 + lo.signExtend 64 = shaEntry base shaOffset := by
    rw [hs11_ra, BitVec.add_assoc]
    change base + 306#64 + ((Lantern.RISCV64.lantern_deposit_tree_root.Relocation.high disp ++ 0#12).signExtend 64 +
      (Lantern.RISCV64.lantern_deposit_tree_root.Relocation.low disp).signExtend 64) = _
    rw [Lantern.RISCV64.lantern_deposit_tree_root.Relocation.signedParts disp (validShaDistance hplaced)]
    exact shaDistance_add hplaced
  have hshaEven : (shaEntry base shaOffset).toNat % 2 = 0 := by
    have ht := shaEntry_mod8 hplaced hbase8
    omega
  have ht2_sha : (s11.reg 1#5 + lo.signExtend 64).toNat % 2 = 0 := by rw [hshaTarget]; exact hshaEven
  obtain ⟨m12, hs12, hb12, hag12⟩ := step_base_jalr hb11 hag11 hplaced hbase8 (hs11_mem ▸ hs8_load) 310 hs11_pc
    (by decide) (by decide) (Lantern.RISCV64.lantern_deposit_tree_root.Relocation.jalr disp) hwords.2 hlo_op lo 1#5 1#5
    (Lantern.RISCV64.lantern_deposit_tree_root.Relocation.decodeLow lo m11 hb11.bare) ht2_sha
  obtain ⟨s12, hs12_eq⟩ : ∃ s12, s12 = cpuStep s11 iLo := ⟨_, rfl⟩
  rw [← hs12_eq] at hag12
  have hiLo : iLo = .Make_instruction_J (.JALR (lo, .Regidx 1#5, .Regidx 1#5)) := rfl
  have hs12_pc : s12.pc = shaEntry base shaOffset := by
    rw [hs12_eq, hiLo, cpuStep_jalr, cpuPut_pc, hshaTarget]
    exact e1_and_not_one_eq_self _ hshaEven

  have hs12_ra : s12.reg 1#5 = base + 314#64 := by
    rw [hs12_eq, hiLo, cpuStep_jalr]; rw [cpuPut_reg_eq _ (by decide)]; simp [cpuAdvance, hs11_pc, BitVec.add_assoc]
  have hs12_reg {r : Reg} (hr1 : r ≠ 1#5) : s12.reg r = s11.reg r := by
    rw [hs12_eq, hiLo, cpuStep_jalr]; rw [cpuPut_reg_ne _ hr1]; rfl
  have hs12_mem : s12.mem = s8.mem := by rw [hs12_eq, hiLo, cpuStep_jalr, cpuPut_mem]; exact hs11_mem
  have hpost : E1ShaEntry base sp0 ra0 shaOffset leftPtr rightPtr outPtr s0 s12 :=
    { pc := hs12_pc
      ra := hs12_ra
      sp := by rw [hs12_reg (by decide), hs11_reg (by decide), hs10_reg (by decide), hs9_reg (by decide), hs8_reg, hs7_reg, hs6_reg (by decide), hs5_reg (by decide), hs4_reg, hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hpb.sp]
      a0 := by rw [hs12_reg (by decide), hs11_reg (by decide), hs10_reg (by decide), hs9_a0]
      a1 := by rw [hs12_reg (by decide), hs11_reg (by decide), hs10_a1]
      pres := by
        intro r hr_mem
        have hr1 : BitVec.ofNat 5 r ≠ 1#5 := by
          simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr_mem
          rcases hr_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hr10 : BitVec.ofNat 5 r ≠ 10#5 := by
          simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr_mem
          rcases hr_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hr11 : BitVec.ofNat 5 r ≠ 11#5 := by
          simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr_mem
          rcases hr_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hr16 : BitVec.ofNat 5 r ≠ 16#5 := by
          simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr_mem
          rcases hr_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hr17 : BitVec.ofNat 5 r ≠ 17#5 := by
          simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr_mem
          rcases hr_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hs12_reg hr1, hs11_reg hr1, hs10_reg hr11, hs9_reg hr10, hs8_reg, hs7_reg, hs6_reg hr17, hs5_reg hr16, hs4_reg, hs3_reg, hs2_reg hr17, hs1_reg hr16]
        exact hpb.pres r hr_mem
      loaded := hs12_mem ▸ hs8_load
      outside := hs12_mem ▸ hs8_out
      slotRa := hs12_mem ▸ hslot8_ra
      slotSize := hs12_mem ▸ hslot8_sz
      slotOff := hs12_mem ▸ hslot8_off
      slotCnt := hs12_mem ▸ hslot8_cnt
      left0 := hs12_mem ▸ hleft8_0
      left1 := hs12_mem ▸ hleft8_1
      left2 := hs12_mem ▸ hleft8_2
      left3 := hs12_mem ▸ hleft8_3
      right0 := hs12_mem ▸ hright8_0
      right1 := hs12_mem ▸ hright8_1
      right2 := hs12_mem ▸ hright8_2
      right3 := hs12_mem ▸ hright8_3 }
  refine ⟨m12, s12, hb12, hag12, hpost, ?_⟩
  intro mf sf evsTail htail
  have hsp_cur : s.reg 2#5 = sp0 - 112#64 := hpb.sp
  have hpc0 : s.pc = base + 270#64 := hpb.pc
  have ha1_cur : s.reg 11#5 = addr rightPtr := hpb.a1
  have ht0_cur : s.reg 5#5 = sp0 - 112#64 + 64#64 := hpb.t0
  have hev0 : Lantern.RISCV64.lantern_e1_hash2.mkEvent s Lantern.RISCV64.lantern_e1_hash2.i3e =
      { pc := base + 208#64 + 62#64, sp := sp0 - 112#64, accesses := [⟨false, BitVec.ofNat 64 rightPtr, 8⟩], target := none } := by
    simp (discharger := decide) [Lantern.RISCV64.lantern_e1_hash2.mkEvent, Lantern.RISCV64.lantern_e1_hash2.instrAccesses,
      Lantern.RISCV64.lantern_e1_hash2.instrTarget, hpc0, hsp_cur, ha1_cur,
      show base + 208#64 + 62#64 = base + 270#64 from by rw [BitVec.add_assoc]; rfl, addr]
  have hev1 : Lantern.RISCV64.lantern_e1_hash2.mkEvent s1 Lantern.RISCV64.lantern_e1_hash2.i42 =
      { pc := base + 208#64 + 66#64, sp := sp0 - 112#64, accesses := [⟨false, BitVec.ofNat 64 rightPtr + 8#64, 8⟩], target := none } := by
    simp (discharger := decide) [Lantern.RISCV64.lantern_e1_hash2.mkEvent, Lantern.RISCV64.lantern_e1_hash2.instrAccesses,
      Lantern.RISCV64.lantern_e1_hash2.instrTarget, hs1_pc, hs1_reg, hsp_cur, ha1_cur,
      show base + 208#64 + 66#64 = base + 274#64 from by rw [BitVec.add_assoc]; rfl, addr]
  have hev2 : Lantern.RISCV64.lantern_e1_hash2.mkEvent s2 Lantern.RISCV64.lantern_e1_hash2.i22 =
      { pc := base + 208#64 + 70#64, sp := sp0 - 112#64, accesses := [⟨true, sp0 - 112#64 + 64#64, 8⟩], target := none } := by
    simp (discharger := decide) [Lantern.RISCV64.lantern_e1_hash2.mkEvent, Lantern.RISCV64.lantern_e1_hash2.instrAccesses,
      Lantern.RISCV64.lantern_e1_hash2.instrTarget, hs2_pc, hs2_reg, hs1_reg, hsp_cur, ht0_cur,
      show base + 208#64 + 70#64 = base + 278#64 from by rw [BitVec.add_assoc]; rfl]
  have hev3 : Lantern.RISCV64.lantern_e1_hash2.mkEvent s3 Lantern.RISCV64.lantern_e1_hash2.i26 =
      { pc := base + 208#64 + 74#64, sp := sp0 - 112#64, accesses := [⟨true, sp0 - 112#64 + 72#64, 8⟩], target := none } := by
    simp (discharger := decide) [Lantern.RISCV64.lantern_e1_hash2.mkEvent, Lantern.RISCV64.lantern_e1_hash2.instrAccesses,
      Lantern.RISCV64.lantern_e1_hash2.instrTarget, hs3_pc, hs3_reg, hs2_reg, hs1_reg, hsp_cur, ht0_cur,
      show base + 208#64 + 74#64 = base + 282#64 from by rw [BitVec.add_assoc]; rfl, BitVec.add_assoc]
  have hev4 : Lantern.RISCV64.lantern_e1_hash2.mkEvent s4 Lantern.RISCV64.lantern_e1_hash2.i4e =
      { pc := base + 208#64 + 78#64, sp := sp0 - 112#64, accesses := [⟨false, BitVec.ofNat 64 rightPtr + 16#64, 8⟩], target := none } := by
    simp (discharger := decide) [Lantern.RISCV64.lantern_e1_hash2.mkEvent, Lantern.RISCV64.lantern_e1_hash2.instrAccesses,
      Lantern.RISCV64.lantern_e1_hash2.instrTarget, hs4_pc, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hsp_cur, ha1_cur,
      show base + 208#64 + 78#64 = base + 286#64 from by rw [BitVec.add_assoc]; rfl, addr]
  have hev5 : Lantern.RISCV64.lantern_e1_hash2.mkEvent s5 Lantern.RISCV64.lantern_e1_hash2.i52 =
      { pc := base + 208#64 + 82#64, sp := sp0 - 112#64, accesses := [⟨false, BitVec.ofNat 64 rightPtr + 24#64, 8⟩], target := none } := by
    simp (discharger := decide) [Lantern.RISCV64.lantern_e1_hash2.mkEvent, Lantern.RISCV64.lantern_e1_hash2.instrAccesses,
      Lantern.RISCV64.lantern_e1_hash2.instrTarget, hs5_pc, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hsp_cur, ha1_cur,
      show base + 208#64 + 82#64 = base + 290#64 from by rw [BitVec.add_assoc]; rfl, addr]
  have hev6 : Lantern.RISCV64.lantern_e1_hash2.mkEvent s6 Lantern.RISCV64.lantern_e1_hash2.i32 =
      { pc := base + 208#64 + 86#64, sp := sp0 - 112#64, accesses := [⟨true, sp0 - 112#64 + 80#64, 8⟩], target := none } := by
    simp (discharger := decide) [Lantern.RISCV64.lantern_e1_hash2.mkEvent, Lantern.RISCV64.lantern_e1_hash2.instrAccesses,
      Lantern.RISCV64.lantern_e1_hash2.instrTarget, hs6_pc, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hsp_cur, ht0_cur,
      show base + 208#64 + 86#64 = base + 294#64 from by rw [BitVec.add_assoc]; rfl, BitVec.add_assoc]
  have hev7 : Lantern.RISCV64.lantern_e1_hash2.mkEvent s7 Lantern.RISCV64.lantern_e1_hash2.i36 =
      { pc := base + 208#64 + 90#64, sp := sp0 - 112#64, accesses := [⟨true, sp0 - 112#64 + 88#64, 8⟩], target := none } := by
    simp (discharger := decide) [Lantern.RISCV64.lantern_e1_hash2.mkEvent, Lantern.RISCV64.lantern_e1_hash2.instrAccesses,
      Lantern.RISCV64.lantern_e1_hash2.instrTarget, hs7_pc, hs7_reg, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hsp_cur, ht0_cur,
      show base + 208#64 + 90#64 = base + 298#64 from by rw [BitVec.add_assoc]; rfl, BitVec.add_assoc]
  have hev8 : Lantern.RISCV64.lantern_e1_hash2.mkEvent s8 Lantern.RISCV64.lantern_e1_hash2.i5e =
      { pc := base + 208#64 + 94#64, sp := sp0 - 112#64, accesses := [], target := none } := by
    simp (discharger := decide) [Lantern.RISCV64.lantern_e1_hash2.mkEvent, Lantern.RISCV64.lantern_e1_hash2.instrAccesses,
      Lantern.RISCV64.lantern_e1_hash2.instrTarget, hs8_pc, hs8_reg, hs7_reg, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hsp_cur,
      show base + 208#64 + 94#64 = base + 302#64 from by rw [BitVec.add_assoc]; rfl]
  have hev9 : Lantern.RISCV64.lantern_e1_hash2.mkEvent s9 Lantern.RISCV64.lantern_e1_hash2.i60 =
      { pc := base + 208#64 + 96#64, sp := sp0 - 112#64, accesses := [⟨false, sp0 - 112#64, 8⟩], target := none } := by
    simp (discharger := decide) [Lantern.RISCV64.lantern_e1_hash2.mkEvent, Lantern.RISCV64.lantern_e1_hash2.instrAccesses,
      Lantern.RISCV64.lantern_e1_hash2.instrTarget, hs9_pc, hs9_reg, hs8_reg, hs7_reg, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hsp_cur,
      show base + 208#64 + 96#64 = base + 304#64 from by rw [BitVec.add_assoc]; rfl, BitVec.add_zero]

  have hev10 : Lantern.RISCV64.lantern_e1_hash2.mkEvent s10 iHi =
      { pc := base + 208#64 + 98#64, sp := sp0 - 112#64, accesses := [], target := none } := by
    simp (discharger := decide) [iHi, Lantern.RISCV64.lantern_e1_hash2.mkEvent,
      Lantern.RISCV64.lantern_e1_hash2.instrAccesses, Lantern.RISCV64.lantern_e1_hash2.instrTarget,
      hs10_pc, hs10_reg, hs9_reg, hs8_reg, hs7_reg, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg,
      hsp_cur, show base + 208#64 + 98#64 = base + 306#64 from by rw [BitVec.add_assoc]; rfl]
  have hev11 : Lantern.RISCV64.lantern_e1_hash2.mkEvent s11 iLo =
      { pc := base + 208#64 + 102#64, sp := sp0 - 112#64, accesses := [], target := some (shaEntry base shaOffset) } := by
    simp (discharger := decide) only [iLo, Lantern.RISCV64.lantern_e1_hash2.mkEvent,
      Lantern.RISCV64.lantern_e1_hash2.instrAccesses, Lantern.RISCV64.lantern_e1_hash2.instrTarget,
      hs11_pc, hs11_reg, hs10_reg, hs9_reg, hs8_reg, hs7_reg, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg,
      hsp_cur, hshaTarget,
      show base + 208#64 + 102#64 = base + 310#64 from by rw [BitVec.add_assoc]; rfl,
      e1_and_not_one_eq_self _ hshaEven]

  simp only [phaseCEvents, List.cons_append, List.nil_append, BitVec.add_zero, addr]
  rw [show sp0 - 112#64 + 64#64 + 8#64 = sp0 - 112#64 + 72#64 from by rw [BitVec.add_assoc]; rfl,
    show sp0 - 112#64 + 64#64 + 16#64 = sp0 - 112#64 + 80#64 from by rw [BitVec.add_assoc]; rfl,
    show sp0 - 112#64 + 64#64 + 24#64 = sp0 - 112#64 + 88#64 from by rw [BitVec.add_assoc]; rfl]
  rw [← hev0, ← hev1, ← hev2, ← hev3, ← hev4, ← hev5, ← hev6, ← hev7, ← hev8, ← hev9, ← hev10, ← hev11]
  refine e1_step_walk_cons' hplaced (off := 62) (by decide) hpc0 _ hs1 rfl hs1_eq hag1 rfl ?_
  refine e1_step_walk_cons' hplaced (off := 66) (by decide) hs1_pc _ hs2 rfl hs2_eq hag2 rfl ?_
  refine e1_step_walk_cons' hplaced (off := 70) (by decide) hs2_pc _ hs3 rfl hs3_eq hag3 rfl ?_
  refine e1_step_walk_cons' hplaced (off := 74) (by decide) hs3_pc _ hs4 rfl hs4_eq hag4 rfl ?_
  refine e1_step_walk_cons' hplaced (off := 78) (by decide) hs4_pc _ hs5 rfl hs5_eq hag5 rfl ?_
  refine e1_step_walk_cons' hplaced (off := 82) (by decide) hs5_pc _ hs6 rfl hs6_eq hag6 rfl ?_
  refine e1_step_walk_cons' hplaced (off := 86) (by decide) hs6_pc _ hs7 rfl hs7_eq hag7 rfl ?_
  refine e1_step_walk_cons' hplaced (off := 90) (by decide) hs7_pc _ hs8 rfl hs8_eq hag8 rfl ?_
  refine e1_step_walk_cons' hplaced (off := 94) (by decide) hs8_pc _ hs9 rfl hs9_eq hag9 rfl ?_
  refine e1_step_walk_cons' hplaced (off := 96) (by decide) hs9_pc _ hs10 rfl hs10_eq hag10 rfl ?_
  refine e1_step_walk_cons' hplaced (off := 98) (by decide) hs10_pc _ hs11 rfl hs11_eq hag11 rfl ?_
  exact e1_step_walk_cons' hplaced (off := 102) (by decide) hs11_pc _ hs12 rfl hs12_eq hag12 rfl htail

private theorem e1_sha {base sp0 ra0 : Addr} {leftPtr rightPtr outPtr : Nat}
    {s0 : CPU} {ms : SailMachine} {ss : CPU}
    (hb : ScalarBoard ms) (hag : StateAgrees ramWindowPred ms ss)
    (hplaced : CodePlaced base shaOffset) (hbase8 : base.toNat % 8 = 0)
    (hsp_al16 : sp0.toNat % 16 = 0)
    (hsp_ram : 0x80000000 + 592 ≤ sp0.toNat ∧ sp0.toNat ≤ 0x100000000)
    (hleft_fit : Fits leftPtr 32) (hright_fit : Fits rightPtr 32)
    (hout8 : outPtr % 8 = 0) (hout_fit : Fits outPtr 32) (hout_ram : RAMWindow (addr outPtr) 32)
    (hstkApart : ∀ p, Within (sp0 - 592#64).toNat 592 p →
      ¬Within base.toNat (textSize shaOffset) p ∧ ¬Within outPtr 32 p)
    (houtApart : ∀ p, Within outPtr 32 p → ¬Within base.toNat (textSize shaOffset) p)
    (hse : E1ShaEntry base sp0 ra0 shaOffset leftPtr rightPtr outPtr s0 ss) :
    ∃ mOut sOut, ScalarBoard mOut ∧ StateAgrees ramWindowPred mOut sOut ∧
      E1ShaExit base sp0 ra0 shaOffset leftPtr rightPtr outPtr s0 sOut ∧
      (∀ mf sf evsTail,
        Lantern.RISCV64.lantern_e1_hash2.SailWalk (cryptoPermStart base shaOffset) (shaEntry base shaOffset) mOut sOut mf sf evsTail →
        Lantern.RISCV64.lantern_e1_hash2.SailWalk (cryptoPermStart base shaOffset) (shaEntry base shaOffset) ms ss mf sf
          (Lantern.RISCV64.lantern_e1_hash2.cryptoEvents (cryptoPermStart base shaOffset) ss
            (Lantern.RISCV64.lantern_e1_hash2.shaCallCount ss) ++ evsTail)) ∧
      Crypto.RISCV64.CallEntry (shaEntry base shaOffset)
        (toCryptoCPU ss (Lantern.RISCV64.lantern_e1_hash2.shaPerm (cryptoPermStart base shaOffset)))
        (bytesAt s0.mem leftPtr 32 ++ bytesAt s0.mem rightPtr 32) ∧
      Lantern.RISCV64.lantern_e1_hash2.shaCallCount ss = 64 ∧
      (∀ ev ∈ Lantern.RISCV64.lantern_e1_hash2.cryptoEvents (cryptoPermStart base shaOffset) ss 64,
        (sp0 - ev.sp).toNat ≤ 592 ∧ ev.target = none ∧
        ∀ acc ∈ ev.accesses, ∀ p ∈ acc.addresses,
          Within (sp0 - 592#64).toNat 592 p ∨ Within base.toNat (textSize shaOffset) p ∨
          (acc.write = true ∧ Within outPtr 32 p)) := by
  have hts : textSize shaOffset = shaOffset + 1344 := rfl
  have hlink_min : 320 ≤ shaOffset := hplaced.link.1
  let e1Base : Addr := cryptoPermStart base shaOffset
  let shaBase : Addr := shaEntry base shaOffset
  have hshaBase_eq : e1Base + 112#64 = shaBase := by
    dsimp only [e1Base, shaBase, cryptoPermStart]
    exact BitVec.sub_add_cancel _ _
  let cs : Crypto.RISCV64.CPU := toCryptoCPU ss (Lantern.RISCV64.lantern_e1_hash2.shaPerm e1Base)
  have hsp1_al8 : (sp0 - 112#64 + 8#64).toNat % 8 = 0 :=
    stk112_align hsp_al16 (by omega) 8 (by omega) (by decide)
  have ha0_to : (sp0 - 112#64 + 8#64).toNat = sp0.toNat - 112 + 8 :=
    stack_sub_add_toNat sp0 112 8 (by omega) (by omega)
  have haddr0 : addr ((sp0 - 112#64 + 8#64).toNat) = sp0 - 112#64 + 8#64 := by
    apply BitVec.eq_of_toNat_eq; simp [addr]
  have haddr8 : addr ((sp0 - 112#64 + 8#64).toNat + 8) = sp0 - 112#64 + 16#64 := by
    rw [← addr_add_nat _ 8 (by rw [ha0_to]; omega), haddr0, BitVec.add_assoc]; rfl
  have haddr16 : addr ((sp0 - 112#64 + 8#64).toNat + 16) = sp0 - 112#64 + 24#64 := by
    rw [← addr_add_nat _ 16 (by rw [ha0_to]; omega), haddr0, BitVec.add_assoc]; rfl
  have hu0 : u64At ss.mem (sp0 - 112#64 + 8#64).toNat = 88 := by
    have hfit0 : Fits (sp0 - 112#64 + 8#64).toNat 8 := by rw [ha0_to]; unfold Fits; omega
    have h1 := congrArg BitVec.toNat hse.slotSize
    rw [← haddr0, read64Mem_eq_ofNat_u64At ss.mem _ hfit0, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (u64At_lt ss.mem _)] at h1
    exact h1
  have hu8 : u64At ss.mem ((sp0 - 112#64 + 8#64).toNat + 8) = 24 := by
    have hfit8 : Fits ((sp0 - 112#64 + 8#64).toNat + 8) 8 := by rw [ha0_to]; unfold Fits; omega
    have h1 := congrArg BitVec.toNat hse.slotOff
    rw [← haddr8, read64Mem_eq_ofNat_u64At ss.mem _ hfit8, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (u64At_lt ss.mem _)] at h1
    exact h1
  have hu16 : u64At ss.mem ((sp0 - 112#64 + 8#64).toNat + 16) = 64 := by
    have hfit16 : Fits ((sp0 - 112#64 + 8#64).toNat + 16) 8 := by rw [ha0_to]; unfold Fits; omega
    have h1 := congrArg BitVec.toNat hse.slotCnt
    rw [← haddr16, read64Mem_eq_ofNat_u64At ss.mem _ hfit16, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (u64At_lt ss.mem _)] at h1
    exact h1
  have hmsg_hdr : ByteListHeader ss.mem (ss.reg 10#5).toNat := by
    rw [hse.a0]
    refine ⟨hsp1_al8, ?_, ?_, ?_, ?_⟩
    · change 24 ≤ u64At ss.mem ((sp0 - 112#64 + 8#64).toNat + 8); rw [hu8]
    · change u64At ss.mem ((sp0 - 112#64 + 8#64).toNat + 8) % 8 = 0; rw [hu8]
    · change u64At ss.mem ((sp0 - 112#64 + 8#64).toNat + 8) +
        u64At ss.mem ((sp0 - 112#64 + 8#64).toNat + 16) ≤
        u64At ss.mem (sp0 - 112#64 + 8#64).toNat
      rw [hu8, hu16, hu0]
    · change Fits (sp0 - 112#64 + 8#64).toNat (u64At ss.mem (sp0 - 112#64 + 8#64).toNat)
      rw [hu0]; unfold Fits; rw [ha0_to]; omega
  let msg : Crypto.Reference.ByteList := byteListAt ss.mem (ss.reg 10#5).toNat
  have hmsg_wf : msg.WellFormed := byteListAt_wellFormed ss.mem _ hmsg_hdr
  have hmsg_sz : msg.size = 88 := by
    dsimp only [msg]; rw [byteListAt_size]; unfold listSize; rw [hse.a0]; exact hu0
  have hmsg_off : msg.offset = 24 := by
    dsimp only [msg]; rw [byteListAt_offset]; unfold listOffset; rw [hse.a0]; exact hu8
  have hmsg_len : msg.bytes.size = 64 := by
    dsimp only [msg]; rw [byteListAt_bytes, byteListBytes, bytesAt_size]; unfold listCount; rw [hse.a0]; exact hu16
  have hs10_to : (ss.reg 10#5).toNat = sp0.toNat - 112 + 8 := by rw [hse.a0]; exact ha0_to
  have hmsg_eq_concat : msg.bytes = bytesAt s0.mem leftPtr 32 ++ bytesAt s0.mem rightPtr 32 := by
    dsimp only [msg]
    rw [byteListAt_bytes]
    have hoff_l : listOffset ss.mem (ss.reg 10#5).toNat = 24 := by
      unfold listOffset
      have h1 : addr (ss.reg 10#5).toNat + 8#64 = sp0 - 112#64 + 16#64 := by
        rw [show addr (ss.reg 10#5).toNat = ss.reg 10#5 from by simp [addr], hse.a0, BitVec.add_assoc]; rfl
      have hfit : Fits ((ss.reg 10#5).toNat + 8) 8 := by unfold Fits; omega
      have hu := read64Mem_eq_u64At ss.mem ((ss.reg 10#5).toNat + 8) hfit
      rw [← addr_add_nat _ 8 (by omega), h1, hse.slotOff] at hu
      simpa [show (24#64 : Addr).toNat = 24 from rfl] using hu.symm
    have hcnt_l : listCount ss.mem (ss.reg 10#5).toNat = 64 := by
      unfold listCount
      have h1 : addr (ss.reg 10#5).toNat + 16#64 = sp0 - 112#64 + 24#64 := by
        rw [show addr (ss.reg 10#5).toNat = ss.reg 10#5 from by simp [addr], hse.a0, BitVec.add_assoc]; rfl
      have hfit : Fits ((ss.reg 10#5).toNat + 16) 8 := by unfold Fits; omega
      have hu := read64Mem_eq_u64At ss.mem ((ss.reg 10#5).toNat + 16) hfit
      rw [← addr_add_nat _ 16 (by omega), h1, hse.slotCnt] at hu
      simpa [show (64#64 : Addr).toNat = 64 from rfl] using hu.symm
    have hadr (i : Nat) (hi : i < 64) :
        addr ((ss.reg 10#5).toNat + 24 + i) = sp0 - 112#64 + 32#64 + BitVec.ofNat 64 i := by
      apply BitVec.eq_of_toNat_eq
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          BitVec.add_assoc, show (32#64 : Addr) + BitVec.ofNat 64 i = BitVec.ofNat 64 (32 + i) from by rw [← bv_ofNat_add],
          show (112#64 : Addr) = BitVec.ofNat 64 112 from rfl,
          stack_sub_add_toNat sp0 112 (32 + i) (by omega) (by omega), hs10_to]
      omega
    have hbyte (i : Nat) (hi : i < 64) :
        ss.mem (sp0 - 112#64 + 32#64 + BitVec.ofNat 64 i) =
          (byteAt s0.mem (if i < 32 then leftPtr + i else rightPtr + (i - 32))).toBitVec := by
      by_cases hlt : i < 32
      · simp only [hlt, ↓reduceIte]
        unfold byteAt
        have hsub : ∃ q j, j < 8 ∧ i = 8 * q + j ∧ q < 4 := ⟨i / 8, i % 8, by omega, by omega, by omega⟩
        rcases hsub with ⟨q, j, hj, hqeq, hq⟩
        subst hqeq
        rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with rfl | rfl | rfl | rfl
        · have hb' := read64Mem_byte_eq' _ _ _ _ hse.left0 j hj
          have hs_eq : (32#64 : Addr) + BitVec.ofNat 64 j = 32#64 + BitVec.ofNat 64 (8 * 0 + j) := by simp
          rw [BitVec.add_assoc, hs_eq, ← BitVec.add_assoc, BitVec.add_zero, addr_add_nat leftPtr j (by unfold Fits at hleft_fit; omega)] at hb'
          simpa using hb'
        · have hb' := read64Mem_byte_eq' _ _ _ _ hse.left1 j hj
          have hs_eq : (40#64 : Addr) + BitVec.ofNat 64 j = 32#64 + BitVec.ofNat 64 (8 * 1 + j) := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
          have hr_eq : (8#64 : Addr) + BitVec.ofNat 64 j = BitVec.ofNat 64 (8 + j) := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
          rw [BitVec.add_assoc, hs_eq, ← BitVec.add_assoc, BitVec.add_assoc (addr leftPtr), hr_eq,
              addr_add_nat leftPtr (8 * 1 + j) (by unfold Fits at hleft_fit; omega)] at hb'
          simpa using hb'
        · have hb' := read64Mem_byte_eq' _ _ _ _ hse.left2 j hj
          have hs_eq : (48#64 : Addr) + BitVec.ofNat 64 j = 32#64 + BitVec.ofNat 64 (8 * 2 + j) := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
          have hr_eq : (16#64 : Addr) + BitVec.ofNat 64 j = BitVec.ofNat 64 (16 + j) := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
          rw [BitVec.add_assoc, hs_eq, ← BitVec.add_assoc, BitVec.add_assoc (addr leftPtr), hr_eq,
              addr_add_nat leftPtr (8 * 2 + j) (by unfold Fits at hleft_fit; omega)] at hb'
          simpa using hb'
        · have hb' := read64Mem_byte_eq' _ _ _ _ hse.left3 j hj
          have hs_eq : (56#64 : Addr) + BitVec.ofNat 64 j = 32#64 + BitVec.ofNat 64 (8 * 3 + j) := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
          have hr_eq : (24#64 : Addr) + BitVec.ofNat 64 j = BitVec.ofNat 64 (24 + j) := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
          rw [BitVec.add_assoc, hs_eq, ← BitVec.add_assoc, BitVec.add_assoc (addr leftPtr), hr_eq,
              addr_add_nat leftPtr (8 * 3 + j) (by unfold Fits at hleft_fit; omega)] at hb'
          simpa using hb'
      · simp only [hlt, ↓reduceIte]
        unfold byteAt
        have hsub : ∃ q j, j < 8 ∧ i - 32 = 8 * q + j ∧ q < 4 := ⟨(i - 32) / 8, (i - 32) % 8, by omega, by omega, by omega⟩
        rcases hsub with ⟨q, j, hj, hqeq, hq⟩
        have hi_eq : i = 32 + 8 * q + j := by omega
        subst hi_eq
        rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with rfl | rfl | rfl | rfl
        · have hb' := read64Mem_byte_eq' _ _ _ _ hse.right0 j hj
          have hs_eq : (64#64 : Addr) + BitVec.ofNat 64 j = 32#64 + BitVec.ofNat 64 (32 + 8 * 0 + j) := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
          rw [BitVec.add_assoc, hs_eq, ← BitVec.add_assoc, BitVec.add_zero, addr_add_nat rightPtr j (by unfold Fits at hright_fit; omega)] at hb'
          simpa [show 32 + 8 * 0 + j - 32 = 0 + j from by omega] using hb'
        · have hb' := read64Mem_byte_eq' _ _ _ _ hse.right1 j hj
          have hs_eq : (72#64 : Addr) + BitVec.ofNat 64 j = 32#64 + BitVec.ofNat 64 (32 + 8 * 1 + j) := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
          have hr_eq : (8#64 : Addr) + BitVec.ofNat 64 j = BitVec.ofNat 64 (8 + j) := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
          rw [BitVec.add_assoc, hs_eq, ← BitVec.add_assoc, BitVec.add_assoc (addr rightPtr), hr_eq,
              addr_add_nat rightPtr (8 + j) (by unfold Fits at hright_fit; omega)] at hb'
          simpa [show 32 + 8 * 1 + j - 32 = 8 + j from by omega] using hb'
        · have hb' := read64Mem_byte_eq' _ _ _ _ hse.right2 j hj
          have hs_eq : (80#64 : Addr) + BitVec.ofNat 64 j = 32#64 + BitVec.ofNat 64 (32 + 8 * 2 + j) := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
          have hr_eq : (16#64 : Addr) + BitVec.ofNat 64 j = BitVec.ofNat 64 (16 + j) := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
          rw [BitVec.add_assoc, hs_eq, ← BitVec.add_assoc, BitVec.add_assoc (addr rightPtr), hr_eq,
              addr_add_nat rightPtr (16 + j) (by unfold Fits at hright_fit; omega)] at hb'
          simpa [show 32 + 8 * 2 + j - 32 = 16 + j from by omega] using hb'
        · have hb' := read64Mem_byte_eq' _ _ _ _ hse.right3 j hj
          have hs_eq : (88#64 : Addr) + BitVec.ofNat 64 j = 32#64 + BitVec.ofNat 64 (32 + 8 * 3 + j) := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
          have hr_eq : (24#64 : Addr) + BitVec.ofNat 64 j = BitVec.ofNat 64 (24 + j) := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
          rw [BitVec.add_assoc, hs_eq, ← BitVec.add_assoc, BitVec.add_assoc (addr rightPtr), hr_eq,
              addr_add_nat rightPtr (24 + j) (by unfold Fits at hright_fit; omega)] at hb'
          simpa [show 32 + 8 * 3 + j - 32 = 24 + j from by omega] using hb'
    refine Lantern.Reference.E1Hash2.byteListBytes_eq_concat s0.mem ss.mem (ss.reg 10#5).toNat leftPtr rightPtr hoff_l hcnt_l ?_ ?_
    · intro i hi
      rw [hadr i (by omega)]
      have hb' := hbyte i (by omega)
      simp only [hi, ↓reduceIte] at hb'
      simpa [byteAt] using hb'
    · intro i hi
      rw [show (ss.reg 10#5).toNat + 24 + 32 + i = (ss.reg 10#5).toNat + 24 + (32 + i) by omega,
          hadr (32 + i) (by omega)]
      have hb' := hbyte (32 + i) (by omega)
      have hnot : ¬(32 + i < 32) := by omega
      simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left] at hb'
      simpa [byteAt] using hb'
  have hcount_eq : Lantern.RISCV64.lantern_e1_hash2.shaCallCount ss = 64 := by
    unfold Lantern.RISCV64.lantern_e1_hash2.shaCallCount
    rw [hse.a0, BitVec.add_assoc, show (8#64 : Addr) + 16#64 = 24#64 from rfl, hse.slotCnt]; rfl
  have hshaImg_win : RAMWindow shaBase Crypto.RISCV64.image.size := by
    rw [sha_image_size]; exact hplaced.full.offset (k := shaOffset) (size := shaImageSize) (by unfold textSize; omega)
  have hshaBase_align : shaBase.toNat % 8 = 0 := shaEntry_mod8 hplaced hbase8
  have hwin_in88 : RAMWindow (ss.reg 10#5) 88 := by
    rw [hse.a0]; exact stk112_win hsp_ram.1 hsp_ram.2 8 88 (by omega)
  have hwin_out32 : RAMWindow (ss.reg 11#5) 32 := by rw [hse.a1]; exact hout_ram
  have hwin_stk480 : RAMWindow (Crypto.RISCV64.entryStack cs) 480 := by
    change RAMWindow (cs.reg 2#5 - 480#64) 480
    rw [toCryptoCPU_reg, hse.sp, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
        show (-112#64 + -480#64 : BitVec 64) = -592#64 from rfl, ← BitVec.sub_eq_add_neg]
    unfold RAMWindow
    rw [stack_sub_toNat sp0 592 (by omega)]; exact ⟨by omega, by omega⟩
  have hno := hplaced.full.noWrap; rw [hts] at hno
  have he1Base_to : e1Base.toNat = base.toNat + (shaOffset - 112) := by
    have h112 : (112#64 : Addr) ≤ shaBase := by
      change 112 ≤ (shaEntry base shaOffset).toNat
      rw [shaEntry_toNat hplaced]
      omega
    dsimp only [e1Base, cryptoPermStart]
    rw [BitVec.toNat_sub_of_le h112, shaEntry_toNat hplaced]
    change base.toNat + shaOffset - 112 = base.toNat + (shaOffset - 112)
    omega
  have hsha_perm_rx (j : Nat) (hj : j < Crypto.RISCV64.image.size) :
      cs.mem.perm (shaBase + BitVec.ofNat 64 j) = some Arm64.Perm.rx := by
    rw [sha_image_size] at hj; unfold shaImageSize at hj
    have hj_win : RAMWindow (shaBase + BitVec.ofNat 64 j) 1 := by
      dsimp only [shaBase, shaEntry]; rw [BitVec.add_assoc, bv_ofNat_add]
      exact hplaced.full.offset (k := shaOffset + j) (size := 1) (by omega)
    have hj_in : e1Base.toNat ≤ (shaBase + BitVec.ofNat 64 j).toNat ∧
        (shaBase + BitVec.ofNat 64 j).toNat < e1Base.toNat + 1456 := by
      dsimp only [shaBase, shaEntry]
      rw [he1Base_to, BitVec.add_assoc, bv_ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    exact shaPerm_mem_perm_rx e1Base ss _ hj_win hj_in
  have hcs_sp_sub : Crypto.RISCV64.entryStack cs = sp0 - 592#64 := by
    change cs.reg 2#5 - 480#64 = _
    rw [toCryptoCPU_reg, hse.sp, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
      show (-112#64 + -480#64 : BitVec 64) = -592#64 from rfl, ← BitVec.sub_eq_add_neg]
  have hreg_valid_of_win {p : Addr} {len : Nat} (hw : RAMWindow p len) :
      Crypto.Baseline.Region.Valid ⟨p, len⟩ := hw.noWrap
  have hstk_bounds : ∀ p, (Crypto.RISCV64.callerStack cs).Contains p →
      sp0.toNat - 592 ≤ p.toNat ∧ p.toNat < sp0.toNat - 112 := by
    intro p hp
    dsimp only [Crypto.RISCV64.callerStack, Crypto.Baseline.Region.Contains] at hp
    rw [hcs_sp_sub, stack_sub_toNat sp0 592 (by omega)] at hp; omega
  have hin_bounds : ∀ p, (Crypto.RISCV64.callerInput cs 88).Contains p →
      sp0.toNat - 104 ≤ p.toNat ∧ p.toNat < sp0.toNat - 16 := by
    intro p hp
    dsimp only [Crypto.RISCV64.callerInput, Crypto.Baseline.Region.Contains] at hp
    rw [show (10 : Crypto.RISCV64.Reg) = 10#5 from rfl, toCryptoCPU_reg, hse.a0, ha0_to] at hp
    omega
  have hout_bounds : ∀ p, (Crypto.RISCV64.callerOutput cs).Contains p →
      outPtr ≤ p.toNat ∧ p.toNat < outPtr + 32 := by
    intro p hp
    have hfits : Fits outPtr 32 := hout_fit
    dsimp only [Crypto.RISCV64.callerOutput, Crypto.Baseline.Region.Contains] at hp
    rw [show (11 : Crypto.RISCV64.Reg) = 11#5 from rfl, toCryptoCPU_reg, hse.a1, addr, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold Fits at hfits; omega)] at hp
    exact hp
  have himg_bounds : ∀ p, (Crypto.RISCV64.callerImage shaBase).Contains p →
      base.toNat + shaOffset ≤ p.toNat ∧ p.toNat < base.toNat + textSize shaOffset := by
    intro p hp
    dsimp only [Crypto.RISCV64.callerImage, Crypto.Baseline.Region.Contains] at hp
    change shaBase.toNat ≤ p.toNat ∧ p.toNat < shaBase.toNat + Crypto.RISCV64.image.size at hp
    dsimp only [shaBase, shaEntry] at hp
    rw [sha_image_size, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hp
    unfold shaImageSize at hp; omega
  have hstk_w (p : Addr) (hp : sp0.toNat - 592 ≤ p.toNat ∧ p.toNat < sp0.toNat) :
      Within (sp0 - 592#64).toNat 592 p := by
    unfold Within; rw [show (592#64 : Addr) = BitVec.ofNat 64 592 from rfl, stack_sub_toNat sp0 592 (by omega)]; omega
  have hdisj_stack_in : (Crypto.RISCV64.callerStack cs).Disjoint (Crypto.RISCV64.callerInput cs 88) := by
    intro p ⟨hp1, hp2⟩; have h1 := hstk_bounds p hp1; have h2 := hin_bounds p hp2; omega
  have hdisj_out_stk : (Crypto.RISCV64.callerOutput cs).Disjoint (Crypto.RISCV64.callerStack cs) := by
    intro p ⟨hp1, hp2⟩; have h1 := hout_bounds p hp1; have h2 := hstk_bounds p hp2
    exact (hstkApart p (hstk_w p (by omega))).2 h1
  have hdisj_out_in : (Crypto.RISCV64.callerOutput cs).Disjoint (Crypto.RISCV64.callerInput cs 88) := by
    intro p ⟨hp1, hp2⟩; have h1 := hout_bounds p hp1; have h2 := hin_bounds p hp2
    exact (hstkApart p (hstk_w p (by omega))).2 h1
  have hdisj_out_img : (Crypto.RISCV64.callerOutput cs).Disjoint (Crypto.RISCV64.callerImage shaBase) := by
    intro p ⟨hp1, hp2⟩; have h1 := hout_bounds p hp1; have h2 := himg_bounds p hp2
    exact houtApart p h1 (by unfold Within; omega)
  have hdisj_stk_img : (Crypto.RISCV64.callerStack cs).Disjoint (Crypto.RISCV64.callerImage shaBase) := by
    intro p ⟨hp1, hp2⟩; have h1 := hstk_bounds p hp1; have h2 := himg_bounds p hp2
    exact (hstkApart p (hstk_w p (by omega))).1 (by unfold Within; omega)
  have hperm_read {p : Addr} (hw : RAMWindow p 1) : cs.mem.canRead p 1 = true := by
    by_cases hin : e1Base.toNat ≤ p.toNat ∧ p.toNat < e1Base.toNat + 1456
    · simp [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
        Arm64.Memory.isLazyFree, Arm64.Memory.perm, cs, toCryptoCPU,
        Arm64.Memory.ofFn, Lantern.RISCV64.lantern_e1_hash2.shaPerm,
        show Lantern.RISCV64.lantern_e1_hash2.textSize = 1456 from rfl, hw, hin, Arm64.Perm.rx, Arm64.Perm.rwx]
    · simp [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
        Arm64.Memory.isLazyFree, Arm64.Memory.perm, cs, toCryptoCPU,
        Arm64.Memory.ofFn, Lantern.RISCV64.lantern_e1_hash2.shaPerm,
        show Lantern.RISCV64.lantern_e1_hash2.textSize = 1456 from rfl, hw, hin, Arm64.Perm.rw, Arm64.Perm.rwx]
  have hperm_write {p : Addr} (hw : RAMWindow p 1) (hout : ¬(e1Base.toNat ≤ p.toNat ∧ p.toNat < e1Base.toNat + 1456)) :
      cs.mem.canWrite p 1 = true := by
    simp [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.perm, cs, toCryptoCPU,
      Arm64.Memory.ofFn, Lantern.RISCV64.lantern_e1_hash2.shaPerm,
      show Lantern.RISCV64.lantern_e1_hash2.textSize = 1456 from rfl, hw, hout, Arm64.Perm.rw, Arm64.Perm.rwx]
  have hstk_not_in_e1Img : ∀ p, (Crypto.RISCV64.callerStack cs).Contains p →
      ¬(e1Base.toNat ≤ p.toNat ∧ p.toNat < e1Base.toNat + 1456) := by
    intro p hp hin; have h1 := hstk_bounds p hp
    exact (hstkApart p (hstk_w p (by omega))).1 (by unfold Within; rw [he1Base_to] at hin; omega)
  have hout_not_in_e1Img : ∀ p, (Crypto.RISCV64.callerOutput cs).Contains p →
      ¬(e1Base.toNat ≤ p.toNat ∧ p.toNat < e1Base.toNat + 1456) := by
    intro p hp hin; have h1 := hout_bounds p hp
    exact houtApart p h1 (by unfold Within; rw [he1Base_to] at hin; omega)
  have hloaded_sha : Crypto.RISCV64.ImageLoaded shaBase cs.mem := by
    intro j hj; rw [sha_image_size] at hj
    change ss.mem (shaBase + BitVec.ofNat 64 j) = Crypto.RISCV64.image[j]!.toBitVec
    have hadd : shaBase + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (shaOffset + j) := by
      dsimp only [shaBase, shaEntry]; rw [BitVec.add_assoc, bv_ofNat_add]
    rw [hadd]
    exact hse.loaded.sha j hj
  have hcs_read8 (q : Addr) : cs.mem.read8 q = ss.mem q := rfl
  have hcs_read64 (p : Addr) : cs.mem.read64 p = read64Mem ss.mem p := by
    unfold Arm64.Memory.read64 read64Mem; simp only [hcs_read8, BitVec.add_zero]; rfl
  have hcs_no_lazy (b : Addr) (k : Nat) : cs.mem.allNoLazyFree b k = true := by
    induction k generalizing b with
    | zero => rfl
    | succ k ih =>
      unfold Arm64.Memory.allNoLazyFree; rw [ih]
      have hlz : cs.mem.isLazyFree b = false := by
        unfold Arm64.Memory.isLazyFree cs toCryptoCPU Arm64.Memory.ofFn Lantern.RISCV64.lantern_e1_hash2.shaPerm
        by_cases hw : RAMWindow b 1
        · by_cases hin : e1Base.toNat ≤ b.toNat ∧ b.toNat < e1Base.toNat + Lantern.RISCV64.lantern_e1_hash2.textSize <;>
            simp [hw, hin, Arm64.Perm.rx, Arm64.Perm.rw]
        · simp [hw]
      simp [hlz]
  have entry : Crypto.RISCV64.CallerEntry shaBase cs msg 88 :=
    { layout := hmsg_wf
      size64 := by rw [hmsg_sz]; omega
      accessible := by rw [hmsg_sz]
      length := by rw [hmsg_len]; omega
      messageAligned := by
        rw [show (10 : Reg) = 10#5 from rfl, toCryptoCPU_reg, hse.a0]; exact hsp1_al8
      digestAligned := by
        have hlt : outPtr < 2 ^ 64 := by unfold Fits at hout_fit; omega
        rw [show (11 : Reg) = 11#5 from rfl, toCryptoCPU_reg, hse.a1, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        exact hout8
      stackAligned := by
        rw [show (2 : Reg) = 2#5 from rfl, toCryptoCPU_reg, hse.sp, stack_sub_toNat sp0 112 (by omega)]
        omega
      stackAvailable := by
        rw [show (2 : Reg) = 2#5 from rfl, toCryptoCPU_reg, hse.sp, stack_sub_toNat sp0 112 (by omega)]; omega
      returnAligned := by
        rw [show (1 : Reg) = 1#5 from rfl, toCryptoCPU_reg, hse.ra]
        exact pc_mod2_at hplaced hbase8 (by rw [hts]; omega) (by decide)
      inputValid := by
        change Crypto.Baseline.Region.Valid ⟨cs.reg 10#5, 88⟩
        rw [toCryptoCPU_reg]; exact hreg_valid_of_win hwin_in88
      outputValid := by
        change Crypto.Baseline.Region.Valid ⟨cs.reg 11#5, 32⟩
        rw [toCryptoCPU_reg]; exact hreg_valid_of_win hwin_out32
      stackValid := hreg_valid_of_win hwin_stk480
      imageValid := hreg_valid_of_win hshaImg_win
      outputInput := hdisj_out_in
      outputStack := hdisj_out_stk
      outputImage := hdisj_out_img
      stackInput := hdisj_stack_in
      stackImage := hdisj_stk_img
      inputRead := fun p hp => by have h := hin_bounds p hp; exact hperm_read ⟨by omega, by omega⟩
      stackRead := fun p hp => by have h := hstk_bounds p hp; exact hperm_read ⟨by omega, by omega⟩
      stackWrite := fun p hp => by
        apply hperm_write _ (hstk_not_in_e1Img p hp)
        have h := hstk_bounds p hp; exact ⟨by omega, by omega⟩
      outputWrite := fun p hp => by
        apply hperm_write _ (hout_not_in_e1Img p hp)
        have ⟨hlo, hhi⟩ := hout_ram
        have hlt : outPtr < 2 ^ 64 := by unfold Fits at hout_fit; omega
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hlo hhi
        have h := hout_bounds p hp
        exact ⟨by omega, by omega⟩
      sizeValue := by
        rw [show (10 : Reg) = 10#5 from rfl, toCryptoCPU_reg, hse.a0, hcs_read64, hse.slotSize, hmsg_sz]
      offsetValue := by
        rw [show (10 : Reg) = 10#5 from rfl, toCryptoCPU_reg, hse.a0, hcs_read64,
            show (8 : Addr) = 8#64 from rfl, BitVec.add_assoc, show (8#64 + 8#64 : Addr) = 16#64 from rfl,
            hse.slotOff, hmsg_off]
      countValue := by
        rw [show (10 : Reg) = 10#5 from rfl, toCryptoCPU_reg, hse.a0, hcs_read64,
            show (16 : Addr) = 16#64 from rfl, BitVec.add_assoc, show (8#64 + 16#64 : Addr) = 24#64 from rfl,
            hse.slotCnt, hmsg_len]
      bytes := fun i => by
        have hi_lt : i.val < 64 := by simpa [hmsg_len] using i.isLt
        have ho : listOffset ss.mem (ss.reg 10#5).toNat = 24 := by unfold listOffset; rw [hse.a0]; exact hu8
        have hc : listCount ss.mem (ss.reg 10#5).toNat = 64 := by unfold listCount; rw [hse.a0]; exact hu16
        have hmb : msg.bytes = bytesAt ss.mem ((ss.reg 10#5).toNat + 24) 64 := by
          dsimp only [msg]; rw [byteListAt_bytes, byteListBytes, ho, hc]
        have hbi : msg.bytes.get! i.val = byteAt ss.mem ((ss.reg 10#5).toNat + 24 + i.val) := by
          rw [congrArg (fun b : ByteArray => b.get! i.val) hmb]
          exact bytesAt_get!_local' ss.mem ((ss.reg 10#5).toNat + 24) 64 i.val hi_lt
        have hadr_i : ss.reg 10#5 + BitVec.ofNat 64 (24 + i.val) = addr ((ss.reg 10#5).toNat + 24 + i.val) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          omega
        rw [show (10 : Reg) = 10#5 from rfl, toCryptoCPU_reg, hmsg_off, hcs_read8, hbi, hadr_i]
        rfl
      pc := hse.pc
      loaded := hloaded_sha
      imageAligned := hshaBase_align
      imageRead := by
        unfold Arm64.Memory.canRead
        rw [hcs_no_lazy, Bool.and_true, Crypto.ARM64.Imported.allPerm_true_iff]
        intro j hj; rw [hsha_perm_rx j hj]; rfl
      textExecute := by
        unfold Arm64.Memory.canExec
        rw [Crypto.ARM64.Imported.allPerm_true_iff]
        intro j hj
        have hfit : Crypto.RISCV64.codeEnd + 2 ≤ Crypto.RISCV64.image.size := by rw [sha_code_end, sha_image_size]; decide
        rw [hsha_perm_rx j (by omega)]; rfl
      imageReadOnly := fun j hj => by rw [hsha_perm_rx j hj]; rfl }
  have place : Crypto.RISCV64.SailPort.CallerPlacement shaBase cs 88 :=
    { input := by rw [show (10 : Reg) = 10#5 from rfl, toCryptoCPU_reg]; exact hwin_in88
      output := by rw [show (11 : Reg) = 11#5 from rfl, toCryptoCPU_reg]; exact hwin_out32
      stack := hwin_stk480
      imageWindow := hshaImg_win
      fetchExecutable := by
        unfold Arm64.Memory.canExec
        rw [Crypto.ARM64.Imported.allPerm_true_iff]
        intro j hj
        have hfit : Crypto.RISCV64.codeEnd + 2 ≤ Crypto.RISCV64.image.size := by rw [sha_code_end, sha_image_size]; decide
        rw [hsha_perm_rx j (by omega)]; rfl }
  have hbound61 : (byteListBytes ss.mem (ss.reg 10#5).toNat).size < 2 ^ 61 := by
    change msg.bytes.size < 2 ^ 61; rw [hmsg_len]; omega
  obtain ⟨final, out, outCrypto, hcall⟩ := sha256_call hb hag
    (fun p hp => by rw [← shaPerm_isSome_iff e1Base p]; exact hp) hse.a1 hbound61 entry place
  obtain ⟨out1, path1, perms1, res1, frame1⟩ := Crypto.RISCV64.SailPort.sha_call_path entry
  have hstart1 : (cs.pc - shaBase).toNat ∈ Crypto.RISCV64.SailPort.shaStarts := by
    simpa [entry.pc] using Crypto.RISCV64.SailPort.sha_entry_boundary
  obtain ⟨final1, hrun1, hag1_c, hsys1⟩ := Crypto.RISCV64.SailPort.run_image path1 perms1
    (Crypto.RISCV64.call_has_return _) place.imageWindow entry.imageAligned place.fetchExecutable
    (place.access_trace entry) hstart1 Crypto.RISCV64.SailPort.sha_certificate
    (scalarBoard_to_crypto hb) (stateAgrees_to_crypto hag (fun p hp => by rw [← shaPerm_isSome_iff e1Base p]; exact hp))
  rw [Crypto.RISCV64.call_instruction_count] at hrun1
  have hrun1_lift := runToReturn_lift (Crypto.RISCV64.callSteps msg.bytes.size) ms final1 hrun1
  have hfinal_eq : final1 = final :=
    sailRunToReturn_det _ _ ms final1 final hrun1_lift hcall.sailRun
  subst hfinal_eq
  have hb_final : ScalarBoard final1 :=
    crypto_to_scalarBoard ((scalarBoard_to_crypto hb).of_system hsys1)
  have hout1_eq : out1 = Crypto.RISCV64.run (Crypto.RISCV64.callCode (Lantern.RISCV64.lantern_e1_hash2.shaCallCount ss)) cs := by
    have hr1 := path1.result
    simpa [hcount_eq, hmsg_len] using hr1
  have hperm_out1 : ∀ p, ramWindowPred p 1 = true → (out1.mem.perm p).isSome = true := by
    intro p hp
    rw [hout1_eq, run_perm]
    unfold cs toCryptoCPU Arm64.Memory.perm Arm64.Memory.ofFn Lantern.RISCV64.lantern_e1_hash2.shaPerm
    have hw : RAMWindow p 1 := decide_eq_true_eq.mp hp
    by_cases hin : e1Base.toNat ≤ p.toNat ∧ p.toNat < e1Base.toNat + Lantern.RISCV64.lantern_e1_hash2.textSize <;>
      simp [hw, hin, perm_rwx_rx, perm_rwx_rw]
  have hag_final : StateAgrees ramWindowPred final1 (Lantern.RISCV64.lantern_e1_hash2.shaAfterCPU e1Base ss) := by
    change StateAgrees ramWindowPred final1 (ofCryptoCPU (Crypto.RISCV64.run (Crypto.RISCV64.callCode (Lantern.RISCV64.lantern_e1_hash2.shaCallCount ss)) cs))
    rw [← hout1_eq]
    exact stateAgrees_of_crypto hag1_c hperm_out1
  have hreg_same (r : Reg) : (Lantern.RISCV64.lantern_e1_hash2.shaAfterCPU e1Base ss).reg r = out.reg r := by
    change (ofCryptoCPU (Crypto.RISCV64.run (Crypto.RISCV64.callCode (Lantern.RISCV64.lantern_e1_hash2.shaCallCount ss)) cs)).reg r = out.reg r
    rw [← hout1_eq]
    have heq_gpr : Crypto.RISCV64.SailPort.readGpr final1 r = Lantern.Proofs.RISCV64.Helpers.readGpr final1 r := by
      have : ∀ q : Reg, Crypto.RISCV64.SailPort.readGpr final1 q = Lantern.Proofs.RISCV64.Helpers.readGpr final1 q := by
        intro q
        refine forall_reg (P := fun q => Crypto.RISCV64.SailPort.readGpr final1 q = Lantern.Proofs.RISCV64.Helpers.readGpr final1 q) ?_ q
        intro n hn; match n with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31 => rfl | n+32 => omega
      exact this r
    have hsome : some ((ofCryptoCPU out1).reg r) = some (out.reg r) := by
      rw [ofCryptoCPU_reg, ← hag1_c.regs.gprs r, heq_gpr, hcall.regsAgree.gprs r]
    exact Option.some.inj hsome
  have hpc_same : (Lantern.RISCV64.lantern_e1_hash2.shaAfterCPU e1Base ss).pc = out.pc := by
    change (ofCryptoCPU (Crypto.RISCV64.run (Crypto.RISCV64.callCode (Lantern.RISCV64.lantern_e1_hash2.shaCallCount ss)) cs)).pc = out.pc
    rw [← hout1_eq]
    have hsome : some ((ofCryptoCPU out1).pc) = some out.pc := by
      rw [ofCryptoCPU_pc, ← hag1_c.regs.pc, hcall.regsAgree.pc]
    exact Option.some.inj hsome
  have hdigest_out : HoldsBytes (Lantern.RISCV64.lantern_e1_hash2.shaAfterCPU e1Base ss).mem outPtr
      (Lantern.Reference.DepositTreeRoot.hashPairBytes (bytesAt s0.mem leftPtr 32) (bytesAt s0.mem rightPtr 32)) := by
    change HoldsBytes (ofCryptoCPU (Crypto.RISCV64.run (Crypto.RISCV64.callCode (Lantern.RISCV64.lantern_e1_hash2.shaCallCount ss)) cs)).mem
      outPtr (Lantern.Reference.DepositTreeRoot.hashPairBytes (bytesAt s0.mem leftPtr 32) (bytesAt s0.mem rightPtr 32))
    rw [← hout1_eq]
    have hvec : Vector.ofFn (fun i : Fin 32 =>
        (byteAt (ofCryptoCPU out1).mem (outPtr + i.val)).toBitVec) =
        (Crypto.Reference.sha256 msg).2.map UInt8.toBitVec := by
      have hd := res1.digest
      rw [show (11 : Reg) = 11#5 from rfl, toCryptoCPU_reg, hse.a1] at hd
      rw [← hd]
      apply Vector.ext
      intro i hi
      simp only [Crypto.ARM64.Imported.memoryBytes32, Vector.getElem_ofFn,
        ofCryptoCPU_mem, byteAt, addr, BitVec.ofNat_add]
    have hb_dig := holdsBytes_of_digestBytes32 (ofCryptoCPU out1).mem outPtr (Crypto.Reference.sha256 msg).2 hvec
    have hbound_msg : msg.bytes.size < 2 ^ 61 := by rw [hmsg_len]; omega
    rw [crypto_sha256_digest_eq msg hbound_msg, hmsg_eq_concat] at hb_dig
    exact hb_dig
  have hframe_out (p : Addr) (hd : ¬Within outPtr 32 p) (hs : ¬Within (sp0 - 592#64).toNat 592 p) :
      (Lantern.RISCV64.lantern_e1_hash2.shaAfterCPU e1Base ss).mem p = s0.mem p := by
    change (ofCryptoCPU (Crypto.RISCV64.run (Crypto.RISCV64.callCode (Lantern.RISCV64.lantern_e1_hash2.shaCallCount ss)) cs)).mem p = s0.mem p
    rw [← hout1_eq]
    have hns_c : ¬(Crypto.RISCV64.callerStack cs).Contains p := by
      intro hp; apply hs; exact hstk_w p (by have h := hstk_bounds p hp; omega)
    have hnd_c : ¬(Crypto.RISCV64.callerOutput cs).Contains p := by
      intro hp; apply hd; unfold Within; exact hout_bounds p hp
    have hcell : out1.mem.cells p = cs.mem.cells p := frame1 p hns_c hnd_c
    have hr8 : out1.mem.read8 p = cs.mem.read8 p := by
      unfold Arm64.Memory.read8; rw [hcell]
    change out1.mem.read8 p = s0.mem p
    rw [hr8]
    exact hse.outside p hs
  have hslot_ra_out : read64Mem (Lantern.RISCV64.lantern_e1_hash2.shaAfterCPU e1Base ss).mem (sp0 - 112#64 + 96#64) = ra0 := by
    have hbyte (j : Nat) (hj : j < 8) :
        (Lantern.RISCV64.lantern_e1_hash2.shaAfterCPU e1Base ss).mem (sp0 - 112#64 + 96#64 + BitVec.ofNat 64 j) =
        ss.mem (sp0 - 112#64 + 96#64 + BitVec.ofNat 64 j) := by
      let q := sp0 - 112#64 + 96#64 + BitVec.ofNat 64 j
      have hq_to : q.toNat = sp0.toNat - 112 + (96 + j) := by
        dsimp only [q]; rw [BitVec.add_assoc, bv_ofNat_add,
          show (112#64 : Addr) = BitVec.ofNat 64 112 from rfl,
          stack_sub_add_toNat sp0 112 (96 + j) (by omega) (by omega)]
      have hns_c : ¬(Crypto.RISCV64.callerStack cs).Contains q := by
        intro hp; have h := hstk_bounds q hp; omega
      have hnd_c : ¬(Crypto.RISCV64.callerOutput cs).Contains q := by
        intro hp
        apply (hstkApart q (hstk_w q (by omega))).2 (hout_bounds q hp)
      change (ofCryptoCPU (Crypto.RISCV64.run (Crypto.RISCV64.callCode (Lantern.RISCV64.lantern_e1_hash2.shaCallCount ss)) cs)).mem q = ss.mem q
      rw [← hout1_eq]
      change out1.mem.read8 q = ss.mem q
      unfold Arm64.Memory.read8; rw [frame1 q hns_c hnd_c]; rfl
    have b0 := hbyte 0 (by omega); have b1 := hbyte 1 (by omega)
    have b2 := hbyte 2 (by omega); have b3 := hbyte 3 (by omega)
    have b4 := hbyte 4 (by omega); have b5 := hbyte 5 (by omega)
    have b6 := hbyte 6 (by omega); have b7 := hbyte 7 (by omega)
    simp only [BitVec.add_zero] at b0
    rw [← hse.slotRa]
    simp only [read64Mem]
    rw [b7, b6, b5, b4, b3, b2, b1, b0]
  have hloaded_out : CodeLoaded base shaOffset (Lantern.RISCV64.lantern_e1_hash2.shaAfterCPU e1Base ss).mem := by
    apply CodeLoaded.congr hse.loaded _ hplaced.link
    intro j hj
    let q := base + BitVec.ofNat 64 j
    have hq_to : q.toNat = base.toNat + j := by
      dsimp only [q]
      have h1 : base.toNat + j < 2 ^ 64 := by omega
      have h2 : j < 2 ^ 64 := by omega
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h1]
    have hq_ns : ¬Within (sp0 - 592#64).toNat 592 q := by
      intro hst; apply (hstkApart q hst).1; unfold Within; rw [hq_to]; omega
    have hq_nw : ¬Within outPtr 32 q := by
      intro hw; apply houtApart q hw; unfold Within; rw [hq_to]; omega
    exact (hframe_out q hq_nw hq_ns).trans (hse.outside q hq_ns).symm
  have hpres_out : ∀ r ∈ lp64dPreservedRegs,
      (Lantern.RISCV64.lantern_e1_hash2.shaAfterCPU e1Base ss).reg (BitVec.ofNat 5 r) =
      if r = 2 then sp0 - 112#64 else s0.reg (BitVec.ofNat 5 r) := by
    intro r hr_mem
    rw [hreg_same, hcall.preserved r hr_mem]
    exact hse.pres r hr_mem
  have ha0_out : (Lantern.RISCV64.lantern_e1_hash2.shaAfterCPU e1Base ss).reg 10#5 = 0#64 := by
    rw [hreg_same, show (10#5 : Reg) = 10 from rfl, hcall.status]; rfl
  have hexit : E1ShaExit base sp0 ra0 shaOffset leftPtr rightPtr outPtr s0 (Lantern.RISCV64.lantern_e1_hash2.shaAfterCPU e1Base ss) :=
    { pc := by rw [hpc_same, hcall.pc, show (1 : Reg) = 1#5 from rfl, hse.ra]
      sp := hpres_out 2 (by decide)
      a0 := ha0_out
      pres := hpres_out
      loaded := hloaded_out
      slotRa := hslot_ra_out
      digest := hdigest_out
      outside := hframe_out }
  have hevs_prop : ∀ ev ∈ Lantern.RISCV64.lantern_e1_hash2.cryptoEvents e1Base ss 64,
      (sp0 - ev.sp).toNat ≤ 592 ∧ ev.target = none ∧
      ∀ acc ∈ ev.accesses, ∀ p ∈ acc.addresses,
        Within (sp0 - 592#64).toNat 592 p ∨ Within base.toNat (textSize shaOffset) p ∨
        (acc.write = true ∧ Within outPtr 32 p) := by
    intro ev hev
    unfold Lantern.RISCV64.lantern_e1_hash2.cryptoEvents at hev
    rw [List.mem_map] at hev
    obtain ⟨cacc, hcacc_mem, rfl⟩ := hev
    have hsp_ev : (sp0 - (ss.reg 2#5 - 480#64)).toNat = 592 := by
      rw [hse.sp]
      rw [show sp0 - 112#64 - 480#64 = sp0 - 592#64 from by
        rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
          show (-112#64 + -480#64 : BitVec 64) = -592#64 from rfl, ← BitVec.sub_eq_add_neg]]
      have hsub_nat := stack_sub_toNat sp0 592 (by omega)
      rw [BitVec.toNat_sub_of_le (by change (sp0 - 592#64).toNat ≤ sp0.toNat; omega), hsub_nat]
      omega
    cases cacc with
    | fetch pc _ =>
      refine ⟨by simpa [Lantern.RISCV64.lantern_e1_hash2.cryptoAccessToEvent] using le_of_eq hsp_ev, rfl,
        by simp [Lantern.RISCV64.lantern_e1_hash2.cryptoAccessToEvent]⟩
    | read ad w =>
      refine ⟨by simpa [Lantern.RISCV64.lantern_e1_hash2.cryptoAccessToEvent] using le_of_eq hsp_ev, rfl, ?_⟩
      intro acc hacc p hp
      simp only [Lantern.RISCV64.lantern_e1_hash2.cryptoAccessToEvent, List.mem_singleton] at hacc
      subst acc
      have hdata : Crypto.RISCV64.Access.read ad w ∈
          Crypto.RISCV64.dataTrace (Crypto.RISCV64.callCode (Lantern.RISCV64.lantern_e1_hash2.shaCallCount ss)) cs := by
        rw [Crypto.RISCV64.dataTrace_eq, List.mem_filter]
        exact ⟨by simpa [hcount_eq] using hcacc_mem, rfl⟩
      have hcd := Crypto.RISCV64.call_data_footprint shaBase cs _ entry.decoded_layout.1 (.read ad w)
        (by simpa [hcount_eq, hmsg_len] using hdata)
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      obtain ⟨off, hoff, rfl⟩ := hp
      rcases hcd with ⟨baseOff, fit, _, rfl⟩ | ⟨baseOff, fit, _, rfl⟩ | ⟨baseOff, fit, _, rfl⟩ | ⟨baseOff, fit, _, rfl⟩
      · left; unfold Within
        rw [hcs_sp_sub, BitVec.add_assoc, bv_ofNat_add,
            show (592#64 : Addr) = BitVec.ofNat 64 592 from rfl,
            stack_sub_toNat sp0 592 (by omega),
            stack_sub_add_toNat sp0 592 (baseOff + off) (by omega) (by omega)]
        omega
      · left; unfold Within
        rw [show (10 : Reg) = 10#5 from rfl, toCryptoCPU_reg, hse.a0, BitVec.add_assoc, bv_ofNat_add,
            BitVec.add_assoc, bv_ofNat_add,
            show (592#64 : Addr) = BitVec.ofNat 64 592 from rfl,
            show (112#64 : Addr) = BitVec.ofNat 64 112 from rfl,
            stack_sub_toNat sp0 592 (by omega),
            stack_sub_add_toNat sp0 112 (8 + (baseOff + off)) (by omega) (by omega)]
        omega
      · left; unfold Within
        have hpay : Crypto.RISCV64.inputPayload cs = sp0 - 112#64 + 32#64 := by
          unfold Crypto.RISCV64.inputPayload
          have h16 : sp0 - 112#64 + 8#64 + 8#64 = sp0 - 112#64 + 16#64 := by rw [BitVec.add_assoc]; rfl
          rw [show (10 : Reg) = 10#5 from rfl, toCryptoCPU_reg, hse.a0, show (8 : Addr) = 8#64 from rfl,
              h16, hcs_read64, hse.slotOff, BitVec.add_assoc]
          rfl
        rw [hpay, BitVec.add_assoc, bv_ofNat_add, BitVec.add_assoc, bv_ofNat_add,
            show (592#64 : Addr) = BitVec.ofNat 64 592 from rfl,
            show (112#64 : Addr) = BitVec.ofNat 64 112 from rfl,
            stack_sub_toNat sp0 592 (by omega),
            stack_sub_add_toNat sp0 112 (32 + (baseOff + off)) (by omega) (by omega)]
        omega
      · right; left; unfold Within
        have hsha : shaBase + BitVec.ofNat 64 baseOff + BitVec.ofNat 64 off =
            base + BitVec.ofNat 64 (shaOffset + (baseOff + off)) := by
          dsimp only [shaBase, shaEntry]; rw [BitVec.add_assoc, BitVec.add_assoc, bv_ofNat_add, bv_ofNat_add]
        rw [sha_image_size] at fit; unfold shaImageSize at fit
        have h64 : base.toNat + (shaOffset + (baseOff + off)) < 2 ^ 64 := by omega
        have h64b : shaOffset + (baseOff + off) < 2 ^ 64 := by omega
        rw [hsha, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64b, Nat.mod_eq_of_lt h64]
        omega
    | write ad w =>
      refine ⟨by simpa [Lantern.RISCV64.lantern_e1_hash2.cryptoAccessToEvent] using le_of_eq hsp_ev, rfl, ?_⟩
      intro acc hacc p hp
      simp only [Lantern.RISCV64.lantern_e1_hash2.cryptoAccessToEvent, List.mem_singleton] at hacc
      subst acc
      have hdata : Crypto.RISCV64.Access.write ad w ∈
          Crypto.RISCV64.dataTrace (Crypto.RISCV64.callCode (Lantern.RISCV64.lantern_e1_hash2.shaCallCount ss)) cs := by
        rw [Crypto.RISCV64.dataTrace_eq, List.mem_filter]
        exact ⟨by simpa [hcount_eq] using hcacc_mem, rfl⟩
      have hcd := Crypto.RISCV64.call_data_footprint shaBase cs _ entry.decoded_layout.1 (.write ad w)
        (by simpa [hcount_eq, hmsg_len] using hdata)
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      obtain ⟨off, hoff, rfl⟩ := hp
      rcases hcd with ⟨baseOff, fit, _, rfl⟩ | ⟨baseOff, fit, _, rfl⟩
      · left; unfold Within
        rw [hcs_sp_sub, BitVec.add_assoc, bv_ofNat_add,
            show (592#64 : Addr) = BitVec.ofNat 64 592 from rfl,
            stack_sub_toNat sp0 592 (by omega),
            stack_sub_add_toNat sp0 592 (baseOff + off) (by omega) (by omega)]
        omega
      · right; right; refine ⟨rfl, ?_⟩
        unfold Within
        have hfits : Fits outPtr 32 := hout_fit
        have hadd_lt : outPtr + (baseOff + off) < 2 ^ 64 := by unfold Fits at hfits; omega
        have hbo_lt : baseOff + off < 2 ^ 64 := by omega
        have ha_lt : outPtr < 2 ^ 64 := by unfold Fits at hfits; omega
        rw [show (11 : Reg) = 11#5 from rfl, toCryptoCPU_reg, hse.a1, BitVec.add_assoc, bv_ofNat_add, addr,
            BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hbo_lt, Nat.mod_eq_of_lt hadd_lt]
        omega
  have hce_out : Crypto.RISCV64.CallEntry shaBase cs (bytesAt s0.mem leftPtr 32 ++ bytesAt s0.mem rightPtr 32) := by
    simpa only [hmsg_eq_concat] using entry.decoded_layout.1
  have hwalk_sha : ∀ mf sf evsTail,
      Lantern.RISCV64.lantern_e1_hash2.SailWalk e1Base shaBase final1 (Lantern.RISCV64.lantern_e1_hash2.shaAfterCPU e1Base ss) mf sf evsTail →
      Lantern.RISCV64.lantern_e1_hash2.SailWalk e1Base shaBase ms ss mf sf
        (Lantern.RISCV64.lantern_e1_hash2.cryptoEvents e1Base ss (Lantern.RISCV64.lantern_e1_hash2.shaCallCount ss) ++ evsTail) := by
    intro mf sf evsTail htail
    have hrun_sha : (sailRunToReturn (Crypto.RISCV64.callSteps (Lantern.RISCV64.lantern_e1_hash2.shaCallCount ss))).run ms = .ok true final1 := by
      rw [hcount_eq, ← hmsg_len]; exact hcall.sailRun
    exact Lantern.RISCV64.lantern_e1_hash2.SailWalk.callSha hse.pc hrun_sha hag_final htail
  exact ⟨final1, Lantern.RISCV64.lantern_e1_hash2.shaAfterCPU e1Base ss, hb_final, hag_final,
    hexit, hwalk_sha, hce_out, hcount_eq, hevs_prop⟩

set_option maxHeartbeats 2400000 in
private theorem e1_epilogue {base sp0 ra0 : Addr} {leftPtr rightPtr outPtr : Nat}
    {s0 : CPU} {m0 : SailMachine} {s : CPU}
    (hb : ScalarBoard m0) (hag : StateAgrees ramWindowPred m0 s)
    (hplaced : CodePlaced base shaOffset) (hbase8 : base.toNat % 8 = 0)
    (hra2 : ra0.toNat % 2 = 0)
    (hsp : s0.reg 2#5 = sp0)
    (hsp_al16 : sp0.toNat % 16 = 0)
    (hsp_ram : 0x80000000 + 592 ≤ sp0.toNat ∧ sp0.toNat ≤ 0x100000000)
    (hx : E1ShaExit base sp0 ra0 shaOffset leftPtr rightPtr outPtr s0 s) :
    ∃ mf sf, ScalarBoard mf ∧ StateAgrees ramWindowPred mf sf ∧
      sf.pc = ra0 ∧
      sf.reg 10#5 = 0#64 ∧
      (∀ r ∈ lp64dPreservedRegs, sf.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r)) ∧
      sf.mem = s.mem ∧
      Lantern.RISCV64.lantern_e1_hash2.SailWalk (cryptoPermStart base shaOffset) (shaEntry base shaOffset) m0 s mf sf
        (Lantern.RISCV64.lantern_e1_hash2.epilogueEvents (base + 208#64) sp0) := by
  have hts : textSize shaOffset = shaOffset + 1344 := rfl
  have hlink_min : 320 ≤ shaOffset := hplaced.link.1
  have hload := hx.loaded
  -- Step 0: i6a @ 208 + 0x6a (274): c.ldsp ra, 96(sp)
  have hwin96 : RAMWindow (s.reg 2#5 + ((0x0c#6 : BitVec 6) +++ 0#3).zeroExtend 64) 8 := by
    rw [hx.sp, show ((0x0c#6 : BitVec 6) +++ 0#3).zeroExtend 64 = BitVec.ofNat 64 96 from by decide]
    exact stk112_win hsp_ram.1 hsp_ram.2 96 8 (by omega)
  have hal96 : (s.reg 2#5 + ((0x0c#6 : BitVec 6) +++ 0#3).zeroExtend 64).toNat % 8 = 0 := by
    rw [hx.sp, show ((0x0c#6 : BitVec 6) +++ 0#3).zeroExtend 64 = BitVec.ofNat 64 96 from by decide]
    exact stk112_align hsp_al16 (by omega) 96 (by omega) (by decide)
  obtain ⟨m1, hs1, hb1, hag1⟩ := step_rvc_ldsp hb hag hplaced hbase8 hload 314 hx.pc
    (by decide) (by decide) 0x7086#16 ((img_e1_half 0x6a 314 rfl (by omega) (by decide)).trans e1_half_6a)
    (e1_rvc_true _ (by decide)) 0x0c#6 1#5 (e1_dec16_b m0 hb.bare).2.2.2.1 hwin96 hal96
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = cpuStep s Lantern.RISCV64.lantern_e1_hash2.i6a := ⟨_, rfl⟩
  rw [← hs1_eq] at hag1
  have hs1_pc : s1.pc = base + 316#64 := by rw [hs1_eq, cpuStep_c_ldsp, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hx.pc, BitVec.add_assoc]; rfl
  have hs1_ra : s1.reg 1#5 = ra0 := by
    rw [hs1_eq, cpuStep_c_ldsp, cpuPut_reg_eq _ (by decide), hx.sp,
        show ((0x0c#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 96#64 from by decide, hx.slotRa]
  have hs1_reg {r : Reg} (hr1 : r ≠ 1#5) : s1.reg r = s.reg r := by
    rw [hs1_eq, cpuStep_c_ldsp]; rw [cpuPut_reg_ne _ hr1]; rfl
  have hs1_mem : s1.mem = s.mem := by rw [hs1_eq, cpuStep_c_ldsp, cpuPut_mem]; rfl
  -- Step 1: i6c @ 208 + 0x6c (276): c.addi16sp +112
  obtain ⟨m2, hs2, hb2, hag2⟩ := step_rvc_addi16sp hb1 hag1 hplaced hbase8 (hs1_mem ▸ hload) 316 hs1_pc
    (by decide) (by decide) 0x6165#16 ((img_e1_half 0x6c 316 rfl (by omega) (by decide)).trans e1_half_6c)
    (e1_rvc_true _ (by decide)) 0x07#6 (e1_dec16_b m1 hb1.bare).2.2.2.2.1
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = cpuStep s1 Lantern.RISCV64.lantern_e1_hash2.i6c := ⟨_, rfl⟩
  rw [← hs2_eq] at hag2
  have hs2_pc : s2.pc = base + 318#64 := by rw [hs2_eq, cpuStep_c_addi16sp, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs1_pc, BitVec.add_assoc]; rfl
  have hs2_sp : s2.reg 2#5 = sp0 := by
    rw [hs2_eq, cpuStep_c_addi16sp]
    rw [cpuPut_reg_eq _ (by decide), hs1_reg (by decide), hx.sp]
    have h112 : ((0x07#6 : BitVec 6) +++ 0#4).signExtend 64 = 112#64 := by decide
    rw [h112, BitVec.sub_add_cancel]
  have hs2_reg {r : Reg} (hr2 : r ≠ 2#5) : s2.reg r = s1.reg r := by
    rw [hs2_eq, cpuStep_c_addi16sp]; rw [cpuPut_reg_ne _ hr2]; rfl
  have hs2_mem : s2.mem = s.mem := by rw [hs2_eq, cpuStep_c_addi16sp, cpuPut_mem]; exact hs1_mem
  -- Step 2: i6e @ 208 + 0x6e (278): c.jr ra
  have ht2_ra : (s2.reg 1#5).toNat % 2 = 0 := by rw [hs2_reg (by decide), hs1_ra]; exact hra2
  obtain ⟨m3, hs3, hb3, hag3⟩ := step_rvc_jr_ra hb2 hag2 hplaced hbase8 (hs2_mem ▸ hload) 318 hs2_pc
    (by decide) (by decide) 0x8082#16 ((img_e1_half 0x6e 318 rfl (by omega) (by decide)).trans e1_half_6e)
    (e1_rvc_true _ (by decide)) (e1_dec16_b m2 hb2.bare).2.2.2.2.2 ht2_ra
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = cpuStep s2 Lantern.RISCV64.lantern_e1_hash2.i6e := ⟨_, rfl⟩
  rw [← hs3_eq] at hag3
  have hs3_pc : s3.pc = ra0 := by rw [hs3_eq, cpuStep_c_jr]; dsimp only; rw [hs2_reg (by decide), hs1_ra]
  have hs3_reg (r : Reg) : s3.reg r = s2.reg r := by rw [hs3_eq, cpuStep_c_jr]; rfl
  have hs3_mem : s3.mem = s.mem := by rw [hs3_eq, cpuStep_c_jr]; exact hs2_mem
  have hev0 : Lantern.RISCV64.lantern_e1_hash2.mkEvent s Lantern.RISCV64.lantern_e1_hash2.i6a =
      { pc := base + 208#64 + 106#64, sp := sp0 - 112#64, accesses := [⟨false, sp0 - 112#64 + 96#64, 8⟩], target := none } := by
    simp (discharger := decide) [Lantern.RISCV64.lantern_e1_hash2.mkEvent, Lantern.RISCV64.lantern_e1_hash2.instrAccesses,
      Lantern.RISCV64.lantern_e1_hash2.instrTarget, hx.pc, hx.sp,
      show base + 208#64 + 106#64 = base + 314#64 from by rw [BitVec.add_assoc]; rfl]
  have hev1 : Lantern.RISCV64.lantern_e1_hash2.mkEvent s1 Lantern.RISCV64.lantern_e1_hash2.i6c =
      { pc := base + 208#64 + 108#64, sp := sp0 - 112#64, accesses := [], target := none } := by
    simp (discharger := decide) [Lantern.RISCV64.lantern_e1_hash2.mkEvent, Lantern.RISCV64.lantern_e1_hash2.instrAccesses,
      Lantern.RISCV64.lantern_e1_hash2.instrTarget, hs1_pc, hs1_reg, hx.sp,
      show base + 208#64 + 108#64 = base + 316#64 from by rw [BitVec.add_assoc]; rfl]
  have hev2 : Lantern.RISCV64.lantern_e1_hash2.mkEvent s2 Lantern.RISCV64.lantern_e1_hash2.i6e =
      { pc := base + 208#64 + 110#64, sp := sp0, accesses := [], target := none } := by
    simp (discharger := decide) [Lantern.RISCV64.lantern_e1_hash2.mkEvent, Lantern.RISCV64.lantern_e1_hash2.instrAccesses,
      Lantern.RISCV64.lantern_e1_hash2.instrTarget, hs2_pc, hs2_sp,
      show base + 208#64 + 110#64 = base + 318#64 from by rw [BitVec.add_assoc]; rfl]
  have hlast : Lantern.RISCV64.lantern_e1_hash2.SailWalk (cryptoPermStart base shaOffset) (shaEntry base shaOffset) m2 s2 m3 s3
      [Lantern.RISCV64.lantern_e1_hash2.mkEvent s2 Lantern.RISCV64.lantern_e1_hash2.i6e] := by
    have hne : s2.pc ≠ shaEntry base shaOffset := by rw [hs2_pc]; exact ne_shaBase_lt hplaced (off := 110) (by decide)
    have hs3_eq' : s3 = Lantern.RISCV64.lantern_e1_hash2.cpuStep s2 Lantern.RISCV64.lantern_e1_hash2.i6e := hs3_eq
    exact hs3_eq' ▸ Lantern.RISCV64.lantern_e1_hash2.SailWalk.last hne hs3 rfl (hs3_eq' ▸ hag3)
  have hwalk_epi : Lantern.RISCV64.lantern_e1_hash2.SailWalk (cryptoPermStart base shaOffset) (shaEntry base shaOffset) m0 s m3 s3
      (Lantern.RISCV64.lantern_e1_hash2.epilogueEvents (base + 208#64) sp0) := by
    simp only [Lantern.RISCV64.lantern_e1_hash2.epilogueEvents]
    rw [← hev0, ← hev1, ← hev2]
    refine e1_step_walk_cons' hplaced (off := 106) (by decide) hx.pc _ hs1 rfl hs1_eq hag1 rfl ?_
    exact e1_step_walk_cons' hplaced (off := 108) (by decide) hs1_pc _ hs2 rfl hs2_eq hag2 rfl hlast
  refine ⟨m3, s3, hb3, hag3, hs3_pc, ?_, ?_, hs3_mem, hwalk_epi⟩
  · rw [hs3_reg, hs2_reg (by decide), hs1_reg (by decide), hx.a0]
  · intro r hr_mem
    rw [hs3_reg]
    by_cases h2 : r = 2
    · subst h2; simpa [hsp] using hs2_sp
    · have hr2 : BitVec.ofNat 5 r ≠ 2#5 := by
        simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr_mem
        rcases hr_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl h2 | decide
      have hr1 : BitVec.ofNat 5 r ≠ 1#5 := by
        simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr_mem
        rcases hr_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs2_reg hr2, hs1_reg hr1]
      simpa [h2] using hx.pres r hr_mem

structure E1CallPost (base sp0 ra0 : Addr) (shaOffset : Nat) (leftPtr rightPtr outPtr : Nat)
    (mPre : SailMachine) (s0 : CPU) (mPost : SailMachine) (sPost ss : CPU) (evs : List Event) : Prop where
  entry : Lantern.Reference.E1Hash2.entry s0.mem ⟨leftPtr, rightPtr, outPtr⟩
  walk : Lantern.RISCV64.lantern_e1_hash2.SailWalk (cryptoPermStart base shaOffset) (shaEntry base shaOffset) mPre s0 mPost sPost evs
  board : ScalarBoard mPost
  agree : StateAgrees ramWindowPred mPost sPost
  pc : sPost.pc = ra0
  a0 : sPost.reg 10#5 = 0#64
  pres : ∀ r ∈ lp64dPreservedRegs, sPost.reg (BitVec.ofNat 5 r) = s0.reg (BitVec.ofNat 5 r)
  loaded : CodeLoaded base shaOffset sPost.mem
  digest : HoldsBytes sPost.mem outPtr
    (Lantern.Reference.DepositTreeRoot.hashPairBytes (bytesAt s0.mem leftPtr 32) (bytesAt s0.mem rightPtr 32))
  outside : ∀ p, ¬Within outPtr 32 p → ¬Within (sp0 - 592#64).toNat 592 p → sPost.mem p = s0.mem p
  evs_eq : evs = preShaEvents (base + 208#64) (shaEntry base shaOffset) sp0 leftPtr rightPtr ++
    Lantern.RISCV64.lantern_e1_hash2.cryptoEvents (cryptoPermStart base shaOffset) ss 64 ++
    Lantern.RISCV64.lantern_e1_hash2.epilogueEvents (base + 208#64) sp0
  evs_len : evs.length ≤ 34 + 2 * (Crypto.RISCV64.callCode 64).length
  evs_sp_bound : ∀ ev ∈ evs, (sp0 - ev.sp).toNat ≤ 592
  evs_targets : ∀ ev ∈ evs, ev.target = none ∨ ev.target = some (shaEntry base shaOffset)
  evs_accesses : ∀ ev ∈ evs, ∀ acc ∈ ev.accesses, ∀ p ∈ acc.addresses,
    Within (sp0 - 592#64).toNat 592 p ∨ Within base.toNat (textSize shaOffset) p ∨
    (acc.write = false ∧ (Within leftPtr 32 p ∨ Within rightPtr 32 p)) ∨
    (acc.write = true ∧ Within outPtr 32 p)
  call_entry : Crypto.RISCV64.CallEntry (shaEntry base shaOffset)
    (toCryptoCPU ss (Lantern.RISCV64.lantern_e1_hash2.shaPerm (cryptoPermStart base shaOffset)))
    (bytesAt s0.mem leftPtr 32 ++ bytesAt s0.mem rightPtr 32)
  ss_pc : ss.pc = shaEntry base shaOffset
  ss_ra : ss.reg 1#5 = base + 314#64
  ss_sp : ss.reg 2#5 = sp0 - 112#64
  ss_a0 : ss.reg 10#5 = sp0 - 112#64 + 8#64
  ss_a1 : ss.reg 11#5 = addr outPtr
  ss_slotOff : read64Mem ss.mem (ss.reg 10#5 + 8#64) = 24#64

private theorem accessTrace_length_le' (code : List Crypto.RISCV64.Instruction) (s : Crypto.RISCV64.CPU) :
    (Crypto.RISCV64.accessTrace code s).length ≤ 2 * code.length := by
  induction code generalizing s with
  | nil => simp [Crypto.RISCV64.accessTrace]
  | cons i tl ih =>
    have hobs : (i.observations s).length ≤ 2 := by
      unfold Crypto.RISCV64.Instruction.observations
      cases i.op <;> simp [Crypto.RISCV64.Op.accesses]
    simp only [Crypto.RISCV64.accessTrace, List.length_append, List.length_cons]
    have iht := ih (i.step s)
    omega

private theorem within_stk_sub {sp0 : Addr} (hlo : 592 ≤ sp0.toNat) (off len : Nat)
    (hoff : off + len ≤ 112) (p : Addr) (hp : p ∈ DataAccess.addresses ⟨w, sp0 - 112#64 + BitVec.ofNat 64 off, len⟩) :
    Within (sp0 - 592#64).toNat 592 p := by
  simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
  obtain ⟨j, hj, rfl⟩ := hp
  unfold Within
  rw [BitVec.add_assoc, bv_ofNat_add,
      show (592#64 : Addr) = BitVec.ofNat 64 592 from rfl,
      show (112#64 : Addr) = BitVec.ofNat 64 112 from rfl,
      stack_sub_toNat sp0 592 hlo,
      stack_sub_add_toNat sp0 112 (off + j) (by omega) (by omega)]
  omega

private theorem within_buf_range {ptr : Nat} (hfit : Fits ptr 32) (off : Nat) (hoff : off + 8 ≤ 32)
    (p : Addr) (hp : p ∈ DataAccess.addresses ⟨false, BitVec.ofNat 64 ptr + BitVec.ofNat 64 off, 8⟩) :
    Within ptr 32 p := by
  simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
  obtain ⟨j, hj, rfl⟩ := hp
  have hlt1 : ptr < 2 ^ 64 := by unfold Fits at hfit; omega
  have hlt2 : off + j < 2 ^ 64 := by omega
  have hlt3 : ptr + (off + j) < 2 ^ 64 := by unfold Fits at hfit; omega
  unfold Within
  rw [BitVec.add_assoc, bv_ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt3]
  omega

private theorem phaseAEvents_acc {base sp0 : Addr} (hlo : 592 ≤ sp0.toNat)
    {ev : Event} (hev : ev ∈ Lantern.RISCV64.lantern_e1_hash2.phaseAEvents (base + 208#64) sp0)
    {acc : DataAccess} (hacc : acc ∈ ev.accesses) {p : Addr} (hp : p ∈ acc.addresses) :
    Within (sp0 - 592#64).toNat 592 p := by
  simp only [Lantern.RISCV64.lantern_e1_hash2.phaseAEvents, List.mem_cons, List.not_mem_nil, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [List.mem_singleton, List.not_mem_nil] at hacc
  · subst acc; exact within_stk_sub hlo 96 8 (by omega) p hp
  · subst acc; exact within_stk_sub hlo 0 8 (by omega) p hp
  · subst acc; exact within_stk_sub hlo 8 8 (by omega) p hp
  · subst acc; exact within_stk_sub hlo 16 8 (by omega) p hp
  · subst acc; exact within_stk_sub hlo 24 8 (by omega) p hp

private theorem phaseBEvents_acc {base sp0 : Addr} {leftPtr : Nat}
    (hlo : 592 ≤ sp0.toNat) (hfit : Fits leftPtr 32)
    {ev : Event} (hev : ev ∈ Lantern.RISCV64.lantern_e1_hash2.phaseBEvents (base + 208#64) sp0 leftPtr)
    {acc : DataAccess} (hacc : acc ∈ ev.accesses) {p : Addr} (hp : p ∈ acc.addresses) :
    Within (sp0 - 592#64).toNat 592 p ∨ (acc.write = false ∧ Within leftPtr 32 p) := by
  simp only [Lantern.RISCV64.lantern_e1_hash2.phaseBEvents, List.mem_cons, List.not_mem_nil, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [List.mem_singleton, List.not_mem_nil] at hacc
  · subst acc; exact Or.inr ⟨rfl, within_buf_range hfit 0 (by omega) p hp⟩
  · subst acc; exact Or.inr ⟨rfl, within_buf_range hfit 8 (by omega) p hp⟩
  · subst acc; rw [BitVec.add_zero] at hp; exact Or.inl (within_stk_sub hlo 32 8 (by omega) p hp)
  · subst acc; rw [BitVec.add_assoc] at hp; exact Or.inl (within_stk_sub hlo 40 8 (by omega) p hp)
  · subst acc; exact Or.inr ⟨rfl, within_buf_range hfit 16 (by omega) p hp⟩
  · subst acc; exact Or.inr ⟨rfl, within_buf_range hfit 24 (by omega) p hp⟩
  · subst acc; rw [BitVec.add_assoc] at hp; exact Or.inl (within_stk_sub hlo 48 8 (by omega) p hp)
  · subst acc; rw [BitVec.add_assoc] at hp; exact Or.inl (within_stk_sub hlo 56 8 (by omega) p hp)

private theorem phaseCEvents_acc {base sp0 : Addr} {rightPtr : Nat}
    (hlo : 592 ≤ sp0.toNat) (hfit : Fits rightPtr 32)
    {ev : Event} (hev : ev ∈ phaseCEvents (base + 208#64) (shaEntry base shaOffset) sp0 rightPtr)
    {acc : DataAccess} (hacc : acc ∈ ev.accesses) {p : Addr} (hp : p ∈ acc.addresses) :
    Within (sp0 - 592#64).toNat 592 p ∨ (acc.write = false ∧ Within rightPtr 32 p) := by
  simp only [phaseCEvents, List.mem_cons, List.not_mem_nil, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [List.mem_singleton, List.not_mem_nil] at hacc
  · subst acc; exact Or.inr ⟨rfl, within_buf_range hfit 0 (by omega) p hp⟩
  · subst acc; exact Or.inr ⟨rfl, within_buf_range hfit 8 (by omega) p hp⟩
  · subst acc; rw [BitVec.add_zero] at hp; exact Or.inl (within_stk_sub hlo 64 8 (by omega) p hp)
  · subst acc; rw [BitVec.add_assoc] at hp; exact Or.inl (within_stk_sub hlo 72 8 (by omega) p hp)
  · subst acc; exact Or.inr ⟨rfl, within_buf_range hfit 16 (by omega) p hp⟩
  · subst acc; exact Or.inr ⟨rfl, within_buf_range hfit 24 (by omega) p hp⟩
  · subst acc; rw [BitVec.add_assoc] at hp; exact Or.inl (within_stk_sub hlo 80 8 (by omega) p hp)
  · subst acc; rw [BitVec.add_assoc] at hp; exact Or.inl (within_stk_sub hlo 88 8 (by omega) p hp)
  · subst acc; exact Or.inl (within_stk_sub hlo 0 8 (by omega) p hp)

private theorem epilogueEvents_acc {base sp0 : Addr} (hlo : 592 ≤ sp0.toNat)
    {ev : Event} (hev : ev ∈ Lantern.RISCV64.lantern_e1_hash2.epilogueEvents (base + 208#64) sp0)
    {acc : DataAccess} (hacc : acc ∈ ev.accesses) {p : Addr} (hp : p ∈ acc.addresses) :
    Within (sp0 - 592#64).toNat 592 p := by
  simp only [Lantern.RISCV64.lantern_e1_hash2.epilogueEvents, List.mem_cons, List.not_mem_nil, or_false] at hev
  rcases hev with rfl | rfl | rfl
  all_goals simp only [List.mem_singleton, List.not_mem_nil] at hacc
  subst acc; exact within_stk_sub hlo 96 8 (by omega) p hp

theorem eval_e1_call {base sp0 ra0 : Addr} {leftPtr rightPtr outPtr : Nat}
    {mPre : SailMachine} {s0 : CPU}
    (hb0 : ScalarBoard mPre) (hag0 : StateAgrees ramWindowPred mPre s0)
    (hplaced : CodePlaced base shaOffset) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base shaOffset s0.mem)
    (hpc : s0.pc = base + 208#64)
    (hra : s0.reg 1#5 = ra0) (hra2 : ra0.toNat % 2 = 0)
    (hsp : s0.reg 2#5 = sp0) (hsp_al16 : sp0.toNat % 16 = 0)
    (hsp_ram : 0x80000000 + 592 ≤ sp0.toNat ∧ sp0.toNat ≤ 0x100000000)
    (ha0 : s0.reg 10#5 = addr leftPtr) (hleft8 : leftPtr % 8 = 0) (hleft_fit : Fits leftPtr 32) (hleft_ram : RAMWindow (addr leftPtr) 32)
    (ha1 : s0.reg 11#5 = addr rightPtr) (hright8 : rightPtr % 8 = 0) (hright_fit : Fits rightPtr 32) (hright_ram : RAMWindow (addr rightPtr) 32)
    (ha2 : s0.reg 12#5 = addr outPtr) (hout8 : outPtr % 8 = 0) (hout_fit : Fits outPtr 32) (hout_ram : RAMWindow (addr outPtr) 32)
    (hentry : Lantern.Reference.E1Hash2.entry s0.mem ⟨leftPtr, rightPtr, outPtr⟩)
    (hstkApart : ∀ p, Within (sp0 - 592#64).toNat 592 p →
      ¬Within base.toNat (textSize shaOffset) p ∧ ¬Within leftPtr 32 p ∧ ¬Within rightPtr 32 p ∧ ¬Within outPtr 32 p)
    (houtApart : ∀ p, Within outPtr 32 p → ¬Within base.toNat (textSize shaOffset) p) :
    ∃ mPost sPost ss evs, E1CallPost base sp0 ra0 shaOffset leftPtr rightPtr outPtr mPre s0 mPost sPost ss evs := by
  have hstk_img : ∀ p, Within (sp0 - 592#64).toNat 592 p → ¬Within base.toNat (textSize shaOffset) p :=
    fun p hp => (hstkApart p hp).1
  have hleftApart : ∀ p, Within leftPtr 32 p → ¬Within (sp0 - 592#64).toNat 592 p :=
    fun p hp hst => (hstkApart p hst).2.1 hp
  have hrightApart : ∀ p, Within rightPtr 32 p → ¬Within (sp0 - 592#64).toNat 592 p :=
    fun p hp hst => (hstkApart p hst).2.2.1 hp
  have hstk_out : ∀ p, Within (sp0 - 592#64).toNat 592 p →
      ¬Within base.toNat (textSize shaOffset) p ∧ ¬Within outPtr 32 p :=
    fun p hp => ⟨(hstkApart p hp).1, (hstkApart p hp).2.2.2⟩
  obtain ⟨mA, sA, hbA, hagA, hpostA, hwalkA⟩ :=
    e1_phaseA hb0 hag0 hplaced hbase8 hload hpc hra hsp hsp_al16 hsp_ram ha0 ha1 ha2 hstk_img
  obtain ⟨mB, sB, hbB, hagB, hpostB, hwalkB⟩ :=
    e1_phaseB hbA hagA hplaced hbase8 hsp_al16 hsp_ram hleft8 hleft_fit hleft_ram hstk_img hleftApart hpostA
  obtain ⟨mC, sC, hbC, hagC, hpostC, hwalkC⟩ :=
    e1_phaseC hbB hagB hplaced hbase8 hsp_al16 hsp_ram hright8 hright_fit hright_ram hstk_img hrightApart hpostB
  obtain ⟨mS, sS, hbS, hagS, hpostS, hwalkS, hce, hcnt, hcrypt_props⟩ :=
    e1_sha hbC hagC hplaced hbase8 hsp_al16 hsp_ram hleft_fit hright_fit hout8 hout_fit hout_ram hstk_out houtApart hpostC
  obtain ⟨mf, sf, hbf, hagf, hf_pc, hf_a0, hf_pres, hf_mem, hwalkE⟩ :=
    e1_epilogue hbS hagS hplaced hbase8 hra2 hsp hsp_al16 hsp_ram hpostS
  let evs := preShaEvents (base + 208#64) (shaEntry base shaOffset) sp0 leftPtr rightPtr ++
    Lantern.RISCV64.lantern_e1_hash2.cryptoEvents (cryptoPermStart base shaOffset) sC 64 ++
    Lantern.RISCV64.lantern_e1_hash2.epilogueEvents (base + 208#64) sp0
  have hwalkFull : Lantern.RISCV64.lantern_e1_hash2.SailWalk (cryptoPermStart base shaOffset) (shaEntry base shaOffset) mPre s0 mf sf evs := by
    have hSE := hwalkS mf sf _ hwalkE
    rw [hcnt] at hSE
    have hCE := hwalkC mf sf _ hSE
    have hBE := hwalkB mf sf _ hCE
    have hAE := hwalkA mf sf _ hBE
    simpa [evs, preShaEvents, List.append_assoc] using hAE
  have hlen : evs.length ≤ 34 + 2 * (Crypto.RISCV64.callCode 64).length := by
    have hcl : (Lantern.RISCV64.lantern_e1_hash2.cryptoEvents (cryptoPermStart base shaOffset) sC 64).length ≤
        2 * (Crypto.RISCV64.callCode 64).length := by
      unfold Lantern.RISCV64.lantern_e1_hash2.cryptoEvents
      rw [List.length_map]
      exact accessTrace_length_le' _ _
    have hpa : (Lantern.RISCV64.lantern_e1_hash2.phaseAEvents (base + 208#64) sp0).length = 10 := rfl
    have hpb : (Lantern.RISCV64.lantern_e1_hash2.phaseBEvents (base + 208#64) sp0 leftPtr).length = 9 := rfl
    have hpc_len : (phaseCEvents (base + 208#64) (shaEntry base shaOffset) sp0 rightPtr).length = 12 := rfl
    have hepi : (Lantern.RISCV64.lantern_e1_hash2.epilogueEvents (base + 208#64) sp0).length = 3 := rfl
    simp only [evs, preShaEvents, List.length_append, hpa, hpb, hpc_len, hepi]
    omega
  have hsp112 : (sp0 - (sp0 - 112#64)).toNat = 112 := by
    rw [show (112#64 : Addr) = BitVec.ofNat 64 112 from rfl]
    have hle : sp0 - BitVec.ofNat 64 112 ≤ sp0 := by
      simp only [BitVec.le_def]; rw [stack_sub_toNat sp0 112 (by omega)]; omega
    rw [BitVec.toNat_sub_of_le hle, stack_sub_toNat sp0 112 (by omega)]
    omega
  have hsp0_sub : (sp0 - sp0).toNat = 0 := by simp
  have hsp_bd : ∀ ev ∈ evs, (sp0 - ev.sp).toNat ≤ 592 := by
    intro ev hev
    simp only [evs, preShaEvents, List.mem_append] at hev
    rcases hev with (((hevA | hevB) | hevC) | hevS) | hevE
    · simp only [Lantern.RISCV64.lantern_e1_hash2.phaseAEvents, List.mem_cons, List.not_mem_nil, or_false] at hevA
      rcases hevA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hsp112]
    · simp only [Lantern.RISCV64.lantern_e1_hash2.phaseBEvents, List.mem_cons, List.not_mem_nil, or_false] at hevB
      rcases hevB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hsp112]
    · simp only [phaseCEvents, List.mem_cons, List.not_mem_nil, or_false] at hevC
      rcases hevC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hsp112]
    · exact (hcrypt_props ev hevS).1
    · simp only [Lantern.RISCV64.lantern_e1_hash2.epilogueEvents, List.mem_cons, List.not_mem_nil, or_false] at hevE
      rcases hevE with rfl | rfl | rfl <;> simp [hsp112]
  have htargs : ∀ ev ∈ evs, ev.target = none ∨ ev.target = some (shaEntry base shaOffset) := by
    intro ev hev
    simp only [evs, preShaEvents, List.mem_append] at hev
    rcases hev with (((hevA | hevB) | hevC) | hevS) | hevE
    · simp only [Lantern.RISCV64.lantern_e1_hash2.phaseAEvents, List.mem_cons, List.not_mem_nil, or_false] at hevA
      rcases hevA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inl rfl
    · simp only [Lantern.RISCV64.lantern_e1_hash2.phaseBEvents, List.mem_cons, List.not_mem_nil, or_false] at hevB
      rcases hevB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inl rfl
    · simp only [phaseCEvents, List.mem_cons, List.not_mem_nil, or_false] at hevC
      rcases hevC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try exact Or.inl rfl
      exact Or.inr rfl
    · exact Or.inl (hcrypt_props ev hevS).2.1
    · simp only [Lantern.RISCV64.lantern_e1_hash2.epilogueEvents, List.mem_cons, List.not_mem_nil, or_false] at hevE
      rcases hevE with rfl | rfl | rfl <;> exact Or.inl rfl
  have hacc_bd : ∀ ev ∈ evs, ∀ acc ∈ ev.accesses, ∀ p ∈ acc.addresses,
      Within (sp0 - 592#64).toNat 592 p ∨ Within base.toNat (textSize shaOffset) p ∨
      (acc.write = false ∧ (Within leftPtr 32 p ∨ Within rightPtr 32 p)) ∨
      (acc.write = true ∧ Within outPtr 32 p) := by
    intro ev hev acc hacc p hp
    simp only [evs, preShaEvents, List.mem_append] at hev
    rcases hev with (((hevA | hevB) | hevC) | hevS) | hevE
    · exact Or.inl (phaseAEvents_acc (by omega) hevA hacc hp)
    · rcases phaseBEvents_acc (by omega) hleft_fit hevB hacc hp with h | ⟨hw, hl⟩
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl ⟨hw, Or.inl hl⟩))
    · rcases phaseCEvents_acc (by omega) hright_fit hevC hacc hp with h | ⟨hw, hr⟩
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl ⟨hw, Or.inr hr⟩))
    · rcases (hcrypt_props ev hevS).2.2 acc hacc p hp with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inl (epilogueEvents_acc (by omega) hevE hacc hp)
  refine ⟨mf, sf, sC, evs, ?_⟩
  exact
    { entry := hentry
      walk := hwalkFull
      board := hbf
      agree := hagf
      pc := hf_pc
      a0 := hf_a0
      pres := hf_pres
      loaded := hf_mem ▸ hpostS.loaded
      digest := hf_mem ▸ hpostS.digest
      outside := fun p ho hs => by rw [hf_mem]; exact hpostS.outside p ho hs
      evs_eq := rfl
      evs_len := hlen
      evs_sp_bound := hsp_bd
      evs_targets := htargs
      evs_accesses := hacc_bd
      call_entry := hce
      ss_pc := hpostC.pc
      ss_ra := hpostC.ra
      ss_sp := hpostC.sp
      ss_a0 := hpostC.a0
      ss_a1 := hpostC.a1
      ss_slotOff := by
        rw [hpostC.a0, BitVec.add_assoc, show (8#64 : Addr) + 8#64 = 16#64 from rfl]
        exact hpostC.slotOff }

theorem cryptoEvents_congr_of_call {base sp0 : Addr} {outPtr : Nat}
    {ss1 ss2 : CPU} {b1 b2 : ByteArray}
    (hb1 : b1.size = 64) (hb2 : b2.size = 64)
    (hce1 : Crypto.RISCV64.CallEntry (shaEntry base shaOffset)
      (toCryptoCPU ss1 (Lantern.RISCV64.lantern_e1_hash2.shaPerm (cryptoPermStart base shaOffset))) b1)
    (hce2 : Crypto.RISCV64.CallEntry (shaEntry base shaOffset)
      (toCryptoCPU ss2 (Lantern.RISCV64.lantern_e1_hash2.shaPerm (cryptoPermStart base shaOffset))) b2)
    (hpc1 : ss1.pc = shaEntry base shaOffset) (hpc2 : ss2.pc = shaEntry base shaOffset)
    (hra1 : ss1.reg 1#5 = base + 314#64) (hra2 : ss2.reg 1#5 = base + 314#64)
    (hsp1 : ss1.reg 2#5 = sp0 - 112#64) (hsp2 : ss2.reg 2#5 = sp0 - 112#64)
    (ha0_1 : ss1.reg 10#5 = sp0 - 112#64 + 8#64) (ha0_2 : ss2.reg 10#5 = sp0 - 112#64 + 8#64)
    (ha1_1 : ss1.reg 11#5 = addr outPtr) (ha1_2 : ss2.reg 11#5 = addr outPtr)
    (hoff1 : read64Mem ss1.mem (ss1.reg 10#5 + 8#64) = 24#64)
    (hoff2 : read64Mem ss2.mem (ss2.reg 10#5 + 8#64) = 24#64) :
    Lantern.RISCV64.lantern_e1_hash2.cryptoEvents (cryptoPermStart base shaOffset) ss1 64 =
      Lantern.RISCV64.lantern_e1_hash2.cryptoEvents (cryptoPermStart base shaOffset) ss2 64 := by
  let cs1 := toCryptoCPU ss1 (Lantern.RISCV64.lantern_e1_hash2.shaPerm (cryptoPermStart base shaOffset))
  let cs2 := toCryptoCPU ss2 (Lantern.RISCV64.lantern_e1_hash2.shaPerm (cryptoPermStart base shaOffset))
  have he : Crypto.RISCV64.PublicAgreement (Crypto.RISCV64.publicRegs Crypto.RISCV64.entryPublicRegs) cs1 cs2 := by
    refine ⟨by change ss1.pc = ss2.pc; rw [hpc1, hpc2], ?_⟩
    intro r hr_mem
    simp only [Crypto.RISCV64.publicRegs, Crypto.RISCV64.entryPublicRegs, Bool.or_eq_true,
      beq_iff_eq, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hr_mem
    rcases hr_mem with rfl | rfl | rfl | rfl | rfl
    · simp [cs1, cs2, toCryptoCPU_reg, Lantern.Proofs.RISCV64.Contract.CPU.reg]
    · simp [cs1, cs2, toCryptoCPU_reg, hra1, hra2]
    · simp [cs1, cs2, toCryptoCPU_reg, hsp1, hsp2]
    · simp [cs1, cs2, toCryptoCPU_reg, ha0_1, ha0_2]
    · simp [cs1, cs2, toCryptoCPU_reg, ha1_1, ha1_2]
  have hread64 (s : CPU) (p a : Addr) :
      Arm64.Memory.read64 (toCryptoCPU s (Lantern.RISCV64.lantern_e1_hash2.shaPerm p)).mem a = read64Mem s.mem a := by
    simp [Arm64.Memory.read64, Arm64.Memory.read8, toCryptoCPU, Arm64.Memory.ofFn, read64Mem, BitVec.add_zero]
  have hpay1 : Crypto.RISCV64.inputPayload cs1 = sp0 - 112#64 + 32#64 := by
    unfold Crypto.RISCV64.inputPayload
    rw [show (10 : Crypto.RISCV64.Reg) = 10#5 from rfl, toCryptoCPU_reg, hread64,
        show (8 : Addr) = 8#64 from rfl, hoff1, ha0_1, BitVec.add_assoc]
    rfl
  have hpay2 : Crypto.RISCV64.inputPayload cs2 = sp0 - 112#64 + 32#64 := by
    unfold Crypto.RISCV64.inputPayload
    rw [show (10 : Crypto.RISCV64.Reg) = 10#5 from rfl, toCryptoCPU_reg, hread64,
        show (8 : Addr) = 8#64 from rfl, hoff2, ha0_2, BitVec.add_assoc]
    rfl
  have hacc := Crypto.RISCV64.call_public_accesses (shaEntry base shaOffset) cs1 cs2 b1 b2
    hce1 hce2 he (hb1.trans hb2.symm) (hpay1.trans hpay2.symm)
  simp only [hb1, hb2] at hacc
  unfold Lantern.RISCV64.lantern_e1_hash2.cryptoEvents
  rw [hsp1, hsp2, hacc]


end Lantern.RISCV64.lantern_deposit_tree_root

