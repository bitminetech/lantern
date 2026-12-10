import EthLib.Base.Base64
import EthLib.Base.Proofs.Base64
import LanternReference.Common

/-!
EthLib-backed Lean reference and `Lantern.Contract.Spec` for `lantern_base64url`
(`docs/reference/engine-api.md`, RFC 4648 §5 URL-safe base64 without padding).
-/
namespace Lantern.Reference.Base64Url

open Lantern.Reference
open Lantern.Contract
open EthLib.Base.Base64

/-- Arguments of `lantern_base64url(bytes, n, out)`. -/
structure Args where
  bytes : Nat
  n : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Register-order argument list for `Lantern.Proofs.<ISA>.Contract`. -/
def argsList (a : Args) : List Nat := [a.bytes, a.n, a.out]

/-- Exact output byte length `(4 * n + 2) / 3` of unpadded base64url on `n` bytes. -/
def encodedLen (n : Nat) : Nat := (4 * n + 2) / 3

/-- EthLib reference encoder (`EthLib.Base.Base64.encode`). -/
def encode (bytes : ByteArray) : String :=
  EthLib.Base.Base64.encode bytes

/-- UTF-8 (ASCII) byte representation of `EthLib.Base.Base64.encode bytes`. -/
def encodeBytes (bytes : ByteArray) : ByteArray :=
  (encode bytes).toUTF8

/-- The 64-byte RFC 4648 §5 URL-safe alphabet table (`base64url_alphabet` in `include/engine_text.inc`). -/
def alphabet : ByteArray :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_".toUTF8

theorem alphabet_size : alphabet.size = 64 := by decide

/-- Byte representation of `EthLib.Base.Base64.encodeSextet v`. -/
def sextetByte (v : Nat) : UInt8 :=
  UInt8.ofNat (encodeSextet v).toNat

theorem encodeSextet_lt_128 : ∀ v : Fin 64, (encodeSextet v.val).toNat < 128 := by
  decide

theorem sextetByte_eq_alphabet : ∀ v : Fin 64, sextetByte v.val = alphabet[v.val]'(by
    rw [alphabet_size]; exact v.isLt) := by
  decide

theorem sextetByte_eq (v : Nat) (hv : v < 64) :
    sextetByte v = alphabet[v]'(by rw [alphabet_size]; exact hv) :=
  sextetByte_eq_alphabet ⟨v, hv⟩

/-- Byte list produced by encoding a list of bytes via `EthLib.Base.Base64.encodeSextet`. -/
def encodeByteList (bs : List UInt8) : List UInt8 :=
  (encodeList bs).map fun c => UInt8.ofNat c.toNat

theorem encodeSextet_ascii (v : Nat) (hv : v < 64) : (encodeSextet v).toNat < 128 :=
  encodeSextet_lt_128 ⟨v, hv⟩

theorem encodeList_ascii : ∀ bs : List UInt8, ∀ c ∈ encodeList bs, c.toNat < 128
  | [] => by simp [encodeList]
  | [b0] => by
    intro c hc
    have h0 := b0.toNat_lt
    simp only [encodeList, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact encodeSextet_ascii _ (by omega)
    · exact encodeSextet_ascii _ (by omega)
  | [b0, b1] => by
    intro c hc
    have h0 := b0.toNat_lt; have h1 := b1.toNat_lt
    simp only [encodeList, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact encodeSextet_ascii _ (by omega)
    · exact encodeSextet_ascii _ (by omega)
    · exact encodeSextet_ascii _ (by omega)
  | b0 :: b1 :: b2 :: rest => by
    intro c hc
    have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt
    simp only [encodeList, List.mem_cons] at hc
    rcases hc with rfl | rfl | rfl | rfl | hrest
    · exact encodeSextet_ascii _ (by omega)
    · exact encodeSextet_ascii _ (by omega)
    · exact encodeSextet_ascii _ (by omega)
    · exact encodeSextet_ascii _ (by omega)
    · exact encodeList_ascii rest c hrest

theorem encodeByteList_length (bs : List UInt8) :
    (encodeByteList bs).length = encodedLen bs.length := by
  simp [encodeByteList, encodedLen, length_encodeList]

private theorem utf8EncodeChar_ascii (c : Char) (hc : c.toNat < 128) :
    String.utf8EncodeChar c = [UInt8.ofNat c.toNat] := by
  have hle : c.val.toNat ≤ 127 := Nat.le_pred_of_lt hc
  unfold String.utf8EncodeChar
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true hle)]
  rfl

private theorem list_utf8Encode_ascii :
    ∀ cs : List Char, (∀ c ∈ cs, c.toNat < 128) →
      cs.utf8Encode = ⟨(cs.map fun c => UInt8.ofNat c.toNat).toArray⟩
  | [], _ => rfl
  | c :: cs, h => by
    have hc : c.toNat < 128 := h c (by simp)
    have hcs : ∀ x ∈ cs, x.toNat < 128 := fun x hx => h x (by simp [hx])
    have ih := list_utf8Encode_ascii cs hcs
    have h1 : [c].utf8Encode = ⟨#[UInt8.ofNat c.toNat]⟩ := by
      simp [List.utf8Encode, utf8EncodeChar_ascii c hc]
      rfl
    rw [List.utf8Encode_cons, h1, ih]
    apply ByteArray.ext
    simp

theorem encodeBytes_eq (bs : ByteArray) :
    encodeBytes bs = ⟨(encodeByteList bs.data.toList).toArray⟩ := by
  unfold encodeBytes encode EthLib.Base.Base64.encode encodeByteList
  rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList]
  exact list_utf8Encode_ascii _ (encodeList_ascii _)

theorem encodeBytes_size (bs : ByteArray) : (encodeBytes bs).size = encodedLen bs.size := by
  rw [encodeBytes_eq]
  change (encodeByteList bs.data.toList).toArray.size = encodedLen bs.data.size
  rw [List.size_toArray, encodeByteList_length, Array.length_toList]

/-- Encode `n` bytes starting at `src` in `m` as a list of ASCII base64url bytes. -/
def encodeRange (m : Memory) (src n : Nat) : List UInt8 :=
  encodeByteList ((List.range n).map fun i => byteAt m (src + i))

theorem encodeRange_length (m : Memory) (src n : Nat) :
    (encodeRange m src n).length = encodedLen n := by
  simp [encodeRange, encodeByteList_length]

theorem encodeBytes_bytesAt (m : Memory) (src n : Nat) :
    encodeBytes (bytesAt m src n) = ⟨(encodeRange m src n).toArray⟩ := by
  rw [encodeBytes_eq]
  rfl

theorem holdsBytes_of_encodeRange (m m' : Memory) (src n dst : Nat)
    (h : ∀ j (hj : j < encodedLen n), byteAt m' (dst + j) = (encodeRange m src n)[j]'(by
      rw [encodeRange_length]; exact hj)) :
    HoldsBytes m' dst (encodeBytes (bytesAt m src n)) := by
  intro i
  have hi : i.val < encodedLen n := Nat.lt_of_lt_of_eq i.isLt (by rw [encodeBytes_size, bytesAt_size])
  have hi' := h i.val hi
  rw [hi']
  have heq : (encodeBytes (bytesAt m src n))[i] = (encodeRange m src n)[i.val]'(by
      rw [encodeRange_length]; exact hi) := by
    change (encodeBytes (bytesAt m src n)).data[i.val] = _
    simp [encodeBytes_bytesAt]
  exact heq.symm

theorem encodeRange_zero (m : Memory) (src : Nat) : encodeRange m src 0 = [] := by
  simp [encodeRange, encodeByteList, encodeList]

private theorem list_range_add3 (n : Nat) :
    List.range (n + 3) = 0 :: 1 :: 2 :: (List.range n).map (fun x => x + 3) := by
  induction n with
  | zero => simp [List.range_succ]
  | succ k ih =>
    rw [show k + 1 + 3 = (k + 3) + 1 by omega, List.range_succ, ih]
    simp [List.range_succ, List.map_append]

theorem encodeRange_add3 (m : Memory) (src n : Nat) :
    let b0 := (byteAt m src).toNat
    let b1 := (byteAt m (src + 1)).toNat
    let b2 := (byteAt m (src + 2)).toNat
    let w := b0 * 2 ^ 16 + b1 * 2 ^ 8 + b2
    encodeRange m src (n + 3) =
      [sextetByte (w / 2 ^ 18), sextetByte (w / 2 ^ 12 % 64),
       sextetByte (w / 2 ^ 6 % 64), sextetByte (w % 64)] ++ encodeRange m (src + 3) n := by
  intro b0 b1 b2 w
  unfold encodeRange encodeByteList
  rw [list_range_add3]
  simp only [List.map_cons, Nat.add_zero, encodeList, List.map_map, Function.comp_def]
  congr 4
  congr 2
  apply List.map_congr_left
  intro x _
  rw [show src + (x + 3) = src + 3 + x by omega]

theorem encodeRange_one (m : Memory) (src : Nat) :
    let w := (byteAt m src).toNat * 2 ^ 16
    encodeRange m src 1 = [sextetByte (w / 2 ^ 18), sextetByte (w / 2 ^ 12 % 64)] := by
  simp [encodeRange, encodeByteList, List.range_succ, encodeList, sextetByte]

theorem encodeRange_two (m : Memory) (src : Nat) :
    let w := (byteAt m src).toNat * 2 ^ 16 + (byteAt m (src + 1)).toNat * 2 ^ 8
    encodeRange m src 2 =
      [sextetByte (w / 2 ^ 18), sextetByte (w / 2 ^ 12 % 64), sextetByte (w / 2 ^ 6 % 64)] := by
  simp [encodeRange, encodeByteList, List.range_succ, encodeList, sextetByte]

/-- ISA-independent contract for `lantern_base64url` (`docs/reference/engine-api.md`, Role L0).
`lantern_base64url(bytes, n, out) -> end` returns `end` in a register (`rdx`/`x2`/`a2`) rather than
a status code in `rax`/`x0`/`a0`; `sufficient := False` reflects that no `BUFFER_TOO_SMALL`
status contract applies (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_base64url"
  entry _ a :=
    a.bytes < 2 ^ 64 ∧
    a.n < 2 ^ 64 ∧
    a.out < 2 ^ 64 ∧
    Fits a.bytes a.n ∧
    Fits a.out (encodedLen a.n) ∧
    Apart a.bytes a.n a.out (encodedLen a.n)
  readable _ a p := Within a.bytes a.n p
  writable _ a p := Within a.out (encodedLen a.n) p
  state _ _ _ := False
  resourceFootprint _ _ _ := False
  result m a _ m' :=
    HoldsBytes m' a.out (encodeBytes (bytesAt m a.bytes a.n))
  sufficient _ _ := False
  secret _ _ _ := False
  callees := []
  effects _ _ _ effs := effs = []
  stackBound
    | .x86_64, _, _ => 8
    | .arm64, _, _ => 0
    | .riscv64, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro _ _ _ _ _ hs _
  cases hs


section BitPack

private theorem bitvec32_or_disjoint_16_8 (b0 b1 : BitVec 8) :
    (b0.setWidth 32 <<< 16) &&& (b1.setWidth 32 <<< 8) = 0#32 := by
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_zero]
  by_cases h16 : i < 16
  · simp [h16]
  · simp [h16, BitVec.getElem_setWidth, BitVec.getLsbD_of_ge b1 (i - 8) (by omega)]

private theorem bitvec32_or_disjoint_168_0 (b0 b1 b2 : BitVec 8) :
    ((b0.setWidth 32 <<< 16) ||| (b1.setWidth 32 <<< 8)) &&& b2.setWidth 32 = 0#32 := by
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_zero]
  by_cases h8 : i < 8
  · simp [h8, show i < 16 by omega]
  · simp [BitVec.getElem_setWidth, BitVec.getLsbD_of_ge b2 i (by omega)]

theorem pack24_toNat (b0 b1 b2 : BitVec 8) :
    ((b0.setWidth 32 <<< 16) ||| (b1.setWidth 32 <<< 8) ||| b2.setWidth 32).toNat =
      b0.toNat * 2 ^ 16 + b1.toNat * 2 ^ 8 + b2.toNat := by
  have hb0 := b0.isLt; have hb1 := b1.isLt; have hb2 := b2.isLt
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ (bitvec32_or_disjoint_168_0 b0 b1 b2)]
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ (bitvec32_or_disjoint_16_8 b0 b1)]
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]

theorem pack24_lt (b0 b1 b2 : BitVec 8) :
    ((b0.setWidth 32 <<< 16) ||| (b1.setWidth 32 <<< 8) ||| b2.setWidth 32).toNat < 2 ^ 24 := by
  rw [pack24_toNat]
  have hb0 := b0.isLt; have hb1 := b1.isLt; have hb2 := b2.isLt
  omega

theorem sextet0_toNat (w : BitVec 32) (hw : w.toNat < 2 ^ 24) :
    (w >>> 18).toNat = w.toNat / 2 ^ 18 ∧ (w >>> 18).toNat < 64 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact ⟨rfl, by omega⟩

theorem sextet1_toNat (w : BitVec 32) :
    ((w >>> 12) &&& 63#32).toNat = w.toNat / 2 ^ 12 % 64 ∧ ((w >>> 12) &&& 63#32).toNat < 64 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  change (w.toNat / 2 ^ 12 &&& (2 ^ 6 - 1)) = w.toNat / 2 ^ 12 % 64 ∧
    (w.toNat / 2 ^ 12 &&& (2 ^ 6 - 1)) < 64
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact ⟨rfl, Nat.mod_lt _ (by decide)⟩

theorem sextet2_toNat (w : BitVec 32) :
    ((w >>> 6) &&& 63#32).toNat = w.toNat / 2 ^ 6 % 64 ∧ ((w >>> 6) &&& 63#32).toNat < 64 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  change (w.toNat / 2 ^ 6 &&& (2 ^ 6 - 1)) = w.toNat / 2 ^ 6 % 64 ∧
    (w.toNat / 2 ^ 6 &&& (2 ^ 6 - 1)) < 64
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact ⟨rfl, Nat.mod_lt _ (by decide)⟩

theorem sextet3_toNat (w : BitVec 32) :
    (w &&& 63#32).toNat = w.toNat % 64 ∧ (w &&& 63#32).toNat < 64 := by
  rw [BitVec.toNat_and]
  change (w.toNat &&& (2 ^ 6 - 1)) = w.toNat % 64 ∧ (w.toNat &&& (2 ^ 6 - 1)) < 64
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact ⟨rfl, Nat.mod_lt _ (by decide)⟩

end BitPack

end Lantern.Reference.Base64Url
