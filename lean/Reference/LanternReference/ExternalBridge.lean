import EthLib.Cryptography.Hash.Sha256
import EthLib.Cryptography.Proofs.Hash.Sha256
import EthLib784.Cryptography.Hash.Sha256
import Reference.SHA256
import LanternReference.Common
import SszReference.Contract.ssz_hash_tree_root

/-!
Equivalence bridge between pinned `EthLib784` (EthLib@784bccaf, used by
`asm-crypto@160e3959` and `asm-ssz@c2761db2`) and `lantern`'s `EthLib`
(EthLib@1db5572e), plus `ByteList` / `HoldsBytes` adapters for `Lantern.Reference`.
-/
namespace Lantern.Reference.ExternalBridge

private abbrev S784 := EthLib784.Cryptography.Hash.Sha256.State
private abbrev S1db := EthLib.Cryptography.Hash.Sha256.State
private abbrev W784 := EthLib784.Cryptography.Hash.Sha256.Window
private abbrev W1db := EthLib.Cryptography.Hash.Sha256.Window

private def toS1db (H : S784) : S1db :=
  ⟨H.a, H.b, H.c, H.d, H.e, H.f, H.g, H.h⟩

private def toW1db (w : W784) : W1db :=
  ⟨w.w0, w.w1, w.w2, w.w3, w.w4, w.w5, w.w6, w.w7,
   w.w8, w.w9, w.w10, w.w11, w.w12, w.w13, w.w14, w.w15⟩

private theorem array_ofFn8_eq (f : Fin 8 → UInt8) :
    (Array.ofFn f) = #[f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7] := by
  apply Array.ext
  · simp
  · intro i hi1 hi2
    have hi : i < 8 := by simpa using hi1
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    | i + 8 => omega

private theorem push_array8 (a b c d e f g h : UInt8) :
    ((((((((ByteArray.emptyWithCapacity 8).push a).push b).push c).push d).push e).push f).push g).push h =
      ⟨#[a, b, c, d, e, f, g, h]⟩ := rfl

private theorem lengthBytes_eq (n : Nat) :
    EthLib784.Cryptography.Hash.Sha256.lengthBytes n =
      EthLib.Cryptography.Hash.Sha256.lengthBytes n := by
  unfold EthLib784.Cryptography.Hash.Sha256.lengthBytes
    EthLib.Cryptography.Hash.Sha256.lengthBytes
  dsimp only
  rw [push_array8]
  apply congrArg ByteArray.mk
  rw [array_ofFn8_eq]
  rfl

private theorem pad_eq (msg : ByteArray) :
    EthLib784.Cryptography.Hash.Sha256.pad msg =
      EthLib.Cryptography.Hash.Sha256.pad msg := by
  unfold EthLib784.Cryptography.Hash.Sha256.pad EthLib.Cryptography.Hash.Sha256.pad
  unfold EthLib784.Cryptography.Hash.Padding.pad EthLib.Cryptography.Hash.Padding.pad
  unfold EthLib784.Cryptography.Hash.Padding.paddingZeros
    EthLib.Cryptography.Hash.Padding.paddingZeros
  unfold EthLib.Cryptography.Hash.Sha256.BLOCK_SIZE_BYTES
  rw [lengthBytes_eq]

private theorem window_ofBlock_eq (bytes : ByteArray) (start : Nat)
    (h1 : start + EthLib784.Cryptography.Hash.Sha256.BLOCK_SIZE_BYTES ≤ bytes.size)
    (h2 : start + EthLib.Cryptography.Hash.Sha256.BLOCK_SIZE_BYTES ≤ bytes.size) :
    toW1db (EthLib784.Cryptography.Hash.Sha256.Window.ofBlock bytes start h1) =
      EthLib.Cryptography.Hash.Sha256.Window.ofBlock bytes start h2 := rfl

private theorem window_next_eq (w : W784) :
    toW1db w.next = (toW1db w).next := rfl

private theorem round_eq (s : S784) (k w : UInt32) :
    toS1db (EthLib784.Cryptography.Hash.Sha256.round s k w) =
      EthLib.Cryptography.Hash.Sha256.round (toS1db s) k w := rfl

private theorem K_eq (i : Nat) (hi : i < 64) :
    (EthLib784.Cryptography.Hash.Sha256.K[i]'(by
      simpa [EthLib784.Cryptography.Hash.Sha256.K] using hi)) =
    (EthLib.Cryptography.Hash.Sha256.K[i]'(by
      simpa [EthLib.Cryptography.Hash.Sha256.K] using hi)) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
  | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31
  | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 | 45 | 46 | 47
  | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57 | 58 | 59 | 60 | 61 | 62 | 63 => rfl
  | i + 64 => omega

private theorem rounds_eq (s : S784) (w : W784) (t : Nat) (h : t + 16 ≤ 64) :
    toS1db (EthLib784.Cryptography.Hash.Sha256.rounds s w t h) =
      EthLib.Cryptography.Hash.Sha256.rounds (toS1db s) (toW1db w) t h := by
  unfold EthLib784.Cryptography.Hash.Sha256.rounds EthLib.Cryptography.Hash.Sha256.rounds
  simp only [K_eq, round_eq, toW1db]

private theorem rounds_field_a (s : S784) (w : W784) (t : Nat) (h : t + 16 ≤ 64) :
    (EthLib784.Cryptography.Hash.Sha256.rounds s w t h).a =
      (EthLib.Cryptography.Hash.Sha256.rounds (toS1db s) (toW1db w) t h).a :=
  congrArg EthLib.Cryptography.Hash.Sha256.State.a (rounds_eq s w t h)

private theorem rounds_field_b (s : S784) (w : W784) (t : Nat) (h : t + 16 ≤ 64) :
    (EthLib784.Cryptography.Hash.Sha256.rounds s w t h).b =
      (EthLib.Cryptography.Hash.Sha256.rounds (toS1db s) (toW1db w) t h).b :=
  congrArg EthLib.Cryptography.Hash.Sha256.State.b (rounds_eq s w t h)

private theorem rounds_field_c (s : S784) (w : W784) (t : Nat) (h : t + 16 ≤ 64) :
    (EthLib784.Cryptography.Hash.Sha256.rounds s w t h).c =
      (EthLib.Cryptography.Hash.Sha256.rounds (toS1db s) (toW1db w) t h).c :=
  congrArg EthLib.Cryptography.Hash.Sha256.State.c (rounds_eq s w t h)

private theorem rounds_field_d (s : S784) (w : W784) (t : Nat) (h : t + 16 ≤ 64) :
    (EthLib784.Cryptography.Hash.Sha256.rounds s w t h).d =
      (EthLib.Cryptography.Hash.Sha256.rounds (toS1db s) (toW1db w) t h).d :=
  congrArg EthLib.Cryptography.Hash.Sha256.State.d (rounds_eq s w t h)

private theorem rounds_field_e (s : S784) (w : W784) (t : Nat) (h : t + 16 ≤ 64) :
    (EthLib784.Cryptography.Hash.Sha256.rounds s w t h).e =
      (EthLib.Cryptography.Hash.Sha256.rounds (toS1db s) (toW1db w) t h).e :=
  congrArg EthLib.Cryptography.Hash.Sha256.State.e (rounds_eq s w t h)

private theorem rounds_field_f (s : S784) (w : W784) (t : Nat) (h : t + 16 ≤ 64) :
    (EthLib784.Cryptography.Hash.Sha256.rounds s w t h).f =
      (EthLib.Cryptography.Hash.Sha256.rounds (toS1db s) (toW1db w) t h).f :=
  congrArg EthLib.Cryptography.Hash.Sha256.State.f (rounds_eq s w t h)

private theorem rounds_field_g (s : S784) (w : W784) (t : Nat) (h : t + 16 ≤ 64) :
    (EthLib784.Cryptography.Hash.Sha256.rounds s w t h).g =
      (EthLib.Cryptography.Hash.Sha256.rounds (toS1db s) (toW1db w) t h).g :=
  congrArg EthLib.Cryptography.Hash.Sha256.State.g (rounds_eq s w t h)

private theorem rounds_field_h (s : S784) (w : W784) (t : Nat) (h : t + 16 ≤ 64) :
    (EthLib784.Cryptography.Hash.Sha256.rounds s w t h).h =
      (EthLib.Cryptography.Hash.Sha256.rounds (toS1db s) (toW1db w) t h).h :=
  congrArg EthLib.Cryptography.Hash.Sha256.State.h (rounds_eq s w t h)

private theorem compress_eq (H : S784) (bytes : ByteArray) (start : Nat)
    (h1 : start + EthLib784.Cryptography.Hash.Sha256.BLOCK_SIZE_BYTES ≤ bytes.size)
    (h2 : start + EthLib.Cryptography.Hash.Sha256.BLOCK_SIZE_BYTES ≤ bytes.size) :
    toS1db (EthLib784.Cryptography.Hash.Sha256.compress H bytes start h1) =
      EthLib.Cryptography.Hash.Sha256.compress (toS1db H) bytes start h2 := by
  unfold EthLib784.Cryptography.Hash.Sha256.compress
    EthLib.Cryptography.Hash.Sha256.compress toS1db
  dsimp only
  simp only [rounds_field_a, rounds_field_b, rounds_field_c, rounds_field_d,
    rounds_field_e, rounds_field_f, rounds_field_g, rounds_field_h,
    rounds_eq, window_next_eq, window_ofBlock_eq bytes start h1 h2]
  rfl

private theorem chain_eq (bytes : ByteArray) (count start : Nat)
    (h1 : start + EthLib784.Cryptography.Hash.Sha256.BLOCK_SIZE_BYTES * count ≤ bytes.size)
    (h2 : start + EthLib.Cryptography.Hash.Sha256.BLOCK_SIZE_BYTES * count ≤ bytes.size)
    (H : S784) :
    toS1db (EthLib784.Cryptography.Hash.Sha256.chain
      EthLib784.Cryptography.Hash.Sha256.compress bytes count start h1 H) =
    EthLib.Cryptography.Hash.Sha256.chain
      EthLib.Cryptography.Hash.Sha256.compress bytes count start h2 (toS1db H) := by
  induction count generalizing start H with
  | zero => rfl
  | succ count ih =>
    unfold EthLib784.Cryptography.Hash.Sha256.chain
      EthLib.Cryptography.Hash.Sha256.chain
    have h1' : start + EthLib.Cryptography.Hash.Sha256.BLOCK_SIZE_BYTES +
        EthLib784.Cryptography.Hash.Sha256.BLOCK_SIZE_BYTES * count ≤ bytes.size := by
      unfold EthLib784.Cryptography.Hash.Sha256.BLOCK_SIZE_BYTES
        EthLib.Cryptography.Hash.Sha256.BLOCK_SIZE_BYTES at *
      omega
    have h2' : start + EthLib.Cryptography.Hash.Sha256.BLOCK_SIZE_BYTES +
        EthLib.Cryptography.Hash.Sha256.BLOCK_SIZE_BYTES * count ≤ bytes.size := by
      unfold EthLib.Cryptography.Hash.Sha256.BLOCK_SIZE_BYTES at *
      omega
    have hb1 : start + EthLib784.Cryptography.Hash.Sha256.BLOCK_SIZE_BYTES ≤ bytes.size := by
      rw [Nat.mul_succ] at h1; omega
    have hb2 : start + EthLib.Cryptography.Hash.Sha256.BLOCK_SIZE_BYTES ≤ bytes.size := by
      rw [Nat.mul_succ] at h2; omega
    have ih' := ih (start + EthLib.Cryptography.Hash.Sha256.BLOCK_SIZE_BYTES) h1' h2'
      (EthLib784.Cryptography.Hash.Sha256.compress H bytes start hb1)
    rw [compress_eq H bytes start hb1 hb2] at ih'
    exact ih'

private theorem digest_eq (H : S784) :
    EthLib784.Cryptography.Hash.Sha256.digest H =
      EthLib.Cryptography.Hash.Sha256.digest (toS1db H) := by
  rw [EthLib.Cryptography.Hash.Sha256.digest_eq_bytes]
  rfl

private theorem chain_pad_eq (msg : ByteArray)
    (h1 : 0 + EthLib784.Cryptography.Hash.Sha256.BLOCK_SIZE_BYTES *
      ((EthLib784.Cryptography.Hash.Sha256.pad msg).size /
        EthLib784.Cryptography.Hash.Sha256.BLOCK_SIZE_BYTES) ≤
      (EthLib784.Cryptography.Hash.Sha256.pad msg).size)
    (h2 : 0 + EthLib.Cryptography.Hash.Sha256.BLOCK_SIZE_BYTES *
      ((EthLib.Cryptography.Hash.Sha256.pad msg).size /
        EthLib.Cryptography.Hash.Sha256.BLOCK_SIZE_BYTES) ≤
      (EthLib.Cryptography.Hash.Sha256.pad msg).size) :
    toS1db (EthLib784.Cryptography.Hash.Sha256.chain
      EthLib784.Cryptography.Hash.Sha256.compress (EthLib784.Cryptography.Hash.Sha256.pad msg)
      ((EthLib784.Cryptography.Hash.Sha256.pad msg).size /
        EthLib784.Cryptography.Hash.Sha256.BLOCK_SIZE_BYTES) 0 h1
      EthLib784.Cryptography.Hash.Sha256.initial) =
    EthLib.Cryptography.Hash.Sha256.chain
      EthLib.Cryptography.Hash.Sha256.compress (EthLib.Cryptography.Hash.Sha256.pad msg)
      ((EthLib.Cryptography.Hash.Sha256.pad msg).size /
        EthLib.Cryptography.Hash.Sha256.BLOCK_SIZE_BYTES) 0 h2
      EthLib.Cryptography.Hash.Sha256.initial := by
  have hp := pad_eq msg
  revert h1
  rw [hp]
  intro h1
  exact chain_eq (EthLib.Cryptography.Hash.Sha256.pad msg) _ 0 h1 h2
    EthLib784.Cryptography.Hash.Sha256.initial

theorem sha256_hash_784_eq (msg : ByteArray) :
    EthLib784.Cryptography.Hash.Sha256.hash msg =
      EthLib.Cryptography.Hash.Sha256.hash msg := by
  unfold EthLib784.Cryptography.Hash.Sha256.hash EthLib.Cryptography.Hash.Sha256.hash
  rw [digest_eq, chain_pad_eq]

theorem sha256_hash32_784_eq (msg : ByteArray) :
    EthLib784.Cryptography.Hash.Sha256.hash32 msg =
      EthLib.Cryptography.Hash.Sha256.hash32 msg := by
  apply Vector.toArray_inj.mp
  exact congrArg ByteArray.data (sha256_hash_784_eq msg)

theorem crypto_digest_eq (msg : ByteArray) (hbound : msg.size < 2 ^ 61) :
    Crypto.Reference.digest msg = EthLib.Cryptography.Hash.Sha256.hash32 msg := by
  unfold Crypto.Reference.digest
  split
  · omega
  · exact sha256_hash32_784_eq msg

theorem crypto_sha256_digest_eq (msg : Crypto.Reference.ByteList) (hbound : msg.bytes.size < 2 ^ 61) :
    (Crypto.Reference.sha256 msg).2 = EthLib.Cryptography.Hash.Sha256.hash32 msg.bytes := by
  exact crypto_digest_eq msg.bytes hbound

/-- Convert an `EthLib.Cryptography.Hash.Sha256.hash32` `Vector UInt8 32` to `ByteArray`. -/
def digestToBytes (d : Vector UInt8 32) : ByteArray :=
  ⟨d.toArray⟩

theorem digestToBytes_size (d : Vector UInt8 32) : (digestToBytes d).size = 32 := by
  change d.toArray.size = 32
  exact d.size_toArray

theorem holdsBytes_of_digestBytes32 (m : Memory) (outAddr : Nat) (d : Vector UInt8 32)
    (h : Vector.ofFn (fun i : Fin 32 => (byteAt m (outAddr + i.val)).toBitVec) =
      d.map UInt8.toBitVec) :
    HoldsBytes m outAddr (digestToBytes d) := by
  intro i
  have hi : i.val < 32 := Nat.lt_of_lt_of_eq i.isLt (digestToBytes_size d)
  have hrow := congrArg (fun v : Vector (BitVec 8) 32 => v[i.val]'hi) h
  simp only [Vector.getElem_ofFn, Vector.getElem_map] at hrow
  have hbyte : byteAt m (outAddr + i.val) = d[i.val] := by
    apply UInt8.eq_of_toBitVec_eq
    exact hrow
  have hget : (digestToBytes d)[i] = d[i.val] := by
    have hidx : i.val < d.toArray.size := by rw [d.size_toArray]; exact hi
    change d.toArray[i.val]'hidx = d[i.val]
    rfl
  exact hbyte.trans hget.symm

/-- Build a `Crypto.Reference.ByteList` view from a `Lantern.Reference.Memory` ByteList header at `a`. -/
def byteListAt (m : Memory) (a : Nat) : Crypto.Reference.ByteList :=
  ⟨listSize m a, listOffset m a, byteListBytes m a⟩

theorem byteListAt_size (m : Memory) (a : Nat) :
    (byteListAt m a).size = listSize m a := rfl

theorem byteListAt_offset (m : Memory) (a : Nat) :
    (byteListAt m a).offset = listOffset m a := rfl

theorem byteListAt_bytes (m : Memory) (a : Nat) :
    (byteListAt m a).bytes = byteListBytes m a := rfl

theorem byteListAt_wellFormed (m : Memory) (a : Nat) (h : ByteListHeader m a) :
    (byteListAt m a).WellFormed := by
  rcases h with ⟨_, hoff, halign, hbound, _⟩
  refine ⟨hoff, halign, ?_, ?_⟩
  · change listOffset m a ≤ listSize m a
    omega
  · simp only [byteListAt, byteListBytes, bytesAt_size]
    omega

theorem crypto_sha256_status (msg : Crypto.Reference.ByteList) :
    (Crypto.Reference.sha256 msg).1 = 0 := rfl

/-- The pinned `asm-ssz` L2 `ssz_hash_tree_root` contract on shared `Memory := BitVec 64 → BitVec 8`. -/
abbrev sszHashTreeRootSpec : Ssz.Contract.Spec Ssz.Contract.HashTreeRoot.Args :=
  Ssz.Contract.HashTreeRoot.spec

theorem ssz_bytesAt_eq (m : Memory) (a n : Nat) :
    Ssz.Layout.bytesAt m a n = bytesAt m a n := rfl

theorem holdsBytes_of_sszRootAt (m : Memory) (a : Nat) (r : ByteArray)
    (h : Ssz.Layout.rootAt m a = r) : HoldsBytes m a r := by
  intro i
  subst h
  have hi : i.val < 32 := by
    simpa [Ssz.Layout.rootAt, ssz_bytesAt_eq, bytesAt_size] using i.isLt
  symm
  change ((List.range 32).map fun j => byteAt m (a + j)).toArray[i.val]'(by
      simpa using hi) = byteAt m (a + i.val)
  simp only [List.getElem_toArray, List.getElem_map, List.getElem_range]

end Lantern.Reference.ExternalBridge
