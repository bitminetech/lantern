import EthLib.Networking.ReqResp.Encoding
import EthLib.Networking.Snappy.FrameEncode
import LanternReference.Common

/-!
EthLib-backed Lean reference and ISA-independent contract for `lantern_chunk_bound`
(`docs/reference/req-resp.md`, `EthLib.Networking.ReqResp.Encoding`,
`EthLib.Networking.Snappy.FrameEncode`).
-/
namespace Lantern.Reference.ChunkBound

open Lantern.Reference Lantern.Contract
open EthLib.Networking.Encoding
open EthLib.Networking.Snappy
open EthLib.Networking.ReqResp

abbrev Args := UInt64

/-- Upper bound on the byte length of an encoded response chunk whose payload has `n` bytes:
`1` (response code) `+ 4` (max fork-digest context) `+ 10` (max varint length prefix)
`+ 10` (Snappy stream identifier) `+ n + 8 * ceil(n / 65536)` (Snappy framing overhead). -/
def boundNat (n : Nat) : Nat :=
  25 + n + 8 * ((n + 65535) / 65536)

/-- Whether `boundNat n.toNat` overflows an unsigned 64-bit integer. -/
def overflow (n : UInt64) : Bool :=
  decide (2 ^ 64 ≤ boundNat n.toNat)

/-- Functional reference for `lantern_chunk_bound(n) -> (bound, overflow)`:
returns `none` on 64-bit overflow and `some bound` otherwise. -/
def reference (n : UInt64) : Option UInt64 :=
  if overflow n then none else some (UInt64.ofNat (boundNat n.toNat))

private theorem varint_encodeAux_length_le (n fuel : Nat) :
    (Varint.encodeAux n fuel).length ≤ fuel := by
  induction fuel generalizing n with
  | zero => simp [Varint.encodeAux]
  | succ fuel ih =>
    unfold Varint.encodeAux
    split
    · simp
    · simp only [List.length_cons]
      have := ih (n / Varint.groupSize)
      omega

theorem varint_encode_length_le (v : UInt64) :
    (Varint.encode v).length ≤ 10 :=
  varint_encodeAux_length_le v.toNat Varint.maxLength

private theorem vector_toList_length {α : Type} {n : Nat} (v : Vector α n) :
    v.toList.length = n := by
  simp

theorem snappy_uncompressedChunk_length (bs : List UInt8) :
    (uncompressedChunk bs).length = 8 + bs.length := by
  simp only [uncompressedChunk, List.length_cons, List.length_append, vector_toList_length]

theorem snappy_dataChunk_length_le (bs : List UInt8) :
    (dataChunk bs).length ≤ 8 + bs.length := by
  unfold dataChunk
  rw [← snappy_uncompressedChunk_length bs]
  split
  · next h => exact Nat.le_of_lt h
  · exact Nat.le_refl _

private theorem ceil_chunk_div_succ (k : Nat) (hk : 0 < k) :
    ((k - 65536) + 65535) / 65536 + 1 = (k + 65535) / 65536 := by
  by_cases h : k ≤ 65536
  · have h1 : k - 65536 = 0 := by omega
    rw [h1]
    have h2 : (0 + 65535) / 65536 = 0 := by decide
    have h3 : (k + 65535) / 65536 = 1 := by omega
    omega
  · have h1 : k - 65536 + 65535 + 65536 = k + 65535 := by omega
    rw [← h1]
    omega

theorem snappy_encodeChunks_length_le (chunk : List UInt8 → List UInt8)
    (hchunk : ∀ bs, bs.length ≤ maxChunkLength → (chunk bs).length ≤ 8 + bs.length)
    (xs : List UInt8) (fuel : Nat) (hf : xs.length ≤ fuel) :
    (encodeChunks chunk xs fuel).length ≤ xs.length + 8 * ((xs.length + 65535) / 65536) := by
  induction fuel generalizing xs with
  | zero =>
    have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp [encodeChunks]
  | succ fuel ih =>
    cases xs with
    | nil => simp [encodeChunks]
    | cons b bs =>
      unfold encodeChunks
      simp only [List.length_append]
      have htake : ((b :: bs).take maxChunkLength).length ≤ maxChunkLength := by
        simp [List.length_take]
        omega
      have hc := hchunk ((b :: bs).take maxChunkLength) htake
      have hdrop_len : ((b :: bs).drop maxChunkLength).length ≤ fuel := by
        simp only [List.length_drop, List.length_cons] at hf ⊢
        have : maxChunkLength = 65536 := rfl
        omega
      have ih_drop := ih ((b :: bs).drop maxChunkLength) hdrop_len
      have hsplit : ((b :: bs).take maxChunkLength).length + ((b :: bs).drop maxChunkLength).length =
          (b :: bs).length := by
        rw [List.length_take, List.length_drop]
        omega
      have hpos : 0 < (b :: bs).length := by simp
      have hceil := ceil_chunk_div_succ (b :: bs).length hpos
      have hdrop_eq : ((b :: bs).drop maxChunkLength).length = (b :: bs).length - 65536 := by
        simp [List.length_drop, maxChunkLength]
      rw [hdrop_eq] at ih_drop hsplit
      rw [← hceil]
      omega

private theorem byteArray_mk_toArray_size (xs : List UInt8) :
    (ByteArray.mk xs.toArray).size = xs.length := by
  change xs.toArray.size = xs.length
  exact List.size_toArray

private theorem byteArray_data_toList_length (data : ByteArray) :
    data.data.toList.length = data.size :=
  Array.length_toList

theorem snappy_encodeFrames_size_le (data : ByteArray) :
    (encodeFrames data).size ≤ 10 + data.size + 8 * ((data.size + 65535) / 65536) := by
  unfold encodeFrames
  rw [byteArray_mk_toArray_size, List.length_append]
  have hsi : streamIdentifier.length = 10 := rfl
  have hlen : data.data.toList.length = data.size := byteArray_data_toList_length data
  have hchunks := snappy_encodeChunks_length_le dataChunk
    (fun bs _ => snappy_dataChunk_length_le bs)
    data.data.toList data.size (Nat.le_of_eq hlen)
  rw [hsi, hlen] at *
  omega

theorem snappy_encodeFramesLiteral_size_le (data : ByteArray) :
    (encodeFramesLiteral data).size ≤ 10 + data.size + 8 * ((data.size + 65535) / 65536) := by
  unfold encodeFramesLiteral
  rw [byteArray_mk_toArray_size, List.length_append]
  have hsi : streamIdentifier.length = 10 := rfl
  have hlen : data.data.toList.length = data.size := byteArray_data_toList_length data
  have hchunks := snappy_encodeChunks_length_le uncompressedChunk
    (fun bs _ => Nat.le_of_eq (snappy_uncompressedChunk_length bs))
    data.data.toList data.size (Nat.le_of_eq hlen)
  rw [hsi, hlen] at *
  omega

theorem ethlib_encodePayload_size_le (data : ByteArray) :
    (encodePayload data).size ≤ 20 + data.size + 8 * ((data.size + 65535) / 65536) := by
  unfold encodePayload
  rw [ByteArray.size_append, byteArray_mk_toArray_size]
  have hv := varint_encode_length_le (UInt64.ofNat data.size)
  have hf := snappy_encodeFrames_size_le data
  omega

theorem ethlib_encodeResponseChunk_size_le (chunk : ResponseChunk) (hctx : chunk.context.size ≤ 4) :
    (encodeResponseChunk chunk).size ≤ boundNat chunk.payload.size := by
  unfold encodeResponseChunk boundNat
  rw [ByteArray.size_append, ByteArray.size_append]
  have hcode : (ByteArray.mk #[chunk.code.toByte]).size = 1 := rfl
  have hp := ethlib_encodePayload_size_le chunk.payload
  omega

theorem ethlib_encodeResponseChunkLiteral_size_le (chunk : ResponseChunk)
    (hctx : chunk.context.size ≤ 4) :
    (encodeResponseChunkLiteral chunk).size ≤ boundNat chunk.payload.size := by
  unfold encodeResponseChunkLiteral encodePayloadLiteral boundNat
  rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_append]
  have hvar := byteArray_mk_toArray_size (Varint.encode (UInt64.ofNat chunk.payload.size))
  have hcode : (ByteArray.mk #[chunk.code.toByte]).size = 1 := rfl
  have hv := varint_encode_length_le (UInt64.ofNat chunk.payload.size)
  have hf := snappy_encodeFramesLiteral_size_le chunk.payload
  omega

theorem boundNat_ge_25 (n : Nat) : 25 ≤ boundNat n := by
  unfold boundNat; omega

theorem ceil65536_eq (n : Nat) :
    (n + 65535) / 65536 = n / 65536 + if n % 65536 = 0 then 0 else 1 := by
  have h : n = 65536 * (n / 65536) + n % 65536 := (Nat.div_add_mod n 65536).symm
  have hm : n % 65536 < 65536 := Nat.mod_lt n (by decide)
  by_cases hz : n % 65536 = 0
  · simp only [hz, ↓reduceIte, Nat.add_zero]
    have : n + 65535 = 65536 * (n / 65536) + 65535 := by omega
    rw [this]
    omega
  · simp only [hz, ↓reduceIte]
    have : n + 65535 = 65536 * (n / 65536 + 1) + (n % 65536 - 1) := by omega
    rw [this]
    omega

theorem boundNat_lt_2_pow_64_iff (n : Nat) :
    boundNat n < 2 ^ 64 ↔
      n + 25 < 2 ^ 64 ∧ (n + 25) + 8 * ((n + 65535) / 65536) < 2 ^ 64 := by
  unfold boundNat
  omega

/-- ISA-independent contract for `lantern_chunk_bound` (`ARCHITECTURE.md` section 8). -/
def spec : Lantern.Contract.Spec Args where
  name := "lantern_chunk_bound"
  entry := fun _ _ => True
  readable := fun _ _ _ => False
  writable := fun _ _ _ => False
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := fun m n status m' =>
    (∀ p, m' p = m p) ∧
    (boundNat n.toNat < 2 ^ 64 → status = boundNat n.toNat) ∧
    (2 ^ 64 ≤ boundNat n.toNat → status < 2 ^ 64)
  sufficient := fun _ n => boundNat n.toNat < 2 ^ 64
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ effs => effs = []
  stackBound := fun isa _ _ =>
    match isa with
    | .x86_64 => 8
    | .arm64 => 0
    | .riscv64 => 0

/-- Providing non-overflowing input `n` guarantees `boundNat n.toNat ≥ 25`, ruling out
`Status.BUFFER_TOO_SMALL = 1`. -/
theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m n s m' _ hs hres
  have hge := boundNat_ge_25 n.toNat
  have hst := hres.2.1 hs
  rw [hst]
  change boundNat n.toNat ≠ 1
  omega

end Lantern.Reference.ChunkBound
