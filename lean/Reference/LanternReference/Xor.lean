import EthLib.Base.Bytes
import EthLib.Base.Proofs.Bytes
import LanternReference.Common

/-!
EthLib-backed reference and ISA-independent contract for `lantern_xor`
(`docs/reference/block-processing.md`, `EthLib.Base.xorByteArray` / `EthLib.Base.xorBytes`).

Role: L1. Leaf function (`<fork>.o`, phase0..gloas × 2 presets). Status `LANTERN_OK` (0) always.
Arguments: `(bytes_1, bytes_2, out)` where `bytes_1`, `bytes_2`, and `out` point to
32-byte `Bytes32` buffers.
-/
namespace Lantern.Reference.Xor

open Lantern.Reference Lantern.Contract Lantern.Models

/-- ABI arguments of `lantern_xor(bytes_1, bytes_2, out)`. -/
structure Args where
  bytes_1 : Nat
  bytes_2 : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Extract the argument register list in core ABI order. -/
def argsList (a : Args) : List Nat := [a.bytes_1, a.bytes_2, a.out]

/-- Read a 32-byte `Bytes32` value from memory at `a` into `EthLib.Base.Bytes32`. -/
def bytes32At (m : Memory) (a : Nat) : EthLib.Base.Bytes32 :=
  Vector.ofFn fun i : Fin 32 => byteAt m (a + i.val)

/-- EthLib `Bytes32` reference output: `EthLib.Base.xorBytes`. -/
def xorBytes32 (m : Memory) (a : Args) : EthLib.Base.Bytes32 :=
  EthLib.Base.xorBytes (bytes32At m a.bytes_1) (bytes32At m a.bytes_2)

/-- EthLib `ByteArray` reference output: `EthLib.Base.xorByteArray`. -/
def xorBytesArray (m : Memory) (a : Args) : ByteArray :=
  EthLib.Base.xorByteArray (bytesAt m a.bytes_1 32) (bytesAt m a.bytes_2 32)

theorem bytesAt_size (m : Memory) (a n : Nat) : (bytesAt m a n).size = n := by
  simp [bytesAt, ByteArray.size]

theorem bytesAt_get (m : Memory) (a n : Nat) (i : Fin (bytesAt m a n).size) :
    (bytesAt m a n)[i.val] = byteAt m (a + i.val) := by
  have hi : i.val < n := by simpa [bytesAt_size] using i.isLt
  simp [bytesAt, ByteArray.getElem_eq_getElem_data]

theorem xorBytesArray_size (m : Memory) (a : Args) : (xorBytesArray m a).size = 32 := by
  unfold xorBytesArray
  rw [EthLib.Base.xorByteArray_size, bytesAt_size]

theorem xorBytesArray_get (m : Memory) (a : Args) (i : Fin 32) :
    (xorBytesArray m a)[i.val]'(by rw [xorBytesArray_size]; exact i.isLt) =
      (xorBytes32 m a)[i.val] := by
  have hsz : (xorBytesArray m a).size = 32 := xorBytesArray_size m a
  have h1 : EthLib.Base.byteAtOrZero (xorBytesArray m a) i.val =
      (xorBytesArray m a)[i.val]'(by rw [hsz]; exact i.isLt) := by
    unfold EthLib.Base.byteAtOrZero
    rw [dite_eq_left (by rw [hsz]; exact i.isLt)]
  have h2 : EthLib.Base.byteAtOrZero (bytesAt m a.bytes_1 32) i.val = byteAt m (a.bytes_1 + i.val) := by
    unfold EthLib.Base.byteAtOrZero
    have hlt : i.val < (bytesAt m a.bytes_1 32).size := by rw [bytesAt_size]; exact i.isLt
    rw [dite_eq_left hlt]
    exact bytesAt_get m a.bytes_1 32 ⟨i.val, hlt⟩
  have h3 : EthLib.Base.byteAtOrZero (bytesAt m a.bytes_2 32) i.val = byteAt m (a.bytes_2 + i.val) := by
    unfold EthLib.Base.byteAtOrZero
    have hlt : i.val < (bytesAt m a.bytes_2 32).size := by rw [bytesAt_size]; exact i.isLt
    rw [dite_eq_left hlt]
    exact bytesAt_get m a.bytes_2 32 ⟨i.val, hlt⟩
  have hxor : EthLib.Base.byteAtOrZero (xorBytesArray m a) i.val =
      byteAt m (a.bytes_1 + i.val) ^^^ byteAt m (a.bytes_2 + i.val) := by
    unfold xorBytesArray
    rw [EthLib.Base.byteAtOrZero_xorByteArray, bytesAt_size, ite_eq_left i.isLt, h2, h3]
  rw [← h1, hxor]
  unfold xorBytes32 EthLib.Base.xorBytes bytes32At
  simp

theorem xorBytes32_get (m : Memory) (a : Args) (i : Fin 32) :
    ((xorBytes32 m a)[i.val]).toBitVec =
      m (addr (a.bytes_1 + i.val)) ^^^ m (addr (a.bytes_2 + i.val)) := by
  unfold xorBytes32 EthLib.Base.xorBytes bytes32At
  simp only [Vector.getElem_zipWith, Vector.getElem_ofFn, byteAt]
  rfl

theorem holdsBytes_xorBytesArray_iff (m m' : Memory) (a : Args) :
    HoldsBytes m' a.out (xorBytesArray m a) ↔
      ∀ i : Fin 32,
        m' (addr (a.out + i.val)) = m (addr (a.bytes_1 + i.val)) ^^^ m (addr (a.bytes_2 + i.val)) := by
  constructor
  · intro h i
    have hi : byteAt m' (a.out + i.val) =
        (xorBytesArray m a)[i.val]'(by rw [xorBytesArray_size]; exact i.isLt) :=
      h ⟨i.val, by rw [xorBytesArray_size]; exact i.isLt⟩
    have htv := congrArg UInt8.toBitVec hi
    rw [xorBytesArray_get, xorBytes32_get] at htv
    exact htv
  · intro h i
    have hi : i.val < 32 := by simpa [xorBytesArray_size] using i.isLt
    let j : Fin 32 := ⟨i.val, hi⟩
    have hj : (xorBytesArray m a)[i] = (xorBytes32 m a)[j.val] := by
      simpa [j] using xorBytesArray_get m a j
    rw [hj]
    apply UInt8.eq_of_toBitVec_eq
    rw [xorBytes32_get]
    exact h j

/-- Caller must:
- `bytes_1` is an 8-byte aligned, non-wrapping 32-byte `Bytes32` buffer.
- `bytes_2` is an 8-byte aligned, non-wrapping 32-byte `Bytes32` buffer.
- `out` is an 8-byte aligned, non-wrapping 32-byte `Bytes32` buffer,
  byte-disjoint from `bytes_1` and `bytes_2`. -/
def entry (_m : Memory) (a : Args) : Prop :=
  a.bytes_1 % 8 = 0 ∧ Fits a.bytes_1 32 ∧
  a.bytes_2 % 8 = 0 ∧ Fits a.bytes_2 32 ∧
  a.out % 8 = 0 ∧ Fits a.out 32 ∧
  Apart a.out 32 a.bytes_1 32 ∧ Apart a.out 32 a.bytes_2 32

/-- Declared readable footprint: the two 32-byte input buffers `bytes_1` and `bytes_2`. -/
def readable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.bytes_1 32 p ∨ Within a.bytes_2 32 p

/-- Declared writable footprint: the 32-byte `out` buffer. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 32 p

/-- Reference behaviour: always returns `LANTERN_OK` (0) and writes the 32-byte
`EthLib.Base.xorByteArray` (equivalently `EthLib.Base.xorBytes`) result to `out`. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsBytes m' a.out (xorBytesArray m a)

/-- Function contract for `lantern_xor` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_xor"
  entry := entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ effs => effs = []
  stackBound
    | .x86_64, _, _ => 8
    | .arm64, _, _ => 0
    | .riscv64, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ _ h
  rw [h.1]
  decide

end Lantern.Reference.Xor
