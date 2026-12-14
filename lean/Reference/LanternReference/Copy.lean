import LanternReference.Common

/-!
Local reference and ISA-independent contract for `lantern_copy`
(`docs/reference/state.md`, `asm/core/*/memory.s`).

Role: L0 (`LOCAL_FUNCTION`, `common` + `app` + `phase0..gloas` objects, 0-call leaf).
Signature: `lantern_copy(dst, src, n) -> nothing` (void return; ARM64/RISC-V leave
`x0`/`a0` at `dst + n`, while x86-64 sets `eax = 0`).
Copies `n` bytes from `src` to `dst` in ascending order, supporting disjoint buffers
or overlapping copies with `dst ≤ src`.
-/
namespace Lantern.Reference.Copy

open Lantern.Reference Lantern.Contract Lantern.Models

/-- ABI arguments of `lantern_copy(dst, src, n)`. -/
structure Args where
  dst : Nat
  src : Nat
  n : Nat
  deriving DecidableEq, Repr

/-- Extract the argument register list in core ABI order. -/
def argsList (a : Args) : List Nat := [a.dst, a.src, a.n]

theorem apart_or_le_iff (dst src n : Nat) :
    (Apart dst n src n ∨ dst ≤ src) ↔ (dst ≤ src ∨ src + n ≤ dst) := by
  unfold Apart
  omega

/-- Byte-copy relation: `m'` holds `bytesAt m src n` at `dst`. -/
theorem holdsBytes_bytesAt_iff (m m' : Memory) (dst src n : Nat) :
    HoldsBytes m' dst (bytesAt m src n) ↔
      ∀ i, i < n → m' (addr (dst + i)) = m (addr (src + i)) := by
  constructor
  · intro h i hi
    have hlt : i < (bytesAt m src n).size := by rw [bytesAt_size]; exact hi
    have hb := h ⟨i, hlt⟩
    change byteAt m' (dst + i) = (bytesAt m src n)[i] at hb
    simp only [byteAt, bytesAt, ByteArray.getElem_eq_getElem_data,
      List.getElem_toArray, List.getElem_map, List.getElem_range] at hb
    exact congrArg UInt8.toBitVec hb
  · intro h i
    have hi : i.val < n := by simpa [bytesAt_size] using i.isLt
    change byteAt m' (dst + i.val) = (bytesAt m src n)[i.val]
    simp only [byteAt, bytesAt, ByteArray.getElem_eq_getElem_data,
      List.getElem_toArray, List.getElem_map, List.getElem_range]
    exact UInt8.eq_of_toBitVec_eq (h i.val hi)

/-- `bytesAt` at `dst` equals the pre-call `bytesAt` at `src` after a successful copy. -/
theorem bytesAt_eq_of_holdsBytes {m m' : Memory} {dst src n : Nat}
    (h : HoldsBytes m' dst (bytesAt m src n)) :
    bytesAt m' dst n = bytesAt m src n := by
  have hbytes := (holdsBytes_bytesAt_iff m m' dst src n).mp h
  apply ByteArray.ext
  apply Array.ext
  · simp [bytesAt]
  · intro i h1 h2
    simp only [bytesAt, List.size_toArray, List.length_map, List.length_range] at h1
    simp only [bytesAt, List.getElem_toArray, List.getElem_map, List.getElem_range, byteAt]
    exact UInt8.eq_of_toBitVec_eq (hbytes i h1)

/-- Caller must:
- `dst` is a non-wrapping `n`-byte buffer.
- `src` is a non-wrapping `n`-byte buffer.
- `dst` and `src` are byte-disjoint (`Apart dst n src n`), or `dst ≤ src`. -/
def entry (_m : Memory) (a : Args) : Prop :=
  Fits a.dst a.n ∧ Fits a.src a.n ∧ (Apart a.dst a.n a.src a.n ∨ a.dst ≤ a.src)

/-- Declared readable footprint: the `n`-byte `src` buffer. -/
def readable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.src a.n p

/-- Declared writable footprint: the `n`-byte `dst` buffer. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.dst a.n p

/-- Reference behaviour: `[dst, dst + n)` holds the pre-call `bytesAt m src n`.
Status is unconstrained because `lantern_copy` returns nothing (`void`). -/
def result (m : Memory) (a : Args) (_status : Nat) (m' : Memory) : Prop :=
  HoldsBytes m' a.dst (bytesAt m a.src a.n)

/-- Function contract for `lantern_copy` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_copy"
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

end Lantern.Reference.Copy
