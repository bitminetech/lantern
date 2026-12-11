import LanternReference.Common

/-!
ISA-independent reference and contract for `lantern_zero`
(`docs/reference/state.md`, `asm/core/*/memory.s`).

Role: L0. Leaf function (`common` object, identical across `mainnet`/`minimal` and all forks).
Void return ABI (`x0`/`a0` not zeroed on ARM64/RISC-V; status unconstrained in `Spec.result`,
`Spec.state := fun _ _ _ => False`).
Arguments: `(dst, n)` where `dst` is an output pointer to `n` bytes (`Fits dst n`),
and `n` is a u64 byte count in a register.
-/
namespace Lantern.Reference.Zero

open Lantern.Reference Lantern.Contract Lantern.Models

/-- ABI arguments of `lantern_zero(dst, n)`. -/
structure Args where
  dst : Nat
  n : Nat
  deriving DecidableEq, Repr

/-- Extract the argument register list in core ABI order. -/
def argsList (a : Args) : List Nat := [a.dst, a.n]

/-- Memory `[dst, dst + n)` holds `n` zero bytes. -/
def ZeroBytes (m' : Memory) (dst n : Nat) : Prop :=
  ∀ i < n, m' (addr (dst + i)) = 0#8

/-- Caller must:
- `dst < 2^64` and `n < 2^64`.
- `dst` points to a writable region of `n` bytes fitting in the 64-bit address space (`Fits dst n`). -/
def entry (_m : Memory) (a : Args) : Prop :=
  a.dst < 2 ^ 64 ∧ a.n < 2 ^ 64 ∧ Fits a.dst a.n

/-- Declared readable footprint: none (`lantern_zero` reads no data bytes). -/
def readable (_m : Memory) (_a : Args) (_p : Address) : Prop := False

/-- Declared writable footprint: the `n`-byte output region `[dst, dst + n)`. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.dst a.n p

/-- Reference behaviour: writes `n` zero bytes at `dst`. Void ABI leaves `status` unconstrained. -/
def result (_m : Memory) (a : Args) (_status : Nat) (m' : Memory) : Prop :=
  ZeroBytes m' a.dst a.n

/-- Equivalence with `HoldsBytes` over an all-zero `ByteArray` of length `n`. -/
theorem zeroBytes_iff_holdsBytes (m' : Memory) (dst n : Nat) :
    ZeroBytes m' dst n ↔ HoldsBytes m' dst ⟨Array.replicate n 0⟩ := by
  constructor
  · intro h i
    have hi : i.val < n := by
      have hlt := i.isLt
      simpa [ByteArray.size] using hlt
    have hbyte : m' (addr (dst + i.val)) = 0#8 := h i.val hi
    apply UInt8.eq_of_toBitVec_eq
    change (byteAt m' (dst + i.val)).toBitVec =
      ((⟨Array.replicate n (0 : UInt8)⟩ : ByteArray).data[i.val]'(by simpa using hi)).toBitVec
    simp [byteAt, hbyte]
  · intro h i hi
    have hi' : i < (⟨Array.replicate n (0 : UInt8)⟩ : ByteArray).size := by
      simpa [ByteArray.size] using hi
    have hb := h ⟨i, hi'⟩
    have htv := congrArg UInt8.toBitVec hb
    change (byteAt m' (dst + i)).toBitVec =
      ((⟨Array.replicate n (0 : UInt8)⟩ : ByteArray).data[i]'(by simpa using hi)).toBitVec at htv
    simp only [Array.getElem_replicate] at htv
    simpa [byteAt] using htv

/-- Function contract for `lantern_zero` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_zero"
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

end Lantern.Reference.Zero
