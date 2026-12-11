import EthLib.Consensus.Transition.EpochRewards
import LanternReference.Common
import LanternReference.Zero

/-!
Local reference and ISA-independent contract for `lantern_zero_deltas`
(`docs/reference/epoch-processing.md`, `asm/core/*/epoch.s`).

Role: L0 (`LOCAL_FUNCTION`, `<fork>.o`, `phase0..gloas` × `mainnet`/`minimal`,
tail-calls `lantern_zero`).
Void return ABI (`status` unconstrained in `Spec.result`, `Spec.state := fun _ _ _ => False`).
Arguments: `(list, n)` where `list` is an 8-byte aligned output `IndexList` buffer with room
for `n` `u64` entries (`list % 8 = 0`, `list + 24 < 2^64`, `Fits list (24 + 8 * n)`), and `n`
is a `u64` entry count in a register.

Writes `offset = 24` at `[list + 8, list + 16)`, `count = n` at `[list + 16, list + 24)`,
and tail-calls `lantern_zero(list + 24, 8 * n)` to write `8 * n` zero bytes at `[list + 24, list + 24 + 8 * n)`,
initializing the zero-valued `Array Gwei` delta buffer used in
`EthLib.Consensus.Transition.EpochRewards` (`Array.replicate n 0`).
-/
namespace Lantern.Reference.ZeroDeltas

open Lantern.Reference Lantern.Contract Lantern.Models

/-- ABI arguments of `lantern_zero_deltas(list, n)`. -/
structure Args where
  list : Nat
  n : Nat
  deriving DecidableEq, Repr

/-- Extract the argument register list in core ABI order. -/
def argsList (a : Args) : List Nat := [a.list, a.n]

/-- Expected delta array matching `zeros : Array EthLib.Consensus.Gwei := Array.replicate n 0`
in `EthLib.Consensus.Transition.EpochRewards.getAttestationComponentDeltas`. -/
def expectedDeltas (n : Nat) : Array EthLib.Consensus.Gwei :=
  Array.replicate n 0

/-- Caller must:
- `list` is 8-byte aligned (`list % 8 = 0`).
- `list + 24 < 2^64` (so `list + 24` does not wrap when forwarded to `lantern_zero`).
- `[list, list + 24 + 8 * n)` fits in the 64-bit address space (`Fits list (24 + 8 * n)`). -/
def entry (_m : Memory) (a : Args) : Prop :=
  a.list % 8 = 0 ∧ a.list + 24 < 2 ^ 64 ∧ Fits a.list (24 + 8 * a.n)

/-- Declared readable footprint: none (`lantern_zero_deltas` reads no data bytes). -/
def readable (_m : Memory) (_a : Args) (_p : Address) : Prop := False

/-- Declared writable footprint: `[list + 8, list + 24 + 8 * n)` (`offset`, `count`, and
`n` 8-byte `u64` entries; `[list, list + 8)` (`size`) is preserved unchanged). -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within (a.list + 8) (16 + 8 * a.n) p

/-- Reference behaviour: writes `offset = 24`, `count = n`, and `8 * n` zero bytes starting at
`list + 24`. Void ABI leaves `status` unconstrained. -/
def result (_m : Memory) (a : Args) (_status : Nat) (m' : Memory) : Prop :=
  listOffset m' a.list = 24 ∧
  listCount m' a.list = a.n ∧
  Zero.ZeroBytes m' (a.list + 24) (8 * a.n)

/-- `entry` for `lantern_zero_deltas` implies `Zero.entry` for `(list + 24, 8 * n)`. -/
theorem zeroEntry_of_entry {m : Memory} {a : Args} (hent : entry m a) :
    Zero.entry m ⟨a.list + 24, 8 * a.n⟩ := by
  rcases hent with ⟨_, hlt24, hfit⟩
  unfold Fits at hfit
  dsimp only [Zero.entry, Fits]
  exact ⟨hlt24, by omega, by omega⟩

/-- Every byte writable by `lantern_zero(list + 24, 8 * n)` lies in `writable m a`. -/
theorem writable_zero_subset {m : Memory} {a : Args} {p : Address}
    (hw : Zero.writable m ⟨a.list + 24, 8 * a.n⟩ p) :
    writable m a p := by
  change Within (a.list + 24) (8 * a.n) p at hw
  change Within (a.list + 8) (16 + 8 * a.n) p
  unfold Within at hw ⊢
  omega

private theorem readLE_zero_of_all_zero (m' : Memory) (base : Nat) :
    ∀ w, (∀ i < w, m' (addr (base + i)) = 0#8) → readLE m' base w = 0
  | 0, _ => rfl
  | w + 1, hz => by
    have h0 : m' (addr base) = 0#8 := by simpa using hz 0 (Nat.zero_lt_succ w)
    have hbyte : (byteAt m' base).toNat = 0 := by
      change (⟨m' (addr base)⟩ : UInt8).toNat = 0
      rw [h0]
      rfl
    have hrest : readLE m' (base + 1) w = 0 :=
      readLE_zero_of_all_zero m' (base + 1) w fun i hi => by
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using hz (1 + i) (by omega)
    unfold readLE
    rw [hbyte, hrest]

/-- Connect `result` to `expectedDeltas a.n` (`EthLib.Consensus.Transition.EpochRewards`
`Array.replicate n 0` of `Gwei`). -/
theorem result_holds_expectedDeltas {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (hres : result m a status m') :
    listOffset m' a.list = 24 ∧
    listCount m' a.list = (expectedDeltas a.n).size ∧
    ∀ i : Fin (expectedDeltas a.n).size,
      HoldsU64 m' (a.list + 24 + 8 * i.val) (expectedDeltas a.n)[i].toNat := by
  rcases hres with ⟨hoff, hcnt, hzero⟩
  refine ⟨hoff, by simpa [expectedDeltas, Array.size_replicate] using hcnt, fun i => ?_⟩
  have hi : i.val < a.n := by simpa [expectedDeltas, Array.size_replicate] using i.isLt
  have hval : (expectedDeltas a.n)[i].toNat = 0 := by
    change ((Array.replicate a.n (0 : EthLib.Consensus.Gwei))[i.val]'(by simpa [Array.size_replicate] using hi)).toNat = 0
    rw [Array.getElem_replicate]
    rfl
  rw [hval]
  refine ⟨by decide, ?_⟩
  change readLE m' (a.list + 24 + 8 * i.val) 8 = 0
  apply readLE_zero_of_all_zero
  intro j hj
  have hidx : 8 * i.val + j < 8 * a.n := by omega
  simpa [Nat.add_assoc] using hzero (8 * i.val + j) hidx

/-- Function contract for `lantern_zero_deltas` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_zero_deltas"
  entry := entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := ["lantern_zero"]
  effects := fun _ _ _ effs => effs = []
  stackBound
    | .x86_64, _, _ => 8
    | .arm64, _, _ => 0
    | .riscv64, _, _ => 0

end Lantern.Reference.ZeroDeltas

