import EthLib.Consensus.ForkChoice.Handlers
import LanternReference.Common
import LanternReference.U256Lo

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_is_valid_terminal_pow_block` (`docs/reference/fork-choice.md`,
`EthLib.Consensus.ForkChoice.Handlers.isValidTerminalPowBlock`).

Role: L1. Calls `lantern_u256_lo` twice (`bellatrix` × `mainnet`/`minimal`).
Status `LANTERN_OK` (0) always.
Arguments: `(block, parent, config, out)` where `block` and `parent` point to 96-byte
`PowBlock` buffers, `config` points to a 1928-byte `Config` buffer, and `out` points to an
8-byte `u64` output buffer (`1` or `0`).
-/
namespace Lantern.Reference.IsValidTerminalPowBlock

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- ABI arguments of `lantern_is_valid_terminal_pow_block(block, parent, config, out)`. -/
structure Args where
  block : Nat
  parent : Nat
  config : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Pointer arguments in core ABI order (`block`, `parent`, `config`, `out`). -/
def argsList (a : Args) : List Nat := [a.block, a.parent, a.config, a.out]

/-- Byte size of a `PowBlock` buffer (`include/lantern.inc`: `POW_BLOCK_BYTES = 96`). -/
def powBlockBytes : Nat := 96

/-- Byte offset of `PowBlock.total_difficulty` (`include/types.inc`: `64`). -/
def powBlockTotalDifficultyOffset : Nat := 64

/-- Byte size of a `Config` buffer (`include/lantern.inc`: `CONFIG_SIZE = 1928`). -/
def configSize : Nat := 1928

/-- Byte offset of `Config.TERMINAL_TOTAL_DIFFICULTY` (`include/lantern.inc`: `952`). -/
def terminalTotalDifficultyOffset : Nat := 952

/-- Callee arguments for `block.total_difficulty < TERMINAL_TOTAL_DIFFICULTY`. -/
def blockU256Args (a : Args) : U256Lo.Args :=
  ⟨a.block + powBlockTotalDifficultyOffset, a.config + terminalTotalDifficultyOffset⟩

/-- Callee arguments for `parent.total_difficulty < TERMINAL_TOTAL_DIFFICULTY`. -/
def parentU256Args (a : Args) : U256Lo.Args :=
  ⟨a.parent + powBlockTotalDifficultyOffset, a.config + terminalTotalDifficultyOffset⟩

/-- Construct an `EthLib.Consensus.PowBlock` from memory at `p`. -/
def powBlockAt (m : Memory) (p : Nat) : EthLib.Consensus.PowBlock where
  blockHash := Vector.replicate 32 0
  parentHash := Vector.replicate 32 0
  totalDifficulty := U256Lo.u256At m (p + powBlockTotalDifficultyOffset)

/-- Construct an `EthLib.Consensus.Config` carrying `TERMINAL_TOTAL_DIFFICULTY` from memory at `cfg`. -/
def configAt (m : Memory) (cfg : Nat) : EthLib.Consensus.Config :=
  { EthLib.Consensus.Config.mainnet with
    TERMINAL_TOTAL_DIFFICULTY := U256Lo.u256At m (cfg + terminalTotalDifficultyOffset) }

/-- EthLib reference boolean for `lantern_is_valid_terminal_pow_block`. -/
def expectedValid (m : Memory) (a : Args) : Bool :=
  EthLib.Consensus.isValidTerminalPowBlock
    (configAt m a.config) (powBlockAt m a.block) (powBlockAt m a.parent)

theorem expectedValid_eq_u256Lo (m : Memory) (a : Args) :
    expectedValid m a = ((!U256Lo.u256Lo m (blockU256Args a)) && U256Lo.u256Lo m (parentU256Args a)) := by
  have h1 : (configAt m a.config).TERMINAL_TOTAL_DIFFICULTY =
      U256Lo.u256At m (a.config + terminalTotalDifficultyOffset) := rfl
  have h2 : (powBlockAt m a.block).totalDifficulty =
      U256Lo.u256At m (a.block + powBlockTotalDifficultyOffset) := rfl
  have h3 : (powBlockAt m a.parent).totalDifficulty =
      U256Lo.u256At m (a.parent + powBlockTotalDifficultyOffset) := rfl
  have hL : expectedValid m a =
      (decide (U256Lo.u256At m (a.config + terminalTotalDifficultyOffset) ≤
          U256Lo.u256At m (a.block + powBlockTotalDifficultyOffset)) &&
        decide (U256Lo.u256At m (a.parent + powBlockTotalDifficultyOffset) <
          U256Lo.u256At m (a.config + terminalTotalDifficultyOffset))) := by
    simp only [expectedValid, EthLib.Consensus.isValidTerminalPowBlock, h1, h2, h3]
  rw [hL]
  unfold U256Lo.u256Lo blockU256Args parentU256Args
  by_cases hb : U256Lo.u256At m (a.block + powBlockTotalDifficultyOffset) <
      U256Lo.u256At m (a.config + terminalTotalDifficultyOffset)
  · have hle : ¬ (U256Lo.u256At m (a.config + terminalTotalDifficultyOffset) ≤
        U256Lo.u256At m (a.block + powBlockTotalDifficultyOffset)) := BitVec.not_le.mpr hb
    simp only [hb, hle, decide_true, decide_false, Bool.not_true, Bool.false_and]
  · have hle : U256Lo.u256At m (a.config + terminalTotalDifficultyOffset) ≤
        U256Lo.u256At m (a.block + powBlockTotalDifficultyOffset) := BitVec.not_lt.mp hb
    simp only [hb, hle, decide_true, decide_false, Bool.not_false, Bool.true_and]

/-- Caller must:
- `block` and `parent` are 8-byte aligned, non-wrapping 96-byte `PowBlock` buffers.
- `config` is an 8-byte aligned, non-wrapping 1928-byte `Config` buffer.
- `out` is an 8-byte aligned, non-wrapping 8-byte `u64` output buffer.
- `out` is byte-disjoint from `block`, `parent`, and `config`. -/
def entry (_m : Memory) (a : Args) : Prop :=
  a.block % 8 = 0 ∧ Fits a.block powBlockBytes ∧
  a.parent % 8 = 0 ∧ Fits a.parent powBlockBytes ∧
  a.config % 8 = 0 ∧ Fits a.config configSize ∧
  a.out % 8 = 0 ∧ Fits a.out 8 ∧
  Apart a.out 8 a.block powBlockBytes ∧
  Apart a.out 8 a.parent powBlockBytes ∧
  Apart a.out 8 a.config configSize

/-- Declared readable footprint: the `block`, `parent`, and `config` buffers. -/
def readable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.block powBlockBytes p ∨
  Within a.parent powBlockBytes p ∨
  Within a.config configSize p

/-- Declared writable footprint: the 8-byte `out` buffer. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 8 p

/-- Reference behaviour: always returns `LANTERN_OK` (0) and writes `1` or `0` matching
`EthLib.Consensus.ForkChoice.Handlers.isValidTerminalPowBlock` as an 8-byte little-endian `u64`
to `out`. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧
  HoldsU64 m' a.out (if expectedValid m a then 1 else 0)

/-- Function contract for `lantern_is_valid_terminal_pow_block` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_is_valid_terminal_pow_block"
  entry := entry
  readable := readable
  writable := writable
  state _ _ _ := False
  resourceFootprint _ _ _ := False
  result := result
  sufficient _ _ := True
  secret _ _ _ := False
  callees := ["lantern_u256_lo"]
  effects _ _ _ effs := effs = []
  stackBound
    | .x86_64, _, _ => 72
    | .arm64, _, _ => 64
    | .riscv64, _, _ => 64

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ _ h
  rw [h.1]
  decide

/-! ### Callee Precondition & Memory-Agreement Helpers -/

theorem blockU256Args_entry {m : Memory} {a : Args} (hent : entry m a) :
    U256Lo.entry m (blockU256Args a) := by
  rcases hent with ⟨hb8, hbfit, _, _, hc8, hcfit, _⟩
  unfold Fits powBlockBytes at hbfit
  unfold Fits configSize at hcfit
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (a.block + powBlockTotalDifficultyOffset) % 8 = 0
    unfold powBlockTotalDifficultyOffset; omega
  · unfold Fits blockU256Args powBlockTotalDifficultyOffset; dsimp only; omega
  · change (a.config + terminalTotalDifficultyOffset) % 8 = 0
    unfold terminalTotalDifficultyOffset; omega
  · unfold Fits blockU256Args terminalTotalDifficultyOffset; dsimp only; omega

theorem parentU256Args_entry {m : Memory} {a : Args} (hent : entry m a) :
    U256Lo.entry m (parentU256Args a) := by
  rcases hent with ⟨_, _, hp8, hpfit, hc8, hcfit, _⟩
  unfold Fits powBlockBytes at hpfit
  unfold Fits configSize at hcfit
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (a.parent + powBlockTotalDifficultyOffset) % 8 = 0
    unfold powBlockTotalDifficultyOffset; omega
  · unfold Fits parentU256Args powBlockTotalDifficultyOffset; dsimp only; omega
  · change (a.config + terminalTotalDifficultyOffset) % 8 = 0
    unfold terminalTotalDifficultyOffset; omega
  · unfold Fits parentU256Args terminalTotalDifficultyOffset; dsimp only; omega

theorem blockU256Args_readable {m : Memory} {a : Args} (hent : entry m a) {p : Address}
    (hr : U256Lo.readable m (blockU256Args a) p) :
    readable m a p := by
  rcases hent with ⟨_, hbfit, _, _, _, hcfit, _⟩
  unfold Fits powBlockBytes at hbfit
  unfold Fits configSize at hcfit
  rcases hr with hb | hc
  · left
    unfold Within blockU256Args powBlockTotalDifficultyOffset at hb
    unfold Within powBlockBytes; dsimp only at hb ⊢; omega
  · right; right
    unfold Within blockU256Args terminalTotalDifficultyOffset at hc
    unfold Within configSize; dsimp only at hc ⊢; omega

theorem parentU256Args_readable {m : Memory} {a : Args} (hent : entry m a) {p : Address}
    (hr : U256Lo.readable m (parentU256Args a) p) :
    readable m a p := by
  rcases hent with ⟨_, _, _, hpfit, _, hcfit, _⟩
  unfold Fits powBlockBytes at hpfit
  unfold Fits configSize at hcfit
  rcases hr with hp | hc
  · right; left
    unfold Within parentU256Args powBlockTotalDifficultyOffset at hp
    unfold Within powBlockBytes; dsimp only at hp ⊢; omega
  · right; right
    unfold Within parentU256Args terminalTotalDifficultyOffset at hc
    unfold Within configSize; dsimp only at hc ⊢; omega

theorem u256At_eq_of_agree {m₁ m₂ : Memory} {p : Nat} (hfit : Fits p 32)
    (h : ∀ q, Within p 32 q → m₁ q = m₂ q) :
    U256Lo.u256At m₁ p = U256Lo.u256At m₂ p := by
  have hv : (Vector.ofFn fun i : Fin 32 => byteAt m₁ (p + i.val)) =
      (Vector.ofFn fun i : Fin 32 => byteAt m₂ (p + i.val)) := by
    apply congrArg Vector.ofFn
    funext i
    unfold byteAt
    congr 1
    apply h
    unfold Fits at hfit
    unfold Within addr
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  simp only [U256Lo.u256At, hv]

theorem expectedValid_eq_of_agree {m₁ m₂ : Memory} {a : Args} (hent : entry m₁ a)
    (h : ∀ q, readable m₁ a q → m₁ q = m₂ q) :
    expectedValid m₁ a = expectedValid m₂ a := by
  have hb_fit : Fits (a.block + powBlockTotalDifficultyOffset) 32 := (blockU256Args_entry hent).2.1
  have hp_fit : Fits (a.parent + powBlockTotalDifficultyOffset) 32 := (parentU256Args_entry hent).2.1
  have hc_fit : Fits (a.config + terminalTotalDifficultyOffset) 32 := (blockU256Args_entry hent).2.2.2
  have hb_eq : U256Lo.u256At m₁ (a.block + powBlockTotalDifficultyOffset) =
      U256Lo.u256At m₂ (a.block + powBlockTotalDifficultyOffset) :=
    u256At_eq_of_agree hb_fit fun q hq => h q (blockU256Args_readable hent (Or.inl hq))
  have hp_eq : U256Lo.u256At m₁ (a.parent + powBlockTotalDifficultyOffset) =
      U256Lo.u256At m₂ (a.parent + powBlockTotalDifficultyOffset) :=
    u256At_eq_of_agree hp_fit fun q hq => h q (parentU256Args_readable hent (Or.inl hq))
  have hc_eq : U256Lo.u256At m₁ (a.config + terminalTotalDifficultyOffset) =
      U256Lo.u256At m₂ (a.config + terminalTotalDifficultyOffset) :=
    u256At_eq_of_agree hc_fit fun q hq => h q (blockU256Args_readable hent (Or.inr hq))
  have h1 : (configAt m₁ a.config).TERMINAL_TOTAL_DIFFICULTY =
      (configAt m₂ a.config).TERMINAL_TOTAL_DIFFICULTY := hc_eq
  have h2 : (powBlockAt m₁ a.block).totalDifficulty =
      (powBlockAt m₂ a.block).totalDifficulty := hb_eq
  have h3 : (powBlockAt m₁ a.parent).totalDifficulty =
      (powBlockAt m₂ a.parent).totalDifficulty := hp_eq
  unfold expectedValid EthLib.Consensus.isValidTerminalPowBlock
  rw [h1, h2, h3]

end Lantern.Reference.IsValidTerminalPowBlock
