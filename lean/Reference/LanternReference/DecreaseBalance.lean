import EthLib.Consensus.Mutators
import EthLib.Base.Proofs.Uint64
import LanternReference.Common

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_decrease_balance` (`docs/reference/helpers.md`,
`EthLib.Consensus.decreaseBalance`).

Role: L1. Calls `lantern_saturating_sub` (`<fork>.o`, phase0..gloas × 2 presets).
Status `LANTERN_OK` (0) always.
Arguments: `(state, index, delta)` where `state` points to a `BeaconState` buffer,
`index` points to an 8-byte `u64` validator index below `state.balances.count`, and
`delta` points to an 8-byte `u64` Gwei delta.
-/
namespace Lantern.Reference.DecreaseBalance

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- ABI and preset arguments of `lantern_decrease_balance(state, index, delta)`. -/
structure Args where
  preset : Preset
  state : Nat
  index : Nat
  delta : Nat
  deriving DecidableEq, Repr

/-- Pointer arguments in core ABI order (`state`, `index`, `delta`). -/
def argsList (a : Args) : List Nat := [a.state, a.index, a.delta]

/-- Map `Lantern.Models.Preset` to `EthLib.Consensus.Preset`. -/
def toEthLibPreset : Preset → EthLib.Consensus.Preset
  | .mainnet => EthLib.Consensus.Preset.mainnet
  | .minimal => EthLib.Consensus.Preset.minimal

/-- Byte offset of `BeaconState.balances` `PartRef` (`BeaconState_balances` in
`include/lantern.inc`), invariant across all 8 forks (`phase0`..`gloas`) and
parameterized by preset. -/
def balancesOffset : Preset → Nat
  | .mainnet => 0x80138
  | .minimal => 0x1138

/-- Minimum fixed-part byte size of a valid `BeaconState` (`phase0` fixed size,
covering the `balances` `PartRef` at `[balancesOffset p, balancesOffset p + 16)`). -/
def beaconStateMinBytes : Preset → Nat
  | .mainnet => 0x2901e8
  | .minimal => 0x1be8

/-- Byte offset of the `balances` part within the `BeaconState` buffer. -/
def balancesPartOffset (m : Memory) (a : Args) : Nat :=
  u64At m (a.state + balancesOffset a.preset)

/-- Number of entries in `state.balances` (`PartRef.count` at `balancesOffset + 8`). -/
def balancesCount (m : Memory) (a : Args) : Nat :=
  u64At m (a.state + balancesOffset a.preset + 8)

/-- Address of `state.balances[i]` in memory. -/
def balanceAddr (m : Memory) (a : Args) (i : Nat) : Nat :=
  a.state + balancesPartOffset m a + 8 * i

/-- Address of `state.balances[index]` in memory. -/
def targetBalanceAddr (m : Memory) (a : Args) : Nat :=
  balanceAddr m a (u64At m a.index)

private theorem readLE_lt (m : Memory) (a : Nat) : ∀ w, readLE m a w < 256 ^ w
  | 0 => by simp [readLE]
  | w + 1 => by
    have ih := readLE_lt m (a + 1) w
    have hb : (byteAt m a).toNat < 256 := (byteAt m a).toBitVec.isLt
    simp only [readLE, Nat.pow_succ]
    omega

theorem u64At_lt (m : Memory) (a : Nat) : u64At m a < 2 ^ 64 := by
  have h := readLE_lt m a 8
  have e : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  rwa [e] at h

/-- Construct an `EthLib.Consensus.BeaconState (toEthLibPreset p) .glamsterdam` from
memory at `a`, populating `balances` from the `balances` `PartRef`. -/
def stateAt (p : Preset) (m : Memory) (a : Nat) :
    EthLib.Consensus.BeaconState (toEthLibPreset p) .glamsterdam where
  genesisTime := 0
  genesisValidatorsRoot := Vector.replicate 32 0
  slot := 0
  forkVersions := ⟨Vector.replicate 4 0, Vector.replicate 4 0, 0⟩
  latestBlockHeader := ⟨0, 0, Vector.replicate 32 0, Vector.replicate 32 0, Vector.replicate 32 0⟩
  blockRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  stateRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  historicalRoots := ⟨#[], by simp⟩
  eth1Data := fun _ => ⟨Vector.replicate 32 0, 0, Vector.replicate 32 0⟩
  eth1DataVotes := fun _ => ⟨#[], by simp⟩
  eth1DepositIndex := fun _ => 0
  validators := .ofData #[] (by rfl)
  balances := ⟨Array.ofFn fun i : Fin (u64At m (a + balancesOffset p + 8)) =>
    UInt64.ofNat (u64At m (a + u64At m (a + balancesOffset p) + 8 * i.val)), by rfl⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨#[], by rfl⟩
  currentEpochParticipation := fun _ => ⟨#[], by rfl⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨#[], by rfl⟩
  currentSyncCommittee := fun _ => .of (EthLib.Consensus.SyncCommittee.empty _)
  nextSyncCommittee := fun _ => .of (EthLib.Consensus.SyncCommittee.empty _)
  latestExecutionPayloadHeader := fun h => absurd h (by decide)
  latestBlockHash := fun _ => Vector.replicate 32 0
  nextWithdrawalIndex := fun _ => 0
  nextWithdrawalValidatorIndex := fun _ => 0
  historicalSummaries := fun _ => ⟨#[], by simp⟩
  depositRequestsStartIndex := fun _ => 0
  depositBalanceToConsume := fun _ => 0
  exitBalanceToConsume := fun _ => 0
  earliestExitEpoch := fun _ => 0
  consolidationBalanceToConsume := fun _ => 0
  earliestConsolidationEpoch := fun _ => 0
  pendingDeposits := fun _ => ⟨#[], by rfl⟩
  pendingPartialWithdrawals := fun _ => ⟨#[], by rfl⟩
  pendingConsolidations := fun _ => ⟨#[], by rfl⟩
  proposerLookahead := fun _ => Vector.replicate _ 0
  builders := fun _ => ⟨#[]⟩
  nextWithdrawalBuilderIndex := fun _ => 0
  executionPayloadAvailability := fun _ => ⟨Vector.replicate _ false⟩
  builderPendingPayments := fun _ => .ofVector (Vector.replicate _ EthLib.Consensus.BuilderPendingPayment.empty)
  builderPendingWithdrawals := fun _ => ⟨#[]⟩
  latestExecutionPayloadBid := fun _ =>
    { parentBlockHash := Vector.replicate 32 0
      parentBlockRoot := Vector.replicate 32 0
      blockHash := Vector.replicate 32 0
      prevRandao := Vector.replicate 32 0
      feeRecipient := Vector.replicate 20 0
      gasLimit := 0
      builderIndex := 0
      slot := 0
      value := 0
      executionPayment := 0
      blobKzgCommitments := ⟨#[], by cases p <;> decide⟩
      executionRequestsRoot := Vector.replicate 32 0
      inclusionListBits := fun h => absurd h (by decide) }
  payloadExpectedWithdrawals := fun _ => ⟨#[], by cases p <;> decide⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))

private theorem stateAt_balances (p : Preset) (m : Memory) (a : Nat) :
    (stateAt p m a).balances.data =
      Array.ofFn fun i : Fin (u64At m (a + balancesOffset p + 8)) =>
        UInt64.ofNat (u64At m (a + u64At m (a + balancesOffset p) + 8 * i.val)) := rfl

/-- EthLib reference transition: `EthLib.Consensus.decreaseBalance`. -/
def expectedState (m : Memory) (a : Args) :
    Except EthLib.Consensus.AccessorError
      (EthLib.Consensus.BeaconState (toEthLibPreset a.preset) .glamsterdam) :=
  EthLib.Consensus.decreaseBalance (stateAt a.preset m a.state)
    (UInt64.ofNat (u64At m a.index)) (UInt64.ofNat (u64At m a.delta))

theorem expectedState_ok {m : Memory} {a : Args}
    (hidx : u64At m a.index < balancesCount m a) :
    ∃ s', expectedState m a = .ok s' ∧
      s'.balances.data.size = balancesCount m a ∧
      ∀ (i : Nat) (hi : i < s'.balances.data.size),
        s'.balances.data[i].toNat =
          if i = u64At m a.index then
            u64At m (targetBalanceAddr m a) - u64At m a.delta
          else
            u64At m (balanceAddr m a i) := by
  have hidx_lt : u64At m a.index < 2 ^ 64 := u64At_lt m a.index
  have hdlt_lt : u64At m a.delta < 2 ^ 64 := u64At_lt m a.delta
  have hidxNat : (UInt64.ofNat (u64At m a.index)).toNat = u64At m a.index :=
    UInt64.toNat_ofNat_of_lt' hidx_lt
  have hdltNat : (UInt64.ofNat (u64At m a.delta)).toNat = u64At m a.delta :=
    UInt64.toNat_ofNat_of_lt' hdlt_lt
  have hsz : (stateAt a.preset m a.state).balances.data.size = balancesCount m a := by
    rw [stateAt_balances, Array.size_ofFn]
    rfl
  have hinside : (UInt64.ofNat (u64At m a.index)).toNat < (stateAt a.preset m a.state).balances.data.size := by
    rw [hidxNat, hsz]; exact hidx
  have hgetElem : (stateAt a.preset m a.state).balances.data[(UInt64.ofNat (u64At m a.index)).toNat]? =
      some (UInt64.ofNat (u64At m (targetBalanceAddr m a))) := by
    rw [stateAt_balances]
    have hinside2 : (UInt64.ofNat (u64At m a.index)).toNat <
        (Array.ofFn fun i : Fin (u64At m (a.state + balancesOffset a.preset + 8)) =>
          UInt64.ofNat (u64At m (a.state + u64At m (a.state + balancesOffset a.preset) + 8 * i.val))).size := by
      rw [Array.size_ofFn, hidxNat]; exact hidx
    rw [Array.getElem?_eq_getElem hinside2]
    simp only [Array.getElem_ofFn, hidxNat, targetBalanceAddr, balanceAddr,
      balancesPartOffset]
  have hget : EthLib.Consensus.getBalance (stateAt a.preset m a.state) (UInt64.ofNat (u64At m a.index)) =
      .ok (UInt64.ofNat (u64At m (targetBalanceAddr m a))) := by
    unfold EthLib.Consensus.getBalance
    rw [hgetElem]
  have hbal_lt : u64At m (targetBalanceAddr m a) < 2 ^ 64 := u64At_lt m _
  have hbalNat : (UInt64.ofNat (u64At m (targetBalanceAddr m a))).toNat = u64At m (targetBalanceAddr m a) :=
    UInt64.toNat_ofNat_of_lt' hbal_lt
  let newBal := EthLib.Base.Uint64.saturatingSub
    (UInt64.ofNat (u64At m (targetBalanceAddr m a))) (UInt64.ofNat (u64At m a.delta))
  let s' := (stateAt a.preset m a.state).putBalance (UInt64.ofNat (u64At m a.index)).toNat hinside newBal
  have hexp : expectedState m a = .ok s' := by
    unfold expectedState EthLib.Consensus.decreaseBalance
    rw [hget]
    dsimp only [bind, Except.bind]
    unfold EthLib.Consensus.BeaconState.setBalance
    rw [dite_eq_left hinside]
  have hsz' : s'.balances.data.size = balancesCount m a := by
    dsimp only [s', EthLib.Consensus.BeaconState.putBalance]
    rw [Array.size_set, hsz]
  refine ⟨s', hexp, hsz', ?_⟩
  intro i hi
  have hi_bc : i < balancesCount m a := hsz' ▸ hi
  dsimp only [s', EthLib.Consensus.BeaconState.putBalance]
  by_cases heq : i = u64At m a.index
  · subst heq
    have heq' : (UInt64.ofNat (u64At m a.index)).toNat = u64At m a.index := hidxNat
    simp only [Array.getElem_set, heq', ↓reduceIte]
    dsimp only [newBal]
    rw [EthLib.Base.Uint64.toNat_saturatingSub, hbalNat, hdltNat]
  · have hne : (UInt64.ofNat (u64At m a.index)).toNat ≠ i := by rw [hidxNat]; exact Ne.symm heq
    simp only [Array.getElem_set, hne, ↓reduceIte, heq, stateAt_balances, Array.getElem_ofFn,
      balanceAddr, balancesPartOffset]
    exact UInt64.toNat_ofNat_of_lt' (u64At_lt m _)

/-- Caller must:
- `state` is an 8-byte aligned, non-wrapping `BeaconState` buffer covering its fixed part
  (`Fits state (beaconStateMinBytes a.preset)`).
- `state.balances` `PartRef` points to an 8-byte aligned, non-wrapping `u64` array after
  the fixed part (`beaconStateMinBytes a.preset ≤ balancesPartOffset m a` and
  `Fits (a.state + balancesPartOffset m a) (8 * balancesCount m a)`).
- `index` is an 8-byte aligned, non-wrapping `u64` below `balancesCount m a`.
- `delta` is an 8-byte aligned, non-wrapping `u64`.
- `index` and `delta` are byte-disjoint from `state`'s `balances` array. -/
def entry (m : Memory) (a : Args) : Prop :=
  a.state % 8 = 0 ∧ Fits a.state (beaconStateMinBytes a.preset) ∧
  balancesPartOffset m a % 8 = 0 ∧ beaconStateMinBytes a.preset ≤ balancesPartOffset m a ∧
  Fits (a.state + balancesPartOffset m a) (8 * balancesCount m a) ∧
  a.index % 8 = 0 ∧ Fits a.index 8 ∧ u64At m a.index < balancesCount m a ∧
  a.delta % 8 = 0 ∧ Fits a.delta 8 ∧
  Apart (a.state + balancesPartOffset m a) (8 * balancesCount m a) a.index 8 ∧
  Apart (a.state + balancesPartOffset m a) (8 * balancesCount m a) a.delta 8

/-- Declared readable footprint: the `state` fixed prefix, `state.balances` array,
`index`, and `delta`. -/
def readable (m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.state (beaconStateMinBytes a.preset) p ∨
  Within (a.state + balancesPartOffset m a) (8 * balancesCount m a) p ∨
  Within a.index 8 p ∨
  Within a.delta 8 p

/-- Declared writable footprint: the 8-byte balance entry `state.balances[index]`. -/
def writable (m : Memory) (a : Args) (p : Address) : Prop :=
  Within (targetBalanceAddr m a) 8 p

/-- Portable `state` footprint: the `state` fixed prefix and `state.balances` array. -/
def stateFootprint (m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.state (beaconStateMinBytes a.preset) p ∨
  Within (a.state + balancesPartOffset m a) (8 * balancesCount m a) p

/-- Reference behaviour: always returns `LANTERN_OK` (`0`), updates
`state.balances` to match `EthLib.Consensus.decreaseBalance`, and preserves the
`state` fixed prefix. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧
  (∃ s', expectedState m a = .ok s' ∧
    s'.balances.data.size = balancesCount m a ∧
    ∀ (i : Nat) (hi : i < s'.balances.data.size),
      HoldsU64 m' (balanceAddr m a i) s'.balances.data[i].toNat) ∧
  SameBytes m m' a.state (beaconStateMinBytes a.preset)

/-- Function contract for `lantern_decrease_balance` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_decrease_balance"
  entry := entry
  readable := readable
  writable := writable
  state := stateFootprint
  resourceFootprint _ _ _ := False
  result := result
  sufficient _ _ := True
  secret _ _ _ := False
  callees := ["lantern_saturating_sub"]
  effects _ _ _ effs := effs = []
  stackBound
    | .x86_64, _, _ => 8
    | .arm64, _, _ => 16
    | .riscv64, _, _ => 16

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ _ h
  rw [h.1]
  decide

theorem targetBalanceAddr_mod8 {m : Memory} {a : Args} (hent : entry m a) :
    targetBalanceAddr m a % 8 = 0 := by
  rcases hent with ⟨hs8, _, hbo8, _, _, _, _, _, _, _, _, _⟩
  unfold targetBalanceAddr balanceAddr
  omega

theorem targetBalanceAddr_fits {m : Memory} {a : Args} (hent : entry m a) :
    Fits (targetBalanceAddr m a) 8 := by
  rcases hent with ⟨_, _, _, _, hbalFit, _, _, hidx, _, _, _, _⟩
  unfold Fits at hbalFit ⊢
  unfold targetBalanceAddr balanceAddr
  omega

theorem targetBalanceAddr_apart_delta {m : Memory} {a : Args} (hent : entry m a) :
    Apart (targetBalanceAddr m a) 8 a.delta 8 := by
  rcases hent with ⟨_, _, _, _, _, _, _, hidx, _, _, _, hapD⟩
  unfold Apart at hapD ⊢
  unfold targetBalanceAddr balanceAddr
  omega

theorem targetBalanceAddr_within_balances {m : Memory} {a : Args} (hent : entry m a)
    {p : Address} (hp : Within (targetBalanceAddr m a) 8 p) :
    Within (a.state + balancesPartOffset m a) (8 * balancesCount m a) p := by
  rcases hent with ⟨_, _, _, _, _, _, _, hidx, _, _, _, _⟩
  unfold Within at hp ⊢
  unfold targetBalanceAddr balanceAddr at hp
  omega

theorem result_of_write {m m' : Memory} {a : Args}
    (hent : entry m a)
    (hok : HoldsU64 m' (targetBalanceAddr m a) (u64At m (targetBalanceAddr m a) - u64At m a.delta))
    (hunch : ∀ p, ¬Within (targetBalanceAddr m a) 8 p → m' p = m p) :
    result m a Status.OK m' := by
  have hidx := hent.2.2.2.2.2.2.2.1
  have hbo := hent.2.2.2.1
  have hsFit := hent.2.1
  have hbalFit := hent.2.2.2.2.1
  obtain ⟨s', hexp, hsz, hvals⟩ := expectedState_ok hidx
  refine ⟨rfl, ⟨s', hexp, hsz, fun i hi => ?_⟩, ?_⟩
  · rw [hvals i hi]
    by_cases heq : i = u64At m a.index
    · subst heq
      simp only [↓reduceIte]
      exact hok
    · simp only [heq, ↓reduceIte]
      have hi_bc : i < balancesCount m a := hsz ▸ hi
      have hfiti : Fits (balanceAddr m a i) 8 := by
        unfold Fits at hbalFit ⊢
        unfold balanceAddr
        omega
      refine ⟨u64At_lt m (balanceAddr m a i), ?_⟩
      have hsame : ∀ k < 8, byteAt m' (balanceAddr m a i + k) = byteAt m (balanceAddr m a i + k) := by
        intro k hk
        have hm : m' (addr (balanceAddr m a i + k)) = m (addr (balanceAddr m a i + k)) := by
          apply hunch
          unfold Within addr
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfiti; omega)]
          unfold targetBalanceAddr balanceAddr
          omega
        simp [byteAt, hm]
      have step : ∀ w off, off + w ≤ 8 → readLE m' (balanceAddr m a i + off) w = readLE m (balanceAddr m a i + off) w := by
        intro w
        induction w with
        | zero => intro _ _; rfl
        | succ w ih =>
          intro off hw
          unfold readLE
          rw [hsame off (by omega), show balanceAddr m a i + off + 1 = balanceAddr m a i + (off + 1) by omega,
            ih (off + 1) (by omega)]
      simpa [u64At] using step 8 0 (by omega)
  · intro off hoff
    apply hunch
    unfold Within addr
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hsFit; omega)]
    unfold targetBalanceAddr balanceAddr
    omega

end Lantern.Reference.DecreaseBalance
