import EthLib.Consensus.Builders
import LanternReference.Common
import LanternReference.GetPendingBalanceToWithdrawForBuilder

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_can_builder_cover_bid` (`docs/reference/block-processing.md`,
`EthLib.Consensus.canBuilderCoverBid`).

Role: L1. Calls `lantern_get_pending_balance_to_withdraw_for_builder` (`gloas` × `mainnet`/`minimal`).
Arguments: `(state, builder_index, bid_amount, out)` where `state` points to a `BeaconState`
(`gloas`) buffer, `builder_index` points to an 8-byte `u64`, `bid_amount` points to an 8-byte
`u64` (`Gwei`), and `out` points to an 8-byte `u64` (`1` or `0`).

Behaviour (matching `EthLib.Consensus.canBuilderCoverBid` and the 3-ISA implementations):
- Clears `out` to `0` at entry (`HoldsU64 m' a.out 0` on every error path as well as false ok).
- If `*builder_index ≥ state.builders.count`: returns `LANTERN_INVALID_VALIDATOR_INDEX` (`31`).
- Calls `lantern_get_pending_balance_to_withdraw_for_builder(state, builder_index, &pending)`.
  If it returns `LANTERN_INVALID_OVERFLOW` (`4`), returns `LANTERN_INVALID_OVERFLOW` (`4`).
- Computes `min_balance = MIN_DEPOSIT_AMOUNT + pending`. If `min_balance ≥ 2^64`, returns
  `LANTERN_INVALID_OVERFLOW` (`4`).
- If `state.builders[*builder_index].balance < min_balance`: writes `0` to `out`, returns `LANTERN_OK` (`0`).
- Otherwise writes `1` if `bid_amount ≤ balance - min_balance` else `0` to `out`, returns `LANTERN_OK` (`0`).
-/
namespace Lantern.Reference.CanBuilderCoverBid

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- ABI and preset arguments of
`lantern_can_builder_cover_bid(state, builder_index, bid_amount, out)`. -/
structure Args where
  preset : Preset
  state : Nat
  builderIndex : Nat
  bidAmount : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Pointer arguments in core ABI order (`state`, `builder_index`, `bid_amount`, `out`). -/
def argsList (a : Args) : List Nat :=
  [a.state, a.builderIndex, a.bidAmount, a.out]

/-- Build arguments for the callee `lantern_get_pending_balance_to_withdraw_for_builder`. -/
def toCalleeArgs (a : Args) (tmpOut : Nat) : GetPendingBalanceToWithdrawForBuilder.Args :=
  ⟨a.preset, a.state, a.builderIndex, tmpOut⟩

/-- Map `Lantern.Models.Preset` to `EthLib.Consensus.Preset`. -/
abbrev toEthLibPreset : Preset → EthLib.Consensus.Preset :=
  GetPendingBalanceToWithdrawForBuilder.toEthLibPreset

/-- Byte offset of `BeaconState.builders` `PartRef` (`gloas`, `include/types.inc`). -/
def buildersOffset : Preset → Nat
  | .mainnet => 0x29c4f8
  | .minimal => 0x2978

/-- Byte offset of `BeaconState.builders.count` (`gloas`). -/
def buildersCountOffset (p : Preset) : Nat :=
  buildersOffset p + 8

/-- Minimum fixed-part byte span of `BeaconState` covering `builders`,
`builder_pending_payments`, and `builder_pending_withdrawals`. -/
def beaconStateMinBytes (p : Preset) : Nat :=
  GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes p

/-- Size in bytes of one `Builder` record (`Builder__mem` in `include/types.inc`). -/
def builderMemBytes : Nat := 0x60

/-- Byte offset of `Builder.balance` within `Builder`. -/
def builderBalanceOffset : Nat := 0x48

/-- `MIN_DEPOSIT_AMOUNT` (`10^9` Gwei, `include/mainnet/preset.inc` / `include/minimal/preset.inc`). -/
def minDepositAmount : Nat := 1000000000

theorem minDepositAmount_eq_ethlib (p : Preset) :
    minDepositAmount = (toEthLibPreset p).MIN_DEPOSIT_AMOUNT.toNat := by
  cases p <;> decide

/-- Read `*builder_index` from memory. -/
def builderIndexVal (m : Memory) (a : Args) : Nat :=
  u64At m a.builderIndex

/-- Read `*bid_amount` from memory. -/
def bidAmountVal (m : Memory) (a : Args) : Nat :=
  u64At m a.bidAmount

/-- Byte offset of the `builders` part within `BeaconState`. -/
def buildersPartOffset (m : Memory) (a : Args) : Nat :=
  u64At m (a.state + buildersOffset a.preset)

/-- Number of builders in `state.builders` (`PartRef.count`). -/
def buildersCount (m : Memory) (a : Args) : Nat :=
  u64At m (a.state + buildersCountOffset a.preset)

/-- Address of `state.builders[i]` in memory. -/
def builderAddr (m : Memory) (a : Args) (i : Nat) : Nat :=
  a.state + buildersPartOffset m a + builderMemBytes * i

/-- Read `state.builders[i].balance` from memory. -/
def builderBalance (m : Memory) (a : Args) (i : Nat) : Nat :=
  u64At m (builderAddr m a i + builderBalanceOffset)

/-- Byte offset of the `builder_pending_withdrawals` part within `BeaconState`. -/
def withdrawalsPartOffset (m : Memory) (a : Args) : Nat :=
  GetPendingBalanceToWithdrawForBuilder.partOffset m (toCalleeArgs a 0)

/-- Number of entries in `state.builder_pending_withdrawals`. -/
def withdrawalsPartCount (m : Memory) (a : Args) : Nat :=
  GetPendingBalanceToWithdrawForBuilder.partCount m (toCalleeArgs a 0)

/-- Size in bytes of one `BuilderPendingWithdrawal` record. -/
abbrev withdrawalMemBytes : Nat :=
  GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes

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

private def dummyBuilder : EthLib.Consensus.Builder where
  pubkey := ⟨Vector.replicate 48 0⟩
  version := 0
  executionAddress := Vector.replicate 20 0
  balance := 0
  depositEpoch := 0
  withdrawableEpoch := 0

/-- Construct an `EthLib.Consensus.Builder` from memory at `state.builders[i]`. -/
private def builderAt (p : Preset) (m : Memory) (a : Nat) (i : Nat) :
    EthLib.Consensus.Builder :=
  { dummyBuilder with
    balance := UInt64.ofNat
      (u64At m (a + u64At m (a + buildersOffset p) + builderMemBytes * i + builderBalanceOffset)) }

/-- Construct an `EthLib.Consensus.BeaconState (toEthLibPreset p) .glamsterdam` from
memory at `a`, populating `builders`, `builderPendingPayments`, and `builderPendingWithdrawals`. -/
def stateAt (p : Preset) (m : Memory) (a : Nat) :
    EthLib.Consensus.BeaconState (toEthLibPreset p) .glamsterdam :=
  let base := GetPendingBalanceToWithdrawForBuilder.stateAt p m a
  { base with
    builders := fun _ =>
      ⟨Array.ofFn fun i : Fin (u64At m (a + buildersCountOffset p)) => builderAt p m a i.val⟩ }

private theorem stateAt_builders (p : Preset) (m : Memory) (a : Nat) :
    ((stateAt p m a).builders (by decide)).data =
      Array.ofFn fun i : Fin (u64At m (a + buildersCountOffset p)) => builderAt p m a i.val :=
  rfl

private theorem getBuilder_stateAt_none {m : Memory} {a : Args}
    (hge : buildersCount m a ≤ builderIndexVal m a) :
    EthLib.Consensus.getBuilder (stateAt a.preset m a.state) (by decide)
      (UInt64.ofNat (builderIndexVal m a)) =
      .error (.builderIndexOutOfRange (UInt64.ofNat (builderIndexVal m a))) := by
  have hidx_lt : builderIndexVal m a < 2 ^ 64 := u64At_lt m _
  have hidxNat : (UInt64.ofNat (builderIndexVal m a)).toNat = builderIndexVal m a :=
    UInt64.toNat_ofNat_of_lt' hidx_lt
  have hgetElem : ((stateAt a.preset m a.state).builders (by decide)).data[(UInt64.ofNat (builderIndexVal m a)).toNat]? = none := by
    rw [stateAt_builders, Array.getElem?_eq_none_iff, Array.size_ofFn, hidxNat]
    exact hge
  unfold EthLib.Consensus.getBuilder
  rw [hgetElem]

private theorem getBuilder_stateAt_some {m : Memory} {a : Args}
    (hlt : builderIndexVal m a < buildersCount m a) :
    EthLib.Consensus.getBuilder (stateAt a.preset m a.state) (by decide)
      (UInt64.ofNat (builderIndexVal m a)) =
      .ok (builderAt a.preset m a.state (builderIndexVal m a)) := by
  have hidx_lt : builderIndexVal m a < 2 ^ 64 := u64At_lt m _
  have hidxNat : (UInt64.ofNat (builderIndexVal m a)).toNat = builderIndexVal m a :=
    UInt64.toNat_ofNat_of_lt' hidx_lt
  have hinside : (UInt64.ofNat (builderIndexVal m a)).toNat <
      (Array.ofFn fun i : Fin (u64At m (a.state + buildersCountOffset a.preset)) =>
        builderAt a.preset m a.state i.val).size := by
    rw [Array.size_ofFn, hidxNat]; exact hlt
  have hgetElem : ((stateAt a.preset m a.state).builders (by decide)).data[(UInt64.ofNat (builderIndexVal m a)).toNat]? =
      some (builderAt a.preset m a.state (builderIndexVal m a)) := by
    rw [stateAt_builders, Array.getElem?_eq_getElem hinside]
    simp only [Array.getElem_ofFn, hidxNat]
  unfold EthLib.Consensus.getBuilder
  rw [hgetElem]

private theorem getPending_stateAt_eq (m : Memory) (a : Args) :
    EthLib.Consensus.getPendingBalanceToWithdrawForBuilder
        (stateAt a.preset m a.state) (by decide) (UInt64.ofNat (builderIndexVal m a)) =
      EthLib.Consensus.getPendingBalanceToWithdrawForBuilder
        (GetPendingBalanceToWithdrawForBuilder.stateAt a.preset m a.state) (by decide)
        (UInt64.ofNat (GetPendingBalanceToWithdrawForBuilder.builderIndexVal m (toCalleeArgs a 0))) := by
  unfold EthLib.Consensus.getPendingBalanceToWithdrawForBuilder EthLib.Consensus.pendingBuilderTotal
  have hw : ((stateAt a.preset m a.state).builderPendingWithdrawals (by decide)).data =
      ((GetPendingBalanceToWithdrawForBuilder.stateAt a.preset m a.state).builderPendingWithdrawals (by decide)).data := rfl
  have hp : ((stateAt a.preset m a.state).builderPendingPayments (by decide)).elements =
      ((GetPendingBalanceToWithdrawForBuilder.stateAt a.preset m a.state).builderPendingPayments (by decide)).elements := rfl
  have hbi : builderIndexVal m a =
      GetPendingBalanceToWithdrawForBuilder.builderIndexVal m (toCalleeArgs a 0) := rfl
  rw [hw, hp, hbi]

/-- EthLib reference call: `EthLib.Consensus.canBuilderCoverBid`. -/
def ethLibCanCover (m : Memory) (a : Args) :
    Except EthLib.Consensus.AccessorError Bool :=
  EthLib.Consensus.canBuilderCoverBid
    (stateAt a.preset m a.state) (by decide)
    (UInt64.ofNat (builderIndexVal m a))
    (UInt64.ofNat (bidAmountVal m a))

/-- Explicit outcome matching `EthLib.Consensus.canBuilderCoverBid`. -/
inductive ExpectedOutcome
  | invalidIndex
  | overflow
  | ok (covers : Bool)
  deriving DecidableEq, Repr

/-- Pure outcome computed from memory at `a`. -/
def expectedOutcome (m : Memory) (a : Args) : ExpectedOutcome :=
  if buildersCount m a ≤ builderIndexVal m a then
    .invalidIndex
  else
    match GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) with
    | none => .overflow
    | some pending =>
      let minBal := minDepositAmount + pending
      if 2 ^ 64 ≤ minBal then
        .overflow
      else if builderBalance m a (builderIndexVal m a) < minBal then
        .ok false
      else
        .ok (decide (bidAmountVal m a ≤ builderBalance m a (builderIndexVal m a) - minBal))

private theorem ethLibCanCover_invalid_idx {m : Memory} {a : Args}
    (hge : buildersCount m a ≤ builderIndexVal m a) :
    ethLibCanCover m a =
      .error (.builderIndexOutOfRange (UInt64.ofNat (builderIndexVal m a))) := by
  unfold ethLibCanCover EthLib.Consensus.canBuilderCoverBid
  rw [getBuilder_stateAt_none hge]
  rfl

private theorem ethLibCanCover_pending_ov {m : Memory} {a : Args}
    (hlt : builderIndexVal m a < buildersCount m a)
    (hnone : GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) = none) :
    ∃ total, ethLibCanCover m a = .error (.balanceOverflow total) := by
  have hmap := GetPendingBalanceToWithdrawForBuilder.ethLibPendingBalance_eq m (toCalleeArgs a 0)
  unfold GetPendingBalanceToWithdrawForBuilder.ethLibPendingBalance at hmap
  rw [hnone] at hmap
  have hpend :
      EthLib.Consensus.getPendingBalanceToWithdrawForBuilder
          (stateAt a.preset m a.state) (by decide) (UInt64.ofNat (builderIndexVal m a)) =
        .error (.balanceOverflow
          (GetPendingBalanceToWithdrawForBuilder.withdrawalsSuffixSum m (toCalleeArgs a 0) 0
              (GetPendingBalanceToWithdrawForBuilder.partCount m (toCalleeArgs a 0)) +
            GetPendingBalanceToWithdrawForBuilder.paymentsSuffixSum m (toCalleeArgs a 0) 0
              (GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset))) := by
    rw [getPending_stateAt_eq m a]
    cases hc : EthLib.Consensus.getPendingBalanceToWithdrawForBuilder
        (GetPendingBalanceToWithdrawForBuilder.stateAt (toCalleeArgs a 0).preset m (toCalleeArgs a 0).state) (by decide)
        (UInt64.ofNat (GetPendingBalanceToWithdrawForBuilder.builderIndexVal m (toCalleeArgs a 0))) with
    | ok v => rw [hc] at hmap; cases hmap
    | error e =>
      rw [hc] at hmap
      simp only [Except.map] at hmap
      have he := Except.error.inj hmap
      subst he
      exact hc
  exact ⟨_, by
    unfold ethLibCanCover EthLib.Consensus.canBuilderCoverBid
    rw [getBuilder_stateAt_some hlt]
    simp only [bind, Except.bind, hpend]
    rfl⟩

private theorem ethLibCanCover_of_pending_some {m : Memory} {a : Args} {pending : Nat}
    (hlt : builderIndexVal m a < buildersCount m a)
    (hsome : GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) = some pending) :
    ethLibCanCover m a =
      if 2 ^ 64 ≤ minDepositAmount + pending then
        .error (.arith .overflow)
      else if builderBalance m a (builderIndexVal m a) < minDepositAmount + pending then
        .ok false
      else
        .ok (decide (bidAmountVal m a ≤ builderBalance m a (builderIndexVal m a) - (minDepositAmount + pending))) := by
  have hmap := GetPendingBalanceToWithdrawForBuilder.ethLibPendingBalance_eq m (toCalleeArgs a 0)
  unfold GetPendingBalanceToWithdrawForBuilder.ethLibPendingBalance at hmap
  rw [hsome] at hmap
  have hpend_pair :
      ∃ v : EthLib.Consensus.Gwei,
        EthLib.Consensus.getPendingBalanceToWithdrawForBuilder
          (stateAt a.preset m a.state) (by decide) (UInt64.ofNat (builderIndexVal m a)) = .ok v ∧
        v.toNat = pending := by
    cases hc : EthLib.Consensus.getPendingBalanceToWithdrawForBuilder
        (GetPendingBalanceToWithdrawForBuilder.stateAt (toCalleeArgs a 0).preset m (toCalleeArgs a 0).state) (by decide)
        (UInt64.ofNat (GetPendingBalanceToWithdrawForBuilder.builderIndexVal m (toCalleeArgs a 0))) with
    | error e => rw [hc] at hmap; cases hmap
    | ok v =>
      rw [hc] at hmap
      simp only [Except.map, Except.ok.injEq] at hmap
      exact ⟨v, by rw [getPending_stateAt_eq m a]; exact hc, hmap⟩
  obtain ⟨v, hpend, hv_toNat⟩ := hpend_pair
  have hpend_lt : pending < 2 ^ 64 := by rw [← hv_toNat]; exact v.toBitVec.isLt
  unfold ethLibCanCover EthLib.Consensus.canBuilderCoverBid
  rw [getBuilder_stateAt_some hlt]
  simp only [bind, Except.bind, hpend]
  unfold EthLib.Consensus.liftArith EthLib.Base.Uint64.addChecked Except.mapError
  have hmin_lt : (toEthLibPreset a.preset).MIN_DEPOSIT_AMOUNT.toNat = minDepositAmount :=
    (minDepositAmount_eq_ethlib a.preset).symm
  have hbal_lt : builderBalance m a (builderIndexVal m a) < 2 ^ 64 := u64At_lt m _
  have hbid_lt : bidAmountVal m a < 2 ^ 64 := u64At_lt m _
  have hbal_eq : (builderAt a.preset m a.state (builderIndexVal m a)).balance.toNat =
      builderBalance m a (builderIndexVal m a) :=
    UInt64.toNat_ofNat_of_lt' hbal_lt
  have hbid_eq : (UInt64.ofNat (bidAmountVal m a)).toNat = bidAmountVal m a :=
    UInt64.toNat_ofNat_of_lt' hbid_lt
  rw [hmin_lt, hv_toNat]
  by_cases hov : 2 ^ 64 ≤ minDepositAmount + pending
  · have hnot : ¬ (minDepositAmount + pending < 2 ^ 64) := by omega
    simp [hov, hnot]
  · have hlt2 : minDepositAmount + pending < 2 ^ 64 := by omega
    simp only [hov, hlt2, ↓reduceIte, pure, Except.pure]
    have hsum_toNat : ((toEthLibPreset a.preset).MIN_DEPOSIT_AMOUNT + v).toNat =
        minDepositAmount + pending := by
      rw [UInt64.toNat_add, hmin_lt, hv_toNat, Nat.mod_eq_of_lt hlt2]
    have hlt_iff :
        (builderAt a.preset m a.state (builderIndexVal m a)).balance <
          (toEthLibPreset a.preset).MIN_DEPOSIT_AMOUNT + v ↔
          builderBalance m a (builderIndexVal m a) < minDepositAmount + pending := by
      change (builderAt a.preset m a.state (builderIndexVal m a)).balance.toNat <
        ((toEthLibPreset a.preset).MIN_DEPOSIT_AMOUNT + v).toNat ↔ _
      rw [hbal_eq, hsum_toNat]
    by_cases hblt : builderBalance m a (builderIndexVal m a) < minDepositAmount + pending
    · have h1 := hlt_iff.mpr hblt
      simp [hblt, h1]
    · have h1 : ¬ ((builderAt a.preset m a.state (builderIndexVal m a)).balance <
          (toEthLibPreset a.preset).MIN_DEPOSIT_AMOUNT + v) := by
        rw [hlt_iff]; exact hblt
      simp only [hblt, h1, ↓reduceIte]
      have hsub_toNat :
          ((builderAt a.preset m a.state (builderIndexVal m a)).balance -
            ((toEthLibPreset a.preset).MIN_DEPOSIT_AMOUNT + v)).toNat =
            builderBalance m a (builderIndexVal m a) - (minDepositAmount + pending) := by
        rw [UInt64.toNat_sub_of_le]
        · rw [hbal_eq, hsum_toNat]
        · change ((toEthLibPreset a.preset).MIN_DEPOSIT_AMOUNT + v).toNat ≤
            (builderAt a.preset m a.state (builderIndexVal m a)).balance.toNat
          rw [hbal_eq, hsum_toNat]; omega
      have hle_iff :
          decide (UInt64.ofNat (bidAmountVal m a) ≤
            (builderAt a.preset m a.state (builderIndexVal m a)).balance -
              ((toEthLibPreset a.preset).MIN_DEPOSIT_AMOUNT + v)) =
            decide (bidAmountVal m a ≤ builderBalance m a (builderIndexVal m a) - (minDepositAmount + pending)) := by
        have hle : UInt64.ofNat (bidAmountVal m a) ≤
            (builderAt a.preset m a.state (builderIndexVal m a)).balance -
              ((toEthLibPreset a.preset).MIN_DEPOSIT_AMOUNT + v) ↔
            bidAmountVal m a ≤ builderBalance m a (builderIndexVal m a) - (minDepositAmount + pending) := by
          change (UInt64.ofNat (bidAmountVal m a)).toNat ≤
            ((builderAt a.preset m a.state (builderIndexVal m a)).balance -
              ((toEthLibPreset a.preset).MIN_DEPOSIT_AMOUNT + v)).toNat ↔ _
          rw [hbid_eq, hsub_toNat]
        simp [hle]
      rw [hle_iff]

/-- Caller must:
- `state` is an 8-byte aligned, non-wrapping `BeaconState` (`gloas`) buffer covering its
  fixed prefix through `builder_pending_withdrawals` (`Fits a.state (beaconStateMinBytes a.preset)`).
- `state.builders` `PartRef` has 8-byte aligned offset `>= beaconStateMinBytes a.preset` and
  `Fits (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a)`.
- `state.builder_pending_withdrawals` `PartRef` has 8-byte aligned offset `>= beaconStateMinBytes a.preset`
  and `Fits (a.state + withdrawalsPartOffset m a) (withdrawalMemBytes * withdrawalsPartCount m a)`.
- `builderIndex`, `bidAmount`, and `out` are 8-byte aligned, non-wrapping 8-byte `u64` pointers.
- `out` is byte-disjoint from `state`'s fixed prefix, `state.builders`, `state.builder_pending_withdrawals`,
  `builderIndex`, and `bidAmount`. -/
def entry (m : Memory) (a : Args) : Prop :=
  a.state % 8 = 0 ∧ Fits a.state (beaconStateMinBytes a.preset) ∧
  buildersPartOffset m a % 8 = 0 ∧ beaconStateMinBytes a.preset ≤ buildersPartOffset m a ∧
  Fits (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) ∧
  withdrawalsPartOffset m a % 8 = 0 ∧ beaconStateMinBytes a.preset ≤ withdrawalsPartOffset m a ∧
  Fits (a.state + withdrawalsPartOffset m a) (withdrawalMemBytes * withdrawalsPartCount m a) ∧
  a.builderIndex % 8 = 0 ∧ Fits a.builderIndex 8 ∧
  a.bidAmount % 8 = 0 ∧ Fits a.bidAmount 8 ∧
  a.out % 8 = 0 ∧ Fits a.out 8 ∧
  Apart a.out 8 a.state (beaconStateMinBytes a.preset) ∧
  Apart a.out 8 (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) ∧
  Apart a.out 8 (a.state + withdrawalsPartOffset m a) (withdrawalMemBytes * withdrawalsPartCount m a) ∧
  Apart a.out 8 a.builderIndex 8 ∧
  Apart a.out 8 a.bidAmount 8

/-- Declared readable footprint: `state` fixed prefix, `state.builders` array,
`state.builder_pending_withdrawals` array, `builder_index`, and `bid_amount`. -/
def readable (m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.state (beaconStateMinBytes a.preset) p ∨
  Within (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a) p ∨
  Within (a.state + withdrawalsPartOffset m a) (withdrawalMemBytes * withdrawalsPartCount m a) p ∨
  Within a.builderIndex 8 p ∨
  Within a.bidAmount 8 p

/-- Declared writable footprint: the 8-byte `out` buffer. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 8 p

/-- Reference behaviour backed by `EthLib.Consensus.canBuilderCoverBid`:
- `builder_index ≥ state.builders.count`: `LANTERN_INVALID_VALIDATOR_INDEX` (`31`) and `out = 0`.
- Overflow in pending withdrawals or `MIN_DEPOSIT_AMOUNT + pending`: `LANTERN_INVALID_OVERFLOW` (`4`) and `out = 0`.
- Otherwise: `LANTERN_OK` (`0`) and `out` holds `1` or `0`. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  (∃ cover, ethLibCanCover m a = .ok cover ∧
    status = Status.OK ∧ HoldsU64 m' a.out (if cover then 1 else 0)) ∨
  (∃ idx, ethLibCanCover m a = .error (.builderIndexOutOfRange idx) ∧
    status = Status.INVALID_VALIDATOR_INDEX ∧ HoldsU64 m' a.out 0) ∨
  (∃ total, ethLibCanCover m a = .error (.balanceOverflow total) ∧
    status = Status.INVALID_OVERFLOW ∧ HoldsU64 m' a.out 0) ∨
  (ethLibCanCover m a = .error (.arith .overflow) ∧
    status = Status.INVALID_OVERFLOW ∧ HoldsU64 m' a.out 0)

theorem result_eq_expectedOutcome (m : Memory) (a : Args) (status : Nat) (m' : Memory) :
    result m a status m' ↔
      match expectedOutcome m a with
      | .invalidIndex => status = Status.INVALID_VALIDATOR_INDEX ∧ HoldsU64 m' a.out 0
      | .overflow => status = Status.INVALID_OVERFLOW ∧ HoldsU64 m' a.out 0
      | .ok cover => status = Status.OK ∧ HoldsU64 m' a.out (if cover then 1 else 0) := by
  unfold result expectedOutcome
  by_cases hge : buildersCount m a ≤ builderIndexVal m a
  · simp only [hge, ↓reduceIte, ethLibCanCover_invalid_idx hge]
    simp
  · have hlt : builderIndexVal m a < buildersCount m a := Nat.lt_of_not_le hge
    simp only [hge, ↓reduceIte]
    cases htp : GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) with
    | none =>
      obtain ⟨total, hcov⟩ := ethLibCanCover_pending_ov hlt htp
      simp [hcov]
    | some pending =>
      rw [ethLibCanCover_of_pending_some hlt htp]
      by_cases hov : 2 ^ 64 ≤ minDepositAmount + pending
      · simp [hov]
      · by_cases hblt : builderBalance m a (builderIndexVal m a) < minDepositAmount + pending
        · simp [hov, hblt]
        · simp [hov, hblt]

/-- Documented total stack bound per ISA (`112` own + `8` callee on x86-64;
`112` own + `0` callee on ARM64 and RISC-V). -/
def stackBytes : Isa → Nat
  | .x86_64 => 120
  | .arm64 => 112
  | .riscv64 => 112

/-- Readable bytes that affect an observed address or branch. The final bid
comparison is branchless and its amount can remain secret unless it aliases a
public word. -/
inductive PublicByte (m : Memory) (a : Args) : Address → Prop
  | builders {p} : Within (a.state + buildersOffset a.preset) 16 p → PublicByte m a p
  | balance {p} (valid : builderIndexVal m a < buildersCount m a) :
      Within (builderAddr m a (builderIndexVal m a) + builderBalanceOffset) 8 p → PublicByte m a p
  | leaf {p out} :
      GetPendingBalanceToWithdrawForBuilder.ABI.PublicByte m (toCalleeArgs a out) p → PublicByte m a p

private theorem buildersRefWithin (p : Preset) :
    buildersOffset p + 16 ≤ beaconStateMinBytes p := by
  cases p <;> decide

theorem PublicByte.inFootprint {m : Memory} {a : Args} {p : Address} (h : PublicByte m a p) :
    readable m a p := by
  cases h with
  | builders hp =>
    left
    have := buildersRefWithin a.preset
    unfold Within at hp ⊢
    omega
  | balance valid hp =>
    right; left
    have hs := Nat.mul_le_mul_left builderMemBytes (Nat.succ_le_iff.mpr valid)
    rw [Nat.mul_succ] at hs
    unfold Within builderAddr builderBalanceOffset at hp
    unfold Within
    unfold builderMemBytes at hs hp ⊢
    omega
  | leaf hp =>
    rcases hp.inFootprint with hf | hw | hi
    · exact Or.inl hf
    · exact Or.inr (Or.inr (Or.inl hw))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hi)))

structure PublicInputsAgree (m₁ m₂ : Memory) (a : Args) : Prop where
  offset : buildersPartOffset m₁ a = buildersPartOffset m₂ a
  count : buildersCount m₁ a = buildersCount m₂ a
  balance : builderIndexVal m₁ a < buildersCount m₁ a →
    builderBalance m₁ a (builderIndexVal m₁ a) = builderBalance m₂ a (builderIndexVal m₂ a)
  leaf : ∀ out, GetPendingBalanceToWithdrawForBuilder.ABI.PublicInputsAgree m₁ m₂ (toCalleeArgs a out)

private theorem readLE_public {m₁ m₂ : Memory} :
    ∀ n b, Fits b n → (∀ p, Within b n p → m₁ p = m₂ p) →
      readLE m₁ b n = readLE m₂ b n := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro b fit agree
    unfold Fits at fit
    have hb : b < 2 ^ 64 := by omega
    have h := agree (addr b) (by simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]; omega)
    rw [readLE, readLE]
    unfold byteAt
    rw [h, ih (b + 1)]
    · unfold Fits; omega
    · intro p hp
      apply agree
      unfold Within at hp ⊢
      omega

theorem publicInputsAgree {m₁ m₂ : Memory} {a : Args} (valid : entry m₁ a)
    (agree : ∀ p, PublicByte m₁ a p → m₁ p = m₂ p) :
    PublicInputsAgree m₁ m₂ a := by
  obtain ⟨sa, fs, _, _, fb, wa, wr, fw, ia, fi, _, _, oa, fo, os, _, ow, oi, _⟩ := valid
  have leafOut : GetPendingBalanceToWithdrawForBuilder.entry m₁ (toCalleeArgs a a.out) :=
    ⟨sa, fs, wa, wr, fw, ia, fi, oa, fo, os, ow, oi⟩
  have leaf : ∀ out, GetPendingBalanceToWithdrawForBuilder.ABI.PublicInputsAgree m₁ m₂ (toCalleeArgs a out) := by
    intro out
    have same := GetPendingBalanceToWithdrawForBuilder.ABI.publicInputsAgree leafOut
      (fun p hp => agree p (.leaf hp))
    exact ⟨same.index, same.offset, same.count, same.withdrawals, same.payments⟩
  have hf := buildersRefWithin a.preset
  have word (i : Nat) (hi : i + 8 ≤ 16) :
      u64At m₁ (a.state + buildersOffset a.preset + i) =
        u64At m₂ (a.state + buildersOffset a.preset + i) := by
    apply readLE_public 8
    · unfold Fits at fs ⊢; omega
    · intro p hp
      apply agree p ∘ PublicByte.builders
      unfold Within at hp ⊢
      omega
  have off : buildersPartOffset m₁ a = buildersPartOffset m₂ a := word 0 (by decide)
  have cnt : buildersCount m₁ a = buildersCount m₂ a := by
    simpa only [buildersCount, buildersCountOffset, Nat.add_assoc] using word 8 (by decide)
  have ix : builderIndexVal m₁ a = builderIndexVal m₂ a := (leaf 0).index
  refine ⟨off, cnt, ?_, leaf⟩
  intro hvalid
  have addrSame : builderAddr m₁ a (builderIndexVal m₁ a) = builderAddr m₂ a (builderIndexVal m₂ a) := by
    simp only [builderAddr, off, ix]
  unfold builderBalance
  rw [← addrSame]
  apply readLE_public 8
  · have hs := Nat.mul_le_mul_left builderMemBytes (Nat.succ_le_iff.mpr hvalid)
    rw [Nat.mul_succ] at hs
    unfold Fits builderAddr builderBalanceOffset at *
    unfold builderMemBytes at fb hs ⊢
    omega
  · exact fun p hp => agree p (.balance hvalid hp)

theorem pendingOutcome_public {m₁ m₂ : Memory} {a : GetPendingBalanceToWithdrawForBuilder.Args}
    (inputs : GetPendingBalanceToWithdrawForBuilder.ABI.PublicInputsAgree m₁ m₂ a) :
    GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m₁ a =
      GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m₂ a := by
  have hw : ∀ rem idx acc, idx + rem ≤ GetPendingBalanceToWithdrawForBuilder.partCount m₁ a →
      GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m₁ a acc idx rem =
      GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m₂ a acc idx rem := by
    intro rem
    induction rem with
    | zero => intros; rfl
    | succ rem ih =>
      intro idx acc hle
      simp only [GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome]
      have hitem := inputs.withdrawals idx (by omega)
      rw [inputs.index, hitem.1, hitem.2]
      split
      · split
        · exact ih _ _ (by omega)
        · rfl
      · exact ih _ _ (by omega)
  have hp : ∀ rem idx acc, idx + rem ≤ GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset →
      GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m₁ a acc idx rem =
      GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m₂ a acc idx rem := by
    intro rem
    induction rem with
    | zero => intros; rfl
    | succ rem ih =>
      intro idx acc hle
      simp only [GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome]
      have hitem := inputs.payments idx (by omega)
      rw [inputs.index, hitem.1, hitem.2]
      split
      · split
        · exact ih _ _ (by omega)
        · rfl
      · exact ih _ _ (by omega)
  simp only [GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome]
  rw [← inputs.count, hw _ 0 0 (by omega)]
  cases GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m₂ a 0 0
      (GetPendingBalanceToWithdrawForBuilder.partCount m₁ a) with
  | none => rfl
  | some acc => exact hp _ 0 acc (by omega)

/-- Function contract for `lantern_can_builder_cover_bid` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_can_builder_cover_bid"
  entry := entry
  readable := readable
  writable := writable
  state _ _ _ := False
  resourceFootprint _ _ _ := False
  result := result
  sufficient _ _ := True
  secret m a p := ¬PublicByte m a p
  callees := ["lantern_get_pending_balance_to_withdraw_for_builder"]
  effects _ _ _ effs := effs = []
  stackBound isa _ _ := stackBytes isa

theorem spec_result_eq_expectedOutcome (m : Memory) (a : Args) (status : Nat) (m' : Memory) :
    spec.result m a status m' ↔
      match expectedOutcome m a with
      | .invalidIndex => status = Status.INVALID_VALIDATOR_INDEX ∧ HoldsU64 m' a.out 0
      | .overflow => status = Status.INVALID_OVERFLOW ∧ HoldsU64 m' a.out 0
      | .ok cover => status = Status.OK ∧ HoldsU64 m' a.out (if cover then 1 else 0) :=
  result_eq_expectedOutcome m a status m'

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ _ h
  dsimp only [spec] at h
  rw [result_eq_expectedOutcome] at h
  cases hexp : expectedOutcome m a with
  | invalidIndex => rw [hexp] at h; rw [h.1]; decide
  | overflow => rw [hexp] at h; rw [h.1]; decide
  | ok cover => rw [hexp] at h; rw [h.1]; decide

end Lantern.Reference.CanBuilderCoverBid

namespace Lantern.Reference.CanBuilderCoverBid

open Lantern.Reference Lantern.Contract Lantern.Models

theorem leafPublicAcross {m₁ m₂ u₁ u₂ : Memory} {a : GetPendingBalanceToWithdrawForBuilder.Args}
    (w₁ : GetPendingBalanceToWithdrawForBuilder.ABI.PublicInputsAgree m₁ u₁ a) (w₂ : GetPendingBalanceToWithdrawForBuilder.ABI.PublicInputsAgree m₂ u₂ a)
    (words : GetPendingBalanceToWithdrawForBuilder.ABI.PublicInputsAgree m₁ m₂ a) : GetPendingBalanceToWithdrawForBuilder.ABI.PublicInputsAgree u₁ u₂ a := by
  refine ⟨w₁.index.symm.trans (words.index.trans w₂.index), w₁.offset.symm.trans (words.offset.trans w₂.offset),
    w₁.count.symm.trans (words.count.trans w₂.count), ?_, ?_⟩
  · intro i hi
    have ha := w₁.withdrawals i (w₁.count.symm ▸ hi)
    have hb := words.withdrawals i (w₁.count.symm ▸ hi)
    have hc := w₂.withdrawals i (words.count ▸ (w₁.count.symm ▸ hi))
    exact ⟨ha.1.symm.trans (hb.1.trans hc.1), ha.2.symm.trans (hb.2.trans hc.2)⟩
  · intro i hi
    obtain ⟨ha, hb⟩ := w₁.payments i hi
    obtain ⟨hc, hd⟩ := words.payments i hi
    obtain ⟨he, hf⟩ := w₂.payments i hi
    exact ⟨ha.symm.trans (hc.trans he), hb.symm.trans (hd.trans hf)⟩

/-- The state extent is an independent caller-supplied memory grant, not an ABI argument. -/
structure AbiArgs extends Args where
  stateBytes : Nat
  deriving DecidableEq, Repr

/-- Full fixed Gloas BeaconState size, including the payload timeliness committee window. -/
def fullFixedBytes : Preset → Nat
  | .mainnet => 0x2fd740
  | .minimal => 0x3948

/-- Layout information about the parts used by the caller or its leaf. The builders part
ends where the pending withdrawals part begins. The next variable part is the latest
execution payload bid, even though the fixed pending payments vector sits between them
in field order. All offsets are relative to the state argument. -/
def StateLayout (m : Memory) (a : AbiArgs) : Prop :=
  let args := a.toArgs
  let bytes := u64At m args.state
  let builders := buildersPartOffset m args
  let withdrawals := withdrawalsPartOffset m args
  let payloadBid := u64At m (args.state + beaconStateMinBytes args.preset)
  Fits args.state a.stateBytes ∧
  fullFixedBytes args.preset ≤ builders ∧
  builders % 8 = 0 ∧ withdrawals % 8 = 0 ∧ payloadBid % 8 = 0 ∧
  builders + builderMemBytes * buildersCount m args ≤ withdrawals ∧
  withdrawals + withdrawalMemBytes * withdrawalsPartCount m args ≤ payloadBid ∧
  payloadBid ≤ bytes ∧ bytes ≤ a.stateBytes

/-- The complete input extent also determines writable buffer separation. -/
def abiEntry (m : Memory) (a : AbiArgs) : Prop :=
  a.state % 8 = 0 ∧ StateLayout m a ∧ Apart a.out 8 a.state a.stateBytes ∧
  a.builderIndex % 8 = 0 ∧ Fits a.builderIndex 8 ∧
  a.bidAmount % 8 = 0 ∧ Fits a.bidAmount 8 ∧
  a.out % 8 = 0 ∧ Fits a.out 8 ∧ Apart a.out 8 a.builderIndex 8 ∧ Apart a.out 8 a.bidAmount 8

private theorem fixedPrefix_le (p : Preset) : beaconStateMinBytes p ≤ fullFixedBytes p := by
  cases p <;> decide

theorem abiEntry_footprint {m : Memory} {a : AbiArgs} (h : abiEntry m a) : entry m a.toArgs := by
  rcases h with ⟨hs, hLayout, hApart, hbi, hbif, hbid, hbidf, ho, hof, hobi, hobid⟩
  rcases hLayout with ⟨hFits, hFixed, hb, hw, _, hbUsed, hwUsed, hp, hsz⟩
  have hPrefix := fixedPrefix_le a.preset
  unfold entry
  unfold Fits at hFits ⊢
  unfold Apart at hApart ⊢
  exact ⟨hs, by omega, hb, by omega, by omega, hw, by omega, by omega,
    hbi, hbif, hbid, hbidf, ho, hof, by omega, by omega, by omega, hobi, hobid⟩

/-- The actual callee receives the same full input extent and the caller's
separate aligned scratch word as its output. -/
def leafAbiArgs (a : AbiArgs) (out : Nat) : GetPendingBalanceToWithdrawForBuilder.ABI.Args :=
  { toArgs := toCalleeArgs a.toArgs out, stateBytes := a.stateBytes }

theorem leafAbiEntry {m : Memory} {a : AbiArgs} {out : Nat}
    (h : abiEntry m a) (aligned : out % 8 = 0) (fits : Fits out 8)
    (stateApart : Apart out 8 a.state a.stateBytes) (indexApart : Apart out 8 a.builderIndex 8) :
    GetPendingBalanceToWithdrawForBuilder.ABI.Entry m (leafAbiArgs a out) := by
  obtain ⟨sa, layout, _, ia, fi, _⟩ := h
  obtain ⟨fs, fixed, _, wa, _, buildersFit, withdrawalsFit, finalPart, sizeFit⟩ := layout
  refine ⟨sa, fs, wa, ?_, ?_, ia, fi, aligned, fits, stateApart, indexApart⟩
  · change fullFixedBytes a.preset ≤ withdrawalsPartOffset m a.toArgs
    omega
  · change withdrawalsPartOffset m a.toArgs +
      withdrawalMemBytes * withdrawalsPartCount m a.toArgs ≤ a.stateBytes
    omega

private theorem apart_of_disjoint {a n b m : Nat}
    (ha : Fits a n) (hn : 0 < n) (hm : 0 < m)
    (disjoint : ∀ q, Within a n q → ¬Within b m q) : Apart a n b m := by
  classical
  by_cases h : Apart a n b m
  · exact h
  · exfalso
    unfold Apart at h
    let j := max a b
    have jlt : j < 2 ^ 64 := by unfold Fits at ha; dsimp [j]; omega
    have qval : (addr j).toNat = j := by unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt jlt]
    have hq : Within a n (addr j) := by unfold Within; rw [qval]; dsimp [j]; omega
    apply disjoint _ hq
    unfold Within
    rw [qval]
    dsimp [j]
    omega

theorem leafAbiEntryOfScratch {m : Memory} {a : AbiArgs} {out : Nat}
    (entry : abiEntry m a) (aligned : out % 8 = 0) (fits : Fits out 8)
    (stateApart : ∀ q, Within out 8 q → ¬Within a.state a.stateBytes q)
    (indexApart : ∀ q, Within out 8 q → ¬Within a.builderIndex 8 q) :
    GetPendingBalanceToWithdrawForBuilder.ABI.Entry m (leafAbiArgs a out) := by
  have stateBytesPos : 0 < a.stateBytes := by
    obtain ⟨_, fixed, _, _, _, buildersFit, withdrawalsFit, finalPart, sizeFit⟩ := entry.2.1
    have hfixed : 0 < fullFixedBytes a.preset := by cases a.preset <;> decide
    omega
  exact leafAbiEntry entry aligned fits
    (apart_of_disjoint fits (by decide) stateBytesPos stateApart)
    (apart_of_disjoint fits (by decide) (by decide) indexApart)

theorem leafAbiEntry_transfer {m n : Memory} {a : AbiArgs} {out : Nat}
    (entry : GetPendingBalanceToWithdrawForBuilder.ABI.Entry m (leafAbiArgs a out))
    (offset : GetPendingBalanceToWithdrawForBuilder.partOffset n (toCalleeArgs a.toArgs out) =
      GetPendingBalanceToWithdrawForBuilder.partOffset m (toCalleeArgs a.toArgs out))
    (count : GetPendingBalanceToWithdrawForBuilder.partCount n (toCalleeArgs a.toArgs out) =
      GetPendingBalanceToWithdrawForBuilder.partCount m (toCalleeArgs a.toArgs out)) :
    GetPendingBalanceToWithdrawForBuilder.ABI.Entry n (leafAbiArgs a out) :=
  ⟨entry.stateAligned, entry.stateFits, offset.symm ▸ entry.partAligned,
    offset.symm ▸ entry.partAfterFixed, offset.symm ▸ count.symm ▸ entry.partInside,
    entry.indexAligned, entry.indexFits, entry.outAligned, entry.outFits,
    entry.outStateApart, entry.outIndexApart⟩

def abiReadable (_m : Memory) (a : AbiArgs) (p : Address) : Prop :=
  Within a.state a.stateBytes p ∨ Within a.builderIndex 8 p ∨ Within a.bidAmount 8 p

theorem footprint_readable {m : Memory} {a : AbiArgs} {p : Address} (h : abiEntry m a)
    (hp : readable m a.toArgs p) : abiReadable m a p := by
  rcases h.2.1 with ⟨_, hFixed, _, _, _, hbUsed, hwUsed, hNext, hSize⟩
  have hPrefix := fixedPrefix_le a.preset
  rcases hp with hp | hp | hp | hp | hp
  · left; unfold Within at hp ⊢; omega
  · left; unfold Within at hp ⊢; omega
  · left; unfold Within at hp ⊢; omega
  · exact Or.inr (Or.inl hp)
  · exact Or.inr (Or.inr hp)

/-- ABI baseline. Full-state preservation holds on success and on every failure. -/
def abiSpec : Spec AbiArgs where
  name := spec.name
  entry := abiEntry
  readable := abiReadable
  writable m a := writable m a.toArgs
  state _ _ _ := False
  resourceFootprint _ _ _ := False
  result m a status after := result m a.toArgs status after ∧ SameBytes m after a.state a.stateBytes
  sufficient _ _ := True
  secret m a p := ¬PublicByte m a.toArgs p
  callees := spec.callees
  effects m a status := spec.effects m a.toArgs status
  stackBound isa _ _ := stackBytes isa

theorem abiCapacity : abiSpec.CapacityRulesOutTooSmall := by
  intro m a status after h _ hresult
  exact capacity m a.toArgs status after (abiEntry_footprint h) trivial hresult.1

/-- Lift the precise instruction-access proof to full caller-owned argument regions.
The model's authority grants cover the full read-only state, including its unused capacity. -/
def abiMachine (M : Machine Args) (readableAt : M.Env → Address → Prop)
    (preserves : M.Env → M.Final → Prop) (controlConfig : M.Env → M.Env → Prop) : Machine AbiArgs where
  Env := M.Env
  Final := M.Final
  admissible e m a := M.admissible e m a.toArgs ∧
    (∀ p, Within a.state a.stateBytes p → readableAt e p ∧ ¬M.stack e p)
  stack := M.stack
  exec := M.exec
  returned e f := M.returned e f ∧ preserves e f
  samePublic e e' := M.samePublic e e' ∧ controlConfig e e'

theorem abiEqual {isa : Isa} {bound : Memory → Args → Nat} {M : Machine Args}
    (authority : M.Env → Address → Prop) (preserves : M.Env → M.Final → Prop) (controlConfig : M.Env → M.Env → Prop)
    (h : spec.Equal isa bound M)
    (hpreserves : ∀ e m a f run, abiSpec.entry m a → (abiMachine M authority preserves controlConfig).admissible e m a →
      M.exec e f run → preserves e f) :
    abiSpec.Equal isa (fun m a => bound m a.toArgs) (abiMachine M authority preserves controlConfig) := by
  intro e m a he ⟨ha, hfull⟩
  obtain ⟨hexists, hrun⟩ := h e m a.toArgs (abiEntry_footprint he) ha
  refine ⟨hexists, fun f run hx => ?_⟩
  obtain ⟨hg, hr⟩ := hrun f run hx
  refine ⟨⟨⟨hg.result, ?_⟩, hg.writes, ?_, hg.unchanged, ?_, hg.noFailedEffects,
    hg.calls, hg.stack, hg.steps, hg.effects⟩, hr, hpreserves e m a f run he ⟨ha, hfull⟩ hx⟩
  · intro i hi
    have hfit : a.state + i < 2 ^ 64 := by
      have := he.2.1.1
      unfold Fits at this
      omega
    have hp : Within a.state a.stateBytes (addr (a.state + i)) := by
      unfold Within
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit]
      omega
    apply hg.unchanged _ (fun ho => ?_) id (hfull _ hp).2
    have hsep := he.2.2.1
    change Within a.out 8 (addr (a.state + i)) at ho
    unfold Within at ho
    unfold Within at hp
    unfold Apart at hsep
    omega
  · intro p hp
    rcases hg.reads p hp with hrd | hw | hf
    · exact Or.inl (footprint_readable he hrd)
    · exact Or.inr (Or.inl hw)
    · exact False.elim hf
  · exact fun _ _ h => False.elim h

theorem abiPublicTrace {M : Machine Args} (authority : M.Env → Address → Prop)
    (preserves : M.Env → M.Final → Prop) (controlConfig : M.Env → M.Env → Prop)
    (h : spec.PublicTrace M) : abiSpec.PublicTrace (abiMachine M authority preserves controlConfig) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hs hp hr₁ hr₂
  exact h e₁ e₂ m₁ m₂ a.toArgs f₁ f₂ r₁ r₂ (abiEntry_footprint he₁) (abiEntry_footprint he₂)
    ha₁.1 ha₂.1 hs.1 (fun p hread hpub => hp p (footprint_readable he₁ hread) hpub) hr₁ hr₂

/-- Equality of the PCs from the architecture's actual execution relation. -/
def ControlTrace (M : Machine AbiArgs)
    (execPCs : M.Env → M.Final → List Address → Prop) : Prop :=
  ∀ e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂,
    abiSpec.entry m₁ a → abiSpec.entry m₂ a →
    M.admissible e₁ m₁ a → M.admissible e₂ m₂ a → M.samePublic e₁ e₂ →
    (∀ p, abiSpec.readable m₁ a p → ¬abiSpec.secret m₁ a p → m₁ p = m₂ p) →
    execPCs e₁ f₁ pcs₁ → execPCs e₂ f₂ pcs₂ → pcs₁ = pcs₂

namespace ABI

abbrev Args := AbiArgs
abbrev spec := abiSpec

end ABI

end Lantern.Reference.CanBuilderCoverBid
