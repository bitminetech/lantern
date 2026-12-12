import EthLib.Consensus.Accessors
import LanternReference.Common
import LanternReference.GetRandaoMix
import LanternReference.Sha256Short

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for `lantern_get_seed`
(`docs/reference/helpers.md`, `EthLib.Consensus.getSeed`).

Role: L1. Calls `lantern_get_randao_mix` and `lantern_sha256_short` across all 8 forks
(`phase0`..`gloas`) and both presets (`mainnet`/`minimal`).
Arguments: `(state, epoch, domain_type, out)` where `state` points to a `BeaconState` buffer
(preset-dependent fixed size ≥ `beaconStateMinBytes preset`), `epoch` points to an 8-byte `u64`,
`domain_type` points to a 4-byte `DomainType`, and `out` points to a 32-byte `Bytes32` output buffer.
Returns `Status.OK` (`0`) and writes `sha256(domain_type || uint_to_bytes(epoch) || mix)` to `out`
when `epoch + EPOCHS_PER_HISTORICAL_VECTOR < 2^64`, or returns `Status.INVALID_OVERFLOW` (`4`)
leaving `out` unchanged when `epoch + (EPOCHS_PER_HISTORICAL_VECTOR - MIN_SEED_LOOKAHEAD - 1) ≥ 2^64`.
-/
namespace Lantern.Reference.GetSeed

open Lantern.Reference Lantern.Contract Lantern.Models
open Lantern.Reference.GetRandaoMix
  (toEthLibPreset randaoMixesOffset epochsPerHistoricalVector beaconStateMinBytes
   stateAt u64At_lt epochsPerHistoricalVector_eq)

/-- ABI and preset arguments of `lantern_get_seed(state, epoch, domain_type, out)`. -/
structure Args where
  preset : Preset
  state : Nat
  epoch : Nat
  domain_type : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- Extract the pointer argument list in core ABI order (`state`, `epoch`, `domain_type`, `out`). -/
def argsList (a : Args) : List Nat := [a.state, a.epoch, a.domain_type, a.out]

/-- `EPOCHS_PER_HISTORICAL_VECTOR - MIN_SEED_LOOKAHEAD - 1` (`65534` for `mainnet`, `62` for `minimal`). -/
def seedLookaheadOffset (p : Preset) : Nat :=
  epochsPerHistoricalVector p - 2

theorem minSeedLookahead_eq (p : Preset) :
    (toEthLibPreset p).MIN_SEED_LOOKAHEAD = 1 := by
  cases p <;> rfl

theorem seedLookaheadOffset_lt (p : Preset) :
    seedLookaheadOffset p < epochsPerHistoricalVector p := by
  cases p <;> decide

/-- Read 4-byte `EthLib.Consensus.DomainType` from memory at `a`. -/
def domainTypeAt (m : Memory) (a : Nat) : EthLib.Consensus.DomainType :=
  Vector.ofFn fun i : Fin 4 => byteAt m (a + i.val)

/-- Shifted epoch `epoch + EPOCHS_PER_HISTORICAL_VECTOR - MIN_SEED_LOOKAHEAD - 1`. -/
def shiftedEpoch (p : Preset) (epochVal : Nat) : Nat :=
  epochVal + seedLookaheadOffset p

/-- Expected 32-byte RANDAO mix for `lantern_get_seed` (`state.randao_mixes[(epoch + V - 2) % V]`). -/
def seedMixAt (m : Memory) (a : Args) : Vector UInt8 32 :=
  Vector.ofFn fun b : Fin 32 =>
    byteAt m (a.state + randaoMixesOffset a.preset +
      32 * (shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset) + b.val)

private theorem byteAt_eq_readLE_shift (m : Memory) (a : Nat) :
    ∀ (w i : Nat), i < w →
      UInt8.ofNat (readLE m a w >>> (8 * i)) = byteAt m (a + i)
  | 0, _, hi => by omega
  | w + 1, 0, _ => by
    simp only [Nat.mul_zero, Nat.shiftRight_zero, Nat.add_zero, readLE]
    have hlt : (byteAt m a).toNat < 256 := (byteAt m a).toBitVec.isLt
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    change ((byteAt m a).toNat + 256 * readLE m (a + 1) w) % 256 = (byteAt m a).toNat
    omega
  | w + 1, i + 1, hi => by
    have ih := byteAt_eq_readLE_shift m (a + 1) w i (by omega)
    have hdiv : readLE m a (w + 1) >>> (8 * (i + 1)) = readLE m (a + 1) w >>> (8 * i) := by
      rw [readLE, show 8 * (i + 1) = 8 + 8 * i by omega, Nat.shiftRight_add]
      have hsh8 : ((byteAt m a).toNat + 256 * readLE m (a + 1) w) >>> 8 = readLE m (a + 1) w := by
        rw [Nat.shiftRight_eq_div_pow, show 2 ^ 8 = 256 by decide]
        have hlt : (byteAt m a).toNat < 256 := (byteAt m a).toBitVec.isLt
        omega
      rw [hsh8]
    rw [hdiv, ih, show a + 1 + i = a + (i + 1) by omega]

/-- 44-byte preimage `domain_type (4) ++ uint_to_bytes(epoch) (8) ++ mix (32)` passed to `lantern_sha256_short`. -/
def seedMsgBytes (m : Memory) (a : Args) : ByteArray :=
  ⟨(domainTypeAt m a.domain_type).toArray ++
   (EthLib.Base.ByteOrder.toLE 8 (u64At m a.epoch)).toArray ++
   (seedMixAt m a).toArray⟩

theorem seedMsgBytes_size (m : Memory) (a : Args) : (seedMsgBytes m a).size = 44 := by
  simp [seedMsgBytes, ByteArray.size, domainTypeAt, seedMixAt, EthLib.Base.ByteOrder.toLE]

theorem seedMsgBytes_eq_bytesAt_msg (m msgMem : Memory) (a : Args) (msgAddr : Nat)
    (hdom : ∀ j < 4, byteAt msgMem (msgAddr + j) = byteAt m (a.domain_type + j))
    (hepoch : ∀ j < 8, byteAt msgMem (msgAddr + 4 + j) = byteAt m (a.epoch + j))
    (hmix : ∀ j < 32, byteAt msgMem (msgAddr + 12 + j) =
      byteAt m (a.state + randaoMixesOffset a.preset +
        32 * (shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset) + j)) :
    bytesAt msgMem msgAddr 44 = seedMsgBytes m a := by
  unfold bytesAt seedMsgBytes
  apply congrArg ByteArray.mk
  apply Array.ext
  · simp [domainTypeAt, seedMixAt, EthLib.Base.ByteOrder.toLE]
  · intro i hi1 _hi2
    have hi44 : i < 44 := by simpa using hi1
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_range]
    have hl4 : (domainTypeAt m a.domain_type).toArray.size = 4 := by simp [domainTypeAt]
    have hl8 : (EthLib.Base.ByteOrder.toLE 8 (u64At m a.epoch)).toArray.size = 8 := by
      simp [EthLib.Base.ByteOrder.toLE]
    have hl12 : ((domainTypeAt m a.domain_type).toArray ++
        (EthLib.Base.ByteOrder.toLE 8 (u64At m a.epoch)).toArray).size = 12 := by
      rw [Array.size_append, hl4, hl8]
    by_cases h4 : i < 4
    · have h1 : (domainTypeAt m a.domain_type).toArray[i]'(by omega) = byteAt m (a.domain_type + i) := by
        simp [domainTypeAt]
      rw [Array.getElem_append_left (by rw [hl12]; omega), Array.getElem_append_left (by rw [hl4]; omega), h1]
      exact hdom i h4
    · by_cases h12 : i < 12
      · rw [Array.getElem_append_left (by rw [hl12]; omega), Array.getElem_append_right (by rw [hl4]; omega)]
        simp only [hl4]
        have heq : (EthLib.Base.ByteOrder.toLE 8 (u64At m a.epoch)).toArray[i - 4]'(by rw [hl8]; omega) =
            UInt8.ofNat (u64At m a.epoch >>> (8 * (i - 4))) := by
          simp [EthLib.Base.ByteOrder.toLE]
        rw [heq, u64At, byteAt_eq_readLE_shift m a.epoch 8 (i - 4) (by omega)]
        have hmem := hepoch (i - 4) (by omega)
        rw [show msgAddr + 4 + (i - 4) = msgAddr + i by omega] at hmem
        exact hmem
      · rw [Array.getElem_append_right (by rw [hl12]; omega)]
        simp only [hl12]
        have hmix_get : (seedMixAt m a).toArray[i - 12]'(by simp [seedMixAt]; omega) =
            byteAt m (a.state + randaoMixesOffset a.preset +
              32 * (shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset) + (i - 12)) := by
          simp [seedMixAt]
        rw [hmix_get]
        have hmem := hmix (i - 12) (by omega)
        rw [show msgAddr + 12 + (i - 12) = msgAddr + i by omega] at hmem
        exact hmem

/-- Direct EthLib `getSeed` computation. -/
def ethLibSeed (m : Memory) (a : Args) : Except EthLib.Consensus.AccessorError EthLib.Base.Bytes32 :=
  EthLib.Consensus.getSeed (stateAt a.preset m a.state)
    (UInt64.ofNat (u64At m a.epoch)) (domainTypeAt m a.domain_type)

private theorem epochsVec_ne_zero (p : Preset) :
    (toEthLibPreset p).EPOCHS_PER_HISTORICAL_VECTOR ≠ 0 := by
  cases p <;> decide

private theorem uint64_ofNat_toNat_eq (n : Nat) (h : n < 2 ^ 64) :
    (UInt64.ofNat n).toNat = n := by
  simp [Nat.mod_eq_of_lt h]

theorem ethLibSeed_eq_ok (m : Memory) (a : Args)
    (hnoOv : u64At m a.epoch + epochsPerHistoricalVector a.preset < 2 ^ 64) :
    ethLibSeed m a =
      .ok (EthLib.Cryptography.Hash.Sha256.hash32 (seedMsgBytes m a)) := by
  have hep_lt : u64At m a.epoch < 2 ^ 64 := u64At_lt m a.epoch
  have hep_nat : (UInt64.ofNat (u64At m a.epoch)).toNat = u64At m a.epoch :=
    uint64_ofNat_toNat_eq _ hep_lt
  have hV_nat : (toEthLibPreset a.preset).EPOCHS_PER_HISTORICAL_VECTOR.toNat =
      epochsPerHistoricalVector a.preset := epochsPerHistoricalVector_eq a.preset
  have hadd_lt : (UInt64.ofNat (u64At m a.epoch)).toNat +
      (toEthLibPreset a.preset).EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64 := by
    rw [hep_nat, hV_nat]; exact hnoOv
  have hsum_nat : (UInt64.ofNat (u64At m a.epoch) +
      (toEthLibPreset a.preset).EPOCHS_PER_HISTORICAL_VECTOR).toNat =
      u64At m a.epoch + epochsPerHistoricalVector a.preset := by
    rw [UInt64.toNat_add, hep_nat, hV_nat, Nat.mod_eq_of_lt hnoOv]
  have hle1 : (1 : UInt64) ≤
      UInt64.ofNat (u64At m a.epoch) + (toEthLibPreset a.preset).EPOCHS_PER_HISTORICAL_VECTOR := by
    rw [UInt64.le_iff_toNat_le, hsum_nat, show (1 : UInt64).toNat = 1 from rfl]
    have : 2 ≤ epochsPerHistoricalVector a.preset := by cases a.preset <;> decide
    omega
  have hsub1_nat : ((UInt64.ofNat (u64At m a.epoch) +
      (toEthLibPreset a.preset).EPOCHS_PER_HISTORICAL_VECTOR) - 1).toNat =
      u64At m a.epoch + epochsPerHistoricalVector a.preset - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ hle1, hsum_nat, show (1 : UInt64).toNat = 1 from rfl]
  have hle2 : (1 : UInt64) ≤
      (UInt64.ofNat (u64At m a.epoch) + (toEthLibPreset a.preset).EPOCHS_PER_HISTORICAL_VECTOR) - 1 := by
    rw [UInt64.le_iff_toNat_le, hsub1_nat, show (1 : UInt64).toNat = 1 from rfl]
    have : 2 ≤ epochsPerHistoricalVector a.preset := by cases a.preset <;> decide
    omega
  have hsub2_nat : (((UInt64.ofNat (u64At m a.epoch) +
      (toEthLibPreset a.preset).EPOCHS_PER_HISTORICAL_VECTOR) - 1) - 1).toNat =
      u64At m a.epoch + epochsPerHistoricalVector a.preset - 2 := by
    rw [UInt64.toNat_sub_of_le _ _ hle2, hsub1_nat, show (1 : UInt64).toNat = 1 from rfl]
    omega
  have hsh_mod :
      ((((UInt64.ofNat (u64At m a.epoch) +
        (toEthLibPreset a.preset).EPOCHS_PER_HISTORICAL_VECTOR) - 1) - 1) %
        (toEthLibPreset a.preset).EPOCHS_PER_HISTORICAL_VECTOR).toNat =
      shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset := by
    rw [UInt64.toNat_mod, hsub2_nat, hV_nat]
    unfold shiftedEpoch seedLookaheadOffset
    have : 2 ≤ epochsPerHistoricalVector a.preset := by cases a.preset <;> decide
    rw [show u64At m a.epoch + epochsPerHistoricalVector a.preset - 2 =
      u64At m a.epoch + (epochsPerHistoricalVector a.preset - 2) by omega]
  unfold ethLibSeed EthLib.Consensus.getSeed EthLib.Consensus.liftArith
    EthLib.Base.Uint64.addChecked EthLib.Base.Uint64.subChecked
    EthLib.Consensus.getRandaoMix EthLib.Consensus.readCircular
  rw [minSeedLookahead_eq a.preset]
  simp only [hadd_lt, hle1, hle2, ↓reduceIte, bind, Except.bind, Except.mapError, pure, Except.pure]
  rw [dite_eq_right (epochsVec_ne_zero a.preset)]
  dsimp only [stateAt, EthLib.Serialization.Ssz.RootedVector.ofVector]
  apply congrArg Except.ok
  apply congrArg EthLib.Cryptography.Hash.Sha256.hash32
  apply congrArg ByteArray.mk
  simp [seedMixAt, domainTypeAt, EthLib.Base.ByteOrder.toLE, Vector.toArray_ofFn,
    hsh_mod, hep_nat]

theorem ethLibSeed_eq_overflow (m : Memory) (a : Args)
    (hOv : 2 ^ 64 ≤ u64At m a.epoch + epochsPerHistoricalVector a.preset) :
    ethLibSeed m a = .error (.arith .overflow) := by
  have hep_nat : (UInt64.ofNat (u64At m a.epoch)).toNat = u64At m a.epoch :=
    uint64_ofNat_toNat_eq _ (u64At_lt m a.epoch)
  have hV_nat : (toEthLibPreset a.preset).EPOCHS_PER_HISTORICAL_VECTOR.toNat =
      epochsPerHistoricalVector a.preset := epochsPerHistoricalVector_eq a.preset
  have hadd_nlt : ¬((UInt64.ofNat (u64At m a.epoch)).toNat +
      (toEthLibPreset a.preset).EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64) := by
    rw [hep_nat, hV_nat]; omega
  unfold ethLibSeed EthLib.Consensus.getSeed EthLib.Consensus.liftArith
    EthLib.Base.Uint64.addChecked
  simp only [hadd_nlt, ↓reduceIte, Except.mapError, bind, Except.bind]

/-- Bridge `Sha256Short.sha256Digest` over a 44-byte stack message matching `seedMsgBytes mPre a`
into `HoldsBytes mFinal a.out ⟨seed.toArray⟩`. -/
theorem holdsBytes_of_sha256Short (mPre mMsg mFinal : Memory) (a : Args) (msgAddr : Nat)
    (hnoOv : u64At mPre a.epoch + epochsPerHistoricalVector a.preset < 2 ^ 64)
    (hmsg : bytesAt mMsg msgAddr 44 = seedMsgBytes mPre a)
    (hsha : HoldsBytes mFinal a.out (Sha256Short.sha256Digest mMsg ⟨msgAddr, 44, a.out⟩)) :
    ∃ seed, ethLibSeed mPre a = .ok seed ∧ HoldsBytes mFinal a.out ⟨seed.toArray⟩ := by
  refine ⟨EthLib.Cryptography.Hash.Sha256.hash32 (seedMsgBytes mPre a), ethLibSeed_eq_ok mPre a hnoOv, ?_⟩
  unfold Sha256Short.sha256Digest ExternalBridge.digestToBytes at hsha
  rw [hmsg] at hsha
  exact hsha

/-- Caller must:
- `state` is an 8-byte aligned, non-wrapping `BeaconState` buffer of at least
  `beaconStateMinBytes a.preset` bytes (`0x2901e8` for `mainnet`, `0x1be8` for `minimal`).
- `epoch` is an 8-byte aligned, non-wrapping 8-byte `u64` buffer.
- `domain_type` is a 4-byte aligned, non-wrapping 4-byte `DomainType` buffer.
- `out` is an 8-byte aligned, non-wrapping 32-byte `Bytes32` output buffer, byte-disjoint from
  `state`, `epoch`, and `domain_type`.
- `epoch + EPOCHS_PER_HISTORICAL_VECTOR < 2^64` or
  `2^64 ≤ epoch + (EPOCHS_PER_HISTORICAL_VECTOR - MIN_SEED_LOOKAHEAD - 1)` (excluding the two
  boundary epochs where `epoch + V` wraps `u64` while `epoch + V - 2` does not). -/
def entry (m : Memory) (a : Args) : Prop :=
  a.state % 8 = 0 ∧ Fits a.state (beaconStateMinBytes a.preset) ∧
  a.epoch % 8 = 0 ∧ Fits a.epoch 8 ∧
  a.domain_type % 4 = 0 ∧ Fits a.domain_type 4 ∧
  a.out % 8 = 0 ∧ Fits a.out 32 ∧
  Apart a.out 32 a.state (beaconStateMinBytes a.preset) ∧
  Apart a.out 32 a.epoch 8 ∧
  Apart a.out 32 a.domain_type 4 ∧
  (u64At m a.epoch + epochsPerHistoricalVector a.preset < 2 ^ 64 ∨
   2 ^ 64 ≤ u64At m a.epoch + seedLookaheadOffset a.preset)

/-- Declared readable footprint: `state`, `epoch`, and `domain_type`. -/
def readable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.state (beaconStateMinBytes a.preset) p ∨
  Within a.epoch 8 p ∨
  Within a.domain_type 4 p

/-- Declared writable footprint: the 32-byte `out` buffer. -/
def writable (_m : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 32 p

/-- Reference behaviour backed by `EthLib.Consensus.getSeed`:
- On `.ok seed`: returns `Status.OK` (`0`) and writes `seed` to `out`.
- On `.error _`: returns `Status.INVALID_OVERFLOW` (`4`) and leaves `out` unchanged. -/
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  match ethLibSeed m a with
  | .ok seed => status = Status.OK ∧ HoldsBytes m' a.out ⟨seed.toArray⟩
  | .error _ => status = Status.INVALID_OVERFLOW ∧ ∀ p, Within a.out 32 p → m' p = m p

/-- Documented stack bound per ISA (`own_frame + Sha256Short.stackBound`). -/
def stackBytes : Isa → Nat
  | .x86_64 => 736
  | .arm64 => 640
  | .riscv64 => 736

/-- ISA-independent contract for `lantern_get_seed` (`ARCHITECTURE.md` section 8). -/
def spec : Spec Args where
  name := "lantern_get_seed"
  entry := entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := ["lantern_get_randao_mix", "lantern_sha256_short", "crypto_sha256"]
  effects := fun _ _ _ effs => effs = []
  stackBound isa _ _ := stackBytes isa

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ _ h
  dsimp only [spec, result] at h
  cases hseed : ethLibSeed m a <;> rw [hseed] at h <;> rw [h.1] <;> decide

end Lantern.Reference.GetSeed
