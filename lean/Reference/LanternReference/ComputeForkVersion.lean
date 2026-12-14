import EthLib.Consensus.ForkSchedule
import LanternReference.Common

/-!
EthLib-backed reference and ISA-independent `Lantern.Contract.Spec` for
`lantern_compute_fork_version` (`docs/reference/networking.md`, `Role: L1`,
`ARCHITECTURE.md` sections 3, 6, 8).

Across all 8 consensus forks (`phase0`..`gloas`), computes the 4-byte `Version`
of the latest fork up to the build's fork whose fork epoch in `config` is at most
`epoch` (defaulting to `GENESIS_FORK_VERSION`), using `EthLib.Consensus.Config.forkVersion`
(and matching `EthLib.Consensus.Config.computeForkVersion` whenever `epoch < HEZE_FORK_EPOCH`).
Writes the 4-byte `Version` to `out` and returns `Status.OK` (`0`) always.
-/
namespace Lantern.Reference.ComputeForkVersion

open Lantern.Reference
open Lantern.Contract
open Lantern.Models

/-- Total byte size of `Config` (`CONFIG_SIZE` in `include/lantern.inc`). -/
def configSize : Nat := 1928

/-- ABI, preset, and fork arguments for `lantern_compute_fork_version(epoch, config, out)`. -/
structure Args where
  preset : Preset
  fork : Fork
  epoch : Nat
  config : Nat
  out : Nat
  deriving DecidableEq, Repr

/-- ABI pointer arguments in signature order. -/
def argsList (a : Args) : List Nat := [a.epoch, a.config, a.out]

theorem readLE_lt (m : Memory) (a : Nat) : ∀ w, readLE m a w < 256 ^ w
  | 0 => by simp [readLE]
  | w + 1 => by
    have h1 := readLE_lt m (a + 1) w
    have h2 : (byteAt m a).toNat < 256 := (byteAt m a).toBitVec.isLt
    simp only [readLE, Nat.pow_succ]
    omega

theorem u64At_lt (m : Memory) (a : Nat) : u64At m a < 2 ^ 64 := by
  have h := readLE_lt m a 8
  have e : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  rwa [e] at h

/-- Read a 4-byte `EthLib.Consensus.Version` (`Vector UInt8 4`) from memory at `a`. -/
def versionAt (m : Memory) (a : Nat) : EthLib.Consensus.Version :=
  Vector.ofFn fun i : Fin 4 => byteAt m (a + i.val)

/-- Memory `[a, a + 4)` holds the 4-byte `EthLib.Consensus.Version` `v`. -/
def HoldsVersion (m : Memory) (a : Nat) (v : EthLib.Consensus.Version) : Prop :=
  ∀ i : Fin 4, byteAt m (a + i.val) = v[i]

/-- Construct an `EthLib.Consensus.Config` carrying all `phase0..gloas` fork versions
and fork epochs read from `Config` in memory at `a` (`include/lantern.inc`), with `HEZE`
set to `FAR_FUTURE_EPOCH`. -/
def configAt (m : Memory) (a : Nat) : EthLib.Consensus.Config :=
  { EthLib.Consensus.Config.mainnet with
    GENESIS_FORK_VERSION := versionAt m a
    ALTAIR_FORK_VERSION := versionAt m (a + 8)
    ALTAIR_FORK_EPOCH := UInt64.ofNat (u64At m (a + 16))
    BELLATRIX_FORK_VERSION := versionAt m (a + 24)
    BELLATRIX_FORK_EPOCH := UInt64.ofNat (u64At m (a + 32))
    CAPELLA_FORK_VERSION := versionAt m (a + 40)
    CAPELLA_FORK_EPOCH := UInt64.ofNat (u64At m (a + 48))
    DENEB_FORK_VERSION := versionAt m (a + 56)
    DENEB_FORK_EPOCH := UInt64.ofNat (u64At m (a + 64))
    ELECTRA_FORK_VERSION := versionAt m (a + 72)
    ELECTRA_FORK_EPOCH := UInt64.ofNat (u64At m (a + 80))
    FULU_FORK_VERSION := versionAt m (a + 88)
    FULU_FORK_EPOCH := UInt64.ofNat (u64At m (a + 96))
    GLOAS_FORK_VERSION := versionAt m (a + 104)
    GLOAS_FORK_EPOCH := UInt64.ofNat (u64At m (a + 112))
    HEZE_FORK_EPOCH := EthLib.Consensus.FAR_FUTURE_EPOCH }

/-- Active consensus fork at `epoch`, considering only forks up to `fk`. -/
def forkAtEpochUpTo (fk : Fork) (cfg : EthLib.Consensus.Config)
    (epoch : EthLib.Consensus.Epoch) : EthLib.Base.Fork :=
  if Fork.gloas.number ≤ fk.number ∧ cfg.GLOAS_FORK_EPOCH ≤ epoch then .glamsterdam
  else if Fork.fulu.number ≤ fk.number ∧ cfg.FULU_FORK_EPOCH ≤ epoch then .fusaka
  else if Fork.electra.number ≤ fk.number ∧ cfg.ELECTRA_FORK_EPOCH ≤ epoch then .pectra
  else if Fork.deneb.number ≤ fk.number ∧ cfg.DENEB_FORK_EPOCH ≤ epoch then .dencun
  else if Fork.capella.number ≤ fk.number ∧ cfg.CAPELLA_FORK_EPOCH ≤ epoch then .shapella
  else if Fork.bellatrix.number ≤ fk.number ∧ cfg.BELLATRIX_FORK_EPOCH ≤ epoch then .bellatrix
  else if Fork.altair.number ≤ fk.number ∧ cfg.ALTAIR_FORK_EPOCH ≤ epoch then .altair
  else .phase0

/-- EthLib-backed reference result for `lantern_compute_fork_version`. -/
def ref (m : Memory) (a : Args) : EthLib.Consensus.Version :=
  let cfg := configAt m a.config
  let epoch := UInt64.ofNat (u64At m a.epoch)
  cfg.forkVersion (forkAtEpochUpTo a.fork cfg epoch)

theorem ref_gloas_eq_computeForkVersion (m : Memory) (a : Args)
    (hfk : a.fork = .gloas) (he : u64At m a.epoch < 2 ^ 64 - 1) :
    ref m a = (configAt m a.config).computeForkVersion (UInt64.ofNat (u64At m a.epoch)) := by
  have hnot : ¬((configAt m a.config).HEZE_FORK_EPOCH ≤ UInt64.ofNat (u64At m a.epoch)) := by
    change ¬(EthLib.Consensus.FAR_FUTURE_EPOCH ≤ UInt64.ofNat (u64At m a.epoch))
    intro hle
    have hleNat : (EthLib.Consensus.FAR_FUTURE_EPOCH).toNat ≤ (UInt64.ofNat (u64At m a.epoch)).toNat :=
      hle
    have hfar : (EthLib.Consensus.FAR_FUTURE_EPOCH).toNat = 2 ^ 64 - 1 := by decide
    have hep : (UInt64.ofNat (u64At m a.epoch)).toNat = u64At m a.epoch :=
      UInt64.toNat_ofNat_of_lt' (u64At_lt m a.epoch)
    omega
  have hNum : ∀ f : Fork, f.number ≤ Fork.gloas.number := by
    intro f; cases f <;> decide
  unfold ref EthLib.Consensus.Config.computeForkVersion EthLib.Consensus.Config.forkAtEpoch
    forkAtEpochUpTo
  rw [hfk]
  simp only [hNum, true_and, hnot, ↓reduceIte]

/-- Offset inside `Config` of the selected `Version` when scanning downward from fork index `k`. -/
def selectedVersionOffset (m : Memory) (cfgPtr epochVal : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    if u64At m (cfgPtr + 16 * (k + 1)) ≤ epochVal then 16 * (k + 1) - 8
    else selectedVersionOffset m cfgPtr epochVal k

theorem selectedVersionOffset_le (m : Memory) (cfgPtr epochVal : Nat) :
    ∀ k, selectedVersionOffset m cfgPtr epochVal k ≤ 16 * k
  | 0 => by simp [selectedVersionOffset]
  | k + 1 => by
    unfold selectedVersionOffset
    split
    · omega
    · have ih := selectedVersionOffset_le m cfgPtr epochVal k; omega

theorem selectedVersionOffset_dvd8 (m : Memory) (cfgPtr epochVal : Nat) :
    ∀ k, selectedVersionOffset m cfgPtr epochVal k % 8 = 0
  | 0 => by simp [selectedVersionOffset]
  | k + 1 => by
    unfold selectedVersionOffset
    split
    · omega
    · exact selectedVersionOffset_dvd8 m cfgPtr epochVal k

private theorem uint64_ofNat_le_iff {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    UInt64.ofNat x ≤ UInt64.ofNat y ↔ x ≤ y := by
  change (UInt64.ofNat x).toNat ≤ (UInt64.ofNat y).toNat ↔ x ≤ y
  rw [UInt64.toNat_ofNat_of_lt' hx, UInt64.toNat_ofNat_of_lt' hy]

private theorem forkVersion_phase0 (cfg : EthLib.Consensus.Config) :
    cfg.forkVersion .phase0 = cfg.GENESIS_FORK_VERSION := by
  unfold EthLib.Consensus.Config.forkVersion; rfl
private theorem forkVersion_altair (cfg : EthLib.Consensus.Config) :
    cfg.forkVersion .altair = cfg.ALTAIR_FORK_VERSION := by
  unfold EthLib.Consensus.Config.forkVersion; rfl
private theorem forkVersion_bellatrix (cfg : EthLib.Consensus.Config) :
    cfg.forkVersion .bellatrix = cfg.BELLATRIX_FORK_VERSION := by
  unfold EthLib.Consensus.Config.forkVersion; rfl
private theorem forkVersion_shapella (cfg : EthLib.Consensus.Config) :
    cfg.forkVersion .shapella = cfg.CAPELLA_FORK_VERSION := by
  unfold EthLib.Consensus.Config.forkVersion; rfl
private theorem forkVersion_dencun (cfg : EthLib.Consensus.Config) :
    cfg.forkVersion .dencun = cfg.DENEB_FORK_VERSION := by
  unfold EthLib.Consensus.Config.forkVersion; rfl
private theorem forkVersion_pectra (cfg : EthLib.Consensus.Config) :
    cfg.forkVersion .pectra = cfg.ELECTRA_FORK_VERSION := by
  unfold EthLib.Consensus.Config.forkVersion; rfl
private theorem forkVersion_fusaka (cfg : EthLib.Consensus.Config) :
    cfg.forkVersion .fusaka = cfg.FULU_FORK_VERSION := by
  unfold EthLib.Consensus.Config.forkVersion; rfl
private theorem forkVersion_glamsterdam (cfg : EthLib.Consensus.Config) :
    cfg.forkVersion .glamsterdam = cfg.GLOAS_FORK_VERSION := by
  unfold EthLib.Consensus.Config.forkVersion; rfl

theorem ref_eq_versionAt (m : Memory) (a : Args) :
    ref m a = versionAt m (a.config + selectedVersionOffset m a.config (u64At m a.epoch) a.fork.number) := by
  have he : u64At m a.epoch < 2 ^ 64 := u64At_lt m a.epoch
  have hle : ∀ off, (UInt64.ofNat (u64At m (a.config + off)) ≤ UInt64.ofNat (u64At m a.epoch)) ↔
      (u64At m (a.config + off) ≤ u64At m a.epoch) := fun off =>
    uint64_ofNat_le_iff (u64At_lt m _) he
  unfold ref forkAtEpochUpTo
  cases hfk : a.fork
  · simp [Fork.number, forkVersion_phase0, configAt, selectedVersionOffset]
  · simp only [Fork.number, configAt, hle, selectedVersionOffset, Nat.reduceLeDiff,
      false_and, true_and, ↓reduceIte]
    split <;> simp [forkVersion_altair, forkVersion_phase0]
  · simp only [Fork.number, configAt, hle, selectedVersionOffset, Nat.reduceLeDiff,
      false_and, true_and, ↓reduceIte]
    split
    · simp [forkVersion_bellatrix]
    · split <;> simp [forkVersion_altair, forkVersion_phase0]
  · simp only [Fork.number, configAt, hle, selectedVersionOffset, Nat.reduceLeDiff,
      false_and, true_and, ↓reduceIte]
    split
    · simp [forkVersion_shapella]
    · split
      · simp [forkVersion_bellatrix]
      · split <;> simp [forkVersion_altair, forkVersion_phase0]
  · simp only [Fork.number, configAt, hle, selectedVersionOffset, Nat.reduceLeDiff,
      false_and, true_and, ↓reduceIte]
    split
    · simp [forkVersion_dencun]
    · split
      · simp [forkVersion_shapella]
      · split
        · simp [forkVersion_bellatrix]
        · split <;> simp [forkVersion_altair, forkVersion_phase0]
  · simp only [Fork.number, configAt, hle, selectedVersionOffset, Nat.reduceLeDiff,
      false_and, true_and, ↓reduceIte]
    split
    · simp [forkVersion_pectra]
    · split
      · simp [forkVersion_dencun]
      · split
        · simp [forkVersion_shapella]
        · split
          · simp [forkVersion_bellatrix]
          · split <;> simp [forkVersion_altair, forkVersion_phase0]
  · simp only [Fork.number, configAt, hle, selectedVersionOffset, Nat.reduceLeDiff,
      false_and, true_and, ↓reduceIte]
    split
    · simp [forkVersion_fusaka]
    · split
      · simp [forkVersion_pectra]
      · split
        · simp [forkVersion_dencun]
        · split
          · simp [forkVersion_shapella]
          · split
            · simp [forkVersion_bellatrix]
            · split <;> simp [forkVersion_altair, forkVersion_phase0]
  · simp only [Fork.number, configAt, hle, selectedVersionOffset, Nat.reduceLeDiff,
      true_and]
    split
    · simp [forkVersion_glamsterdam]
    · split
      · simp [forkVersion_fusaka]
      · split
        · simp [forkVersion_pectra]
        · split
          · simp [forkVersion_dencun]
          · split
            · simp [forkVersion_shapella]
            · split
              · simp [forkVersion_bellatrix]
              · split <;> simp [forkVersion_altair, forkVersion_phase0]

def entry (_ : Memory) (a : Args) : Prop :=
  a.epoch % 8 = 0 ∧ Fits a.epoch 8 ∧
  a.config % 8 = 0 ∧ Fits a.config configSize ∧
  a.out % 4 = 0 ∧ Fits a.out 4 ∧
  Apart a.out 4 a.epoch 8 ∧
  Apart a.out 4 a.config configSize

def readable (_ : Memory) (a : Args) (p : Address) : Prop :=
  Within a.epoch 8 p ∨ Within a.config configSize p

def writable (_ : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out 4 p

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsVersion m' a.out (ref m a)

theorem result_iff_offset {m : Memory} {a : Args} {status : Nat} {m' : Memory} :
    result m a status m' ↔
      status = Status.OK ∧
      HoldsVersion m' a.out
        (versionAt m (a.config + selectedVersionOffset m a.config (u64At m a.epoch) a.fork.number)) := by
  unfold result
  rw [ref_eq_versionAt]

/-- Documented stack bound per ISA (`docs/reference/networking.md`). -/
def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 => 0
  | .riscv64 => 0

/-- ISA-independent contract for `lantern_compute_fork_version`. -/
def spec : Spec Args where
  name := "lantern_compute_fork_version"
  entry := entry
  readable := readable
  writable := writable
  state _ _ _ := False
  resourceFootprint _ _ _ := False
  result := result
  sufficient _ _ := True
  secret _ _ _ := False
  callees := []
  effects _ _ _ effs := effs = []
  stackBound isa _ _ := stackBytes isa

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s m' _ _ hres
  dsimp only [spec] at hres
  rw [hres.1]
  decide

end Lantern.Reference.ComputeForkVersion
