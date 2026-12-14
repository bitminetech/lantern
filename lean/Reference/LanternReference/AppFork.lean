import EthLib.Consensus.Time
import LanternReference.ComputeForkVersion

namespace Lantern.Reference.AppFork

open Lantern.Models Lantern.Contract

/-- Portable Config prefix through GLOAS_FORK_EPOCH, excluding all native cache addresses. -/
def scheduleBytes : Nat := 120

/-- The preset choice is compiled into the app object and is part of its image identity. -/
structure Args where
  preset : Preset
  slot : Nat
  schedule : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) : List Nat := [a.slot, a.schedule, a.out]

/-- Project the ETHLIB fork fields from the portable prefix. The adapter's other
fields are defaults. No field beyond the prefix is read. -/
abbrev scheduleAt := ComputeForkVersion.configAt

def ethPreset : Preset → EthLib.Consensus.Preset
  | .mainnet => .mainnet
  | .minimal => .minimal

def epochShift : Preset → Nat
  | .mainnet => 5
  | .minimal => 3

def epoch (p : Preset) (slot : Nat) : Nat := slot / 2 ^ epochShift p

theorem epoch_eq (p : Preset) (slot : UInt64) :
    (EthLib.Consensus.computeEpochAtSlot (ethPreset p) slot).toNat = epoch p slot.toNat := by
  cases p <;> simp [epoch, epochShift, ethPreset, EthLib.Consensus.computeEpochAtSlot,
    EthLib.Consensus.Preset.mainnet, EthLib.Consensus.Preset.minimal, UInt64.toNat_div] <;> rfl

theorem epoch_lt_farFuture (p : Preset) (slot : UInt64) :
    (EthLib.Consensus.computeEpochAtSlot (ethPreset p) slot).toNat <
      EthLib.Consensus.FAR_FUTURE_EPOCH.toNat := by
  rw [epoch_eq]
  have h : slot.toNat < 2 ^ 64 := slot.toBitVec.isLt
  change epoch p slot.toNat < 2 ^ 64 - 1
  cases p <;> simp only [epoch, epochShift, Nat.reducePow] <;> omega

def number : EthLib.Base.Fork → Option Nat
  | .phase0 => some 0
  | .altair => some 1
  | .bellatrix => some 2
  | .shapella => some 3
  | .dencun => some 4
  | .pectra => some 5
  | .fusaka => some 6
  | .glamsterdam => some 7
  | _ => none

theorem number_forkToEthLib (f : Fork) : number (forkToEthLib f) = some f.number := by
  cases f <;> rfl

/-- Direct use of the pinned ETHLIB fork and time behavior. -/
def ref (m : Memory) (a : Args) : Option Nat :=
  let cfg := scheduleAt m a.schedule
  let slot := UInt64.ofNat (u64At m a.slot)
  number (cfg.forkAtEpoch (EthLib.Consensus.computeEpochAtSlot (ethPreset a.preset) slot))

/-- The descending schedule scan, including Phase 0 as the default. -/
def select (m : Memory) (schedule epoch : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if u64At m (schedule + 16 * (k + 1)) ≤ epoch then k + 1
    else select m schedule epoch k

theorem select_le (m : Memory) (schedule epoch : Nat) :
    ∀ k, select m schedule epoch k ≤ k
  | 0 => by simp [select]
  | k + 1 => by
    simp only [select]
    split
    · omega
    · have h := select_le m schedule epoch k
      omega

theorem ref_eq_select (m : Memory) (a : Args) :
    ref m a = some (select m a.schedule (epoch a.preset (u64At m a.slot)) 7) := by
  let s := UInt64.ofNat (u64At m a.slot)
  let q := EthLib.Consensus.computeEpochAtSlot (ethPreset a.preset) s
  have hs : s.toNat = u64At m a.slot :=
    UInt64.toNat_ofNat_of_lt' (ComputeForkVersion.u64At_lt m a.slot)
  have hq : q.toNat = epoch a.preset (u64At m a.slot) := by
    change (EthLib.Consensus.computeEpochAtSlot (ethPreset a.preset) s).toNat = _
    rw [epoch_eq, hs]
  have hheze : ¬ (EthLib.Consensus.FAR_FUTURE_EPOCH ≤ q) := by
    change ¬ (EthLib.Consensus.FAR_FUTURE_EPOCH.toNat ≤ q.toNat)
    exact Nat.not_le_of_gt (epoch_lt_farFuture a.preset s)
  have hle (off : Nat) :
      UInt64.ofNat (u64At m (a.schedule + off)) ≤ q ↔
        u64At m (a.schedule + off) ≤ epoch a.preset (u64At m a.slot) := by
    change (UInt64.ofNat (u64At m (a.schedule + off))).toNat ≤ q.toNat ↔ _
    rw [UInt64.toNat_ofNat_of_lt' (ComputeForkVersion.u64At_lt m _), hq]
  have number_ite (p : Prop) [Decidable p] (x y : EthLib.Base.Fork) :
      number (if p then x else y) = (if p then number x else number y) := by
    split <;> rfl
  have some_ite (p : Prop) [Decidable p] (x y : Nat) :
      some (if p then x else y) = (if p then some x else some y) := by
    split <;> rfl
  change number ((scheduleAt m a.schedule).forkAtEpoch q) = _
  simp only [EthLib.Consensus.Config.forkAtEpoch, ComputeForkVersion.configAt,
    hle, hheze, ↓reduceIte, select, number_ite, some_ite]
  rfl

structure Entry (_ : Memory) (a : Args) : Prop where
  slotAligned : a.slot % 8 = 0
  slotFits : Fits a.slot 8
  scheduleAligned : a.schedule % 8 = 0
  scheduleFits : Fits a.schedule scheduleBytes
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8
  outSlot : Apart a.out 8 a.slot 8
  outSchedule : Apart a.out 8 a.schedule scheduleBytes

def readable (_ : Memory) (a : Args) (p : Address) : Prop :=
  Within a.slot 8 p ∨ Within a.schedule scheduleBytes p

def writable (_ : Memory) (a : Args) (p : Address) : Prop := Within a.out 8 p

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ ref m a = some (u64At m' a.out)

theorem result_iff_select (m : Memory) (a : Args) (status : Nat) (m' : Memory) :
    result m a status m' ↔
      status = Status.OK ∧ u64At m' a.out = select m a.schedule (epoch a.preset (u64At m a.slot)) 7 := by
  rw [result, ref_eq_select]
  simp [eq_comm]

def spec : Spec Args where
  name := "lantern_app_fork"
  entry := Entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status m' _ _ h
  have hs : status = Status.OK := h.1
  rw [hs]
  decide

end Lantern.Reference.AppFork
