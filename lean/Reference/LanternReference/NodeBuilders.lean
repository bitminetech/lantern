import EthLib.Consensus.Containers.State
import LanternReference.Common

/-! The internal portable view of the pinned EthLib `BeaconState.builders` field. -/
namespace Lantern.Reference.NodeBuilders

open Lantern.Models Lantern.Contract
open EthLib.Consensus

/-- Arguments and independently established full state extent. The selected entry gives the fork. -/
structure Args where
  fork : Lantern.Models.Fork
  preset : Lantern.Models.Preset
  state : Nat
  stateBytes : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) : List Nat := [a.state, a.out]

def toEthLibPreset : Lantern.Models.Preset → EthLib.Consensus.Preset
  | .mainnet => .mainnet
  | .minimal => .minimal

def hasBuilders (fork : Lantern.Models.Fork) : Bool :=
  decide (EthLib.Base.Fork.glamsterdam ≤ forkToEthLib fork)

theorem hasBuilders_eq (fork : Lantern.Models.Fork) :
    hasBuilders fork = (fork == .gloas) := by cases fork <;> decide

/-- Read the actual optional EthLib field at the given fork. -/
def registry (a : Args)
    (s : BeaconState (toEthLibPreset a.preset) (forkToEthLib a.fork)) : Option Builders :=
  if h : EthLib.Base.Fork.glamsterdam ≤ forkToEthLib a.fork then some (s.builders h)
  else none

/-- Portable fixed-header extent, from `BeaconState__fixed` in `include/types.inc`. -/
def fixedBytes : Lantern.Models.Preset → Lantern.Models.Fork → Nat
  | .mainnet, .phase0 => 0x2901e8
  | .mainnet, .altair => 0x29c258
  | .mainnet, .bellatrix => 0x29c268
  | .mainnet, .capella | .mainnet, .deneb => 0x29c288
  | .mainnet, .electra => 0x29c2e8
  | .mainnet, .fulu => 0x29c4e8
  | .mainnet, .gloas => 0x2fd740
  | .minimal, .phase0 => 0x1be8
  | .minimal, .altair => 0x2858
  | .minimal, .bellatrix => 0x2868
  | .minimal, .capella | .minimal, .deneb => 0x2888
  | .minimal, .electra => 0x28e8
  | .minimal, .fulu => 0x2968
  | .minimal, .gloas => 0x3948

def buildersRef : Lantern.Models.Preset → Nat
  | .mainnet => 0x29c4f8
  | .minimal => 0x2978

/-- The next variable part in the Gloas state, `BeaconState_builder_pending_withdrawals`. -/
def nextRef : Lantern.Models.Preset → Nat
  | .mainnet => 0x29d710
  | .minimal => 0x2d18

def stride : Nat := 96
def outBytes : Nat := 24
def noStateAnswer : Nat := 66

def partOffset (m : Memory) (a : Args) : Nat := u64At m (a.state + buildersRef a.preset)
def partCount (m : Memory) (a : Args) : Nat := u64At m (a.state + buildersRef a.preset + 8)
def partEnd (m : Memory) (a : Args) : Nat := u64At m (a.state + nextRef a.preset)

theorem buildersRef_bound (p : Lantern.Models.Preset) :
    buildersRef p + 16 ≤ fixedBytes p .gloas := by cases p <;> decide

theorem buildersRef_aligned (p : Lantern.Models.Preset) :
    buildersRef p % 8 = 0 := by cases p <;> decide

theorem nextRef_bound (p : Lantern.Models.Preset) :
    nextRef p + 16 ≤ fixedBytes p .gloas := by cases p <;> decide

/-- The six fields occupy their portable in-memory positions. Bytes 69–71 are padding. -/
def HoldsBuilder (m : Memory) (start : Nat) (b : Builder) : Prop :=
  (∀ i : Fin 48, byteAt m (start + i.val) = b.pubkey.bytes[i]) ∧
  byteAt m (start + 48) = b.version ∧
  (∀ i : Fin 20, byteAt m (start + 49 + i.val) = b.executionAddress[i]) ∧
  HoldsU64 m (start + 72) b.balance.toNat ∧
  HoldsU64 m (start + 80) b.depositEpoch.toNat ∧
  HoldsU64 m (start + 88) b.withdrawableEpoch.toNat

/-- `Builders` is the pinned progressive list with no preset-specific logical length restriction.
The storage adapter represents every element in order using its typed EthLib fields. -/
def HoldsRegistry (m : Memory) (a : Args) (builders : Builders) : Prop :=
  partCount m a = builders.data.size ∧
  ∀ i : Fin builders.data.size,
    HoldsBuilder m (a.state + partOffset m a + stride * i.val) builders.data[i]

structure ActiveLayout (m : Memory) (a : Args) : Prop where
  offsetAligned : partOffset m a % 8 = 0
  endAligned : partEnd m a % 8 = 0
  startsAfterFixed : fixedBytes a.preset a.fork ≤ partOffset m a
  fitsBeforeNext : partOffset m a + stride * partCount m a ≤ partEnd m a
  nextFits : partEnd m a ≤ a.stateBytes
  validBuilders : ∃ builders : Builders, HoldsRegistry m a builders

structure Entry (m : Memory) (a : Args) : Prop where
  stateAligned : a.state % 8 = 0
  outAligned : a.out % 8 = 0
  stateFits : Fits a.state a.stateBytes
  outFits : Fits a.out outBytes
  apart : Apart a.out outBytes a.state a.stateBytes
  stateSized : HoldsU64 m a.state a.stateBytes
  fixedFits : fixedBytes a.preset a.fork ≤ a.stateBytes
  active : hasBuilders a.fork = true → ActiveLayout m a

def readable (_ : Memory) (a : Args) (p : Address) : Prop := Within a.state a.stateBytes p

def writable (_ : Memory) (a : Args) (p : Address) : Prop := Within a.out outBytes p

def result (m : Memory) (a : Args) (status : Nat) (after : Memory) : Prop :=
  SameBytes m after a.state a.stateBytes ∧
  if hasBuilders a.fork then
    status = Status.OK ∧ HoldsU64 after a.out (partOffset m a) ∧
    HoldsU64 after (a.out + 8) (partCount m a) ∧ HoldsU64 after (a.out + 16) stride
  else
    status = noStateAnswer ∧ SameBytes m after a.out outBytes

def spec : Spec Args where
  name := "lantern_node_builders"
  entry := Entry
  readable := readable
  writable := writable
  state := readable
  result := result
  sufficient _ _ := True
  secret _ a p := ¬(hasBuilders a.fork = true ∧ Within (a.state + buildersRef a.preset) 16 p)
  callees := []
  stackBound isa _ _ := if isa = .x86_64 then 8 else 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status after _ _ h
  change result m a status after at h
  unfold result at h
  split at h <;> rcases h with ⟨_, rfl, _⟩ <;> decide

/-- All concrete field addresses inside a nonempty view stay within the accessible state. -/
theorem entryAddress {m : Memory} {a : Args} (he : Entry m a) (active : hasBuilders a.fork = true)
    {index offset : Nat} (hi : index < partCount m a) (hf : offset < stride) :
    let address := a.state + partOffset m a + stride * index + offset
    a.state ≤ address ∧ address < a.state + a.stateBytes ∧ address < 2 ^ 64 := by
  have layout := he.active active
  have hc := Nat.mul_le_mul_left stride (Nat.succ_le_of_lt hi)
  rw [Nat.mul_succ] at hc
  have hfit := he.stateFits
  unfold Fits at hfit
  have hp := layout.fitsBeforeNext
  have hn := layout.nextFits
  dsimp
  omega

theorem entryAligned {m : Memory} {a : Args} (he : Entry m a)
    (active : hasBuilders a.fork = true) (index : Nat) :
    (a.state + partOffset m a + stride * index) % 8 = 0 := by
  rw [Nat.add_mod, Nat.add_mod a.state, he.stateAligned, (he.active active).offsetAligned,
    Nat.mul_mod]
  simp [stride]

/-- Match the actual state field to the view's count and each of its six portable entry fields.
Before Gloas, the field is absent and all output bytes are preserved. -/
theorem ethLibResult {m after : Memory} {a : Args} {status : Nat}
    (s : BeaconState (toEthLibPreset a.preset) (forkToEthLib a.fork))
    (represented : ∀ builders, registry a s = some builders → HoldsRegistry m a builders)
    (h : result m a status after) :
    match registry a s with
    | none => status = noStateAnswer ∧ SameBytes m after a.out outBytes
    | some builders => status = Status.OK ∧ HoldsU64 after a.out (partOffset m a) ∧
        HoldsU64 after (a.out + 8) builders.data.size ∧ HoldsU64 after (a.out + 16) stride ∧
        ∀ i : Fin builders.data.size,
          HoldsBuilder m (a.state + partOffset m a + stride * i.val) builders.data[i] := by
  unfold result at h
  by_cases hf : EthLib.Base.Fork.glamsterdam ≤ forkToEthLib a.fork
  · have hflag : hasBuilders a.fork = true := decide_eq_true hf
    simp only [hflag, ite_true] at h
    let builders := s.builders hf
    have hreg : registry a s = some builders := by simp [registry, hf, builders]
    have hr := represented builders hreg
    rw [hreg]
    obtain ⟨_, hs, ho, hc, hb⟩ := h
    rw [hr.1] at hc
    exact ⟨hs, ho, hc, hb, hr.2⟩
  · have hflag : hasBuilders a.fork = false := decide_eq_false hf
    simp only [hflag, Bool.false_eq_true, ite_false] at h
    simpa [registry, hf] using h.2

def ControlTrace (M : Machine Args) (execution : M.Env → M.Final → List Address → Prop) : Prop :=
  ∀ e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂, spec.entry m₁ a → spec.entry m₂ a →
    M.admissible e₁ m₁ a → M.admissible e₂ m₂ a → M.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    execution e₁ f₁ pcs₁ → execution e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.NodeBuilders
