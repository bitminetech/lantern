import LanternReference.IsValidTerminalPowBlock
import LanternReference.ComputeEpochAtSlot
import EthLib.Base.Proofs.ByteOrder

namespace Lantern.Reference.ValidateMergeBlock

open Lantern.Models Lantern.Contract EthLib.Base
open ComputeEpochAtSlot (log2SlotsPerEpoch toEthLibPreset)

set_option maxHeartbeats 1800000

structure Quad where
  w0 : Nat
  w1 : Nat
  w2 : Nat
  w3 : Nat
  deriving DecidableEq, Repr

def zero : Quad := ⟨0,0,0,0⟩

def quadAt (m : Memory) (p : Nat) : Quad :=
  ⟨u64At m p, u64At m (p+8), u64At m (p+16), u64At m (p+24)⟩

def lower (x y : Quad) : Bool :=
  U256Lo.limbsLo x.w3 x.w2 x.w1 x.w0 y.w3 y.w2 y.w1 y.w0

structure Args where
  preset : Preset
  block : Nat
  terminal : Nat
  parent : Nat
  config : Nat
  extent : Nat
  bodyOff : Nat
  payloadOff : Nat
  slot : Nat
  activation : Nat
  payloadHash : Quad
  overrideHash : Quad
  terminalHash : Quad
  linkHash : Quad
  priorHash : Quad
  total : Quad
  earlier : Quad
  threshold : Quad
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.block,a.terminal,a.parent,a.config]

def payloadField : Preset → Nat
  | .mainnet => 448
  | .minimal => 392

def body (a : Args) := a.block + a.bodyOff
def payload (a : Args) := body a + a.payloadOff
def epoch (a : Args) := a.slot >>> log2SlotsPerEpoch a.preset

structure Entry (m : Memory) (a : Args) : Prop where
  blockFit : Fits a.block a.extent
  configFit : Fits a.config 1928
  terminalFit : a.terminal ≠ 0 → Fits a.terminal 96
  parentFit : a.parent ≠ 0 → Fits a.parent 96
  blockAligned : a.block % 8 = 0
  configAligned : a.config % 8 = 0
  terminalAligned : a.terminal % 8 = 0
  parentAligned : a.parent % 8 = 0
  bodyAligned : a.bodyOff % 8 = 0
  payloadAligned : a.payloadOff % 8 = 0
  bodyMin : 104 ≤ a.bodyOff
  payloadMin : payloadField a.preset + 16 ≤ a.payloadOff
  withinBlock : a.bodyOff + a.payloadOff + 544 ≤ a.extent
  bodyOffEq : u64At m (a.block+88) = a.bodyOff
  payloadOffEq : u64At m (body a + payloadField a.preset) = a.payloadOff
  slotEq : u64At m (a.block+8) = a.slot
  activationEq : u64At m (a.config+1016) = a.activation
  payloadHashEq : quadAt m (payload a+8) = a.payloadHash
  overrideHashEq : quadAt m (a.config+984) = a.overrideHash
  terminalHashEq : a.terminal ≠ 0 → quadAt m a.terminal = a.terminalHash
  linkHashEq : a.terminal ≠ 0 → quadAt m (a.terminal+32) = a.linkHash
  priorHashEq : a.parent ≠ 0 → quadAt m a.parent = a.priorHash
  totalEq : a.terminal ≠ 0 → quadAt m (a.terminal+64) = a.total
  earlierEq : a.parent ≠ 0 → quadAt m (a.parent+64) = a.earlier
  thresholdEq : quadAt m (a.config+952) = a.threshold

def Readable (a : Args) (q : Address) : Prop :=
  Within a.block a.extent q ∨ Within a.config 1928 q ∨
    (a.terminal ≠ 0 ∧ Within a.terminal 96 q) ∨ (a.parent ≠ 0 ∧ Within a.parent 96 q)

def Writable (_ : Args) (_ : Address) : Prop := False

def decision (a : Args) : Nat :=
  if a.overrideHash = zero then
    if a.terminal ≠ 0 ∧ a.parent ≠ 0 ∧ a.payloadHash = a.terminalHash ∧
        a.linkHash = a.priorHash ∧ lower a.total a.threshold = false ∧
        lower a.earlier a.threshold = true then 0 else 47
  else if a.activation ≤ epoch a ∧ a.payloadHash = a.overrideHash then 0 else 47

def hashAt (m : Memory) (p : Nat) : Hash32 :=
  Vector.ofFn fun i : Fin 32 => byteAt m (p+i.val)

private theorem number (m : Memory) (p : Nat) :
    ByteOrder.ofLE (hashAt m p) = (U256Lo.u256At m p).toNat := by
  have h := ByteOrder.ofLE_lt (hashAt m p)
  rw [show (256 : Nat)^32 = 2^256 by decide] at h
  exact (Nat.mod_eq_of_lt h).symm

private theorem sameNumber {x y : Hash32} :
    x = y ↔ ByteOrder.ofLE x = ByteOrder.ofLE y := by
  refine ⟨congrArg _,fun h => ?_⟩
  simpa only [ByteOrder.toLE_ofLE] using congrArg (ByteOrder.toLE 32) h

theorem hash_eq (m : Memory) (p q : Nat) :
    hashAt m p = hashAt m q ↔ quadAt m p = quadAt m q := by
  rw [sameNumber, number, number, U256Lo.u256At_toNat_eq_limbs, U256Lo.u256At_toNat_eq_limbs]
  have hp := U256Lo.u64At_lt m p
  have hq := U256Lo.u64At_lt m q
  have hp1 := U256Lo.u64At_lt m (p+8)
  have hq1 := U256Lo.u64At_lt m (q+8)
  have hp2 := U256Lo.u64At_lt m (p+16)
  have hq2 := U256Lo.u64At_lt m (q+16)
  simp only [quadAt,Quad.mk.injEq]
  omega

theorem emptyHash (m : Memory) (p : Nat) :
    hashAt m p = Vector.replicate 32 0 ↔ quadAt m p = zero := by
  rw [sameNumber, number, U256Lo.u256At_toNat_eq_limbs,
    show ByteOrder.ofLE (Vector.replicate 32 0) = 0 by decide]
  simp only [quadAt,zero,Quad.mk.injEq]
  omega

section
open EthLib.Consensus

def powAt (m : Memory) (p : Nat) : PowBlock :=
  ⟨hashAt m p, hashAt m (p+32), U256Lo.u256At m (p+64)⟩

def lookup (m : Memory) (p : Nat) (key : Hash32) : Option PowBlock :=
  if p ≠ 0 ∧ key = hashAt m p then some (powAt m p) else none

private theorem valid {m : Memory} {a : Args} (h : Entry m a)
    (t : a.terminal ≠ 0) (p : a.parent ≠ 0) (cfg : Config)
    (td : cfg.TERMINAL_TOTAL_DIFFICULTY = U256Lo.u256At m (a.config+952)) :
    isValidTerminalPowBlock cfg (powAt m a.terminal) (powAt m a.parent) =
      ((!lower a.total a.threshold) && lower a.earlier a.threshold) := by
  have eq := IsValidTerminalPowBlock.expectedValid_eq_u256Lo m ⟨a.terminal,a.parent,a.config,0⟩
  rw [U256Lo.u256Lo_eq_limbsLo, U256Lo.u256Lo_eq_limbsLo] at eq
  unfold isValidTerminalPowBlock
  rw [td, ← h.totalEq t, ← h.earlierEq p, ← h.thresholdEq]
  exact eq

def outcome : Except ForkChoiceError Unit → Nat
  | .ok _ => 0
  | .error _ => 47

/-- A missing record or a record returned under the wrong key denotes a failed
    lookup. No lookup is required in the configured override case. -/
theorem agrees {m : Memory} {a : Args} (h : Entry m a)
    (cfg : Config) (get : Hash32 → Option PowBlock)
    (b : BeaconBlock (toEthLibPreset a.preset) .bellatrix)
    (fork : EthLib.Base.Fork.bellatrix ≤ .bellatrix ∧ EthLib.Base.Fork.bellatrix < .glamsterdam)
    (slot : b.slot.toNat = a.slot)
    (key : (b.body.executionPayload fork).parentHash = hashAt m (payload a+8))
    (override : cfg.TERMINAL_BLOCK_HASH = hashAt m (a.config+984))
    (activation : cfg.TERMINAL_BLOCK_HASH_ACTIVATION_EPOCH.toNat = a.activation)
    (td : cfg.TERMINAL_TOTAL_DIFFICULTY = U256Lo.u256At m (a.config+952))
    (first : a.overrideHash = zero →
      get (hashAt m (payload a+8)) = lookup m a.terminal (hashAt m (payload a+8)))
    (second : a.overrideHash = zero → a.terminal ≠ 0 → a.payloadHash = a.terminalHash →
      get (hashAt m (a.terminal+32)) = lookup m a.parent (hashAt m (a.terminal+32))) :
    outcome (validateMergeBlock cfg get b fork) = decision a := by
  have he : (computeEpochAtSlot (toEthLibPreset a.preset) b.slot).toNat = epoch a := by
    unfold computeEpochAtSlot epoch
    rw [UInt64.toNat_div, slot, Nat.shiftRight_eq_div_pow, ← ComputeEpochAtSlot.slotsPerEpoch_eq_pow]
    rfl
  have active : computeEpochAtSlot (toEthLibPreset a.preset) b.slot <
      cfg.TERMINAL_BLOCK_HASH_ACTIVATION_EPOCH ↔ epoch a < a.activation := by
    rw [← he, ← activation]
    rfl
  simp only [validateMergeBlock, key, override, ne_eq, emptyHash, h.overrideHashEq, decision]
  by_cases z : a.overrideHash = zero
  · simp only [z, not_true_eq_false, ↓reduceIte, first z, lookup, hash_eq, h.payloadHashEq]
    by_cases t : a.terminal = 0
    · simp [t]; rfl
    simp only [h.terminalHashEq t,t,ne_eq, not_false_eq_true,true_and]
    by_cases k : a.payloadHash = a.terminalHash
    · simp only [k,↓reduceIte, true_and, show (powAt m a.terminal).parentHash =
        hashAt m (a.terminal+32) from rfl, second z t k, lookup, hash_eq, h.linkHashEq t]
      by_cases p : a.parent = 0
      · simp [p]; rfl
      simp only [h.priorHashEq p,ne_eq,p,not_false_eq_true,true_and]
      by_cases l : a.linkHash = a.priorHash
      · cases h1 : lower a.total a.threshold <;> cases h2 : lower a.earlier a.threshold <;>
          simp [l,valid h t p cfg td,h1,h2] <;> rfl
      · simp [l]; rfl
    · simp [k]; rfl
  · by_cases time : epoch a < a.activation
    · simp [z, active, time, Nat.not_le.mpr time]; rfl
    · by_cases same : a.payloadHash = a.overrideHash <;>
        simp [z, active, time, Nat.le_of_not_lt time, hash_eq, h.payloadHashEq, h.overrideHashEq, same] <;> rfl
end

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  status = decision a ∧ f = m

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q

def spec : Spec Args where
  name := "lantern_validate_merge_block"
  entry := Entry
  readable := fun _ a => Readable a
  writable := fun _ a => Writable a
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

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status f _ _ h
  change result m a status f at h
  rw [h.1]
  unfold decision
  split <;> split <;> decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.ValidateMergeBlock
