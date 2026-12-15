import LanternReference.RlpHeader
import LanternReference.SeenSize
import LanternReference.GenesisSize

namespace Lantern.Reference.BlockScratch
open Lantern.Contract Lantern.Models

abbrev Args := RlpHeader.Args
abbrev argsList := RlpHeader.argsList

def field (m : Memory) (a : Args) (d : Nat) := SeenSize.ethRead m (a.view+d) 8

structure Entry (m : Memory) (a : Args) : Prop where
  viewAligned : a.view % 8 = 0
  outAligned : a.out % 8 = 0
  viewFits : Fits a.view 56
  outFits : Fits a.out 8
  apart : Apart a.view 56 a.out 8
  validators : field m a 0 < 2^57
  attest : field m a 8 < 2^32
  sync : field m a 16 < 2^32
  transactions : field m a 40 + field m a 48 < 2^64

def readable (_ : Memory) (a : Args) (p : Address) := Within a.view 56 p
def writable (_ : Memory) (a : Args) (p : Address) := Within a.out 8 p

/-- Attestations use ten lists and the sync aggregate uses one. Their
fixed costs include the headers. Sequential phases reuse the same space. -/
def required (m : Memory) (a : Args) (n : Nat) :=
  max (max (max (max (10*(8*n) + field m a 8) (8*n + field m a 16))
    (field m a 24)) (field m a 32)) (field m a 40 + field m a 48)

def ref (m : Memory) (a : Args) := required m a (field m a 0)

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a)

def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 | .riscv64 => 0

def spec : Spec Args where
  name := "lantern_block_scratch"
  entry := Entry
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
  intro m a status m' _ _ hr
  change result m a status m' at hr
  rw [hr.1]
  decide

variable {m : Memory} {a : Args}

theorem readHeader {d j : Nat} (he : Entry m a) (hd : d+8 ≤ 56) (hj : j < 8) :
    readable m a (addr (a.view+d) + addr j) := RlpHeader.inside he.viewFits hd hj


/-- Reserve at most one new validator per pending deposit processed.
Before Electra the queue is absent, so the caller supplies zero passes. -/
def projected {f : EthLib.Base.Fork} (p : Preset)
    (st : EthLib.Consensus.BeaconState (GenesisSize.ethPreset p) f) (passes : Nat) :=
  st.validators.data.size + passes*(GenesisSize.ethPreset p).MAX_PENDING_DEPOSITS_PER_EPOCH.toNat

theorem rate (p : Preset) :
    (GenesisSize.ethPreset p).MAX_PENDING_DEPOSITS_PER_EPOCH.toNat = 16 := by
  cases p <;> decide

theorem covers {f : EthLib.Base.Fork}
    (st : EthLib.Consensus.BeaconState (GenesisSize.ethPreset a.preset) f) (passes n : Nat)
    (hn : n ≤ projected a.preset st passes) (copy : field m a 0 = projected a.preset st passes) :
    required m a n ≤ ref m a := by
  rw [ref,copy]
  unfold required
  omega

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, readable m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.BlockScratch
