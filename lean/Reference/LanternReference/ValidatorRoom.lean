import LanternReference.RlpHeader
import LanternReference.SeenSize
import LanternReference.GenesisSize

namespace Lantern.Reference.ValidatorRoom
open Lantern.Contract Lantern.Models

abbrev Args := RlpHeader.Args
abbrev argsList := RlpHeader.argsList

def field (m : Memory) (a : Args) (d : Nat) := SeenSize.ethRead m (a.view+d) 8

def extent (m : Memory) (a : Args) (d : Nat) :=
  field m a (d+16) - field m a d

def free (m : Memory) (a : Args) (d stride : Nat) :=
  extent m a d / stride - field m a (d+8)

def sane (m : Memory) (a : Args) (d stride : Nat) :=
  field m a d ≤ field m a (d+16) ∧ field m a (d+8) ≤ extent m a d / stride

structure Entry (m : Memory) (a : Args) : Prop where
  viewAligned : a.view % 8 = 0
  outAligned : a.out % 8 = 0
  viewFits : Fits a.view 120
  outFits : Fits a.out 8
  apart : Apart a.view 120 a.out 8
  validators : sane m a 0 GenesisSize.validatorStride
  balances : sane m a 24 GenesisSize.balanceStride
  previous : sane m a 48 1
  current : sane m a 72 1
  inactivity : sane m a 96 8

def readable (_ : Memory) (a : Args) (p : Address) := Within a.view 120 p
def writable (_ : Memory) (a : Args) (p : Address) := Within a.out 8 p

/-- Physical headroom, independently of the consensus limit on the registry. -/
def ref (m : Memory) (a : Args) :=
  min (min (min (min (free m a 0 GenesisSize.validatorStride)
    (free m a 24 GenesisSize.balanceStride)) (free m a 48 1)) (free m a 72 1)) (free m a 96 8)

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a)

def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 | .riscv64 => 0

def spec : Spec Args where
  name := "lantern_validator_room"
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

theorem readHeader {d j : Nat} (he : Entry m a) (hd : d+8 ≤ 120) (hj : j < 8) :
    readable m a (addr (a.view+d) + addr j) := RlpHeader.inside he.viewFits hd hj


theorem phase0 {m : Memory} {a : Args}
    (pad : ∀ d ∈ [48,72,96], extent m a d = extent m a 0 ∧ field m a (d+8) = field m a 8) :
    ref m a = min (free m a 0 GenesisSize.validatorStride) (free m a 24 GenesisSize.balanceStride) := by
  have h := pad 48 (by decide)
  have i := pad 72 (by decide)
  have j := pad 96 (by decide)
  simp only [Nat.reduceAdd,Nat.zero_add,Nat.div_one,ref,free,h.1,h.2,i.1,i.2,j.1,j.2,GenesisSize.validatorStride,GenesisSize.balanceStride]
  omega

theorem registry {p : EthLib.Consensus.Preset} {f : EthLib.Base.Fork}
    (st : EthLib.Consensus.BeaconState p f) (he : Entry m a)
    (h : field m a 8 = st.validators.data.size) :
    st.validators.data.size + ref m a ≤ extent m a 0 / GenesisSize.validatorStride := by
  have hv := he.validators.2
  change field m a 8 ≤ extent m a 0 / GenesisSize.validatorStride at hv
  have tail : ref m a ≤ free m a 0 GenesisSize.validatorStride := by unfold ref; omega
  rw [← h, Nat.add_comm]
  exact (Nat.le_sub_iff_add_le hv).mp tail

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, readable m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.ValidatorRoom
