import EthLib.Consensus.ForkChoice.PayloadVotes
import LanternReference.RlpHeader
import LanternReference.SeenSize
import LanternReference.GenesisSize

namespace Lantern.Reference.PayloadVote
open Lantern.Contract Lantern.Models

abbrev Args := RlpHeader.Args
abbrev argsList := RlpHeader.argsList

def field (m : Memory) (a : Args) (d : Nat) := SeenSize.ethRead m (a.view+d) 8


def word (m : Memory) (a : Args) (d : Nat) : Address := addr (field m a d)

def count (a : Args) := (GenesisSize.ethPreset a.preset).PTC_SIZE.toNat

def present (m : Memory) (a : Args) (i : Nat) := word m a (56+16*i)
def values (m : Memory) (a : Args) (i : Nat) := word m a (64+16*i)
def side (m : Memory) (a : Args) := decide (field m a 32 = 0)
def vote (m : Memory) (a : Args) (i : Nat) : Option Bool :=
  if (present m a (i/64)).getLsbD (i%64) then
    some ((values m a (i/64)).getLsbD (i%64))
  else none

def votes (m : Memory) (a : Args) : Vector (Option Bool) (count a) :=
  ⟨((List.range' 0 (count a)).map (vote m a)).toArray, by simp⟩

def ref (m : Memory) (a : Args) : Nat :=
  let want := side m a
  let majority := EthLib.Consensus.ptcMajority
    (EthLib.Consensus.ptcThreshold (GenesisSize.ethPreset a.preset)) (votes m a) want
  (if field m a 40 = 0 then !want else majority).toNat

structure Entry (m : Memory) (a : Args) : Prop where
  viewAligned : a.view % 8 = 0
  outAligned : a.out % 8 = 0
  viewFits : Fits a.view 184
  outFits : Fits a.out 8
  apart : Apart a.view 184 a.out 8
  mask1 : field m a 0 = 0x5555555555555555
  mask2 : field m a 8 = 0x3333333333333333
  mask4 : field m a 16 = 0x0f0f0f0f0f0f0f0f
  mask8 : field m a 24 = 0x00ff00ff00ff00ff
  inversion : field m a 32 = 0 ∨ field m a 32 = 2^64-1
  verified : field m a 40 = 0 ∨ field m a 40 = 1
  threshold : field m a 48 = EthLib.Consensus.ptcThreshold (GenesisSize.ethPreset a.preset)
  padding : ∀ i, count a ≤ i → i < 512 → vote m a i = none

def readable (_ : Memory) (a : Args) (p : Address) := Within a.view 184 p
def writable (_ : Memory) (a : Args) (p : Address) := Within a.out 8 p

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a)

def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 | .riscv64 => 0

def spec : Spec Args where
  name := "lantern_payload_vote"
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

theorem readHeader {d j : Nat} (he : Entry m a) (hd : d+8 ≤ 184) (hj : j < 8) :
    readable m a (addr (a.view+d) + addr j) := RlpHeader.inside he.viewFits hd hj


abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, readable m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.PayloadVote
