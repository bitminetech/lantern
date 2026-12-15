import LanternReference.RlpHeader
import LanternReference.GetCurrentEpoch
import EthLib.Consensus.PayloadTimeliness

namespace Lantern.Reference.PtcAt

open Lantern.Contract Lantern.Models
open ComputeEpochAtSlot

abbrev Args := RlpHeader.Args
abbrev argsList := RlpHeader.argsList
def currentSlot (m : Memory) (a : Args) := u64At m a.view
def requested (m : Memory) (a : Args) := u64At m (a.view+8)
def forkEpoch (m : Memory) (a : Args) := u64At m (a.view+16)
def shift (m : Memory) (a : Args) := u64At m (a.view+24)

structure Entry (m : Memory) (a : Args) : Prop where
  viewAligned : a.view % 8 = 0
  outAligned : a.out % 8 = 0
  viewFits : Fits a.view 32
  outFits : Fits a.out 16
  apart : Apart a.view 32 a.out 16
  width : shift m a = log2SlotsPerEpoch a.preset

def readable (_ : Memory) (a : Args) (p : Address) := Within a.view 32 p
def writable (_ : Memory) (a : Args) (p : Address) := Within a.out 16 p

/-- Only the state slot and the Gloas epoch are read by ETHLIB's window accessor. -/
def state (m : Memory) (a : Args) :=
  { GetCurrentEpoch.stateAt a.preset m 0 with slot := UInt64.ofNat (currentSlot m a) }

def config (m : Memory) (a : Args) :=
  { EthLib.Consensus.Config.mainnet with GLOAS_FORK_EPOCH := UInt64.ofNat (forkEpoch m a) }

def outcome (v : Except EthLib.Consensus.AccessorError UInt64) : Nat × Nat :=
  match v with
  | .ok pos => (pos.toNat,0)
  | .error (.ptcSlotOutOfRange ..) => (0,71)
  | .error _ => (0,1)

def ref (m : Memory) (a : Args) := outcome
  (EthLib.Consensus.ptcWindowPosition (config m a) (state m a) (UInt64.ofNat (requested m a)))

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a).1 ∧ HoldsU64 m' (a.out+8) (ref m a).2

def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 | .riscv64 => 0

def spec : Spec Args where
  name := "lantern_ptc_at"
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

theorem readHeader {d j : Nat} (he : Entry m a) (hd : d+8 ≤ 32) (hj : j < 8) :
    readable m a (addr (a.view+d) + addr j) := RlpHeader.inside he.viewFits hd hj

def window (n cur s g : Nat) : Nat × Nat :=
  if g ≤ s/n ∧ cur/n ≤ s/n+1 ∧ s/n ≤ cur/n+1 then
    (s+n-cur/n*n,0)
  else (0,71)

open EthLib.Consensus EthLib.Base.Uint64 in
theorem position {p : EthLib.Consensus.Preset} {f : EthLib.Base.Fork}
    (st : BeaconState p f) (cfg : Config) (s : UInt64)
    (hp : p.SLOTS_PER_EPOCH = 8 ∨ p.SLOTS_PER_EPOCH = 32) (hl : p.MIN_SEED_LOOKAHEAD = 1) :
    outcome (ptcWindowPosition cfg st s) =
      window p.SLOTS_PER_EPOCH.toNat st.slot.toNat s.toNat cfg.GLOAS_FORK_EPOCH.toNat := by
  simp only [ptcWindowPosition,getCurrentEpoch,computeEpochAtSlot,hl]
  have cur := st.slot.toNat_lt
  have req := s.toNat_lt
  have inc : liftArith (addChecked (st.slot / p.SLOTS_PER_EPOCH) 1) =
      .ok (st.slot / p.SLOTS_PER_EPOCH + 1) := by
    unfold addChecked
    rw [ite_eq_left]
    · rfl
    · rw [UInt64.toNat_div]
      rcases hp with h | h <;> rw [h] <;> simp <;> omega
  simp only [inc, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]
  clear inc
  split
  next fork =>
    split
    next prev =>
      by_cases h : s / p.SLOTS_PER_EPOCH + 1 = st.slot / p.SLOTS_PER_EPOCH
      · simp only [h]
        rcases hp with e|e <;> simp [e,UInt64.le_iff_toNat_le,← UInt64.toNat_inj,
          UInt64.toNat_add,UInt64.toNat_div,outcome,window] at * <;> (try split) <;> (try simp) <;> omega
      · simp only [h]
        rcases hp with e|e <;> simp [e,UInt64.lt_iff_toNat_lt,← UInt64.toNat_inj,
          UInt64.toNat_add,UInt64.toNat_div,outcome,window] at * <;> (try split) <;> (try simp) <;> omega
    next later =>
      by_cases h : s / p.SLOTS_PER_EPOCH ≤ st.slot / p.SLOTS_PER_EPOCH + 1
      · simp only [h]
        have plus : (s / p.SLOTS_PER_EPOCH - st.slot / p.SLOTS_PER_EPOCH).toNat + (1:UInt64).toNat < 2^64 := by
          rcases hp with e|e <;> simp [e,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le,UInt64.toNat_sub,
            UInt64.toNat_div,UInt64.toNat_add] at * <;> omega
        let d := s / p.SLOTS_PER_EPOCH - st.slot / p.SLOTS_PER_EPOCH + 1
        have product : d.toNat * p.SLOTS_PER_EPOCH.toNat < 2^64 := by
          rcases hp with e|e <;> simp [d,e,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le,UInt64.toNat_sub,
            UInt64.toNat_div,UInt64.toNat_add] at * <;> omega
        have sum : (d * p.SLOTS_PER_EPOCH).toNat + (s % p.SLOTS_PER_EPOCH).toNat < 2^64 := by
          rcases hp with e|e <;> simp [d,e,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le,UInt64.toNat_sub,
            UInt64.toNat_div,UInt64.toNat_add] at * <;> omega
        dsimp [d] at product sum
        simp only [addChecked,ite_eq_left plus,mulChecked,ite_eq_left product,liftArith,Except.mapError,
          ite_true,ite_eq_left sum]
        rcases hp with e|e <;> simp [e,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le,UInt64.toNat_sub,
          UInt64.toNat_div,UInt64.toNat_add,outcome,window] at * <;> (try split) <;> (try simp) <;> omega
      · simp only [h]
        rcases hp with e|e <;> simp [e,UInt64.le_iff_toNat_le,UInt64.toNat_add,
          UInt64.toNat_div,outcome,window] at * <;> (try split) <;> (try simp) <;> omega
  next fork =>
    rcases hp with e|e <;> simp [e,UInt64.le_iff_toNat_le,UInt64.toNat_div,outcome,window] at * <;>
      (try split) <;> (try simp) <;> omega

theorem refEq (m : Memory) (a : Args) :
    ref m a = window (slotsPerEpoch a.preset) (currentSlot m a) (requested m a) (forkEpoch m a) := by
  have hn : (toEthLibPreset a.preset).SLOTS_PER_EPOCH = 8 ∨
      (toEthLibPreset a.preset).SLOTS_PER_EPOCH = 32 := by cases a.preset <;> decide
  have hl : (toEthLibPreset a.preset).MIN_SEED_LOOKAHEAD = 1 := by cases a.preset <;> rfl
  rw [ref,position _ _ _ hn hl]
  change window _ (UInt64.ofNat (currentSlot m a)).toNat _
    (UInt64.ofNat (forkEpoch m a)).toNat = _
  rw [UInt64.toNat_ofNat_of_lt' (show currentSlot m a < 2^64 from GetCurrentEpoch.u64At_lt _ _),
    UInt64.toNat_ofNat_of_lt' (show requested m a < 2^64 from GetCurrentEpoch.u64At_lt _ _),
    UInt64.toNat_ofNat_of_lt' (show forkEpoch m a < 2^64 from GetCurrentEpoch.u64At_lt _ _)]
  rfl

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, readable m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.PtcAt
