import LanternReference.GetMaxPayloadGasLimit
import EthLib.Consensus.HonestProposer
import LanternReference.NodeWindow

namespace Lantern.Reference.NodeEth1Period

open Lantern.Models Lantern.Contract EthLib.Base

structure Args where
  preset : Preset
  slot : Nat
  duration : Nat
  genesis : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.slot, a.duration, a.genesis, a.out]

def Readable (a : Args) (p : Address) :=
  Within a.slot 8 p ∨ Within a.duration 8 p ∨ Within a.genesis 8 p

structure Entry (_ : Memory) (a : Args) : Prop where
  slotAligned : a.slot % 8 = 0
  slotFits : Fits a.slot 8
  durationAligned : a.duration % 8 = 0
  durationFits : Fits a.duration 8
  genesisAligned : a.genesis % 8 = 0
  genesisFits : Fits a.genesis 8
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8
  outSlot : Apart a.out 8 a.slot 8
  outDuration : Apart a.out 8 a.duration 8
  outGenesis : Apart a.out 8 a.genesis 8


abbrev input := NodeWindow.input
abbrev input_nat := NodeWindow.input_nat
abbrev word := NodeWindow.word

def amount : Preset → Nat
  | .mainnet => 11
  | .minimal => 5

def period (p : Preset) : UInt64 := UInt64.ofNat (2 ^ amount p)

theorem period_eq (p : Preset) :
    let preset := ComputeEpochAtSlot.toEthLibPreset p
    Uint64.mulChecked preset.EPOCHS_PER_ETH1_VOTING_PERIOD preset.SLOTS_PER_EPOCH =
      .ok (period p) := by
  cases p <;> rfl

def checkedPeriod (p : Preset) (slot duration genesisMs : UInt64) : Except ArithError UInt64 := do
  let first := slot - slot % period p
  let time ← Uint64.addChecked genesisMs (← Uint64.mulChecked first duration)
  return EthLib.Consensus.millisecondsToSeconds time

/-- Store.genesis_time_ms is already converted. Recover the proposer's full operation
    for every state by supplying the pinned conversion, including saturation. -/
theorem voting_exact (p : Preset) (cfg : EthLib.Consensus.Config) {fork}
    (state : EthLib.Consensus.BeaconState (ComputeEpochAtSlot.toEthLibPreset p) fork) :
    EthLib.Consensus.votingPeriodStartTime cfg state =
      (checkedPeriod p state.slot cfg.SLOT_DURATION_MS
        (EthLib.Consensus.secondsToMilliseconds state.genesisTime)).mapError .arith := by
  unfold EthLib.Consensus.votingPeriodStartTime
  rw [period_eq]
  have h : period p ≠ 0 := by cases p <;> decide
  simp only [Except.mapError, bind, Except.bind, ite_eq_right h]
  unfold EthLib.Consensus.computeTimeAtSlot EthLib.Consensus.computeTimeAtSlotMs checkedPeriod
  dsimp only
  cases Uint64.mulChecked (state.slot - state.slot % period p) cfg.SLOT_DURATION_MS <;> rfl

def ref (m : Memory) (a : Args) :=
  checkedPeriod a.preset (input m a.slot) (input m a.duration) (input m a.genesis)

def first (p : Preset) (x : Nat) := x / 2 ^ amount p * 2 ^ amount p

theorem first_eq (p : Preset) (x : UInt64) :
    (x - x % period p).toNat = first p x.toNat := by
  have h : x % period p ≤ x := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_mod]
    exact Nat.mod_le _ _
  rw [UInt64.toNat_sub_of_le _ _ h, UInt64.toNat_mod,
      show (period p).toNat = 2 ^ amount p by cases p <;> rfl]
  unfold first
  cases p <;> simp only [amount] <;> omega

def product (m : Memory) (a : Args) :=
  first a.preset (u64At m a.slot) * u64At m a.duration
def total (m : Memory) (a : Args) := product m a + u64At m a.genesis

theorem checked_eq (p : Preset) (x d g : UInt64) :
    let n := first p x.toNat * d.toNat + g.toNat
    checkedPeriod p x d g =
      if n < 2^64 then .ok (UInt64.ofNat (n / 1000)) else .error .overflow := by
  dsimp only
  unfold checkedPeriod
  dsimp only
  rw [Uint64.mulChecked, first_eq]
  split <;> rename_i hp
  · change (do let t ← Uint64.addChecked g ((x - x % period p) * d)
               return EthLib.Consensus.millisecondsToSeconds t) = _
    rw [Uint64.addChecked, UInt64.toNat_mul, first_eq, Nat.mod_eq_of_lt hp, Nat.add_comm g.toNat]
    split <;> rename_i h
    · change Except.ok (EthLib.Consensus.millisecondsToSeconds _) = _
      apply congrArg Except.ok
      apply UInt64.toNat_inj.mp
      rw [EthLib.Consensus.millisecondsToSeconds, UInt64.toNat_div, UInt64.toNat_add,
          UInt64.toNat_mul, first_eq, Nat.mod_eq_of_lt hp, Nat.add_comm g.toNat,
          Nat.mod_eq_of_lt h, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]
      rfl
    · rfl
  · rw [ite_eq_right (by omega)]
    rfl

theorem ref_eq (m : Memory) (a : Args) : ref m a =
    if total m a < 2^64 then .ok (UInt64.ofNat (total m a / 1000)) else .error .overflow := by
  simp only [ref, checked_eq, input_nat, total, product]
  rfl

def outcome (r : Except ArithError UInt64) (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = (if r.isOk then Status.OK else Status.INVALID_OVERFLOW) ∧
  match r with
  | .ok v => HoldsU64 m' a.out v.toNat
  | .error .overflow => ∀ p, m' p = m p
  | .error _ => False

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  outcome (ref m a) m a status m'

theorem result_ok {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (h : total m a < 2 ^ 64) :
    result m a status m' ↔ status = Status.OK ∧ HoldsU64 m' a.out (total m a / 1000) := by
  rw [result, ref_eq, ite_eq_left h, outcome]
  change (status = Status.OK ∧ HoldsU64 m' a.out (UInt64.ofNat (total m a / 1000)).toNat) ↔ _
  rw [UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]

theorem result_overflow {m : Memory} {a : Args} {status : Nat} {m' : Memory}
    (h : 2 ^ 64 ≤ total m a) :
    result m a status m' ↔ status = Status.INVALID_OVERFLOW ∧ ∀ p, m' p = m p := by
  rw [result, ref_eq, ite_eq_right (by omega), outcome]
  rfl

structure Write (m : Memory) (p v : Nat) (f : Memory) : Prop where
  holds : HoldsU64 f p v
  frame : ∀ q, ¬Within p 8 q → f q = m q

def Writable (a : Args) (p : Address) := Within a.out 8 p

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q

def shifted (m : Memory) (a : Args) := addr (u64At m a.slot) >>> amount a.preset
def aligned (m : Memory) (a : Args) := shifted m a <<< amount a.preset
def low (m : Memory) (a : Args) := aligned m a * addr (u64At m a.duration)
def high (x y : BitVec 64) := addr (x.toNat * y.toNat / 2^64)
def upper (m : Memory) (a : Args) := high (aligned m a) (addr (u64At m a.duration))
def sum (m : Memory) (a : Args) := low m a + addr (u64At m a.genesis)
def carry (m : Memory) (a : Args) : BitVec 64 :=
  if (sum m a).toNat < u64At m a.genesis then 1 else 0
def flag (m : Memory) (a : Args) := upper m a ||| carry m a
def magic : BitVec 64 := 0x20c49ba5e353f7cf
def pick (m : Memory) (a : Args) := high (sum m a >>> (3 : Nat)) magic >>> (4 : Nat)

theorem aligned_nat (m : Memory) (a : Args) :
    (aligned m a).toNat = first a.preset (u64At m a.slot) := by
  rw [aligned, shifted, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, word]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) (SeenSize.u64At_lt _ _))

theorem low_nat (m : Memory) (a : Args) :
    (low m a).toNat = product m a % 2^64 := by
  rw [low, BitVec.toNat_mul, aligned_nat, word, product]

theorem high_nat (x y : BitVec 64) : (high x y).toNat = x.toNat * y.toNat / 2^64 := by
  have h : x.toNat * y.toNat < 2^128 := by
    have hh := Nat.mul_lt_mul_of_lt_of_lt x.isLt y.isLt
    exact hh
  exact Nat.mod_eq_of_lt (by omega)

theorem upper_nat (m : Memory) (a : Args) : (upper m a).toNat = product m a / 2^64 := by
  rw [upper, high_nat, aligned_nat, word, product]

theorem sum_nat (m : Memory) (a : Args) : (sum m a).toNat = total m a % 2^64 := by
  rw [sum, BitVec.toNat_add, low_nat, word, Nat.mod_add_mod, total]

theorem flag_ok (m : Memory) (a : Args) : flag m a = 0 ↔ total m a < 2^64 := by
  have hz (x y : BitVec 64) : x ||| y = 0 ↔ x = 0 ∧ y = 0 := BitVec.or_eq_zero_iff
  have hg := SeenSize.u64At_lt m a.genesis
  rw [flag, hz, BitVec.toNat_eq (x := upper m a), upper_nat, show (0 : BitVec 64).toNat = 0 from rfl,
    carry, sum_nat, total]
  by_cases hp : product m a < 2^64
  · rw [Nat.div_eq_of_lt hp, and_iff_right rfl]
    by_cases ht : product m a + u64At m a.genesis < 2^64
    · rw [Nat.mod_eq_of_lt ht, ite_eq_right (by omega)]
      exact iff_of_true rfl ht
    · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt ht), Nat.mod_eq_of_lt (by omega),
        ite_eq_left (by omega)]
      exact iff_of_false (by decide) ht
  · have hn : product m a / 2^64 ≠ 0 := by omega
    exact iff_of_false (fun h => hn h.1) (by omega)

theorem pick_nat (m : Memory) (a : Args) (h : total m a < 2^64) :
    (pick m a).toNat = total m a / 1000 := by
  rw [pick, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, high_nat,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, sum_nat,
    Nat.mod_eq_of_lt h, show magic.toNat = 2361183241434822607 by rfl, Nat.div_div_eq_div_mul]
  omega

theorem post {m f : Memory} {a : Args} (ok : total m a < 2^64)
    (w : Write m a.out (pick m a).toNat f) : Post m a 0 f :=
  ⟨(result_ok ok).mpr ⟨rfl,by rw [← pick_nat m a ok];exact w.holds⟩,w.frame⟩

theorem rollback {m : Memory} {a : Args} (bad : 2^64 ≤ total m a) : Post m a 4 m :=
  ⟨(result_overflow bad).mpr ⟨rfl,fun _ => rfl⟩, fun _ _ => rfl⟩

def spec : Spec Args where
  name := "lantern_node_eth1_period"
  entry := Entry
  readable := fun _ a x => Readable a x
  writable := fun _ a x => Within a.out 8 x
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
  intro m a status m' _ _ h
  have hz : status = (if (ref m a).isOk then Status.OK else Status.INVALID_OVERFLOW) := h.1
  rw [hz]
  split <;> decide

theorem publicFields {m n : Memory} {a : Args} (he : Entry m a)
    (h : ∀ q, spec.readable m a q → ¬spec.secret m a q → m q = n q) :
    product m a = product n a ∧ total m a = total n a := by
  have hh (p : Nat) (hf : Fits p 8) (hr : ∀ q, Within p 8 q → Readable a q) :
      u64At m p = u64At n p := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro i hi
    apply h
    · apply hr
      unfold Fits at hf
      unfold Within
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    · exact id
  unfold total product
  rw [hh a.slot he.slotFits (fun _ => Or.inl), hh a.duration he.durationFits (fun _ t => Or.inr (Or.inl t)),
    hh a.genesis he.genesisFits (fun _ t => Or.inr (Or.inr t))]
  exact ⟨rfl,rfl⟩

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.NodeEth1Period
