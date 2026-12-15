import LanternReference.GetMaxPayloadGasLimit
import LanternReference.HasCompoundingWithdrawalCredential
import LanternReference.SeenSize

namespace Lantern.Reference.UpgradeDepositCount

open Lantern.Models Lantern.Contract EthLib.Base

/-- The owner supplies the extent of the Deneb validator and balance lists. -/
structure Args where
  preset : Preset
  table : Nat
  query : Nat
  balances : Nat
  out : Nat
  count : Nat
  deriving DecidableEq, Repr

def Args.stride (_ : Args) : Nat := 128

def argsList (a : Args) := [a.table,a.query,a.balances,a.out]

def Readable (a : Args) (p : Address) :=
  Within a.table (a.count*a.stride) p ∨ Within a.query 16 p ∨ Within a.balances (a.count*8) p

structure Entry (m : Memory) (a : Args) : Prop where
  tableAligned : a.table % 8 = 0
  tableFit : Fits a.table (a.count*a.stride)
  queryAligned : a.query % 8 = 0
  queryFit : Fits a.query 16
  balancesAligned : a.balances % 8 = 0
  balancesFit : Fits a.balances (a.count*8)
  apartBalances : Apart a.out 8 a.balances (a.count*8)
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8
  apartTable : Apart a.out 8 a.table (a.count*a.stride)
  apartQuery : Apart a.out 8 a.query 16
  countEq : u64At m (a.query+8) = a.count

def atIndex (a : Args) (i : Nat) := a.table + i*a.stride
def credential (a : Args) (i : Nat) := atIndex a i + 48

def toEthLibPreset : Preset → EthLib.Consensus.Preset
  | .mainnet => EthLib.Consensus.Preset.mainnet
  | .minimal => EthLib.Consensus.Preset.minimal

def activation (a : Args) (i : Nat) := atIndex a i + 104
def balance (a : Args) (i : Nat) := a.balances + i*8

/-- Size the queue in EthLib.Consensus.upgradeToElectra. The first pass
(preActivationIndices and queuePreActivation) queues each waiting validator
and zeros its balance. Thus the second pass (queueCompoundingExcess and
queueExcessActiveBalance) can add only a non-waiting validator. -/
def queued (m : Memory) (a : Args) (i : Nat) : Bool :=
  let v := HasCompoundingWithdrawalCredential.validatorAt m (atIndex a i)
  decide (v.activationEpoch.toNat = EthLib.Consensus.FAR_FUTURE_EPOCH.toNat) ||
    (EthLib.Consensus.hasCompoundingWithdrawalCredential v &&
      decide ((toEthLibPreset a.preset).MIN_ACTIVATION_BALANCE.toNat < u64At m (balance a i)))

def ref (m : Memory) (a : Args) : Nat :=
  ((List.range' 0 a.count).filter (queued m a)).length

def waiting (m : Memory) (a : Args) (i : Nat) := u64At m (activation a i) = 18446744073709551615
def compounding (m : Memory) (a : Args) (i : Nat) := m (addr (credential a i)) = 2#8
def excess (m : Memory) (a : Args) (i : Nat) := 32000000000 < u64At m (balance a i)
def hit (m : Memory) (a : Args) (i : Nat) : Prop :=
  waiting m a i ∨ compounding m a i ∧ excess m a i

instance (m : Memory) (a : Args) (i : Nat) : Decidable (waiting m a i) := by unfold waiting; infer_instance
instance (m : Memory) (a : Args) (i : Nat) : Decidable (compounding m a i) := by unfold compounding; infer_instance
instance (m : Memory) (a : Args) (i : Nat) : Decidable (excess m a i) := by unfold excess; infer_instance

instance (m : Memory) (a : Args) (i : Nat) : Decidable (hit m a i) := by
  unfold hit
  infer_instance

def search (m : Memory) (a : Args) (i n : Nat) :=
  ((List.range' i n).filter fun j => decide (hit m a j)).length

theorem empty (m : Memory) (a : Args) (i : Nat) : search m a i 0 = 0 := rfl

theorem more (m : Memory) (a : Args) (i n v : Nat) :
    v + search m a i (n+1) =
      (if hit m a i then v+1 else v) + search m a (i+1) n := by
  by_cases eq : hit m a i
  · simp [search,List.range'_succ,eq,Nat.add_assoc,Nat.add_comm]
  · simp [search,List.range'_succ,eq]

theorem ref_eq (m : Memory) (a : Args) : ref m a = search m a 0 a.count := by
  have amin : (toEthLibPreset a.preset).MIN_ACTIVATION_BALANCE.toNat = 32000000000 := by
    cases a.preset <;> decide
  have hf : EthLib.Consensus.FAR_FUTURE_EPOCH.toNat = 18446744073709551615 := by decide
  have q : queued m a = (fun j => decide (hit m a j)) := by
    funext i
    have hc := HasCompoundingWithdrawalCredential.hasCompoundingBool_eq m ⟨atIndex a i, a.out⟩
    unfold HasCompoundingWithdrawalCredential.hasCompoundingBool at hc
    have epoch : (HasCompoundingWithdrawalCredential.validatorAt m (atIndex a i)).activationEpoch.toNat =
        u64At m (activation a i) := Nat.mod_eq_of_lt (SeenSize.u64At_lt m _)
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    simp only [queued,epoch,hf,hc,amin,hit,waiting,compounding,excess,credential,
      Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  simp only [ref,q,search]

theorem countBound {m : Memory} {a : Args} (h : Entry m a) : a.count < 2^64 :=
  h.countEq ▸ SeenSize.u64At_lt m (a.query+8)

theorem searchBound {m : Memory} {a : Args} (h : Entry m a) (i n : Nat)
    (total : i+n = a.count) : search m a i n < 2^64 := by
  have := countBound h
  have le : search m a i n ≤ n := by
    unfold search
    exact Nat.le_trans (List.length_filter_le ..) (by simp)
  omega

theorem fitAt {m : Memory} {a : Args} (_h : Entry m a) {i : Nat} (lt : i < a.count) :
    i*a.stride + 48 + 8 ≤ a.count*a.stride := by
  have le := Nat.mul_le_mul_right a.stride (show i+1 ≤ a.count from lt)
  rw [Nat.succ_mul] at le
  unfold Args.stride at *
  omega

theorem fitEpoch {m : Memory} {a : Args} (_h : Entry m a) {i : Nat} (lt : i < a.count) :
    i*a.stride + 104 + 8 ≤ a.count*a.stride := by
  unfold Args.stride
  omega

theorem nextBalance (a : Args) (i : Nat) :
    balance a i + 8 = balance a (i+1) := by simp [balance, Nat.add_assoc,Nat.succ_mul]

theorem nextIndex (a : Args) (i : Nat) :
    atIndex a i + a.stride = atIndex a (i+1) := by
  simp only [atIndex,Nat.succ_mul,Nat.add_assoc]

theorem alignedAt {m : Memory} {a : Args} (h : Entry m a) (i : Nat) :
    credential a i % 8 = 0 := by
  simp [credential,atIndex,Nat.add_mod,Nat.mul_mod,h.tableAligned,Args.stride]

theorem word (m : Memory) (p : Nat) : (addr (u64At m p)).toNat = u64At m p :=
  Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)

theorem lowPrefix (m : Memory) (p : Nat) :
    ((addr (u64At m p) + (-2#64)) <<< (56 : Nat)) = 0 ↔ m (addr p) = 2#8 := by
  rw [← BitVec.toNat_inj,BitVec.toNat_shiftLeft,BitVec.toNat_add,word,← BitVec.toNat_inj (x := m (addr p))]
  rw [Nat.shiftLeft_eq,show (-2#64).toNat = 18446744073709551614 by decide,
    show (2#8).toNat = 2 by decide,show (0 : BitVec 64).toNat = 0 by decide,
    show u64At m p = (m (addr p)).toNat + 256 * readLE m (p+1) 7 from rfl]
  omega

theorem rowAgree {m₁ m₂ : Memory} {a : Args}
    (he : Entry m₁ a) (hm : ∀ p, Readable a p → m₁ p = m₂ p)
    (i : Nat) (lt : i < a.count) :
    (waiting m₁ a i ↔ waiting m₂ a i) ∧ (compounding m₁ a i ↔ compounding m₂ a i) ∧
      (excess m₁ a i ↔ excess m₂ a i) ∧ (hit m₁ a i ↔ hit m₂ a i) := by
  have t := he.tableFit
  have b := he.balancesFit
  have f := fitEpoch he lt
  unfold Fits at t b
  have ep : u64At m₁ (activation a i) = u64At m₂ (activation a i) := by
    apply GetMaxPayloadGasLimit.readLE_congr
    intro j hj
    apply hm
    apply Or.inl
    unfold Within activation atIndex
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  have tag : m₁ (addr (credential a i)) = m₂ (addr (credential a i)) := by
    apply hm
    apply Or.inl
    unfold Within credential atIndex
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  have bal : u64At m₁ (balance a i) = u64At m₂ (balance a i) := by
    apply GetMaxPayloadGasLimit.readLE_congr
    intro j hj
    apply hm
    apply Or.inr
    apply Or.inr
    unfold Within balance
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  simp only [hit,waiting,compounding,excess,ep,tag,bal,iff_self,and_self]

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a)

def spec : Spec Args where
  name := "lantern_upgrade_deposit_count"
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
  have hz : status = Status.OK := h.1
  rw [hz]
  decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.UpgradeDepositCount
