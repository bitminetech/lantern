import Std.Tactic.BVDecide
import EthLib.Consensus.Config
import EthLib.Networking.Enr.Consensus
import LanternReference.NodeColumnCount

namespace Lantern.Reference.NodeSubscriptions
open Lantern.Contract Lantern.Models

inductive Variant where
  | attestation | sync
  deriving DecidableEq, Repr

def width : Variant → Nat
  | .attestation => EthLib.Consensus.Config.mainnet.ATTESTATION_SUBNET_COUNT.toNat
  | .sync => EthLib.Networking.Enr.SYNC_COMMITTEE_SUBNET_COUNT

theorem widths :
    width .attestation = 64 ∧ width .sync = 4 ∧
    EthLib.Consensus.Config.minimal.ATTESTATION_SUBNET_COUNT.toNat = width .attestation := by
  decide

theorem limits (v : Variant) : 0 < width v ∧ width v ≤ 64 := by cases v <;> decide

structure Args where
  version : Variant
  expiry : Nat
  time : Nat
  mask : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.expiry,a.time,a.mask]

def atIndex (a : Args) (i : Nat) := a.expiry + 8*i

def Readable (a : Args) (p : Address) :=
  Within a.time 8 p ∨ Within a.expiry (8*width a.version) p ∨ Within a.mask 8 p

def Writable (a : Args) (p : Address) := Within a.mask 8 p

structure Entry (_m : Memory) (a : Args) : Prop where
  expiryFit : Fits a.expiry (8*width a.version)
  expiryAligned : a.expiry%8 = 0
  timeFit : Fits a.time 8
  timeAligned : a.time%8 = 0
  maskFit : Fits a.mask 8
  maskAligned : a.mask%8 = 0
  apartExpiry : Apart a.mask 8 a.expiry (8*width a.version)
  apartTime : Apart a.mask 8 a.time 8

abbrev word := NodeColumnCount.word
theorem word_eq (m : Memory) (p : Nat) : word m p = addr (u64At m p) :=
  NodeColumnCount.word_eq m p

def live (m : Memory) (a : Args) (i : Nat) : Bool :=
  decide (word m a.time < word m (atIndex a i))

/-- The low bit corresponds to the first deadline in the slice. -/
def flags (m : Memory) (a : Args) : Nat → Nat → BitVec 64
  | _,0 => 0
  | i,n+1 =>
    let rest := flags m a (i+1) n
    rest + rest + (if live m a i then 1#64 else 0#64)

theorem bit (x : BitVec 64) (b : Bool) (j : Nat) (hj : j < 64) :
    (x + x + (if b then 1#64 else 0#64)).getLsbD j =
    if j = 0 then b else x.getLsbD (j-1) := by
  have step : x + x + (if b then 1#64 else 0#64) = (x <<< 1) ||| (if b then 1#64 else 0#64) := by
    have twice : x + x = x <<< 1 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.pow_one,Nat.mul_two]
    rw [twice]
    apply BitVec.add_eq_or_of_and_eq_zero
    ext i
    cases b <;> cases i <;> simp
  rw [step,BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft]
  cases j with
  | zero => cases b <;> simp
  | succ j =>
    cases b <;> simp [hj]

theorem membership (m : Memory) (a : Args) (i n j : Nat) (hj : j < 64) :
    (flags m a i n).getLsbD j = if j < n then live m a (i+j) else false := by
  induction n generalizing i j with
  | zero => simp [flags]
  | succ n ih =>
    rw [flags,bit _ _ _ hj]
    cases j with
    | zero => simp
    | succ j =>
      simp [ih (i+1) j (by omega),show i+1+j = i+(j+1) by omega]

def ref (m : Memory) (a : Args) :=
  (word m a.mask ||| flags m a 0 (width a.version)).toNat

theorem resultBit (m : Memory) (a : Args) (i : Nat) (hi : i < 64) :
    (addr (ref m a)).getLsbD i = ((word m a.mask).getLsbD i ||
      (decide (i < width a.version) && live m a i)) := by
  unfold ref addr
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.getLsbD_or,membership m a _ _ _ hi]
  simp

theorem small (m : Memory) (a : Args) : ref m a < 2^64 := BitVec.isLt _

theorem value (m : Memory) (a : Args) :
    flags m a 0 (width a.version) ||| word m a.mask = addr (ref m a) := by
  rw [ref,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.or_comm]

theorem fits {m : Memory} {a : Args} (he : Entry m a) {i : Nat} (hi : i < width a.version) :
    Fits (atIndex a i) 8 := by
  have := he.expiryFit
  unfold Fits at *
  unfold atIndex
  omega

theorem allow {a : Args} {i : Nat} (hi : i < width a.version) {q : Address}
    (hq : Within (atIndex a i) 8 q) : Readable a q := by
  right;left
  unfold Within at *
  unfold atIndex at hq
  omega

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  status = Status.OK ∧ HoldsU64 f a.mask (ref m a)

structure Write (m : Memory) (p v : Nat) (f : Memory) : Prop where
  holds : HoldsU64 f p v
  frame : ∀ q, ¬Within p 8 q → f q = m q

def Access (a : Args) (write : Bool) (p : Address) : Prop :=
  ∀ j : Nat, j < 8 → if write then Writable a (p + addr j) else Readable a (p + addr j)

theorem inside {base j : Nat} (hf : Fits base 8) (hj : j < 8) :
    Within base 8 (addr base + addr j) := by
  unfold Fits at hf
  unfold Within addr
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ p, ¬Writable a p → f p = m p

def spec : Spec Args where
  name := "node_subscriptions"
  entry := Entry
  readable := fun _ => Readable
  writable := fun _ => Writable
  state := fun _ a => Within a.mask 8
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

def specialize (kind : Bool) : Spec Args := { spec with
  name := if kind then "lantern_node_syncnets_want" else "lantern_node_subnets_want"
  entry := fun m a => Entry m a ∧ decide (a.version = .sync) = kind }

theorem capacity (kind : Bool) : (specialize kind).CapacityRulesOutTooSmall := by
  intro m a status m' _ _ h
  change result m a status m' at h
  rw [h.1]
  decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂


end Lantern.Reference.NodeSubscriptions
