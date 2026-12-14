import LanternReference.GetCurrentSlot
import LanternReference.ComputeEpochAtSlot

namespace Lantern.Reference.NodeEth1SnapshotSize

open Lantern.Contract Lantern.Models

structure Args where
  preset : Preset
  view : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.view,a.out]

/-- The follower's public fields, relative to Node.eth1_state. -/
def field (m : Memory) (a : Args) (offset : Nat) := u64At m (a.view+offset)
def active (m : Memory) (a : Args) := field m a 0 = 1
instance (m : Memory) (a : Args) : Decidable (active m a) :=
  inferInstanceAs (Decidable (field m a 0 = 1))

def cap (p : Preset) := (ComputeEpochAtSlot.toEthLibPreset p).MAX_DEPOSITS.toNat

theorem cap_eq (p : Preset) :
    cap p = 16 := by
  cases p <;> decide

def blocks (m : Memory) (a : Args) := if active m a then field m a 1088 else 0
def first (m : Memory) (a : Args) := if active m a then field m a 40 else 0
def leaves (m : Memory) (a : Args) := if active m a then field m a 1120 else 0
def pending (m : Memory) (a : Args) := field m a 1104 - field m a 40
def deposits (m : Memory) (a : Args) := if active m a then min (pending m a) (cap a.preset) else 0
def length (m : Memory) (a : Args) := 24 + blocks m a * 88 + deposits m a * 200 + leaves m a * 32

/-- In a live follower these arrays all fit together inside one Node. -/
structure Entry (m : Memory) (a : Args) : Prop where
  viewAligned : a.view % 8 = 0
  outAligned : a.out % 8 = 0
  viewFits : Fits a.view 1128
  outFits : Fits a.out 40
  apart : Apart a.view 1128 a.out 40
  arrays : active m a →
    1128 + field m a 1088 * 88 + field m a 1104 * 200 + field m a 1120 * 32 ≤ 2^64

def word (d : Nat) : Prop := d = 0 ∨ d = 40 ∨ d = 1088 ∨ d = 1104 ∨ d = 1120

def readable (_ : Memory) (a : Args) (p : Address) := ∃ d, word d ∧ Within (a.view+d) 8 p
def writable (_ : Memory) (a : Args) (p : Address) := Within a.out 40 p

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (length m a) ∧
    HoldsU64 m' (a.out+8) (blocks m a) ∧ HoldsU64 m' (a.out+16) (deposits m a) ∧
    HoldsU64 m' (a.out+24) (leaves m a) ∧ HoldsU64 m' (a.out+32) (first m a)

def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 | .riscv64 => 0

def spec : Spec Args where
  name := "lantern_node_eth1_snapshot_size"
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

theorem inside {base n off j : Nat} (fits : Fits base n) (word : off + 8 ≤ n) (within : j < 8) :
    Within base n (addr (base + off) + addr j) := by
  have fit : base + off + j < 2^64 := by unfold Fits at fits; omega
  rw [← show addr (base + off + j) = addr (base + off) + addr j from BitVec.ofNat_add ..]
  unfold Within
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  omega

private theorem readLE_congr {m₁ m₂ : Memory} {base n : Nat}
    (h : ∀ i, i < n → m₁ (addr (base + i)) = m₂ (addr (base + i))) :
    readLE m₁ base n = readLE m₂ base n := by
  induction n generalizing base with
  | zero => rfl
  | succ k ih =>
    unfold readLE
    have b0 : byteAt m₁ base = byteAt m₂ base := by
      unfold byteAt
      congr 1
      simpa using h 0 (by omega)
    have tail : readLE m₁ (base + 1) k = readLE m₂ (base + 1) k := by
      apply ih
      intro i hi
      simpa [Nat.add_assoc, Nat.add_comm 1] using h (i + 1) (by omega)
    rw [b0, tail]


variable {m m₁ m₂ : Memory} {a : Args} {d j : Nat}

theorem fieldLt (m : Memory) (a : Args) (d : Nat) : field m a d < 2^64 :=
  GetCurrentSlot.u64At_lt _ _

theorem bounds (he : Entry m a) : length m a < 2^64 ∧ blocks m a < 2^64 ∧
    deposits m a < 2^64 ∧ leaves m a < 2^64 ∧ first m a < 2^64 := by
  unfold length blocks deposits leaves first pending
  by_cases h : active m a
  · have := he.arrays h
    have h1 := fieldLt m a 40
    simp only [ite_eq_left h]
    omega
  · simp only [ite_eq_right h]
    decide

theorem fieldFit (he : Entry m a) (hw : word d) : Fits (a.view+d) 8 := by
  have := he.viewFits
  unfold Fits at *
  unfold word at hw
  omega

theorem readWord (he : Entry m a) (hw : word d) (hj : j < 8) :
    readable m a (addr (a.view+d)+addr j) :=
  ⟨d,hw,inside (fieldFit he hw) (off := 0) (by decide) hj⟩

theorem publicFields (he : Entry m₁ a) (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p)
    (hw : word d) : field m₁ a d = field m₂ a d := by
  apply readLE_congr
  intro j hj
  rw [show addr (a.view+d+j) = addr (a.view+d) + addr j from BitVec.ofNat_add ..]
  exact agree _ (readWord he hw hj)

theorem publicInputs (he : Entry m₁ a) (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    active m₁ a = active m₂ a ∧ field m₁ a 1104 = field m₂ a 1104 ∧ field m₁ a 40 = field m₂ a 40 ∧
    pending m₁ a = pending m₂ a := by
  have s := publicFields he agree (d := 0) (by unfold word;decide)
  have d := publicFields he agree (d := 1104) (by unfold word;decide)
  have i := publicFields he agree (d := 40) (by unfold word;decide)
  simp only [active,pending,s,d,i,and_self]

theorem lengthWord (m : Memory) (a : Args) :
    addr (blocks m a)*88 + 24 + addr (deposits m a)*200 + (addr (leaves m a) <<< (5:Nat)) =
      addr (length m a) := by
  have sh (x : Nat) : addr x <<< (5:Nat) = addr (x*32) := by
    rw [BitVec.shiftLeft_eq_mul_twoPow]
    exact (BitVec.ofNat_mul ..).symm
  rw [sh,length,Nat.add_comm 24]
  simp only [addr,BitVec.ofNat_add,BitVec.ofNat_mul]
  rfl

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, readable m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.NodeEth1SnapshotSize
