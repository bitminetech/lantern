import EthLib.Base.Proofs.Uint64
import LanternReference.GetMaxPayloadGasLimit
import EthLib.Base.Proofs.ByteOrder
import LanternReference.SeenSize

namespace Lantern.Reference.ProduceRoom

open Lantern.Models Lantern.Contract EthLib.Base

structure Args where
  preset : Preset
  cap : Nat
  span : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.cap, a.span]

structure Entry (m : Memory) (a : Args) : Prop where
  capAligned : a.cap % 8 = 0
  capFit : Fits a.cap 8
  spanAligned : a.span % 8 = 0
  spanFits : Fits a.span 16

def read (m : Memory) (p : Nat) := UInt64.ofNat (SeenSize.ethRead m p 8)

theorem read_eq (m : Memory) (p : Nat) : (read m p).toNat = u64At m p := by
  rw [read, SeenSize.ethRead_eq, UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)

def ref (m : Memory) (a : Args) : Nat :=
  match Uint64.addChecked (read m a.span) (read m (a.span+8)) with
  | .error _ => Status.BUFFER_TOO_SMALL
  | .ok n => if n.toNat ≤ (read m a.cap).toNat then Status.OK else Status.BUFFER_TOO_SMALL

def enough (m : Memory) (a : Args) : Prop :=
  u64At m a.span + u64At m (a.span+8) ≤ u64At m a.cap

instance (m : Memory) (a : Args) : Decidable (enough m a) := by unfold enough; infer_instance

theorem ref_eq (m : Memory) (a : Args) :
    ref m a = if enough m a then Status.OK else Status.BUFFER_TOO_SMALL := by
  unfold ref enough Uint64.addChecked
  by_cases h : (read m a.span).toNat + (read m (a.span+8)).toNat < 2^64
  · rw [ite_eq_left h]
    simp only [read_eq] at h
    simp only [UInt64.toNat_add,read_eq,Nat.mod_eq_of_lt h]
  · rw [ite_eq_right h]
    simp only [read_eq] at h
    have hb := SeenSize.u64At_lt m a.cap
    rw [ite_eq_right (by omega : ¬ (u64At m a.span + u64At m (a.span+8) ≤ u64At m a.cap))]

abbrev pos (m : Memory) (a : Args) := addr (u64At m a.span)
abbrev len (m : Memory) (a : Args) := addr (u64At m (a.span+8))
abbrev bound (m : Memory) (a : Args) := addr (u64At m a.cap)

theorem eqWord (m : Memory) (p : Nat) : (addr (u64At m p)).toNat = u64At m p :=
  Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)

theorem enough_iff (m : Memory) (a : Args) : enough m a ↔
    ¬ (pos m a + len m a < len m a) ∧ ¬ (bound m a < pos m a + len m a) := by
  have eq : enough m a ↔ (pos m a).toNat + (len m a).toNat ≤ (bound m a).toNat := by
    simp only [pos,len,bound,eqWord,enough]
  rw [eq]
  generalize pos m a = x
  generalize len m a = y
  generalize bound m a = z
  bv_omega

inductive Path where
  | wrap | short | fits

def path (m : Memory) (a : Args) : Path :=
  if pos m a + len m a < len m a then .wrap
  else if bound m a < pos m a + len m a then .short else .fits

theorem status_eq (m : Memory) (a : Args) : ref m a =
    (match path m a with | .fits => 0 | _ => 1) := by
  rw [ref_eq]
  unfold path
  by_cases hw : pos m a + len m a < len m a
  · rw [ite_eq_left hw, ite_eq_right (fun h => ((enough_iff m a).mp h).1 hw)]
    rfl
  rw [ite_eq_right hw]
  by_cases hs : bound m a < pos m a + len m a
  · rw [ite_eq_left hs, ite_eq_right (fun h => ((enough_iff m a).mp h).2 hs)]
    rfl
  rw [ite_eq_right hs,ite_eq_left ((enough_iff m a).mpr ⟨hw,hs⟩)]
  rfl

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) :=
  status = ref m a ∧ m' = m

def spec : Spec Args where
  name := "lantern_produce_room"
  entry := Entry
  readable := fun _ a x => Within a.cap 8 x ∨ Within a.span 16 x
  writable := fun _ _ _ => False
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := enough
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status m' _ hs hr
  change enough m a at hs
  have hr : status = ref m a := hr.1
  rw [hr,ref_eq,ite_eq_left hs]
  decide

theorem samePath {m n : Memory} {a : Args} (he : Entry m a)
    (hm : ∀ p, spec.readable m a p → ¬spec.secret m a p → m p = n p) :
    path m a = path n a := by
  have word {p d size : Nat} (hf : Fits p size) (h : d + 8 ≤ size)
      (region : ∀ q, Within p size q → spec.readable m a q) :
      u64At m (p+d) = u64At n (p+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro i hi
    apply hm _ (region _ ?_) (fun h => h)
    unfold Fits at hf
    unfold Within
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  have h0 := word he.capFit (d := 0) (by decide) (fun _ h => Or.inl h)
  have h1 := word he.spanFits (d := 0) (by decide) (fun _ h => Or.inr h)
  have h2 := word he.spanFits (d := 8) (by decide) (fun _ h => Or.inr h)
  simp only [Nat.add_zero] at h0 h1
  simp only [path,pos,len,bound,h0,h1,h2]

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.ProduceRoom
