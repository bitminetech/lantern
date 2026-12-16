import LanternReference.IsFutureSlot
import LanternReference.FinalizedSlot

namespace Lantern.Reference.SidecarTime

open Lantern.Models Lantern.Contract

abbrev viewBytes : Nat := 56

structure Args where
  view : Nat
  out : Nat
  preset : Preset
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.view,a.out]

def field (m : Memory) (a : Args) (off : Nat) := u64At m (a.view+off)

structure Entry (m : Memory) (a : Args) : Prop where
  viewAligned : a.view % 8 = 0
  viewFit : Fits a.view viewBytes
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8
  outView : Apart a.out 8 a.view viewBytes
  slots : field m a 48 = 2 ^ FinalizedSlot.shift a.preset

abbrev top : Nat := 2^64-1

def sat (n : Nat) := min n top

def future (m : Memory) (a : Args) : Bool :=
  decide (sat (field m a 24 + field m a 32) <
    sat (field m a 0 * field m a 8 + field m a 16))

/-- The caller projects the Store clock, header slot and current time.
On the checked clock domain this is ETHLIB's Store.isFutureSlot. Outside
that domain both sums follow the saturating gossip clock convention. -/
theorem futureAgreement {m owner : Memory} {a : Args} {b : IsFutureSlot.Args}
    (entry : IsFutureSlot.entry owner b)
    (slot : field m a 0 = b.slot) (duration : field m a 8 = IsFutureSlot.slotDurationMs owner b)
    (genesis : field m a 16 = IsFutureSlot.genesisTimeMs owner b)
    (now : field m a 24 = b.current_time_ms)
    (disparity : field m a 32 = IsFutureSlot.maxGossipClockDisparity owner b) :
    IsFutureSlot.ref owner b = .ok (future m a) := by
  obtain ⟨_,_,hs,ht,hd,hl⟩ := entry
  rw [IsFutureSlot.ref_eq hs ht hd hl]
  unfold future
  rw [slot,duration,genesis,now,disparity]
  have h : sat (IsFutureSlot.latestTime owner b) = IsFutureSlot.latestTime owner b :=
    Nat.min_eq_left (Nat.le_of_lt hl)
  change _ = Except.ok (decide (sat (IsFutureSlot.latestTime owner b) < IsFutureSlot.slotTimeSat owner b))
  rw [h]

def finalArgs (a : Args) : FinalizedSlot.Args := ⟨a.preset,a.view+40,a.out⟩

def ref (m : Memory) (a : Args) : Nat :=
  if future m a || FinalizedSlot.sidecarPrune (FinalizedSlot.slot m (finalArgs a)) (field m a 0)
  then 1 else 0

def prune (s t g now gap e k : Nat) :=
  if sat (now+gap) < sat (s*t+g) ∨ (e*k < 2^64 ∧ s ≤ e*k) then 1 else 0

theorem fieldLt (m : Memory) (a : Args) (off : Nat) :
    field m a off < 2^64 := IsFutureSlot.u64At_lt _ _

theorem finalRule {m : Memory} {a : Args} (he : Entry m a) :
    FinalizedSlot.sidecarPrune (FinalizedSlot.slot m (finalArgs a)) (field m a 0) =
      decide (field m a 40 * field m a 48 < 2^64 ∧ field m a 0 ≤ field m a 40 * field m a 48) := by
  rw [he.slots]
  unfold FinalizedSlot.slot FinalizedSlot.raw
  rw [FinalizedSlot.raw_eq]
  change FinalizedSlot.sidecarPrune (FinalizedSlot.encode
    (if (UInt64.ofNat (field m a 40)).toNat * 2^FinalizedSlot.shift a.preset < 2^64 then
      .ok (UInt64.ofNat ((UInt64.ofNat (field m a 40)).toNat * 2^FinalizedSlot.shift a.preset))
     else .error .overflow)) _ = _
  rw [UInt64.toNat_ofNat_of_lt' (fieldLt m a 40)]
  split
  · rename_i h
    have ne := FinalizedSlot.noSentinel a.preset h
    simp only [FinalizedSlot.encode,FinalizedSlot.sidecarPrune,UInt64.toNat_ofNat_of_lt' h]
    simp [ne,h]
  · rename_i h
    simp [FinalizedSlot.encode,FinalizedSlot.sidecarPrune,h]

theorem ref_eq {m : Memory} {a : Args} (he : Entry m a) :
    ref m a = prune (field m a 0) (field m a 8) (field m a 16) (field m a 24)
      (field m a 32) (field m a 40) (field m a 48) := by
  simp [ref,finalRule he,prune,future]

theorem bound (m : Memory) (a : Args) : ref m a < 2^64 := by
  unfold ref
  split <;> decide

def readable (_ : Memory) (a : Args) (p : Address) := Within a.view viewBytes p
def writable (_ : Memory) (a : Args) (p : Address) := Within a.out 8 p
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a)

def spec : Spec Args where
  name := "lantern_sidecar_time"
  entry := Entry
  readable := readable
  writable := writable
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

end Lantern.Reference.SidecarTime
