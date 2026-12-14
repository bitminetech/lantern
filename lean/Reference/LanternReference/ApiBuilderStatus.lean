import EthLib.Consensus.BeaconApi.Validators
import LanternReference.NodeBuilders
import LanternReference.SaturatingSub

/-! The portable Builder and epoch borrow for the pinned Beacon API builder status. -/
namespace Lantern.Reference.ApiBuilderStatus

open Lantern.Contract
open EthLib.Consensus EthLib.Consensus.BeaconApi

structure Args where
  builder : Nat
  epoch : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) : List Nat := [a.builder, a.epoch, a.out]

def builderBytes : Nat := NodeBuilders.stride
def depositOffset : Nat := 80
def withdrawableOffset : Nat := 88
def wordBytes : Nat := 8

structure Entry (_ : Memory) (a : Args) : Prop where
  builderAligned : a.builder % 8 = 0
  epochAligned : a.epoch % 8 = 0
  outAligned : a.out % 8 = 0
  builderFits : Fits a.builder builderBytes
  epochFits : Fits a.epoch wordBytes
  outFits : Fits a.out wordBytes
  outBuilderApart : Apart a.out wordBytes a.builder builderBytes
  outEpochApart : Apart a.out wordBytes a.epoch wordBytes

def readable (_ : Memory) (a : Args) (p : Address) : Prop :=
  Within a.builder builderBytes p ∨ Within a.epoch wordBytes p

def writable (_ : Memory) (a : Args) (p : Address) : Prop :=
  Within a.out wordBytes p

private theorem wordWithin {b n off j : Nat} (h : Fits b n)
    (endFits : off + wordBytes ≤ n) (jFits : j < wordBytes) :
    Within b n (addr (b + off) + addr j) := by
  unfold Within Fits wordBytes at *
  rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem readBuilderWord {m : Memory} {a : Args} (he : Entry m a)
    {off j : Nat} (belongs : off + wordBytes ≤ builderBytes) (within : j < wordBytes) :
    readable m a (addr (a.builder + off) + addr j) :=
  Or.inl (wordWithin he.builderFits belongs within)

theorem readEpochWord {m : Memory} {a : Args} (he : Entry m a)
    {j : Nat} (within : j < wordBytes) :
    readable m a (addr a.epoch + addr j) :=
  Or.inr (by simpa only [Nat.add_zero] using
    wordWithin (off := 0) he.epochFits (by simp : 0 + wordBytes ≤ wordBytes) within)

theorem writeOutputWord {m : Memory} {a : Args} (he : Entry m a)
    {j : Nat} (within : j < wordBytes) :
    writable m a (addr a.out + addr j) := by
  change Within a.out wordBytes (addr a.out + addr j)
  simpa only [Nat.add_zero] using
    wordWithin (off := 0) he.outFits (by simp : 0 + wordBytes ≤ wordBytes) within

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, readable m₁ a p → ¬True → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

def wordAt (m : Memory) (p : Nat) : UInt64 := UInt64.ofNat (u64At m p)

theorem wordAt_toNat (m : Memory) (p : Nat) : (wordAt m p).toNat = u64At m p :=
  UInt64.toNat_ofNat_of_lt' (SaturatingSub.u64At_lt m p)

def builderAt (m : Memory) (p : Nat) : Builder where
  pubkey := ⟨Vector.ofFn (fun i => byteAt m (p + i.val))⟩
  version := byteAt m (p + 48)
  executionAddress := Vector.ofFn (fun i => byteAt m (p + 49 + i.val))
  balance := wordAt m (p + 72)
  depositEpoch := wordAt m (p + depositOffset)
  withdrawableEpoch := wordAt m (p + withdrawableOffset)

theorem builderAt_holds (m : Memory) (p : Nat) : NodeBuilders.HoldsBuilder m p (builderAt m p) := by
  have word (q : Nat) : HoldsU64 m q (wordAt m q).toNat := by
    rw [wordAt_toNat]
    exact ⟨SaturatingSub.u64At_lt m q, rfl⟩
  refine ⟨?_, rfl, ?_, word _, word _, word _⟩
  · intro i
    simp [builderAt, _root_.Vector.getElem_ofFn]
  · intro i
    simp [builderAt, _root_.Vector.getElem_ofFn]

def classify (builder : Builder) (finalized : Epoch) : BuilderStatus :=
  if builder.withdrawableEpoch ≠ FAR_FUTURE_EPOCH then .exited
  else if builder.depositEpoch < finalized then .active
  else .pending

theorem classify_holds_iff (builder : Builder) (finalized : Epoch) (s : BuilderStatus) :
    s.Holds builder finalized ↔ classify builder finalized = s := by
  by_cases hx : builder.withdrawableEpoch = FAR_FUTURE_EPOCH <;>
    by_cases hd : builder.depositEpoch < finalized <;>
    cases s <;> simp [BuilderStatus.Holds, classify, hx, hd]

/-- The helper receives an already selected builder and the state's finalized epoch. -/
theorem classify_eq_builderStatus {p : EthLib.Consensus.Preset} {f : EthLib.Base.Fork}
    (s : BeaconState p f) (gloas : .glamsterdam ≤ f) (i : BuilderIndex) (builder : Builder)
    (found : getBuilder s gloas i = .ok builder) :
    builderStatus s gloas i = .ok (classify builder s.finalizedCheckpoint.epoch) := by
  unfold builderStatus isActiveBuilder
  rw [found]
  simp only [bind, Except.bind]
  by_cases hx : builder.withdrawableEpoch = FAR_FUTURE_EPOCH <;>
    by_cases hd : builder.depositEpoch < s.finalizedCheckpoint.epoch <;>
    simp [classify, hx, hd] <;> rfl

def encode : BuilderStatus → Nat
  | .pending => 0
  | .active => 1
  | .exited => 2

def output (m : Memory) (a : Args) : Nat :=
  encode (classify (builderAt m a.builder) (wordAt m a.epoch))

theorem output_eq_words (m : Memory) (a : Args) :
    output m a =
      if u64At m (a.builder + withdrawableOffset) ≠ 2 ^ 64 - 1 then 2
      else if u64At m (a.builder + depositOffset) < u64At m a.epoch then 1 else 0 := by
  have ex : (FAR_FUTURE_EPOCH : UInt64).toNat = 2 ^ 64 - 1 := by decide
  have hw : wordAt m (a.builder + withdrawableOffset) = FAR_FUTURE_EPOCH ↔
      u64At m (a.builder + withdrawableOffset) = 2 ^ 64 - 1 := by
    rw [← UInt64.toNat_inj, wordAt_toNat, ex]
  have hd : wordAt m (a.builder + depositOffset) < wordAt m a.epoch ↔
      u64At m (a.builder + depositOffset) < u64At m a.epoch := by
    change (wordAt m (a.builder + depositOffset)).toNat < (wordAt m a.epoch).toNat ↔ _
    rw [wordAt_toNat, wordAt_toNat]
  by_cases hx : u64At m (a.builder + withdrawableOffset) = 2 ^ 64 - 1 <;>
    by_cases ha : u64At m (a.builder + depositOffset) < u64At m a.epoch <;>
    simp [output, classify, builderAt, encode, hw, hd, hx, ha]

theorem output_fits (m : Memory) (a : Args) : output m a < 2 ^ 64 := by
  unfold output
  cases classify (builderAt m a.builder) (wordAt m a.epoch) <;> decide

def result (m : Memory) (a : Args) (status : Nat) (after : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 after a.out (output m a)

def spec : Spec Args where
  name := "lantern_api_builder_status"
  entry := Entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => True
  callees := []
  stackBound := fun isa _ _ => if isa = .x86_64 then 8 else 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro _ _ status _ _ _ h
  rw [h.1]
  decide

end Lantern.Reference.ApiBuilderStatus
