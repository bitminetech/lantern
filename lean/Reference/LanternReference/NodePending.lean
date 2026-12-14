import LanternReference.NodeBuilders
import LanternReference.SaturatingSub

/-! The pending queues and payment vector of the pinned ETHLIB BeaconState, viewed through
Lantern's portable in-memory layout. -/
namespace Lantern.Reference.NodePending

open Lantern.Models Lantern.Contract
open EthLib.Consensus EthLib.Serialization.Ssz

set_option maxHeartbeats 2000000

structure Args where
  fork : Lantern.Models.Fork
  preset : Lantern.Models.Preset
  state : Nat
  stateBytes : Nat
  kind : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) : List Nat := [a.state, a.kind, a.out]

inductive Kind
  | deposits
  | partialWithdrawals
  | consolidations
  | builderPayments
  | builderWithdrawals
  deriving DecidableEq, Repr

def Kind.number : Kind → Nat
  | .deposits => 0
  | .partialWithdrawals => 1
  | .consolidations => 2
  | .builderPayments => 3
  | .builderWithdrawals => 4

def Kind.since : Kind → EthLib.Base.Fork
  | .deposits | .partialWithdrawals | .consolidations => .pectra
  | .builderPayments | .builderWithdrawals => .glamsterdam

def available (f : Lantern.Models.Fork) (k : Kind) : Bool :=
  decide (k.since ≤ forkToEthLib f)

def select (f : Lantern.Models.Fork) (n : Nat) : Option Kind := do
  let k ← match n with
    | 0 => some .deposits
    | 1 => some .partialWithdrawals
    | 2 => some .consolidations
    | 3 => some .builderPayments
    | 4 => some .builderWithdrawals
    | _ => none
  if available f k then some k else none

theorem select_at_kind (f : Lantern.Models.Fork) (k : Kind) :
    select f k.number = if available f k then some k else none := by
  cases k <;> rfl

theorem select_above (f : Lantern.Models.Fork) (n : Nat) (h : 4 < n) : select f n = none := by
  obtain ⟨t, rfl⟩ : ∃ t, n = 5 + t := ⟨n - 5, by omega⟩
  rw [Nat.add_comm]
  rfl

theorem available_forks (f : Lantern.Models.Fork) (k : Kind) :
    available f k =
      (f == .gloas || ((f == .fulu || f == .electra) && k.number < 3)) := by
  cases f <;> cases k <;> decide

theorem select_some {f : Lantern.Models.Fork} {n : Nat} {k : Kind}
    (h : select f n = some k) : n = k.number ∧ available f k = true := by
  by_cases hbig : 4 < n
  · simp [select_above f n hbig] at h
  have hsmall : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases hsmall with rfl | rfl | rfl | rfl | rfl <;>
    cases f <;> cases k <;> (first | exact ⟨rfl, rfl⟩ | contradiction)

def selected (m : Memory) (a : Args) : Option Kind := select a.fork (u64At m a.kind)

abbrev fixedBytes := NodeBuilders.fixedBytes

def depositsRef (p : Lantern.Models.Preset) (f : Lantern.Models.Fork) : Nat :=
  match p, f with
  | .mainnet, .gloas => 0x29c2c8
  | .mainnet, _ => 0x29c2b8
  | .minimal, .gloas => 0x28c8
  | .minimal, _ => 0x28b8

def paymentsOffset : Lantern.Models.Preset → Nat
  | .mainnet => 0x29c910
  | .minimal => 0x2998

abbrev builderWithdrawalsRef := NodeBuilders.nextRef

def field (p : Lantern.Models.Preset) (f : Lantern.Models.Fork) : Kind → Nat
  | .deposits => depositsRef p f
  | .partialWithdrawals => depositsRef p f + 16
  | .consolidations => depositsRef p f + 32
  | .builderPayments => paymentsOffset p
  | .builderWithdrawals => builderWithdrawalsRef p

def stride : Kind → Nat
  | .deposits => 192
  | .partialWithdrawals => 24
  | .consolidations => 16
  | .builderPayments => 56
  | .builderWithdrawals => 40

def encodedStride : Kind → Nat
  | .builderPayments => 52
  | .builderWithdrawals => 36
  | k => stride k

abbrev toEthLibPreset := NodeBuilders.toEthLibPreset

def paymentCount (p : Lantern.Models.Preset) : Nat :=
  2 * (toEthLibPreset p).SLOTS_PER_EPOCH.toNat

def queueLimit (p : Lantern.Models.Preset) (f : Lantern.Models.Fork) : Kind → Option Nat
  | .deposits => forkLimit .glamsterdam (forkToEthLib f)
      (toEthLibPreset p).PENDING_DEPOSITS_LIMIT.toNat none
  | .partialWithdrawals => forkLimit .glamsterdam (forkToEthLib f)
      (toEthLibPreset p).PENDING_PARTIAL_WITHDRAWALS_LIMIT.toNat none
  | .consolidations => forkLimit .glamsterdam (forkToEthLib f)
      (toEthLibPreset p).PENDING_CONSOLIDATIONS_LIMIT.toNat none
  | .builderPayments | .builderWithdrawals => none

theorem field_aligned (p : Lantern.Models.Preset) (f : Lantern.Models.Fork) (k : Kind) :
    field p f k % 8 = 0 := by cases p <;> cases f <;> cases k <;> decide

theorem descriptor_fits (p : Lantern.Models.Preset) (f : Lantern.Models.Fork) (k : Kind)
    (ha : available f k = true) (hq : k ≠ .builderPayments) :
    field p f k + 16 ≤ fixedBytes p f := by
  cases p <;> cases f <;> cases k <;> (first | contradiction | decide)

theorem payments_fit (p : Lantern.Models.Preset) :
    paymentsOffset p + stride .builderPayments * paymentCount p ≤ fixedBytes p .gloas := by
  cases p <;> decide

def viewOffset (m : Memory) (a : Args) (k : Kind) : Nat :=
  if k = .builderPayments then paymentsOffset a.preset
  else u64At m (a.state + field a.preset a.fork k)

def viewCount (m : Memory) (a : Args) (k : Kind) : Nat :=
  if k = .builderPayments then paymentCount a.preset
  else u64At m (a.state + field a.preset a.fork k + 8)

def outBytes : Nat := 24
def kindBytes : Nat := 8
def noStateAnswer : Nat := 66

structure QueueLayout (m : Memory) (a : Args) (k : Kind) : Prop where
  offsetAligned : viewOffset m a k % 8 = 0
  startsAfterFixed : fixedBytes a.preset a.fork ≤ viewOffset m a k
  fits : viewOffset m a k + stride k * viewCount m a k ≤ u64At m a.state
  limit : withinBound (queueLimit a.preset a.fork k) (viewCount m a k)

structure Entry (m : Memory) (a : Args) : Prop where
  stateAligned : a.state % 8 = 0
  kindAligned : a.kind % 8 = 0
  outAligned : a.out % 8 = 0
  stateFits : Fits a.state a.stateBytes
  kindFits : Fits a.kind kindBytes
  outFits : Fits a.out outBytes
  apartState : Apart a.out outBytes a.state a.stateBytes
  apartKind : Apart a.out outBytes a.kind kindBytes
  sizeWithinExtent : u64At m a.state ≤ a.stateBytes
  fixedFits : fixedBytes a.preset a.fork ≤ u64At m a.state
  queues : ∀ k, available a.fork k = true → k ≠ .builderPayments → QueueLayout m a k

def readable (_ : Memory) (a : Args) (p : Address) : Prop :=
  Within a.state a.stateBytes p ∨ Within a.kind kindBytes p

def writable (_ : Memory) (a : Args) (p : Address) : Prop := Within a.out outBytes p

def result (m : Memory) (a : Args) (status : Nat) (after : Memory) : Prop :=
  SameBytes m after a.state a.stateBytes ∧ SameBytes m after a.kind kindBytes ∧
  match selected m a with
  | none => status = noStateAnswer ∧ SameBytes m after a.out outBytes
  | some k => status = Status.OK ∧ HoldsU64 after a.out (viewOffset m a k) ∧
      HoldsU64 after (a.out + 8) (viewCount m a k) ∧ HoldsU64 after (a.out + 16) (stride k)

def spec : Spec Args where
  name := "lantern_node_pending"
  entry := Entry
  readable := readable
  writable := writable
  state _ a := Within a.state a.stateBytes
  result := result
  sufficient _ _ := True
  secret _ a p := ¬Within a.kind kindBytes p
  callees := []
  stackBound isa _ _ := if isa = .x86_64 then 8 else 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status after _ _ h
  change result m a status after at h
  unfold result at h
  split at h <;> rcases h with ⟨_, _, rfl, _⟩ <;> decide

theorem kind_eq_of_public {m₁ m₂ : Memory} {a : Args} (he : Entry m₁ a)
    (publicEq : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) :
    u64At m₁ a.kind = u64At m₂ a.kind := by
  apply Lantern.Reference.SaturatingSub.u64At_of_sameBytes
  intro i hi
  have hfit := he.kindFits
  unfold Fits kindBytes at hfit
  have hw : Within a.kind kindBytes (addr (a.kind + i)) := by
    unfold Within kindBytes
    rw [show (addr (a.kind + i)).toNat = a.kind + i from Nat.mod_eq_of_lt (by omega)]
    omega
  exact (publicEq _ (Or.inr hw) (fun hn => hn hw))

theorem viewExtent {m : Memory} {a : Args} {k : Kind} (he : Entry m a)
    (ha : available a.fork k = true) :
    viewOffset m a k + stride k * viewCount m a k ≤ u64At m a.state := by
  by_cases h : k = .builderPayments
  · subst k
    have hf : a.fork = .gloas := by
      rw [available_forks] at ha
      simpa [Kind.number] using ha
    simp [viewOffset, viewCount]
    exact Nat.le_trans (payments_fit a.preset) (hf ▸ he.fixedFits)
  · exact (he.queues k ha h).fits

theorem entryAddress {m : Memory} {a : Args} {k : Kind} (he : Entry m a)
    (ha : available a.fork k = true)
    {index byte : Nat} (hi : index < viewCount m a k) (hb : byte < stride k) :
    let address := a.state + viewOffset m a k + stride k * index + byte
    a.state ≤ address ∧ address < a.state + a.stateBytes ∧ address < 2 ^ 64 := by
  have hc := Nat.mul_le_mul_left (stride k) (Nat.succ_le_of_lt hi)
  rw [Nat.mul_succ] at hc
  have hv := viewExtent he ha
  have hl := he.sizeWithinExtent
  have hf := he.stateFits
  unfold Fits at hf
  dsimp
  omega

theorem entryAligned {m : Memory} {a : Args} {k : Kind} (he : Entry m a)
    (ha : available a.fork k = true) (index : Nat) :
    (a.state + viewOffset m a k + stride k * index) % 8 = 0 := by
  have ho : viewOffset m a k % 8 = 0 := by
    by_cases h : k = .builderPayments
    · subst k
      exact field_aligned a.preset a.fork .builderPayments
    · exact (he.queues k ha h).offsetAligned
  have hs : stride k % 8 = 0 := by cases k <;> decide
  rw [Nat.add_mod, Nat.add_mod a.state, he.stateAligned, ho, Nat.mul_mod, hs]
  simp

/-- The selected entries have the pinned ETHLIB element type. -/
def Kind.item : Kind → Type
  | .deposits => PendingDeposit
  | .partialWithdrawals => PendingPartialWithdrawal
  | .consolidations => PendingConsolidation
  | .builderPayments => BuilderPendingPayment
  | .builderWithdrawals => BuilderPendingWithdrawal

/-- Project the actual ETHLIB state field, with its fork and collection proofs intact
until the projection to its array of elements. -/
def fieldItems (a : Args) (k : Kind)
    (s : BeaconState (toEthLibPreset a.preset) (forkToEthLib a.fork)) : Option (Array k.item) :=
  match k with
  | .deposits =>
    if h : .pectra ≤ forkToEthLib a.fork then some (s.pendingDeposits h).data else none
  | .partialWithdrawals =>
    if h : .pectra ≤ forkToEthLib a.fork then some (s.pendingPartialWithdrawals h).data else none
  | .consolidations =>
    if h : .pectra ≤ forkToEthLib a.fork then some (s.pendingConsolidations h).data else none
  | .builderPayments =>
    if h : .glamsterdam ≤ forkToEthLib a.fork then
      some (s.builderPendingPayments h).elements.toArray else none
  | .builderWithdrawals =>
    if h : .glamsterdam ≤ forkToEthLib a.fork then
      some (s.builderPendingWithdrawals h).data else none

theorem items_present (a : Args) (k : Kind)
    (s : BeaconState (toEthLibPreset a.preset) (forkToEthLib a.fork)) :
    (fieldItems a k s).isSome = available a.fork k := by
  cases k <;> simp only [fieldItems, available, Kind.since] <;> split <;> simp_all [Option.isSome]

theorem ethLibLength (a : Args) (k : Kind)
    (s : BeaconState (toEthLibPreset a.preset) (forkToEthLib a.fork))
    (items : Array k.item) (h : fieldItems a k s = some items) :
    (if k = .builderPayments then items.size = paymentCount a.preset
      else withinBound (queueLimit a.preset a.fork k) items.size) := by
  cases k with
  | deposits =>
    simp only [fieldItems] at h
    split at h
    · cases h
      exact (s.pendingDeposits ‹_›).bound
    · contradiction
  | partialWithdrawals =>
    simp only [fieldItems] at h
    split at h
    · cases h
      exact (s.pendingPartialWithdrawals ‹_›).bound
    · contradiction
  | consolidations =>
    simp only [fieldItems] at h
    split at h
    · cases h
      exact (s.pendingConsolidations ‹_›).bound
    · contradiction
  | builderPayments =>
    simp only [fieldItems] at h
    split at h
    · cases h
      exact (s.builderPendingPayments ‹_›).elements.size_toArray
    · contradiction
  | builderWithdrawals => trivial

def HoldsSsz {α : Type} [SszType α] (m : Memory) (start size : Nat) (value : α) : Prop :=
  ∃ bytes, SszType.serialize value = .ok bytes ∧ bytes.size = size ∧ HoldsBytes m start bytes

def HoldsWithdrawal (m : Memory) (start : Nat) (w : BuilderPendingWithdrawal) : Prop :=
  (∀ i : Fin 20, byteAt m (start + i.val) = w.feeRecipient[i]) ∧
  HoldsU64 m (start + 24) w.amount.toNat ∧
  HoldsU64 m (start + 32) w.builderIndex.toNat

def HoldsPayment (m : Memory) (start : Nat) (p : BuilderPendingPayment) : Prop :=
  HoldsU64 m start p.weight.toNat ∧ HoldsWithdrawal m (start + 8) p.withdrawal ∧
  HoldsU64 m (start + 48) p.proposerIndex.toNat

/-- The three Electra entries are verbatim ETHLIB SSZ. The two Gloas builder entries
contain four padding bytes after the fee recipient. -/
def HoldsItem (m : Memory) (start : Nat) : (k : Kind) → k.item → Prop
  | .deposits, item => @HoldsSsz PendingDeposit _ m start 192 item
  | .partialWithdrawals, item => @HoldsSsz PendingPartialWithdrawal _ m start 24 item
  | .consolidations, item => @HoldsSsz PendingConsolidation _ m start 16 item
  | .builderPayments, item => HoldsPayment m start item
  | .builderWithdrawals, item => HoldsWithdrawal m start item

def Represents (m : Memory) (a : Args)
    (s : BeaconState (toEthLibPreset a.preset) (forkToEthLib a.fork)) : Prop :=
  ∀ k (items : Array k.item), fieldItems a k s = some items →
    viewCount m a k = items.size ∧
    ∀ i : Fin items.size,
      HoldsItem m (a.state + viewOffset m a k + stride k * i.val) k items[i]

theorem ethLibResult {m after : Memory} {a : Args} {status : Nat}
    (s : BeaconState (toEthLibPreset a.preset) (forkToEthLib a.fork))
    (hr : Represents m a s) (h : result m a status after) :
    match (selected m a).bind (fun k => (fieldItems a k s).map (fun items => (⟨k, items⟩ : Σ k : Kind, Array k.item))) with
    | none => status = noStateAnswer ∧ SameBytes m after a.out outBytes
    | some ⟨k, items⟩ =>
      status = Status.OK ∧ HoldsU64 after a.out (viewOffset m a k) ∧
      HoldsU64 after (a.out + 8) items.size ∧ HoldsU64 after (a.out + 16) (stride k) ∧
      ∀ i : Fin items.size,
        HoldsItem m (a.state + viewOffset m a k + stride k * i.val) k items[i] := by
  rcases hh : selected m a with _ | k
  · simpa [result, hh] using h.2.2
  have ha := (select_some hh).2
  rcases hi : fieldItems a k s with _ | items
  · rw [← items_present a k s, hi] at ha
    contradiction
  obtain ⟨hc, hi'⟩ := hr k items hi
  have hv := h.2.2
  rw [hh] at hv
  change status = Status.OK ∧ HoldsU64 after a.out (viewOffset m a k) ∧
    HoldsU64 after (a.out + 8) (viewCount m a k) ∧ HoldsU64 after (a.out + 16) (stride k) at hv
  rw [hc] at hv
  simp only [Option.bind_some, hi, Option.map_some]
  exact ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hi'⟩

def ControlTrace (M : Machine Args) (execution : M.Env → M.Final → List Address → Prop) : Prop :=
  ∀ e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂, spec.entry m₁ a → spec.entry m₂ a →
    M.admissible e₁ m₁ a → M.admissible e₂ m₂ a → M.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    execution e₁ f₁ pcs₁ → execution e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.NodePending
