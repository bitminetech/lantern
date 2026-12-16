import LanternReference.GetSeed
import EthLib.Consensus.Mutators
import LanternReference.NodePending

namespace Lantern.Reference.AppendPendingDeposit

open Lantern.Models Lantern.Contract
open EthLib.Consensus EthLib.Serialization.Ssz

/-- Only state and deposit are ABI arguments. The other fields record the selected
code profile and the caller's independently established state extent and layout. -/
structure Args where
  preset : Lantern.Models.Preset
  fork : Lantern.Models.Fork
  state : Nat
  deposit : Nat
  extent : Nat
  start : Nat
  count : Nat
  next : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.state,a.deposit]
def field (a : Args) := NodePending.depositsRef a.preset a.fork
def header (a : Args) := a.state + field a
def dst (a : Args) := a.state + (a.start + a.count * 192)
def room (a : Args) := a.next - (a.start + a.count * 192)
def limit (a : Args) := NodePending.queueLimit a.preset a.fork .deposits
def allowed (a : Args) := withinBound (limit a) (a.count+1)
def sufficient (a : Args) : Prop := allowed a = true ∧ 192 ≤ room a
instance (a : Args) : Decidable (sufficient a) := by unfold sufficient;infer_instance

structure Entry (m : Memory) (a : Args) : Prop where
  era : a.fork = .electra ∨ a.fork = .fulu ∨ a.fork = .gloas
  stateAligned : a.state % 8 = 0
  depositAligned : a.deposit % 8 = 0
  stateFit : Fits a.state a.extent
  depositFit : Fits a.deposit 192
  separate : Apart a.state a.extent a.deposit 192
  fixed : NodePending.fixedBytes a.preset a.fork ≤ a.start
  aligned : a.start % 8 = 0
  nextAligned : a.next % 8 = 0
  live : a.start + a.count * 192 ≤ a.next
  fits : a.next ≤ a.extent
  bounded : withinBound (limit a) a.count
  sizeEq : u64At m a.state = a.extent
  startEq : u64At m (header a) = a.start
  countEq : u64At m (header a+8) = a.count
  nextEq : u64At m (header a+16) = a.next

def Readable (a : Args) (p : Address) := Within a.state a.extent p ∨ Within a.deposit 192 p

def Writable (a : Args) (p : Address) :=
  sufficient a ∧ (Within (header a+8) 8 p ∨ Within (dst a) 192 p)

def Copied (m f : Memory) (a : Args) : Prop :=
  ∀ i, i < 192 → byteAt f (dst a+i) = byteAt m (a.deposit+i)

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  if sufficient a then status = Status.OK ∧ HoldsU64 f (header a+8) (a.count+1) ∧ Copied m f a
  else status = Status.BUFFER_TOO_SMALL

def spec : Spec Args where
  name := "lantern_append_pending_deposit"
  entry := Entry
  readable := fun _ => Readable
  writable := fun _ => Writable
  state := fun _ a => Within a.state a.extent
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ => sufficient
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a st f _ ok res
  change result m a st f at res
  change sufficient a at ok
  rw [result,ite_eq_left ok] at res
  rw [res.1];decide

variable {m f : Memory} {a : Args}

theorem allowed_eq (a : Args) :
    allowed a = true ↔ a.fork = .gloas ∨ a.count < 134217728 := by
  have eq : limit a = if a.fork = .gloas then none else some 134217728 := by
    unfold limit
    cases a.fork <;> cases a.preset <;> decide
  unfold allowed
  rw [eq]
  split <;> simp [withinBound, *] <;> omega

theorem Entry.bounds (h : Entry m a) :
    field a + 24 ≤ a.start ∧ field a % 8 = 0 ∧ 0 < field a ∧
    a.state + a.extent ≤ 2^64 ∧ a.start + a.count * 192 ≤ a.next ∧
    a.next ≤ a.extent ∧ a.count+1 < 2^64 := by
  have fixed : field a + 24 ≤ NodePending.fixedBytes a.preset a.fork ∧
      field a % 8 = 0 ∧ 0 < field a := by
    unfold field
    rcases h.era with eq|eq|eq <;> rw [eq] <;> cases a.preset <;> decide
  have := h.live
  have := h.fits
  have fit := h.stateFit
  unfold Fits at fit
  exact ⟨Nat.le_trans fixed.1 h.fixed,fixed.2.1,fixed.2.2,fit,h.live,h.fits,by omega⟩

theorem Entry.headerFit (h : Entry m a) {k : Nat} (hk : k+8 ≤ 24) : Fits (header a+k) 8 := by
  have := h.bounds
  unfold Fits header;omega

theorem Entry.dstFit (h : Entry m a) (ok : sufficient a) : Fits (dst a) 192 := by
  have := h.bounds
  have := ok.2
  unfold room at this
  unfold Fits dst;omega

theorem Entry.dstAligned (h : Entry m a) : dst a % 8 = 0 := by
  have := h.stateAligned
  have := h.aligned
  unfold dst;omega

/-- Interpret the copied record with the same ETHLIB SSZ encoding as the state queue. -/
theorem Copied.encoding (cp : Copied m f a) (item : PendingDeposit)
    (src : NodePending.HoldsSsz m a.deposit 192 item) : NodePending.HoldsSsz f (dst a) 192 item := by
  obtain ⟨bytes,enc,len,mem⟩ := src
  exact ⟨bytes,enc,len,fun i => (cp _ (len ▸ i.isLt)).trans (mem i)⟩

abbrev State (a : Args) := BeaconState (NodePending.toEthLibPreset a.preset) (forkToEthLib a.fork)

/-- When the queue has physical room, the remaining test is exactly ETHLIB's fork-specific
list bound. On success the new count and appended SSZ record agree with addPendingDeposit.
The machine frame guarantee preserves every earlier record byte. -/
theorem ethLibResult (st : State a) (era : .pectra ≤ forkToEthLib a.fork)
    (sz : (st.pendingDeposits era).data.size = a.count)
    (item : PendingDeposit) (src : NodePending.HoldsSsz m a.deposit 192 item)
    {status : Nat} (res : result m a status f) (space : 192 ≤ room a) :
    match addPendingDeposit st era item with
    | .error _ => status = Status.BUFFER_TOO_SMALL
    | .ok post => status = Status.OK ∧
        (post.pendingDeposits era).data = (st.pendingDeposits era).data.push item ∧
        HoldsU64 f (header a+8) (post.pendingDeposits era).data.size ∧
        NodePending.HoldsSsz f (dst a) 192 item := by
  unfold addPendingDeposit appendWithinLimit
  by_cases fits : withinBound (forkLimit .glamsterdam (forkToEthLib a.fork)
      (NodePending.toEthLibPreset a.preset).PENDING_DEPOSITS_LIMIT.toNat none)
      ((st.pendingDeposits era).data.size + 1) = true
  · rw [dite_eq_left fits]
    have ok : sufficient a := ⟨by unfold allowed;rw [← sz];exact fits,space⟩
    rw [result,ite_eq_left ok] at res
    exact ⟨res.1,rfl,by change HoldsU64 f _ ((st.pendingDeposits era).data.push item).size;rw [Array.size_push,sz];exact res.2.1,res.2.2.encoding item src⟩
  · rw [dite_eq_right fits]
    have no : ¬sufficient a := by
      intro ok;apply fits
      have h := ok.1
      unfold allowed at h;rw [← sz] at h;exact h
    rw [result,ite_eq_right no] at res
    exact res

inductive Shape where
  | mainnet | mainnetG | minimal | minimalG
  deriving DecidableEq, Repr

def shape (a : Args) : Shape :=
  match a.preset, a.fork with
  | .mainnet, .gloas => .mainnetG
  | .minimal, .gloas => .minimalG
  | .mainnet, _ => .mainnet
  | .minimal, _ => .minimal

def Shape.capped : Shape → Bool
  | .mainnet | .minimal => true
  | _ => false

def Shape.offset : Shape → Nat
  | .mainnet => 0x29c2b8
  | .mainnetG => 0x29c2c8
  | .minimal => 0x28b8
  | .minimalG => 0x28c8

theorem shape_offset (a : Args) : (shape a).offset = field a := by
  unfold shape field
  cases a.preset <;> cases a.fork <;> rfl

theorem shape_allowed (a : Args) :
    allowed a = true ↔ (shape a).capped = false ∨ a.count < 134217728 := by
  rw [allowed_eq]
  unfold shape
  cases a.preset <;> cases a.fork <;> simp [Shape.capped]

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂


variable {m' n : Memory}

theorem readCongr {p q n : Nat} (h : ∀ j, j < n → m (addr (p+j)) = m' (addr (q+j))) :
    readLE m p n = readLE m' q n := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih =>
    rw [readLE,readLE,show byteAt m p = byteAt m' q from congrArg UInt8.ofBitVec (h 0 (by omega))]
    rw [ih (p := p+1) (q := q+1)]
    intro j hj
    rw [Nat.add_assoc,Nat.add_assoc]
    exact h _ (by omega)

theorem eqBytes {b c : Nat} (eq : u64At m b = u64At n c) (j : Nat) (hj : j < 8) :
    m (addr (b+j)) = n (addr (c+j)) := by
  have h := GetSeed.byteAt_eq_readLE_shift m b 8 j hj
  unfold u64At at eq
  rw [eq,GetSeed.byteAt_eq_readLE_shift n c 8 j hj] at h
  exact congrArg UInt8.toBitVec h.symm


theorem Entry.readHeader (he : Entry m a) {j : Nat} (hj : j+8 ≤ 24)
    {q : Address} (hq : Within (header a+j) 8 q) : Readable a q := by
  have := he.bounds
  left
  unfold Within header at *
  omega

theorem Entry.written (he : Entry m a) {q : Address} (hw : Writable a q) :
    Within a.state a.extent q := by
  have := he.bounds
  have h := hw.1.2
  unfold room at h
  rcases hw.2 with hq|hq <;> unfold Within at * <;> simp only [header,dst] at * <;> omega

theorem offsetWrite (ok : sufficient a) {i len : Nat} (hi : i+len ≤ 192)
    {q : Address} (hq : Within (dst a+i) len q) : Writable a q := by
  exact ⟨ok,.inr (by unfold Within at *;omega)⟩

theorem Entry.storeFits (he : Entry m a) (ok : sufficient a)
    {i len : Nat} (hi : i+len ≤ 192) : Fits (dst a+i) len := by
  have := he.dstFit ok
  unfold Fits at *
  omega

structure Filled (m : Memory) (a : Args) (i : Nat) (f : Memory) : Prop where
  frame : ∀ q, ¬Writable a q → f q = m q
  count : HoldsU64 f (header a+8) (a.count+1)
  bytes : ∀ j, j < i → f (addr (dst a+j)) = m (addr (a.deposit+j))

variable {i len : Nat}

theorem Filled.source (h : Filled m a i f) (he : Entry m a) {j : Nat} (hj : j < 192) :
    f (addr (a.deposit+j)) = m (addr (a.deposit+j)) := by
  apply h.frame
  intro hw
  have w := he.written hw
  have fit := he.depositFit
  have sep := he.separate
  unfold Fits at fit
  unfold Apart at sep
  unfold Within at w
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at w
  omega

theorem Filled.sourceWord (h : Filled m a i f) (he : Entry m a) (hi : i+8 ≤ 192) :
    u64At f (a.deposit+i) = u64At m (a.deposit+i) := by
  apply readCongr
  intro j hj
  rw [Nat.add_assoc]
  exact h.source he (by omega)

theorem Filled.more (h : Filled m a i f) (he : Entry m a) (ok : sufficient a) (hi : i+len ≤ 192)
    (data : ∀ j, j < len → n (addr (dst a+i+j)) = m (addr (a.deposit+i+j)))
    (out : ∀ q, ¬Within (dst a+i) len q → n q = f q) :
    Filled m a (i+len) n := by
  refine ⟨fun q nq => (out q (fun w => nq (offsetWrite ok hi w))).trans (h.frame q nq),
    ⟨h.count.1,Eq.trans ?_ h.count.2⟩,?_⟩
  · apply readCongr
    intro j hj
    apply out
    have := he.bounds
    unfold Within header dst
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  · intro j hj
    by_cases lt : j < i
    · refine (out _ ?_).trans (h.bytes _ lt)
      have fit := he.dstFit ok
      unfold Fits at fit
      unfold Within
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega
    · simpa only [Nat.add_assoc,Nat.add_sub_of_le (by omega : i ≤ j)] using data (j-i) (by omega)

theorem Filled.word (h : Filled m a i f) (he : Entry m a) (ok : sufficient a) (hi : i+8 ≤ 192)
    (data : u64At n (dst a+i) = u64At m (a.deposit+i))
    (out : ∀ q, ¬Within (dst a+i) 8 q → n q = f q) :
    Filled m a (i+8) n := h.more he ok hi (eqBytes data) out

theorem Filled.finish (h : Filled m a 192 f) (ok : sufficient a) :
    result m a 0 f ∧ ∀ q, ¬Writable a q → f q = m q := by
  rw [result,ite_eq_left ok]
  exact ⟨⟨rfl,h.count,fun j hj => congrArg UInt8.ofBitVec (h.bytes j hj)⟩,h.frame⟩

theorem failed (no : ¬sufficient a) (eq : ∀ q, f q = m q) :
    result m a 1 f ∧ ∀ q, ¬Writable a q → f q = m q := by
  rw [result,ite_eq_right no]
  exact ⟨rfl,fun q _ => eq q⟩

theorem Entry.roomEq (he : Entry m a) :
    addr a.next - addr (a.start+a.count*192) = addr (room a) := by
  have eq : room a + (a.start+a.count*192) = a.next := Nat.sub_add_cancel he.live
  rw [← eq]
  unfold addr
  rw [BitVec.ofNat_add,BitVec.add_sub_cancel]

theorem Entry.roomNat (he : Entry m a) : (addr (room a)).toNat = room a := by
  have := he.bounds
  exact Nat.mod_eq_of_lt (by unfold room;omega)

theorem Entry.countNat (he : Entry m a) : (addr a.count).toNat = a.count :=
  Nat.mod_eq_of_lt (by have := he.bounds;omega)

end Lantern.Reference.AppendPendingDeposit
