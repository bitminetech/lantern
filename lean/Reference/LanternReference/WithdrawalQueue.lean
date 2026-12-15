import EthLib.Consensus.Transition.Withdrawals
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.GetCurrentEpoch
import LanternReference.GetPendingBalanceToWithdraw
import LanternReference.GetPendingBalanceToWithdrawForBuilder

namespace Lantern.Reference.WithdrawalQueue

set_option maxHeartbeats 400000
open Lantern.Contract Lantern.Models
open EthLib.Consensus (BeaconState BuilderPendingWithdrawal PendingPartialWithdrawal
  updatePendingPartialWithdrawals updateBuilderPendingWithdrawals)
open Lantern.Reference.ComputeEpochAtSlot (toEthLibPreset)

inductive Variant where
  | mainPartial | mainPartialG | smallPartial | smallPartialG | mainBuilder | smallBuilder
  deriving DecidableEq, Repr

def partialVariant (p : Preset) (f : Fork) : Variant :=
  match p,f with
  | .mainnet,.gloas => .mainPartialG
  | .mainnet,_ => .mainPartial
  | .minimal,.gloas => .smallPartialG
  | .minimal,_ => .smallPartial

def builderVariant (p : Preset) : Variant := match p with
  | .mainnet => .mainBuilder
  | .minimal => .smallBuilder

def builder : Variant → Bool
  | .mainBuilder | .smallBuilder => true
  | _ => false

def stride (p : Variant) := if builder p then 40 else 24
def offset : Variant → Nat
  | .mainPartial => 0x29c2c8
  | .mainPartialG => 0x29c2d8
  | .smallPartial => 0x28c8
  | .smallPartialG => 0x28d8
  | .mainBuilder => 0x29d710
  | .smallBuilder => 0x2d18

theorem partialLayout (p : Preset) (f : Fork) :
    offset (partialVariant p f) = GetPendingBalanceToWithdraw.pendingPartialWithdrawalsOffset p f ∧
    stride (partialVariant p f) = GetPendingBalanceToWithdraw.withdrawalMemBytes := by
  cases p <;> cases f <;> decide

theorem builderLayout (p : Preset) :
    offset (builderVariant p) = GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset p ∧
    stride (builderVariant p) = GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes := by
  cases p <;> decide

/-- Only state and request are machine arguments. Entry ties the public queue
metadata and requested count to the words in the borrowed buffers. -/
structure Args where
  version : Variant
  state : Nat
  request : Nat
  stateBytes : Nat
  relative : Nat
  count : Nat
  processed : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.state,a.request]
def header (a : Args) := a.state + offset a.version
def lengthAt (a : Args) := header a + 8
def dst (a : Args) := a.state + a.relative
def width (a : Args) := stride a.version
def bytes (a : Args) (n : Nat) := width a * n
def skip (a : Args) := bytes a a.processed
def src (a : Args) := dst a + skip a
def remaining (a : Args) := a.count - a.processed
def span (a : Args) := bytes a (remaining a)

structure Entry (m : Memory) (a : Args) : Prop where
  stateFit : Fits a.state a.stateBytes
  stateAligned : a.state % 8 = 0
  requestFit : Fits a.request 8
  requestAligned : a.request % 8 = 0
  apart : Apart a.state a.stateBytes a.request 8
  start : offset a.version + 16 ≤ a.relative
  aligned : a.relative % 8 = 0
  room : a.relative + bytes a a.count ≤ a.stateBytes
  pointer : u64At m (header a) = a.relative
  length : u64At m (lengthAt a) = a.count
  input : u64At m a.request = a.processed

def Readable (a : Args) (q : Address) :=
  Within a.state a.stateBytes q ∨ Within a.request 8 q

def Writable (a : Args) (q : Address) :=
  Within (lengthAt a) 8 q ∨ Within (dst a) (span a) q

def ref (m : Memory) (a : Args) := u64At m (lengthAt a) - u64At m a.request

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  status = Status.OK ∧ HoldsU64 f (lengthAt a) (ref m a) ∧
    ∀ j < bytes a (ref m a), f (addr (dst a+j)) =
      m (addr (dst a + bytes a (u64At m a.request) + j))

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q

def partAt (m : Memory) (b : Nat) : PendingPartialWithdrawal where
  validatorIndex := UInt64.ofNat (u64At m b)
  amount := UInt64.ofNat (u64At m (b+8))
  withdrawableEpoch := UInt64.ofNat (u64At m (b+16))

def builderAt (m : Memory) (b : Nat) : BuilderPendingWithdrawal where
  feeRecipient := Vector.ofFn fun i => byteAt m (b+i.val)
  amount := UInt64.ofNat (u64At m (b+24))
  builderIndex := UInt64.ofNat (u64At m (b+32))

theorem remainingEq {m : Memory} {a : Args} (he : Entry m a) : ref m a = remaining a := by
  rw [ref,he.length,he.input]; rfl

theorem processedFit {m : Memory} {a : Args} (he : Entry m a) : a.processed < 2^64 :=
  he.input ▸ GetCurrentEpoch.u64At_lt m a.request

private theorem readLE_congr (m m' : Memory) (a b : Nat) :
    ∀ w, (∀ i < w, m' (addr (a + i)) = m (addr (b + i))) → readLE m' a w = readLE m b w
  | 0, _ => rfl
  | w + 1, h => by
    have h0 : m' (addr a) = m (addr b) := by simpa using h 0 (by omega)
    have hb : byteAt m' a = byteAt m b := UInt8.eq_of_toBitVec_eq h0
    have htail : readLE m' (a + 1) w = readLE m (b + 1) w :=
      readLE_congr m m' (a + 1) (b + 1) w fun i hi => by
        have hi' := h (i + 1) (by omega)
        rwa [show a + (i + 1) = (a + 1) + i by omega,
             show b + (i + 1) = (b + 1) + i by omega] at hi'
    simp [readLE, hb, htail]



private theorem numberEq {m f : Memory} {a : Args} {st : Nat} (he : Entry m a)
    (res : result m a st f) (i d : Nat) (hi : i < remaining a) (hd : d+8 ≤ width a) :
    u64At f (dst a + bytes a i + d) = u64At m (dst a + bytes a (a.processed+i) + d) := by
  apply readLE_congr
  intro j hj
  have h := res.2.2
  rw [remainingEq he,he.input] at h
  have le := Nat.mul_le_mul_left (width a) (show i+1 ≤ remaining a by omega)
  rw [Nat.mul_succ] at le
  rw [show bytes a (a.processed+i) = bytes a a.processed + bytes a i from Nat.mul_add ..]
  simpa only [Nat.add_assoc] using h (bytes a i+d+j) (by unfold bytes;omega)

private theorem sameRecipient {m f : Memory} {a : Args} {st : Nat} (he : Entry m a)
    (res : result m a st f) (i : Nat) (lt : i < remaining a) (wd : width a = 40) :
    (Vector.ofFn fun j : Fin 20 => byteAt m (dst a + bytes a (a.processed+i) + j.val)) =
    (Vector.ofFn fun j : Fin 20 => byteAt f (dst a + bytes a i + j.val)) := by

  apply congrArg Vector.ofFn
  funext j
  apply UInt8.eq_of_toBitVec_eq
  have h := res.2.2
  rw [remainingEq he,he.input] at h
  have le := Nat.mul_le_mul_left (width a) (show i+1 ≤ remaining a by omega)
  rw [Nat.mul_succ] at le
  rw [show bytes a (a.processed+i) = bytes a a.processed + bytes a i from Nat.mul_add ..]
  simpa only [Nat.add_assoc,byteAt] using (h (bytes a i+j.val) (by unfold bytes;omega)).symm

theorem partialAgreement (p : Preset) (fk : Fork) (hf : EthLib.Base.Fork.pectra ≤ forkToEthLib fk)
    (state : BeaconState (toEthLibPreset p) (forkToEthLib fk))
    {m f : Memory} {a : Args} {st : Nat} (he : Entry m a) (version : a.version = partialVariant p fk)
    (res : result m a st f)
    (size : (state.pendingPartialWithdrawals hf).data.size = a.count)
    (inp : ∀ i (h : i < (state.pendingPartialWithdrawals hf).data.size),
      (state.pendingPartialWithdrawals hf).data[i] = partAt m (dst a + bytes a i)) :
    let q := ((updatePendingPartialWithdrawals state hf (UInt64.ofNat a.processed)).pendingPartialWithdrawals hf).data
    q.size = u64At f (lengthAt a) ∧
      ∀ i (h : i < q.size), q[i] = partAt f (dst a + bytes a i) := by
  let q := (state.pendingPartialWithdrawals hf).data
  change (q.extract (UInt64.ofNat a.processed).toNat q.size).size = _ ∧
    ∀ i (h : i < (q.extract (UInt64.ofNat a.processed).toNat q.size).size),
      (q.extract (UInt64.ofNat a.processed).toNat q.size)[i] = _
  have sz : q.size = a.count := size
  have cnt : (UInt64.ofNat a.processed).toNat = a.processed := Nat.mod_eq_of_lt (processedFit he)
  have wd : width a = 24 := by unfold width;rw [version];cases p <;> cases fk <;> decide
  constructor
  · rw [Array.size_extract,cnt,sz,Nat.min_self,res.2.1.2,remainingEq he];rfl
  intro i hi
  have lt : i < remaining a := by simpa [Array.size_extract,cnt,sz,remaining] using hi
  rw [Array.getElem_extract]
  rw [(show ∀ j (h : j < q.size), q[j] = partAt m (dst a + bytes a j) from inp) ((UInt64.ofNat a.processed).toNat+i) (by rw [cnt,sz];unfold remaining at lt;omega)]
  rw [cnt]

  simp only [partAt,numberEq he res i 8 lt (by omega),numberEq he res i 16 lt (by omega)]
  rw [show u64At f (dst a + bytes a i) = u64At m (dst a + bytes a (a.processed+i)) from
    numberEq he res i 0 lt (by omega)]

theorem builderAgreement (p : Preset) (fk : Fork) (hf : EthLib.Base.Fork.glamsterdam ≤ forkToEthLib fk)
    (state : BeaconState (toEthLibPreset p) (forkToEthLib fk))
    {m f : Memory} {a : Args} {st : Nat} (he : Entry m a) (version : a.version = builderVariant p)
    (res : result m a st f)
    (size : (state.builderPendingWithdrawals hf).data.size = a.count)
    (inp : ∀ i (h : i < (state.builderPendingWithdrawals hf).data.size),
      (state.builderPendingWithdrawals hf).data[i] = builderAt m (dst a + bytes a i)) :
    let q := ((updateBuilderPendingWithdrawals state hf (UInt64.ofNat a.processed)).builderPendingWithdrawals hf).data
    q.size = u64At f (lengthAt a) ∧
      ∀ i (h : i < q.size), q[i] = builderAt f (dst a + bytes a i) := by
  let q := (state.builderPendingWithdrawals hf).data
  change (q.extract (UInt64.ofNat a.processed).toNat q.size).size = _ ∧
    ∀ i (h : i < (q.extract (UInt64.ofNat a.processed).toNat q.size).size),
      (q.extract (UInt64.ofNat a.processed).toNat q.size)[i] = _
  have sz : q.size = a.count := size
  have cnt : (UInt64.ofNat a.processed).toNat = a.processed := Nat.mod_eq_of_lt (processedFit he)
  have wd : width a = 40 := by unfold width;rw [version];cases p <;> cases fk <;> decide
  constructor
  · rw [Array.size_extract,cnt,sz,Nat.min_self,res.2.1.2,remainingEq he];rfl
  intro i hi
  have lt : i < remaining a := by simpa [Array.size_extract,cnt,sz,remaining] using hi
  rw [Array.getElem_extract]
  rw [(show ∀ j (h : j < q.size), q[j] = builderAt m (dst a + bytes a j) from inp) ((UInt64.ofNat a.processed).toNat+i) (by rw [cnt,sz];unfold remaining at lt;omega)]
  rw [cnt]

  simp only [builderAt,numberEq he res i 24 lt (by omega),numberEq he res i 32 lt (by omega)]
  rw [sameRecipient he res i lt wd]

def spec : Spec Args where
  name := "withdrawal_queue"
  entry := Entry
  readable := fun _ => Readable
  writable := fun _ => Writable
  state := fun _ a => Within a.state a.stateBytes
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
  name := if kind then "lantern_update_builder_pending_withdrawals" else "lantern_update_pending_partial_withdrawals"
  entry := fun m a => Entry m a ∧ builder a.version = kind }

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


theorem widthBounds (a : Args) : 8 ≤ width a ∧ width a ≤ 40 ∧ width a % 8 = 0 := by
  unfold width stride
  split <;> decide

theorem sizes {m : Memory} {a : Args} (he : Entry m a) :
    dst a + bytes a a.count ≤ a.state + a.stateBytes ∧ a.state + a.stateBytes ≤ 2^64 ∧
    header a + 16 ≤ dst a ∧ dst a % 8 = 0 ∧ header a % 8 = 0 := by
  have := he.room
  have := he.stateFit
  have := he.start
  have := he.aligned
  have := he.stateAligned
  have : offset a.version % 8 = 0 := by cases a.version <;> decide
  unfold Fits header dst at *
  omega

theorem countFit {m : Memory} {a : Args} (he : Entry m a) : a.count < 2^64 :=
  he.length ▸ GetCurrentEpoch.u64At_lt m (lengthAt a)

theorem spanBound (a : Args) : span a ≤ bytes a a.count :=
  Nat.mul_le_mul_left _ (Nat.sub_le _ _)

theorem splitSize {a : Args} (move : a.processed < a.count) :
    skip a + span a = bytes a a.count := by
  unfold skip span bytes remaining
  rw [← Nat.mul_add, Nat.add_sub_of_le (Nat.le_of_lt move)]

theorem headerWithin {m : Memory} {a : Args} (he : Entry m a) :
    offset a.version + 16 ≤ a.stateBytes := Nat.le_trans he.start (Nat.le_trans (Nat.le_add_right ..) he.room)

theorem srcLayout {m : Memory} {a : Args} (he : Entry m a) (move : a.processed < a.count) :
    a.state ≤ src a ∧ src a + span a ≤ a.state + a.stateBytes ∧ src a % 8 = 0 := by
  have := sizes he
  have := splitSize move
  have h : skip a % 8 = 0 := by
    unfold skip bytes
    rw [Nat.mul_mod,(widthBounds a).2.2];simp
  have : a.state ≤ dst a := Nat.le_add_right ..
  unfold src
  omega

theorem within {m : Memory} {a : Args} (he : Entry m a) {p n : Nat} (l : a.state ≤ p)
    (u : p+n ≤ a.state+a.stateBytes) {j : Nat} (hj : j < n) : Within a.state a.stateBytes (addr (p+j)) := by
  have := sizes he
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem writableState {m : Memory} {a : Args} (he : Entry m a) {q : Address}
    (hw : Writable a q) : Within a.state a.stateBytes q := by
  have := sizes he
  have := spanBound a
  have : a.state ≤ header a := Nat.le_add_right ..
  unfold Writable lengthAt Within at hw
  unfold Within
  omega

theorem countRoom {m : Memory} {a : Args} (he : Entry m a) : Fits (lengthAt a) 8 := by
  have := sizes he
  unfold Fits lengthAt
  omega

theorem countPermit {a : Args} (q) (h : Within (lengthAt a) 8 q) : Writable a q := .inl h

theorem allow {a : Args} {i : Nat} (le : i+8 ≤ span a) (q) (h : Within (dst a+i) 8 q) :
    Writable a q := by right;unfold Within at *;omega

structure Copied (m : Memory) (a : Args) (f : Memory) (n : Nat) : Prop where
  frame : ∀ q, ¬Writable a q → f q = m q
  head : HoldsU64 f (lengthAt a) (remaining a)
  prefixBytes : ∀ j < n, f (addr (dst a+j)) = m (addr (src a+j))
  tailBytes : ∀ j, n ≤ j → j < bytes a a.count → f (addr (dst a+j)) = m (addr (dst a+j))

structure Write (m : Memory) (p v : Nat) (f : Memory) : Prop where
  holds : HoldsU64 f p v
  frame : ∀ q, ¬Within p 8 q → f q = m q

private theorem readLE_inj (m m' : Memory) (a b : Nat) :
    ∀ w, readLE m' a w = readLE m b w → ∀ i < w, m' (addr (a + i)) = m (addr (b + i))
  | 0, _, _, hi => by omega
  | w + 1, heq, i, hi => by
    have ih := readLE_inj m m' (a + 1) (b + 1) w
    have hb1 : (byteAt m' a).toNat < 256 := (byteAt m' a).toBitVec.isLt
    have hb2 : (byteAt m b).toNat < 256 := (byteAt m b).toBitVec.isLt
    simp only [readLE] at heq
    have hhead : (byteAt m' a).toNat = (byteAt m b).toNat := by omega
    have htail : readLE m' (a + 1) w = readLE m (b + 1) w := by omega
    cases i with
    | zero =>
      simp only [Nat.add_zero]
      exact congrArg UInt8.toBitVec (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hhead))
    | succ j =>
      have hj := ih htail j (by omega)
      rwa [show a + (j + 1) = (a + 1) + j by omega, show b + (j + 1) = (b + 1) + j by omega]



theorem start {m f : Memory} {a : Args} (he : Entry m a)
    (w : Write m (lengthAt a) (remaining a) f) : Copied m a f 0 := by
  refine ⟨fun q h => w.frame q (fun hx => h (.inl hx)),w.holds,fun j hj => by omega,?_⟩
  intro j _ hj
  apply w.frame
  have := sizes he
  unfold Within lengthAt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem equalWord {m f : Memory} {a : Args} {n : Nat} (move : a.processed < a.count)
    (h : Copied m a f n) (le : n+8 ≤ span a) : u64At f (src a+n) = u64At m (src a+n) := by
  apply GetMaxPayloadGasLimit.u64At_congr
  intro j hj
  have := splitSize move
  simpa only [src,Nat.add_assoc] using h.tailBytes (skip a+n+j) (by omega) (by omega)

theorem extend {m f g : Memory} {a : Args} (he : Entry m a) {n : Nat}
    (h : Copied m a f n) (le : n+8 ≤ span a)
    (w : Write f (dst a+n) (u64At m (src a+n)) g) : Copied m a g (n+8) := by
  have := sizes he
  have := spanBound a
  refine ⟨fun q hq => (w.frame _ (fun hw => hq (allow le _ hw))).trans (h.frame q hq),?_,?_,?_⟩
  · refine ⟨h.head.1,Eq.trans (GetMaxPayloadGasLimit.u64At_congr ?_) h.head.2⟩
    intro j hj
    apply w.frame
    unfold Within lengthAt
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  · intro i hi
    by_cases lt : i < n
    · refine (w.frame _ ?_).trans (h.prefixBytes i lt)
      unfold Within
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega
    · have eq := readLE_inj m g (dst a+n) (src a+n) 8 w.holds.2 (i-n) (by omega)
      rwa [show dst a+n+(i-n) = dst a+i by omega,show src a+n+(i-n) = src a+i by omega] at eq
  · intro j hj hj'
    refine (w.frame _ ?_).trans (h.tailBytes j (by omega) hj')
    unfold Within
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega

theorem after {m f : Memory} {a : Args} (he : Entry m a) (h : Copied m a f (span a)) :
    Post m a 0 f := by
  refine ⟨?_,h.frame⟩
  rw [result,remainingEq he,he.input]
  exact ⟨rfl,h.head,h.prefixBytes⟩

theorem clearAll {m f : Memory} {a : Args} (he : Entry m a) (stop : a.count ≤ a.processed)
    (w : Write m (lengthAt a) 0 f) : Post m a 0 f := by
  have h : remaining a = 0 := Nat.sub_eq_zero_of_le stop
  apply after he
  rw [show span a = 0 by simp [span,h,bytes]]
  exact start he (h.symm ▸ w)

theorem keepAll {m : Memory} {a : Args} (he : Entry m a) (zero : a.processed = 0) :
    Post m a 0 m := by
  refine ⟨?_,fun _ _ => rfl⟩
  rw [result,remainingEq he,he.input,remaining,zero]
  simp only [Nat.sub_zero,bytes,Nat.mul_zero,Nat.add_zero]
  exact ⟨rfl,⟨countFit he,he.length⟩,fun _ _ => trivial⟩

theorem preservedHeader {m f : Memory} {a : Args} {v : Nat} (he : Entry m a)
    (w : Write m (lengthAt a) v f) : u64At f (header a) = a.relative := by
  refine Eq.trans (readLE_congr m f (header a) (header a) 8 ?_) he.pointer
  intro i hi
  apply w.frame
  have := sizes he
  unfold Within lengthAt
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem subValue {a : Args} (move : a.processed < a.count) :
    addr a.count - addr a.processed = addr (remaining a) := by
  have eq : a.count = remaining a + a.processed := by unfold remaining;omega
  exact (congrArg (fun n => addr n - addr a.processed) eq).trans
    (by unfold addr;rw [BitVec.ofNat_add];exact BitVec.add_sub_cancel _ _)

end Lantern.Reference.WithdrawalQueue
