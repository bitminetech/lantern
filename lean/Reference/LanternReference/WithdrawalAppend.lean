import LanternReference.GetBalanceAfterWithdrawals
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.HasEth1WithdrawalCredential
import LanternReference.SeenRootRoom
import EthLib.Consensus.Transition.Withdrawals

namespace Lantern.Reference.WithdrawalAppend

open Lantern.Models Lantern.Contract
open EthLib.Consensus (Withdrawal appendWithdrawal credentialAddress)
open EthLib.Consensus (ExecutionAddress)

inductive Source
  | validator
  | address
  deriving DecidableEq, Repr

def Source.skip : Source → Nat
  | .validator => 60
  | .address => 0

def Source.width : Source → Nat
  | .validator => 128
  | .address => 20

def Source.symbol : Source → String
  | .validator => "lantern_append_withdrawal"
  | .address => "lantern_append_address_withdrawal"

/-- The last three fields describe the independent extent and public values
in the list header and index buffer. Only the first five addresses are passed. -/
structure Args where
  preset : Preset
  list : Nat
  index : Nat
  validatorIndex : Nat
  source : Nat
  amount : Nat
  extent : Nat
  count : Nat
  number : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.list,a.index,a.validatorIndex,a.source,a.amount]
abbrev countPtr (a : Args) := a.list+16
abbrev base (a : Args) := a.list+a.count*48
abbrev dst (a : Args) := base a+24
abbrev src (k : Source) (a : Args) := a.source+k.skip

def maxCount (p : Preset) :=
  (GetBalanceAfterWithdrawals.toEthLibPreset p).MAX_WITHDRAWALS_PER_PAYLOAD.toNat

structure Entry (k : Source) (m : Memory) (a : Args) : Prop where
  listFit : Fits a.list a.extent
  listAligned : a.list % 8 = 0
  countEq : u64At m (countPtr a) = a.count
  bound : a.count < maxCount a.preset
  room : 24+(a.count+1)*48 ≤ a.extent
  indexFit : Fits a.index 8
  indexAligned : a.index % 8 = 0
  indexApart : Apart a.list a.extent a.index 8
  indexEq : u64At m a.index = a.number
  validatorFit : Fits a.validatorIndex 8
  validatorAligned : a.validatorIndex % 8 = 0
  validatorApart : Apart a.list a.extent a.validatorIndex 8
  sourceFit : Fits a.source k.width
  sourceAligned : a.source % 8 = 0
  sourceApart : Apart a.list a.extent a.source k.width
  amountFit : Fits a.amount 8
  amountAligned : a.amount % 8 = 0
  amountApart : Apart a.list a.extent a.amount 8

def Readable (k : Source) (a : Args) (q : Address) :=
  Within (countPtr a) 8 q ∨ Within a.index 8 q ∨ Within a.validatorIndex 8 q ∨
  Within (src k a) 20 q ∨ Within a.amount 8 q

def Writable (a : Args) (q : Address) :=
  Within (countPtr a) 8 q ∨ Within (dst a) 48 q

def addressAt (m : Memory) (p : Nat) : ExecutionAddress :=
  Vector.ofFn fun i => byteAt m (p+i.val)

def recipient (k : Source) (m : Memory) (a : Args) : ExecutionAddress :=
  match k with
  | .validator => credentialAddress (HasEth1WithdrawalCredential.validatorAt m a.source).withdrawalCredentials
  | .address => addressAt m a.source

def withdrawalAt (m : Memory) (p : Nat) : Withdrawal :=
  ⟨UInt64.ofNat (u64At m p),UInt64.ofNat (u64At m (p+8)),addressAt m (p+16),
    UInt64.ofNat (u64At m (p+40))⟩

def prior (m : Memory) (a : Args) : Array Withdrawal :=
  Array.ofFn fun i : Fin a.count => withdrawalAt m (a.list+24+i.val*48)

def newRow (k : Source) (m : Memory) (a : Args) : Withdrawal :=
  ⟨UInt64.ofNat (u64At m a.index),UInt64.ofNat (u64At m a.validatorIndex),recipient k m a,
    UInt64.ofNat (u64At m a.amount)⟩

def ref (k : Source) (m : Memory) (a : Args) :=
  let w := newRow k m a
  appendWithdrawal (prior m a) w.index w.validatorIndex w.address w.amount

/-- The three address words include the four required zero padding bytes. -/
def padded (v : ExecutionAddress) : Memory := fun p =>
  if h : p.toNat < 20 then v[p.toNat].toBitVec else 0

def word (w : Withdrawal) : Nat → Nat
  | 0 => w.index.toNat
  | 1 => w.validatorIndex.toNat
  | 2 => u64At (padded w.address) 0
  | 3 => u64At (padded w.address) 8
  | 4 => u64At (padded w.address) 16
  | _ => w.amount.toNat

def post (m : Memory) (a : Args) (status : Nat) (m' : Memory)
    (out : Except EthLib.Consensus.AccessorError (Array Withdrawal × UInt64)) : Prop :=
  match out with
  | .error _ => status = Status.INVALID_OVERFLOW ∧ m' = m
  | .ok (ws,next) =>
    status = Status.OK ∧ next.toNat = a.number+1 ∧ HoldsU64 m' (countPtr a) ws.size ∧
    ∃ w, ws = (prior m a).push w ∧ ∀ i, i < 6 → HoldsU64 m' (dst a+i*8) (word w i)

structure Result (k : Source) (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop where
  matchesRef : post m a status m' (ref k m a)

def spec (k : Source) : Spec Args where
  name := k.symbol
  entry := Entry k
  readable := fun _ a x => Readable k a x
  writable := fun _ a x => Writable a x
  state := fun _ a x => Within a.list a.extent x
  resourceFootprint := fun _ _ _ => False
  result := Result k
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

variable {k : Source} {a : Args} {m m' m'' : Memory}

theorem Entry.numberLt (he : Entry k m a) : a.number < 2^64 :=
  he.indexEq ▸ SeenSize.u64At_lt m a.index

theorem Entry.countLt (he : Entry k m a) : a.count+1 < 2^64 := by
  have hb := he.bound
  have : maxCount a.preset < 2^64 := by cases a.preset <;> decide
  omega

theorem Entry.outFit (he : Entry k m a) : Fits (dst a) 48 := by
  have := he.room
  have := he.listFit
  unfold Fits dst base at *
  omega

theorem Entry.countFit (he : Entry k m a) : Fits (countPtr a) 8 := by
  have := he.room
  have := he.listFit
  unfold Fits countPtr at *
  omega

theorem Entry.srcFit (he : Entry k m a) : Fits (src k a) 20 := by
  have h := he.sourceFit
  have : k.skip + 20 ≤ k.width := by cases k <;> decide
  unfold Fits src at *
  omega

theorem Entry.wordFit (he : Entry k m a) {i : Nat} (hi : i < 6) : Fits (dst a+i*8) 8 := by
  have := he.outFit
  unfold Fits at *
  omega

theorem base_eq (a : Args) :
    addr a.list + ((addr a.count + addr a.count + addr a.count) <<< 4) = addr (base a) := by
  have h (v : BitVec 64) : (v+v+v) <<< 4 = v * 48 := by bv_omega
  rw [h]
  change addr a.list + addr a.count * addr 48 = _
  rw [← BitVec.ofNat_mul,← BitVec.ofNat_add]

theorem u64exact (m : Memory) (p : Nat) :
    (UInt64.ofNat (u64At m p)).toNat = u64At m p := Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)

theorem indexEq (he : Entry k m a) : (newRow k m a).index.toNat = a.number :=
  (u64exact m a.index).trans he.indexEq

theorem success (he : Entry k m a) (ok : a.number+1 < 2^64) :
    ref k m a = .ok ((prior m a).push (newRow k m a),(newRow k m a).index+1) := by
  unfold ref appendWithdrawal
  simp only [EthLib.Base.Uint64.addChecked,indexEq he,show (1 : UInt64).toNat = 1 from rfl,ok,ite_true]
  rfl

theorem overflow (he : Entry k m a) (bad : ¬a.number+1 < 2^64) :
    Result k m a Status.INVALID_OVERFLOW m := by
  constructor
  unfold post ref appendWithdrawal
  simp only [EthLib.Base.Uint64.addChecked,indexEq he,show (1 : UInt64).toNat = 1 from rfl,bad,ite_false]
  exact ⟨trivial,trivial⟩

theorem post_capacity {status : Nat} {out : Except EthLib.Consensus.AccessorError (Array Withdrawal × UInt64)}
    (h : post m a status m' out) : status ≠ Status.BUFFER_TOO_SMALL := by
  cases out with
  | error _ => rw [h.1];decide
  | ok pair => cases pair;rw [h.1];decide

theorem capacity (k : Source) : (spec k).CapacityRulesOutTooSmall := by
  intro m a status m' _ _ h
  exact post_capacity (out := ref k m a) (m := m) (a := a) (m' := m') h.matchesRef

abbrev ControlTrace (k : Source) (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry k m₁ a → Entry k m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, (spec k).readable m₁ a p → ¬(spec k).secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

theorem recipient_eq (k : Source) (m : Memory) (a : Args) :
    recipient k m a = addressAt m (src k a) := by
  cases k
  · apply Vector.ext
    intro i hi
    simp only [recipient,credentialAddress,HasEth1WithdrawalCredential.validatorAt,addressAt,
      Vector.getElem_ofFn,src,Source.skip]
    congr 1
    omega
  · rfl

theorem pad_eq {i : Nat} (hi : i < 20) :
    padded (recipient k m a) (addr i) = m (addr (src k a+i)) := by
  unfold padded
  rw [recipient_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),dite_eq_left hi]
  simp only [addressAt, Vector.getElem_ofFn]
  rfl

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

theorem pad_read {i : Nat} (hi : i+8 ≤ 20) :
    u64At (padded (recipient k m a)) i = u64At m (src k a+i) := by
  apply readCongr
  intro j hj
  rw [pad_eq (by omega : i+j < 20),Nat.add_assoc (src k a) i j]

theorem pad_last :
    u64At (padded (recipient k m a)) 16 = u32At m (src k a+16) := by
  have high (i : Nat) (lo : 20 ≤ i) (up : i < 24) :
      padded (recipient k m a) (addr i) = 0 := by
    unfold padded
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),dite_eq_right (by omega)]
  have lo (i : Nat) (hi : i < 20) : byteAt (padded (recipient k m a)) i = byteAt m (src k a+i) := by
    unfold byteAt; rw [pad_eq hi]
  have zero (i : Nat) (hl : 20 ≤ i) (hu : i < 24) : (byteAt (padded (recipient k m a)) i).toNat = 0 := by
    unfold byteAt;rw [high i hl hu];rfl
  simp only [u64At,u32At,readLE,Nat.mul_zero,Nat.add_zero]
  rw [lo _ (by decide),lo _ (by decide),lo _ (by decide),lo _ (by decide),
    zero _ (by decide) (by decide),zero _ (by decide) (by decide),
    zero _ (by decide) (by decide),zero _ (by decide) (by decide)]
  simp only [Nat.mul_zero,Nat.add_zero,Nat.add_assoc]

def value (k : Source) (m : Memory) (a : Args) : Nat → Nat
  | 0 => a.number
  | 1 => u64At m a.validatorIndex
  | 2 => u64At m (src k a)
  | 3 => u64At m (src k a+8)
  | 4 => u32At m (src k a+16)
  | _ => u64At m a.amount

theorem word_eq (he : Entry k m a) (i : Nat) : word (newRow k m a) i = value k m a i := by
  match i with
  | 0 => exact indexEq he
  | 1 => exact u64exact m _
  | 2 => exact pad_read (i := 0) (by decide)
  | 3 => exact pad_read (i := 8) (by decide)
  | 4 => exact pad_last
  | _+5 => exact u64exact m _

theorem value_lt (he : Entry k m a) (i : Nat) : value k m a i < 2^64 := by
  rw [← word_eq he]
  match i with
  | 0 => exact (newRow k m a).index.toNat_lt
  | 1 => exact (newRow k m a).validatorIndex.toNat_lt
  | 2 => exact SeenSize.u64At_lt _ _
  | 3 => exact SeenSize.u64At_lt _ _
  | 4 => exact SeenSize.u64At_lt _ _
  | _+5 => exact (newRow k m a).amount.toNat_lt

theorem offsetWrite {q : Address} {i : Nat} (hi : i < 6) (hq : Within (dst a+i*8) 8 q) :
    Writable a q := by
  right
  unfold Within at *
  omega

structure Filled (k : Source) (m : Memory) (a : Args) (n : Nat) (mem : Memory) : Prop where
  frame : ∀ p, ¬Writable a p → mem p = m p
  words : ∀ j, j < n → HoldsU64 mem (dst a+j*8) (value k m a j)

theorem initial (k : Source) (a : Args) (eq : ∀ p, m' p = m p) : Filled k m a 0 m' :=
  ⟨fun p _ => eq p,fun _ h => (Nat.not_lt_zero _ h).elim⟩

theorem Entry.writtenInside (he : Entry k m a) {q : Address} (hq : Writable a q) :
    Within a.list a.extent q := by
  have := he.room
  unfold Writable countPtr dst base Within at *
  omega

theorem Filled.read {n : Nat} (h : Filled k m a n m') (he : Entry k m a)
    {p len : Nat} (fit : Fits p len) (apart : Apart a.list a.extent p len) :
    readLE m' p len = readLE m p len := by
  apply readCongr
  intro j hj
  apply h.frame
  intro hw
  have inside := he.writtenInside hw
  unfold Fits Apart Within at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : p+j < 2^64)] at inside
  omega

theorem Filled.readSrc {n : Nat} (h : Filled k m a n m') (he : Entry k m a)
    {i len : Nat} (lim : i+len ≤ 20) :
    readLE m' (src k a+i) len = readLE m (src k a+i) len := by
  have := he.srcFit
  have := he.sourceApart
  have : k.skip+20 ≤ k.width := by cases k <;> decide
  apply h.read he <;> unfold Fits Apart src at * <;> omega

theorem Filled.next {n : Nat} (hc : Filled k m a n m') (he : Entry k m a) (hn : n < 6)
    (store : HoldsU64 m'' (dst a+n*8) (value k m a n))
    (outside : ∀ q, ¬Within (dst a+n*8) 8 q → m'' q = m' q) :
    Filled k m a (n+1) m'' := by
  constructor
  · intro q h
    exact (outside q (fun hw => h (offsetWrite hn hw))).trans (hc.frame q h)
  intro j hj
  by_cases e : j = n
  · subst j;exact store
  have h := hc.words j (by omega)
  refine ⟨h.1,Eq.trans (GetMaxPayloadGasLimit.u64At_congr ?_) h.2⟩
  intro i hi
  apply outside
  have := he.outFit
  unfold Within Fits at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Filled.finish (hc : Filled k m a 6 m') (he : Entry k m a) (ok : a.number+1 < 2^64)
    (store : HoldsU64 m'' (countPtr a) (a.count+1))
    (outside : ∀ q, ¬Within (countPtr a) 8 q → m'' q = m' q) :
    Result k m a Status.OK m'' ∧ (∀ q, ¬Writable a q → m'' q = m q) := by
  refine ⟨?_,fun q h => (outside q (fun hw => h (Or.inl hw))).trans (hc.frame q h)⟩
  constructor
  unfold post
  rw [success he ok]
  refine ⟨rfl,?_,?_,newRow k m a,rfl,?_⟩
  · rw [UInt64.toNat_add,indexEq he]
    exact Nat.mod_eq_of_lt ok
  · simpa only [prior,Array.size_push,Array.size_ofFn] using store
  intro j hj
  rw [word_eq he]
  have h := hc.words j hj
  refine ⟨h.1,Eq.trans (GetMaxPayloadGasLimit.u64At_congr ?_) h.2⟩
  intro i hi
  apply outside
  have := he.outFit
  unfold Within Fits countPtr dst base at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Result.rollback {status : Nat} (h : Result k m a status m') (bad : status ≠ Status.OK) :
    m' = m := by
  have postOk := h.matchesRef
  generalize ref k m a = out at postOk
  cases out with
  | error _ => exact postOk.2
  | ok pair => cases pair;exact (bad postOk.1).elim

end Lantern.Reference.WithdrawalAppend
