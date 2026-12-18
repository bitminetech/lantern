import LanternReference.UpgradeHeader
import LanternReference.UpgradeBidRoot
import LanternReference.StateCopySize

namespace Lantern.Reference.UpgradeBid

open Lantern.Models Lantern.Contract
open UpgradeHeader (readWord)
open EthLib.Consensus (BeaconState ExecutionPayloadBid upgradeBid ExecutionRequests)
open EthLib.Serialization.Ssz (SszType)
open GenesisSize (ethPreset)

set_option maxHeartbeats 1000000
set_option maxRecDepth 64000

structure Args where
  preset : Preset
  pre : Nat
  scratch : Nat
  bid : Nat
  extent : Nat
  work : Nat
  offset : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.pre,a.scratch,a.bid]
abbrev dst (a : Args) := a.bid
def descriptor : Preset → Nat
  | .mainnet => 2736728
  | .minimal => 10328

def room (p : Preset) := 248 + 48 * (ethPreset p).MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat
def header (a : Args) := a.pre + a.offset
def Readable (a : Args) (q : Address) := Within a.pre a.extent q ∨ Within a.scratch 8 q
def Writable (a : Args) (q : Address) := Within a.bid 248 q

/-- The external owner supplies the outer extents of all three regions.
The output is the fixed, empty bid at the start of the reserved bid part.
No byte of that part is used as an input. -/
structure Entry (m : Memory) (a : Args) : Prop where
  preFits : Fits a.pre a.extent
  preAligned : a.pre % 8 = 0
  workFits : Fits a.scratch a.work
  workAligned : a.scratch % 8 = 0
  reserve : Fits a.bid (room a.preset)
  dstAligned : a.bid % 8 = 0
  apartPre : Apart a.bid (room a.preset) a.pre a.extent
  apartWork : Apart a.bid (room a.preset) a.scratch a.work
  apartInputs : Apart a.scratch a.work a.pre a.extent
  preSize : u64At m a.pre = a.extent
  workSize : u64At m a.scratch = a.work
  workMin : 8 ≤ a.work
  payload : u64At m (a.pre + descriptor a.preset) = a.offset
  aligned : a.offset % 8 = 0
  prefixFits : StateCopySize.fixed a.preset .fulu ≤ a.offset
  headerFits : a.offset + 608 ≤ a.extent

theorem Entry.outFits {a : Args} {m : Memory} (e : Entry m a) : Fits a.bid 248 := by
  have h := e.reserve
  unfold Fits room at *
  omega

theorem hash (p : Preset) :
    SszType.hashTreeRoot (ExecutionRequests.empty (ethPreset p) .glamsterdam) = .ok emptyRoot := by
  cases p
  · exact empty_mainnet
  · exact empty_minimal

abbrev Pre (a : Args) := BeaconState (ethPreset a.preset) .fusaka
abbrev Bid (a : Args) := ExecutionPayloadBid (ethPreset a.preset) .glamsterdam

def source {a : Args} (s : Pre a) := s.latestExecutionPayloadHeader (by decide)

/-- Relate exactly the projections read from a Fulu state, without
constraining its remaining data, alignment padding or free space. -/
structure Represents (m : Memory) (a : Args) (s : Pre a) : Prop where
  parent : ∀ i, i < 4 → u64At m (header a + 8 + i*8) = readWord (source (a:=a) s).parentHash.toArray i
  root : ∀ i, i < 4 → u64At m (a.pre + 88 + i*8) = readWord s.latestBlockHeader.parentRoot.toArray i
  block : ∀ i, i < 4 → u64At m (header a + 496 + i*8) = readWord (source (a:=a) s).blockHash.toArray i
  mix : ∀ i, i < 4 → u64At m (header a + 380 + i*8) = readWord (source (a:=a) s).prevRandao.toArray i
  limit : u64At m (header a + 424) = (source (a:=a) s).gasLimit.toNat
  slot : u64At m (a.pre + 72) = s.latestBlockHeader.slot.toNat

def field (m : Memory) (a : Args) (j : Nat) : Nat :=
  if j = 0 then 248
  else if j < 5 then u64At m (header a + 8 + (j-1)*8)
  else if j < 9 then u64At m (a.pre + 88 + (j-5)*8)
  else if j < 13 then u64At m (header a + 496 + (j-9)*8)
  else if j < 17 then u64At m (header a + 380 + (j-13)*8)
  else if j < 20 then 0
  else if j = 20 then u64At m (header a + 424)
  else if j = 21 then 2^64-1
  else if j = 22 then u64At m (a.pre + 72)
  else if j < 25 then 0
  else if j = 25 then 248
  else if j = 26 then 0
  else readWord emptyRoot.toArray (j-27)

def encode {p : EthLib.Consensus.Preset} (b : ExecutionPayloadBid p .glamsterdam) (j : Nat) :=
  if j = 0 then 248 + 48 * b.blobKzgCommitments.data.size
  else if j < 5 then readWord b.parentBlockHash.toArray (j-1)
  else if j < 9 then readWord b.parentBlockRoot.toArray (j-5)
  else if j < 13 then readWord b.blockHash.toArray (j-9)
  else if j < 17 then readWord b.prevRandao.toArray (j-13)
  else if j < 20 then readWord b.feeRecipient.toArray (j-17)
  else if j = 20 then b.gasLimit.toNat
  else if j = 21 then b.builderIndex.toNat
  else if j = 22 then b.slot.toNat
  else if j = 23 then b.value.toNat
  else if j = 24 then b.executionPayment.toNat
  else if j = 25 then 248
  else if j = 26 then b.blobKzgCommitments.data.size
  else readWord b.executionRequestsRoot.toArray (j-27)

private theorem zeroFee (i : Nat) (h : i < 3) :
    0 = readWord (Vector.replicate 20 (0 : UInt8)).toArray i := by
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl|rfl|rfl <;> decide +kernel

attribute [local irreducible] readWord u64At

theorem upgrade {m : Memory} {a : Args} (s : Pre a)
    (rep : Represents m a s) (j : Nat) (hj : j < 31) :
    field m a j = encode (upgradeBid s emptyRoot) j := by
  unfold field encode
  by_cases h0 : j = 0
  · rw [ite_eq_left h0,ite_eq_left h0]
    rfl
  rw [ite_eq_right h0,ite_eq_right h0]
  by_cases h1 : j < 5
  · rw [ite_eq_left h1,ite_eq_left h1]
    exact rep.parent _ (by omega)
  rw [ite_eq_right h1,ite_eq_right h1]
  by_cases h2 : j < 9
  · rw [ite_eq_left h2,ite_eq_left h2]
    exact rep.root _ (by omega)
  rw [ite_eq_right h2,ite_eq_right h2]
  by_cases h3 : j < 13
  · rw [ite_eq_left h3,ite_eq_left h3]
    exact rep.block _ (by omega)
  rw [ite_eq_right h3,ite_eq_right h3]
  by_cases h4 : j < 17
  · rw [ite_eq_left h4,ite_eq_left h4]
    exact rep.mix _ (by omega)
  rw [ite_eq_right h4,ite_eq_right h4]
  by_cases h5 : j < 20
  · rw [ite_eq_left h5,ite_eq_left h5]
    exact zeroFee _ (by omega)
  rw [ite_eq_right h5,ite_eq_right h5]
  by_cases h6 : j = 20
  · rw [ite_eq_left h6,ite_eq_left h6]
    exact rep.limit
  rw [ite_eq_right h6,ite_eq_right h6]
  by_cases h7 : j = 21
  · rw [ite_eq_left h7,ite_eq_left h7]
    rfl
  rw [ite_eq_right h7,ite_eq_right h7]
  by_cases h8 : j = 22
  · rw [ite_eq_left h8,ite_eq_left h8]
    exact rep.slot
  rw [ite_eq_right h8,ite_eq_right h8]
  by_cases lo : j < 25
  · rw [ite_eq_left lo]
    by_cases e : j = 23
    · rw [ite_eq_left e];rfl
    rw [ite_eq_right e,ite_eq_left (show j = 24 by omega)];rfl
  rw [ite_eq_right lo,ite_eq_right (show j ≠ 23 by omega),ite_eq_right (show j ≠ 24 by omega)]
  by_cases w : j = 25
  · rw [ite_eq_left w,ite_eq_left w]
  rw [ite_eq_right w,ite_eq_right w]
  by_cases y : j = 26
  · rw [ite_eq_left y,ite_eq_left y];rfl
  rw [ite_eq_right y,ite_eq_right y];rfl

def result (m : Memory) (a : Args) (status : Nat) (b : Memory) : Prop :=
  status = Status.OK ∧
  (∀ j, j < 31 → HoldsU64 b (dst a+j*8) (field m a j)) ∧
  ∀ s : Pre a, Represents m a s →
    ∃ root, SszType.hashTreeRoot (ExecutionRequests.empty (ethPreset a.preset) .glamsterdam) = .ok root ∧
      ∀ j, j < 31 → HoldsU64 b (dst a+j*8) (encode (upgradeBid s root) j)

def spec : Spec Args where
  name := "lantern_upgrade_bid"
  entry := Entry
  readable := fun _ a => Readable a
  writable := fun _ a x => Writable a x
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


variable {a : Args} {m m' m'' : Memory}

theorem Entry.wordFits (h : Entry m a) {d : Nat} (hd : d+8 ≤ 248) : Fits (dst a+d) 8 := by
  unfold dst
  have := h.outFits
  unfold Fits at *
  omega

theorem offsetWrite {q : Address} {d : Nat} (hd : d+8 ≤ 248) (hq : Within (dst a+d) 8 q) :
    Writable a q := by
  unfold Writable Within dst at *
  omega

structure Copied (m : Memory) (a : Args) (n : Nat) (mem : Memory) : Prop where
  frame : ∀ p, ¬Writable a p → mem p = m p
  words : ∀ j, j < n → HoldsU64 mem (dst a+j*8) (field m a j)

theorem initial (a : Args) (eq : ∀ p, m' p = m p) : Copied m a 0 m' :=
  ⟨fun p _ => eq p,by intro j hj;omega⟩

theorem Copied.next {n : Nat} (hc : Copied m a n m') (he : Entry m a) (hn : n < 31)
    (store : HoldsU64 m'' (dst a+n*8) (field m a n))
    (outside : ∀ q, ¬Within (dst a+n*8) 8 q → m'' q = m' q) :
    Copied m a (n+1) m'' := by
  constructor
  · intro q h
    exact (outside q (fun hw => h (offsetWrite (by omega) hw))).trans (hc.frame q h)
  intro j hj
  by_cases e : j = n
  · subst j; exact store
  have h := hc.words j (by omega)
  refine ⟨h.1,Eq.trans (GetMaxPayloadGasLimit.u64At_congr ?_) h.2⟩
  intro i hi
  apply outside
  have := he.outFits
  unfold Within Fits dst at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Copied.finish (hc : Copied m a 31 m') :
    result m a Status.OK m' ∧ (∀ q, ¬Writable a q → m' q = m q) := by
  refine ⟨⟨rfl,hc.words,?_⟩,hc.frame⟩
  intro h rep
  refine ⟨emptyRoot,hash a.preset,?_⟩
  intro j hj
  rw [← upgrade h rep j hj]
  exact hc.words _ hj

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

end Lantern.Reference.UpgradeBid
