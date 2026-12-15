import EthLib.Base.Bytes
import LanternReference.NodeOutCount
import LanternReference.SeenSize
import LanternReference.GetBalanceAfterWithdrawals

namespace Lantern.Reference.NodeEngineConsume

open Lantern.Models Lantern.Contract



structure Args where
  preset : Preset
  list : Nat
  amount : Nat
  size : Nat
  requested : Nat

def cut (a : Args) := a.requested

def argsList (a : Args) := [a.list,a.amount]
def count (a : Args) := a.size-cut a
def lenPtr (a : Args) := a.list+16
def dst (a : Args) := lenPtr a+8
def src (a : Args) := dst a+cut a

def consumed (m : Memory) (a : Args) := SeenSize.ethRead m a.amount 8

structure Entry (m : Memory) (a : Args) : Prop where
  listFit : Fits a.list (24+a.size)
  listAligned : a.list % 8 = 0
  amountFit : Fits a.amount 8
  amountAligned : a.amount % 8 = 0
  separate : Apart a.list (24+a.size) a.amount 8
  amountEq : u64At m a.amount = a.requested
  sizeEq : u64At m (lenPtr a) = a.size
  fits : a.requested ≤ a.size

def Readable (a : Args) (p : Address) :=
  Within a.amount 8 p ∨ Within a.list (24+a.size) p

def Written (a : Args) (n : Nat) (p : Address) :=
  Within (lenPtr a) 8 p ∨ Within (dst a) n p

abbrev Writable (a : Args) := Written a (count a)

/-- Exact initial queue contents, excluding the ByteList header. -/
def payload (m : Memory) (a : Args) (size : Nat) : ByteArray :=
  ⟨Array.ofFn (n := size) fun i => UInt8.ofBitVec (m (addr (dst a+i.val)))⟩

/-- Read the retained suffix from the initial state with ETHLIB, even
when the source and destination byte ranges overlap. -/
def retained (m : Memory) (a : Args) (f : Memory) (size start n : Nat) :=
  let b := payload m a size
  ∃ h : start+n ≤ b.size, HoldsU64 f (lenPtr a) n ∧
    (∀ i : Fin n, f (addr (dst a+i.val)) = ((EthLib.Base.readBytes b start n h)[i.val]'i.isLt).toBitVec) ∧
    ∀ p, ¬Written a n p → f p = m p

def ref (m : Memory) (a : Args) (f : Memory) :=
  let size := SeenSize.ethRead m (lenPtr a) 8
  let start := consumed m a
  retained m a f size start (size-start)

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  status = Status.OK ∧ ref m a f

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ p, ¬Writable a p → f p = m p

def spec : Spec Args where
  name := "lantern_node_engine_consume"
  entry := Entry
  readable := fun _ => Readable
  writable := fun _ => Writable
  state := fun _ a => Within a.list (24+a.size)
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




variable {a : Args} {m f g : Memory}



theorem stop (he : Entry m a) : cut a ≤ a.size := he.fits

theorem consumed_eq (he : Entry m a) : consumed m a = cut a := by
  unfold consumed
  rw [SeenSize.ethRead_eq]; exact he.amountEq

theorem bounds (he : Entry m a) :
    a.list+(24+a.size) ≤ 2^64 ∧ a.amount+8 ≤ 2^64 ∧ src a+count a ≤ 2^64 ∧
    dst a+count a ≤ 2^64 ∧ count a < 2^64 ∧ a.requested < 2^64 ∧
    lenPtr a+8 ≤ 2^64 ∧ cut a ≤ a.size ∧ a.size < 2^64 := by
  have := he.listFit
  have := he.amountFit
  have := stop he
  have := he.amountEq ▸ SeenSize.u64At_lt m a.amount
  unfold Fits at *
  unfold src dst lenPtr count
  omega

structure Write (m : Memory) (p v : Nat) (f : Memory) : Prop where
  holds : HoldsU64 f p v
  frame : ∀ q, ¬Within p 8 q → f q = m q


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


structure Progress (m : Memory) (a : Args) (f : Memory) (n : Nat) : Prop where
  frame : ∀ p, ¬Written a n p → f p = m p
  length : HoldsU64 f (lenPtr a) (count a)
  bytes : ∀ j < n, f (addr (dst a+j)) = m (addr (src a+j))

theorem start (w : Write m (lenPtr a) (count a) f) : Progress m a f 0 :=
  ⟨fun p hp => w.frame p (fun h => hp (.inl h)),w.holds,fun _ hi => by omega⟩

theorem inRange {i b n : Nat} (hf : b+n ≤ 2^64) (hi : i < n) :
    Within b n (addr (b+i)) := by
  unfold Within addr
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega


theorem sourceReadable (he : Entry m a) {n : Nat} (hi : n < count a) :
    Readable a (addr (src a+n)) := by
  have := bounds he
  right
  unfold Within addr
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  unfold src dst lenPtr count at *
  omega

theorem readByte (he : Entry m a) {n : Nat} (h : Progress m a f n) (hi : n < count a) :
    f (addr (src a+n)) = m (addr (src a+n)) := by
  have hb := bounds he
  apply h.frame
  unfold Written Within addr
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  unfold src dst
  omega

theorem advance (he : Entry m a) {n : Nat} (h : Progress m a f n) (hi : n < count a)
    (byte : g (addr (dst a+n)) = f (addr (src a+n)))
    (keep : ∀ p, p ≠ addr (dst a+n) → g p = f p) : Progress m a g (n+1) := by
  have hb := bounds he
  have hm := inRange (show dst a+count a ≤ 2^64 by omega) hi
  refine ⟨?_,
    ⟨h.length.1,?_⟩,?_⟩
  · intro p hp
    rw [keep p (by
      intro eq
      subst p
      apply hp
      right
      unfold Within addr
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega)]
    apply h.frame
    unfold Written Within at *
    omega
  · have eq : SameBytes f g (lenPtr a) 8 := by
      intro i hlt
      apply keep
      have hi' := inRange (show (lenPtr a)+8 ≤ 2^64 by omega) hlt
      intro same
      rw [same] at hi'
      unfold Within dst at *
      omega
    exact (readLE_congr f g (lenPtr a) (lenPtr a) 8 eq).trans h.length.2
  · intro j hj
    by_cases eq : j = n
    · subst j;exact byte.trans (readByte he h hi)
    · rw [keep _ (by
        intro same
        have := congrArg BitVec.toNat same
        unfold addr at this
        rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at this
        omega)]
      exact h.bytes j (by omega)


private theorem payloadSize (m : Memory) (a : Args) (n : Nat) :
    (payload m a n).size = n := by
  change (Array.ofFn (n := n) fun i => UInt8.ofBitVec (m (addr (dst a+i.val)))).size = n
  rw [Array.size_ofFn]

private theorem suffix (m : Memory) (a : Args) (n p k : Nat)
    (h : p+k ≤ (payload m a n).size) (i : Fin k) :
    ((EthLib.Base.readBytes (payload m a n) p k h)[i.val]'i.isLt).toBitVec =
      m (addr (dst a+p+i.val)) := by
  have hi : p+i.val < n := by rw [payloadSize] at h; omega
  rw [EthLib.Base.readBytes, Vector.getElem_ofFn]
  change ((Array.ofFn (n := n) fun j => UInt8.ofBitVec (m (addr (dst a+j.val))))[p+i.val]'(by rw [Array.size_ofFn];exact hi)).toBitVec = _
  rw [Array.getElem_ofFn, Nat.add_assoc]

set_option maxHeartbeats 1000000 in
theorem after (he : Entry m a) (h : Progress m a f (count a)) : Post m a 0 f := by
  refine ⟨⟨rfl,?_⟩,h.frame⟩
  simp only [ref,consumed_eq he,SeenSize.ethRead_eq,← show ∀ p, u64At m p = readLE m p 8 from fun _ => rfl,he.sizeEq]
  have hb := stop he
  unfold retained
  have hw : cut a + count a ≤ (payload m a a.size).size := by rw [payloadSize];unfold count;omega
  refine ⟨hw,h.length,?_,h.frame⟩
  intro i
  exact (h.bytes _ i.isLt).trans (suffix m a a.size (cut a) (count a) hw i).symm

theorem cwWithin {base len off j : Nat} (hf : Fits base len) (le : off+8 ≤ len)
    (hj : j < 8) : Within base len (addr (base+off) + addr j) := by
  unfold Fits at hf
  unfold Within addr
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

def Access (a : Args) (write : Bool) (p : Address) : Prop :=
  ∀ j : Nat, j < 8 → if write then Writable a (p + addr j) else Readable a (p + addr j)


end Lantern.Reference.NodeEngineConsume
