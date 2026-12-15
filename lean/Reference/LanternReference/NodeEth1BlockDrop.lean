import EthLib.Base.Bytes
import LanternReference.SeenSize
import LanternReference.GetBalanceAfterWithdrawals

namespace Lantern.Reference.NodeEth1BlockDrop

open Lantern.Models Lantern.Contract



structure Args where
  preset : Preset
  list : Nat
  amount : Nat
  size : Nat

def argsList (a : Args) := [a.list,a.amount]
def total (a : Args) := a.size-1
def count (a : Args) := total a*11
def extent (a : Args) := a.size*88
def dst (a : Args) := a.list
def src (a : Args) := a.list+88

structure Entry (m : Memory) (a : Args) : Prop where
  listFit : Fits a.list (extent a)
  listAligned : a.list % 8 = 0
  pointer : a.list < 2^64
  amountFit : Fits a.amount 8
  amountAligned : a.amount % 8 = 0
  separate : Apart a.list (extent a) a.amount 8
  sizeEq : u64At m a.amount = a.size

def Readable (a : Args) (p : Address) :=
  Within a.amount 8 p ∨ Within a.list (extent a) p

def Written (a : Args) (n : Nat) (p : Address) :=
  Within a.amount 8 p ∨ Within a.list (n*8) p

abbrev Writable (a : Args) := Written a (count a)

def payload (m : Memory) (a : Args) (size : Nat) : ByteArray :=
  ⟨Array.ofFn (n := size) fun i => UInt8.ofBitVec (m (addr (dst a+i.val)))⟩


/-- One Eth1Block occupies 88 bytes. Read all records except the oldest
from the original window, leaving the unused tail intact. -/
def retained (m : Memory) (a : Args) (f : Memory) (size start n : Nat) :=
  let b := payload m a (size*88)
  ∃ h : start+n*88 ≤ b.size, HoldsU64 f a.amount n ∧
    (∀ i : Fin (n*88), f (addr (dst a+i.val)) = ((EthLib.Base.readBytes b start (n*88) h)[i.val]'i.isLt).toBitVec) ∧
    ∀ p, ¬Written a (n*11) p → f p = m p

def ref (m : Memory) (a : Args) (f : Memory) :=
  let size := SeenSize.ethRead m a.amount 8
  retained m a f size (min (size*88) 88) (size-1)

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  status = Status.OK ∧ ref m a f

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ p, ¬Writable a p → f p = m p

def spec : Spec Args where
  name := "lantern_node_eth1_block_drop"
  entry := Entry
  readable := fun _ => Readable
  writable := fun _ => Writable
  state := fun _ a => Readable a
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




theorem bounds (he : Entry m a) :
    a.list+extent a ≤ 2^64 ∧ a.amount+8 ≤ 2^64 ∧ a.size < 2^64 ∧
    total a < 2^64 ∧ count a < 2^64 ∧ count a*8 ≤ extent a := by
  have := he.listFit
  have := he.amountFit
  unfold Fits extent at *
  unfold total count
  unfold total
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



structure Progress (m : Memory) (a : Args) (f : Memory) (n : Nat) : Prop where
  frame : ∀ p, ¬Written a n p → f p = m p
  length : HoldsU64 f a.amount (total a)
  bytes : ∀ j < n*8, f (addr (dst a+j)) = m (addr (src a+j))

theorem start (w : Write m a.amount (total a) f) : Progress m a f 0 :=
  ⟨fun p hp => w.frame p (fun h => hp (.inl h)),w.holds,fun _ hi => by omega⟩

theorem empty (he : Entry m a) (hz : a.size = 0) : Progress m a m (count a) := by
  refine ⟨fun _ _ => rfl,⟨by unfold total;omega,by rw [he.sizeEq,total,hz]⟩,?_⟩
  simp [count,total,hz]

theorem wordBounds (he : Entry m a) {i : Nat} (hi : i < count a) :
    dst a+i*8+8 ≤ 2^64 ∧ src a+i*8+8 ≤ 2^64 ∧ i*8+88+8 ≤ extent a := by
  have := bounds he
  unfold dst src
  unfold count total extent at *
  omega

theorem readWord (he : Entry m a) {i : Nat} (h : Progress m a f i) (hi : i < count a) :
    u64At f (src a+i*8) = u64At m (src a+i*8) := by
  have := wordBounds he hi
  have := he.separate
  apply readLE_congr
  intro j hj
  apply h.frame
  unfold Written Within addr
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  unfold Apart src at *
  omega

theorem allow {i : Nat} (hi : i < count a) (p : Address)
    (h : Within (dst a+i*8) 8 p) : Writable a p := by
  right
  unfold dst Within at *
  omega

theorem advance (he : Entry m a) {i : Nat} (h : Progress m a f i) (hi : i < count a)
    (w : Write f (dst a+i*8) (u64At f (src a+i*8)) g) : Progress m a g (i+1) := by
  have := bounds he
  have := wordBounds he hi
  refine ⟨?_,⟨h.length.1,?_⟩,?_⟩
  · intro p hp
    refine (w.frame p ?_).trans (h.frame p ?_) <;> unfold Written Within dst at * <;> omega
  · refine Eq.trans (readLE_congr f g a.amount a.amount 8 ?_) h.length.2
    intro j hj
    apply w.frame
    have := he.separate
    unfold Within addr
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    unfold Apart dst at *
    omega
  · intro j hj
    by_cases lt : j < i*8
    · refine (w.frame _ ?_).trans (h.bytes _ lt)
      unfold Within addr
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega
    · have eq := readLE_inj m g (dst a+i*8) (src a+i*8) 8
        (w.holds.2.trans (readWord he h hi)) (j-i*8) (by omega)
      rwa [show dst a+i*8+(j-i*8) = dst a+j by omega,show src a+i*8+(j-i*8) = src a+j by omega] at eq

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


theorem after (he : Entry m a) (h : Progress m a f (count a)) : Post m a 0 f := by
  refine ⟨⟨rfl,?_⟩,h.frame⟩
  simp only [ref,SeenSize.ethRead_eq,← show ∀ p, u64At m p = readLE m p 8 from fun _ => rfl,he.sizeEq]
  unfold retained
  have hw : min (a.size*88) 88 + (a.size-1)*88 ≤ (payload m a (a.size*88)).size := by rw [payloadSize];omega
  refine ⟨hw,h.length,?_,h.frame⟩
  intro i
  have hi := i.isLt
  rw [suffix m a _ _ _ hw i,show min (a.size*88) 88 = 88 by omega]
  exact h.bytes _ (by unfold count total;omega)

theorem cwWithin {base len off j : Nat} (hf : Fits base len) (le : off+8 ≤ len)
    (hj : j < 8) : Within base len (addr (base+off) + addr j) := by
  unfold Fits at hf
  unfold Within addr
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

def Access (a : Args) (write : Bool) (p : Address) : Prop :=
  ∀ j : Nat, j < 8 → if write then Writable a (p + addr j) else Readable a (p + addr j)



theorem accessRead (he : Entry m a) {i : Nat} (hi : i < count a) :
    Access a false (addr (src a+i*8)) := by
  intro j hj
  rw [show src a+i*8 = a.list+(i*8+88) by unfold src;omega]
  exact Or.inr (cwWithin he.listFit (wordBounds he hi).2.2 hj)

theorem accessWrite (he : Entry m a) {i : Nat} (hi : i < count a) :
    Access a true (addr (dst a+i*8)) := by
  intro j hj
  exact Or.inr (cwWithin (show Fits a.list (count a*8) by have := bounds he;unfold Fits;omega)
    (by omega : i*8+8 ≤ count a*8) hj)

end Lantern.Reference.NodeEth1BlockDrop
