import LanternReference.GetMaxPayloadGasLimit
import LanternReference.SeenRootRoom

namespace Lantern.Reference.SeenAddRoot

open Lantern.Models Lantern.Contract EthLib.Base

/-- The caller supplies the independent extent of Seen. The roots offset and
count are its public PartRef, not extra machine arguments. -/
structure Args where
  preset : Preset
  seen : Nat
  row : Nat
  extent : Nat
  roots : Nat
  count : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.seen,a.row]
abbrev dst (a : Args) := a.seen + a.roots + a.count*128
abbrev countPtr (a : Args) := a.seen + 104

structure Entry (m : Memory) (a : Args) : Prop where
  seenFit : Fits a.seen a.extent
  seenAligned : a.seen % 8 = 0
  rowFit : Fits a.row 128
  rowAligned : a.row % 8 = 0
  separate : Apart a.seen a.extent a.row 128
  rootsEq : u64At m (a.seen+96) = a.roots
  countEq : u64At m (countPtr a) = a.count
  aligned : a.roots % 8 = 0
  fixed : 112 ≤ a.roots
  room : a.roots + (a.count+1)*128 ≤ u64At m (a.seen+56)
  headers : u64At m (a.seen+56) ≤ a.extent

def Readable (a : Args) (q : Address) :=
  Within (a.seen+96) 16 q ∨ Within a.row 128 q

def Writable (a : Args) (q : Address) :=
  Within (countPtr a) 8 q ∨ Within (dst a) 128 q

/-- The root list grows by one. Each of the sixteen eight-byte chunks
(including the final bytes of the fee recipient and padding) is preserved
exactly by ETHLIB's little-endian codec. -/
def ref (m : Memory) (a : Args) : Nat × (Fin 16 → Vector UInt8 8) :=
  (SeenSize.ethRead m (countPtr a) 8 + 1,
    fun j => ByteOrder.toLE 8 (SeenSize.ethRead m (a.row+j.val*8) 8))

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' (countPtr a) (ref m a).1 ∧
    ∀ j : Fin 16, (Vector.ofFn (n := 8) fun k => byteAt m' (dst a+j.val*8+k.val)) = (ref m a).2 j

def spec : Spec Args where
  name := "lantern_seen_add_root"
  entry := Entry
  readable := fun _ a x => Readable a x
  writable := fun _ a x => Writable a x
  state := fun _ a x => Within a.seen a.extent x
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

theorem Entry.space (h : Entry m a) : dst a + 128 ≤ a.seen + a.extent := by
  have := h.room
  have := h.headers
  unfold dst
  omega

theorem Entry.nodeFits (h : Entry m a) : Fits a.seen 112 := by
  have := h.space
  have := h.fixed
  have := h.seenFit
  unfold Fits dst at *
  omega

theorem Entry.outFits (h : Entry m a) : Fits (dst a) 128 := Nat.le_trans h.space h.seenFit

theorem Entry.wordFits (h : Entry m a) {d : Nat} (hd : d+8 ≤ 128) : Fits (dst a+d) 8 := by
  have := h.outFits
  unfold Fits at *
  omega

theorem Entry.countFits (h : Entry m a) : Fits (countPtr a) 8 := by
  have := h.nodeFits
  unfold countPtr Fits at *
  omega

theorem Entry.bound (h : Entry m a) : a.count+1 < 2^64 := by
  have := h.outFits
  unfold Fits dst at *
  omega

theorem Entry.dstAligned (h : Entry m a) : dst a % 8 = 0 := by
  have := h.seenAligned
  have := h.aligned
  unfold dst
  omega

theorem offsetWrite {q : Address} {d : Nat} (hd : d+8 ≤ 128) (hq : Within (dst a+d) 8 q) :
    Writable a q := by
  right
  unfold Within at *
  omega

theorem Entry.keep (he : Entry m a) {q : Address} (hq : Within a.row 128 q) : ¬Writable a q := by
  have := he.space
  have := he.separate
  have := he.fixed
  unfold Writable Within countPtr Apart dst at *
  omega

structure Copied (m : Memory) (a : Args) (n : Nat) (mem : Memory) : Prop where
  frame : ∀ p, ¬Writable a p → mem p = m p
  words : ∀ j, j < n → HoldsU64 mem (dst a+j*8) (u64At m (a.row+j*8))

theorem initial (a : Args) (eq : ∀ p, m' p = m p) : Copied m a 0 m' :=
  ⟨fun p _ => eq p,by intro j hj;omega⟩

theorem Copied.read {n : Nat} (hc : Copied m a n m') (he : Entry m a)
    {d : Nat} (hd : d+8 ≤ 128) : u64At m' (a.row+d) = u64At m (a.row+d) := by
  apply GetMaxPayloadGasLimit.u64At_congr
  intro i hi
  apply hc.frame
  apply he.keep
  have := he.rowFit
  unfold Within Fits at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Copied.next {n : Nat} (hc : Copied m a n m') (he : Entry m a) (hn : n < 16)
    (store : HoldsU64 m'' (dst a+n*8) (u64At m (a.row+n*8)))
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
  unfold Within Fits at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Copied.finish (hc : Copied m a 16 m') (he : Entry m a)
    (store : HoldsU64 m'' (countPtr a) (a.count+1))
    (outside : ∀ q, ¬Within (countPtr a) 8 q → m'' q = m' q) :
    result m a Status.OK m'' ∧ (∀ q, ¬Writable a q → m'' q = m q) := by
  refine ⟨⟨rfl,?_,?_⟩,fun q h => (outside q (fun w => h (Or.inl w))).trans (hc.frame q h)⟩
  · have h : SeenSize.ethRead m (countPtr a) 8 = a.count := by
      rw [SeenSize.ethRead_eq]
      exact he.countEq
    simp only [ref,h]
    exact store
  intro j
  have keep : u64At m'' (dst a+j.val*8) = u64At m (a.row+j.val*8) := by
    refine Eq.trans (GetMaxPayloadGasLimit.u64At_congr ?_) (hc.words j.val j.isLt).2
    intro i hi
    apply outside
    have := he.outFits
    have := he.fixed
    have := j.isLt
    unfold Within Fits dst countPtr at *
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  have eq : SeenSize.ethRead m'' (dst a+j.val*8) 8 = SeenSize.ethRead m (a.row+j.val*8) 8 := by
    rw [SeenSize.ethRead_eq,SeenSize.ethRead_eq]
    exact keep
  simp only [ref]
  rw [← eq,SeenSize.ethRead,ByteOrder.toLE_ofLE]

theorem dst_eq (a : Args) :
    addr a.seen + addr a.roots + (addr a.count <<< 7) = addr (dst a) := by
  have h (v : BitVec 64) : v <<< 7 = v * 128 := by bv_omega
  rw [h]
  change addr a.seen + addr a.roots + addr a.count * addr 128 = _
  rw [← BitVec.ofNat_add,← BitVec.ofNat_mul,← BitVec.ofNat_add]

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

end Lantern.Reference.SeenAddRoot
