import EthLib.Base.Proofs.ByteOrder
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.SeenSize

namespace Lantern.Reference.NodeServing

open Lantern.Models Lantern.Contract EthLib.Base

-- The owner supplies independent extents for the variable-stride stream array.
structure Args where
  preset : Preset
  table : Nat
  layout : Nat
  key : Nat
  out : Nat
  count : Nat
  stride : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.table,a.layout,a.key,a.out]
def Readable (a : Args) (p : Address) :=
  Within a.table (a.count*a.stride) p ∨ Within a.layout 32 p ∨ Within a.key 8 p

def atIndex (a : Args) (i : Nat) := a.table + i*a.stride
def item (a : Args) (i j : Nat) := atIndex a i + j*8 + 88

def key (m : Memory) (a : Args) := u64At m a.key
def state (m : Memory) (a : Args) (i : Nat) := u64At m (atIndex a i + 32)
def first (m : Memory) (a : Args) (i : Nat) := u64At m (atIndex a i + 40)
def bytes (m : Memory) (a : Args) (i : Nat) := u64At m (atIndex a i + 80)
def limit (m : Memory) (a : Args) (i : Nat) := bytes m a i / 8
def active (m : Memory) (a : Args) (i : Nat) : Prop :=
  state m a i = 3 ∨ state m a i = 4

instance (m : Memory) (a : Args) (i : Nat) : Decidable (active m a i) := by
  unfold active;infer_instance

structure Entry (m : Memory) (a : Args) : Prop where
  tableAligned : a.table % 8 = 0
  tableFit : Fits a.table (a.count*a.stride)
  layoutAligned : a.layout % 8 = 0
  layoutFit : Fits a.layout 32
  keyAligned : a.key % 8 = 0
  keyFit : Fits a.key 8
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8
  apartTable : Apart a.out 8 a.table (a.count*a.stride)
  apartLayout : Apart a.out 8 a.layout 32
  apartKey : Apart a.out 8 a.key 8
  countEq : u64At m a.layout = a.count
  strideEq : u64At m (a.layout+24) = a.stride
  strideAligned : a.stride % 8 = 0
  room : 0 < a.count → 88 ≤ a.stride
  listFit : ∀ i, i < a.count → active m a i → bytes m a i + 88 ≤ a.stride

/-- ETHLIB little-endian words in the node's stream header and BufferId list.
Only the unconsumed suffix of a SERVE or SERVING list can retain a buffer. -/
def pending (read : Nat → Nat) (a : Args) (i : Nat) : Bool :=
  let p := atIndex a i
  let start := read (p+40)
  let stop := read (p+80) / 8
  (read (p+32) == 3 || read (p+32) == 4) &&
    (List.range' start (stop-start)).any (fun j => read (item a i j) == read a.key)

def ref (m : Memory) (a : Args) : Nat :=
  let read := fun p => SeenSize.ethRead m p 8
  if read a.key = 0 then 0 else
    if (List.range' 0 a.count).any (pending read a) then 1 else 0

def search (m : Memory) (a : Args) (i n : Nat) : Nat :=
  if (List.range' i n).any (pending (u64At m) a) then 1 else 0

def inner (m : Memory) (a : Args) (i j k fallback : Nat) : Nat :=
  if (List.range' j k).any (fun t => u64At m (item a i t) == key m a) then 1 else fallback

theorem ref_eq (m : Memory) (a : Args) :
    ref m a = if key m a = 0 then 0 else search m a 0 a.count := by
  simp only [ref,search,key,SeenSize.ethRead_eq,u64At]
  rfl

theorem empty (m : Memory) (a : Args) (i : Nat) : search m a i 0 = 0 := rfl

theorem more (m : Memory) (a : Args) (i n : Nat) :
    search m a i (n+1) =
      if active m a i then
        inner m a i (first m a i) (limit m a i - first m a i) (search m a (i+1) n)
      else search m a (i+1) n := by
  simp only [search,inner,List.range'_succ,List.any_cons,pending,active,state,first,limit,bytes,key,
    Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
  grind

theorem innerEmpty (m : Memory) (a : Args) (i j f : Nat) : inner m a i j 0 f = f := rfl

theorem innerMore (m : Memory) (a : Args) (i j k f : Nat) :
    inner m a i j (k+1) f = if u64At m (item a i j) = key m a then 1 else inner m a i (j+1) k f := by
  simp only [inner,List.range'_succ,List.any_cons,Bool.or_eq_true,beq_iff_eq]
  grind

theorem countBound {m : Memory} {a : Args} (h : Entry m a) : a.count < 2^64 :=
  h.countEq ▸ SeenSize.u64At_lt m a.layout

theorem bound (m : Memory) (a : Args) : ref m a < 2^64 := by
  rw [ref_eq]
  unfold search
  split <;> first | decide | (split <;> decide)

theorem inside {a : Args} {i : Nat} (lt : i < a.count) :
    i*a.stride + a.stride ≤ a.count*a.stride := by
  simpa only [Nat.succ_mul] using Nat.mul_le_mul_right a.stride lt

theorem fitAt {m : Memory} {a : Args} (h : Entry m a) {i : Nat} (lt : i < a.count) :
    i*a.stride + 88 ≤ a.count*a.stride := by
  have := h.room (by omega)
  have := inside lt
  omega

theorem fitItem {m : Memory} {a : Args} (h : Entry m a) {i j : Nat} (lt : i < a.count)
    (act : active m a i) (hj : j < limit m a i) :
    i*a.stride + j*8 + 88 + 8 ≤ a.count*a.stride := by
  have := h.listFit i lt act
  have := inside lt
  unfold limit at hj
  omega

theorem nextIndex (a : Args) (i : Nat) :
    atIndex a i + a.stride = atIndex a (i+1) := by
  simp only [atIndex,Nat.succ_mul,Nat.add_assoc]

theorem alignedAt {m : Memory} {a : Args} (h : Entry m a) (i : Nat) :
    atIndex a i % 8 = 0 := by
  simp [atIndex,Nat.add_mod,Nat.mul_mod,h.tableAligned,h.strideAligned]

theorem word (m : Memory) (p : Nat) : (addr (u64At m p)).toNat = u64At m p :=
  Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)


theorem limitBound (m : Memory) (a : Args) (i : Nat) : limit m a i < 2^64 := by
  have h : bytes m a i < 2^64 := SeenSize.u64At_lt _ _
  unfold limit
  omega

theorem limitShift (m : Memory) (a : Args) (i : Nat) :
    addr (bytes m a i) >>> (3 : Nat) = addr (limit m a i) := by
  rw [← BitVec.toNat_inj,BitVec.toNat_ushiftRight,bytes,word,Nat.shiftRight_eq_div_pow]
  exact (Nat.mod_eq_of_lt (limitBound m a i)).symm

theorem activeCmp (m : Memory) (a : Args) (i : Nat) :
    (addr (state m a i) - 3#64).toNat < 2 ↔ active m a i := by
  unfold active state
  rw [← word m (atIndex a i + 32)]
  simp only [addr,BitVec.ofNat_toNat]
  bv_omega


theorem rowBounds {m : Memory} {a : Args} (he : Entry m a) {i : Nat} (lt : i < a.count) :
    Fits (atIndex a i) a.stride := by
  have := inside lt
  have := he.tableFit
  unfold Fits at *
  unfold atIndex
  omega

theorem indexEq (a : Args) (i j : Nat) : item a i j = a.table + (i*a.stride+j*8+88) := by
  simp only [item,atIndex,Nat.add_assoc]

structure Agreement (m r : Memory) (a : Args) : Prop where
  id : key m a = key r a
  serving : ∀ i, i < a.count → (active m a i ↔ active r a i)
  start : ∀ i, i < a.count → first m a i = first r a i
  stop : ∀ i, i < a.count → limit m a i = limit r a i
  same : ∀ i, i < a.count → active m a i → ∀ j, j < limit m a i →
    u64At m (item a i j) = u64At r (item a i j)

theorem agree {m r : Memory} {a : Args} (he : Entry m a)
    (h : ∀ p, Readable a p → ¬False → m p = r p) : Agreement m r a := by
  have tab (d : Nat) (hd : d+8 ≤ a.count*a.stride) :
      u64At m (a.table+d) = u64At r (a.table+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply h _ _ (fun e => e)
    apply Or.inl
    have := he.tableFit
    unfold Fits at this
    unfold Within
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.table+d+j < 2^64)]
    omega
  constructor
  · apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply h _ _ (fun e => e)
    apply Or.inr;apply Or.inr
    have := he.keyFit
    unfold Fits at this
    unfold Within
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.key+j < 2^64)]
    omega
  · intro i hi
    unfold active state atIndex
    rw [Nat.add_assoc,tab _ (by have := fitAt he hi;omega)]
  · intro i hi
    unfold first atIndex
    rw [Nat.add_assoc,tab _ (by have := fitAt he hi;omega)]
  · intro i hi
    unfold limit bytes atIndex
    rw [Nat.add_assoc,tab _ (by have := fitAt he hi;omega)]
  · intro i hi act j hj
    rw [indexEq,tab _ (fitItem he hi act hj)]

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a)

def spec : Spec Args where
  name := "lantern_node_serving"
  entry := Entry
  readable := fun _ a x => Readable a x
  writable := fun _ a x => Within a.out 8 x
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

end Lantern.Reference.NodeServing
