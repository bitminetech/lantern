import LanternReference.DbSize
import LanternReference.SeenSize
import EthLib.Serialization.Ssz.Type.Desc

namespace Lantern.Reference.NodeBodyItem

open Lantern.Contract Lantern.Models
open EthLib.Serialization.Ssz (bytesPerOffset)

structure Args where
  preset : Preset
  view : Nat
  query : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.view,a.query,a.out]

def size (m : Memory) (a : Args) := u64At m a.view
def start (m : Memory) (a : Args) := u64At m (a.view+8)
def count (m : Memory) (a : Args) := u64At m (a.view+16)
def payload (m : Memory) (a : Args) := a.view + start m a

/-- SSZ uint32, using EthLib's offset width and little-endian decoder. -/
def offset (m : Memory) (p : Nat) := SeenSize.ethRead m p bytesPerOffset

theorem offset_eq (m : Memory) (p : Nat) : offset m p = u32At m p :=
  SeenSize.ethRead_eq m p 4

def message (m : Memory) (a : Args) := offset m (payload m a)
def rest (m : Memory) (a : Args) := count m a - message m a
def msgPos (m : Memory) (a : Args) := start m a + message m a
def inner (m : Memory) (a : Args) := offset m (a.view + msgPos m a + 80)
def bodyPos (m : Memory) (a : Args) := msgPos m a + inner m a
def bodyLen (m : Memory) (a : Args) := rest m a - inner m a
def field (m : Memory) (a : Args) := u64At m a.query
def index (m : Memory) (a : Args) := u64At m (a.query+8)
def directory (m : Memory) (a : Args) := a.view + bodyPos m a + field m a
def first (m : Memory) (a : Args) := offset m (directory m a + 204)
def limit (m : Memory) (a : Args) := offset m (directory m a + 208)
def listPos (m : Memory) (a : Args) := bodyPos m a + first m a
def extent (m : Memory) (a : Args) := limit m a - first m a
def base (m : Memory) (a : Args) := a.view + listPos m a
def table (m : Memory) (a : Args) := offset m (base m a)
def entries (m : Memory) (a : Args) := table m a / bytesPerOffset
def item (m : Memory) (a : Args) := base m a + index m a * bytesPerOffset
def lo (m : Memory) (a : Args) := offset m (item m a)
def hi (m : Memory) (a : Args) :=
  if index m a + 1 < entries m a then offset m (item m a + bytesPerOffset) else extent m a

/-- Only consult offsets on the path to the requested field and item. -/
def Header (m : Memory) (a : Args) : Prop :=
  184 ≤ count m a ∧ message m a ≤ count m a ∧ 88 ≤ rest m a ∧ inner m a ≤ rest m a ∧
  216 ≤ bodyLen m a ∧ first m a ≤ limit m a ∧ limit m a ≤ bodyLen m a

def Directory (m : Memory) (a : Args) : Prop :=
  bytesPerOffset ≤ extent m a ∧ table m a ≤ extent m a ∧
  0 < entries m a ∧ entries m a * bytesPerOffset = table m a

def Slice (m : Memory) (a : Args) : Prop := lo m a ≤ hi m a ∧ hi m a ≤ extent m a

instance (m : Memory) (a : Args) : Decidable (Header m a) := by unfold Header; infer_instance
instance (m : Memory) (a : Args) : Decidable (Directory m a) := by unfold Directory; infer_instance
instance (m : Memory) (a : Args) : Decidable (Slice m a) := by unfold Slice; infer_instance

def Valid (m : Memory) (a : Args) : Prop :=
  Header m a ∧ (extent m a = 0 ∨ (Directory m a ∧ (entries m a ≤ index m a ∨ Slice m a)))

instance (m : Memory) (a : Args) : Decidable (Valid m a) := by unfold Valid; infer_instance

def total (m : Memory) (a : Args) := if extent m a = 0 then 0 else entries m a
def position (m : Memory) (a : Args) :=
  if index m a < total m a then listPos m a + lo m a else 0
def length (m : Memory) (a : Args) :=
  if index m a < total m a then hi m a - lo m a else 0

def ref (m : Memory) (a : Args) : Option (Nat × Nat × Nat) :=
  if Valid m a then some (total m a, position m a, length m a) else none

structure Entry (m : Memory) (a : Args) : Prop where
  viewAligned : a.view % 8 = 0
  queryAligned : a.query % 8 = 0
  queryFits : Fits a.query 16
  selector : field m a = 0 ∨ field m a = 4
  separate : Apart a.query 16 a.out 24
  outAligned : a.out % 8 = 0
  viewFits : Fits a.view (size m a)
  outFits : Fits a.out 24
  apart : Apart a.view (size m a) a.out 24
  header : 24 ≤ start m a
  aligned : start m a % 8 = 0
  capacity : start m a + count m a ≤ size m a

def readable (m : Memory) (a : Args) (p : Address) := Within a.view (size m a) p ∨ Within a.query 16 p
def writable (_ : Memory) (a : Args) (p : Address) := Within a.out 24 p
def failure : Nat := 2^64 - 1

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  (status = failure ∧ ref m a = none ∧ m' = m) ∨
  (status = Status.OK ∧ ∃ c p n, ref m a = some (c,p,n) ∧
    HoldsU64 m' a.out c ∧ HoldsU64 m' (a.out+8) p ∧ HoldsU64 m' (a.out+16) n)

theorem rejected {m m' : Memory} {a : Args} (h : ¬ Valid m a) (same : m' = m) :
    result m a failure m' :=
  Or.inl ⟨rfl,by rw [ref,ite_eq_right h],same⟩

def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 | .riscv64 => 0

def spec : Spec Args where
  name := "lantern_node_body_item"
  entry := Entry
  readable := readable
  writable := writable
  state _ _ _ := False
  resourceFootprint _ _ _ := False
  result := result
  sufficient _ _ := True
  secret _ _ _ := False
  callees := []
  effects _ _ _ effs := effs = []
  stackBound isa _ _ := stackBytes isa

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status m' _ _ hr
  change result m a status m' at hr
  rcases hr with h|h <;> rw [h.1] <;> decide

theorem inside {base n off j : Nat} (fits : Fits base n) (word : off + 8 ≤ n) (within : j < 8) :
    Within base n (addr (base + off) + addr j) := by
  have fit : base + off + j < 2^64 := by unfold Fits at fits; omega
  rw [← show addr (base + off + j) = addr (base + off) + addr j from BitVec.ofNat_add ..]
  unfold Within
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  omega

theorem readLE_congr {m₁ m₂ : Memory} {base n : Nat}
    (h : ∀ i, i < n → m₁ (addr (base + i)) = m₂ (addr (base + i))) :
    readLE m₁ base n = readLE m₂ base n := by
  induction n generalizing base with
  | zero => rfl
  | succ k ih =>
    unfold readLE
    have b0 : byteAt m₁ base = byteAt m₂ base := by
      unfold byteAt
      congr 1
      simpa using h 0 (by omega)
    have tail : readLE m₁ (base + 1) k = readLE m₂ (base + 1) k := by
      apply ih
      intro i hi
      simpa [Nat.add_assoc, Nat.add_comm 1] using h (i + 1) (by omega)
    rw [b0, tail]


variable {m m₁ m₂ : Memory} {a : Args} {d j : Nat}


theorem countLt (m : Memory) (a : Args) : count m a < 2^64 := DbSize.u64At_lt _ _
theorem startLt (m : Memory) (a : Args) : start m a < 2^64 := DbSize.u64At_lt _ _
theorem restLt (m : Memory) (a : Args) : rest m a < 2^64 :=
  Nat.lt_of_le_of_lt (Nat.sub_le ..) (countLt ..)
theorem offsetLt (m : Memory) (p : Nat) : offset m p < 2^32 := by
  rw [offset_eq]
  exact DbSize.readLE_lt m p 4

theorem width : bytesPerOffset = 4 := rfl

theorem tableLt (m : Memory) (a : Args) : table m a < 2^32 := offsetLt ..
theorem entriesLt (m : Memory) (a : Args) : entries m a < 2^32 :=
  Nat.lt_of_le_of_lt (Nat.div_le_self ..) (tableLt ..)

theorem bounds (he : Entry m a) (v : Valid m a) :
    total m a < 2^64 ∧ position m a < 2^64 ∧ length m a < 2^64 ∧
    position m a + length m a ≤ start m a + count m a := by
  have := he.capacity
  have h : size m a < 2^64 := DbSize.u64At_lt _ _
  have e := entriesLt m a
  unfold position length total
  rcases v with ⟨hdr,emp | ⟨dir,hs⟩⟩
  · simp [emp]
  · have ne : extent m a ≠ 0 := by
      have := dir.1
      rw [width] at this
      omega
    rw [ite_eq_right ne]
    unfold Header at hdr
    unfold Slice at hs
    simp only [listPos,bodyPos,msgPos,extent,bodyLen,rest] at *
    split <;> omega

theorem headerFit (he : Entry m a) (hd : d+8 ≤ 24) : Fits (a.view+d) 8 := by
  have := he.header
  have := he.capacity
  have := he.viewFits
  unfold Fits at *
  omega

theorem payloadFit (he : Entry m a) (h : 4 ≤ count m a) : Fits (payload m a) 4 := by
  have := he.capacity
  have := he.viewFits
  unfold Fits payload at *
  omega

theorem innerFit (he : Entry m a) (h : 88 ≤ rest m a) : Fits (a.view + msgPos m a + 80) 4 := by
  have := he.capacity
  have := he.viewFits
  unfold Fits msgPos rest at *
  omega

theorem inView (he : Entry m a) {p n : Nat} (lo : a.view ≤ p)
    (hi : p+n ≤ a.view + size m a) (hj : j < n) :
    readable m a (addr p + addr j) := by
  have := he.viewFits
  unfold Fits at this
  rw [← show addr (p+j) = addr p + addr j from BitVec.ofNat_add ..]
  left
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem readHeader (he : Entry m a) (hd : d+8 ≤ 24) (hj : j < 8) :
    readable m a (addr (a.view+d) + addr j) :=
  Or.inl <| inside he.viewFits (by have := he.header;have := he.capacity;omega) hj

theorem readMessage (he : Entry m a) (h : 4 ≤ count m a) (hj : j < 4) :
    readable m a (addr (payload m a) + addr j) :=
  inView he (by unfold payload;omega) (by have := he.capacity;unfold payload;omega) hj

theorem readInner (he : Entry m a) (h : 88 ≤ rest m a) (hj : j < 4) :
    readable m a (addr (a.view + msgPos m a + 80) + addr j) :=
  inView he (by omega) (by have := he.capacity;unfold rest at h;unfold msgPos;omega) hj

theorem readQuery (he : Entry m a) (hd : d+8 ≤ 16) (hj : j < 8) :
    readable m a (addr (a.query+d)+addr j) :=
  Or.inr <| inside he.queryFits hd hj

theorem readField (he : Entry m a) (k : 216 ≤ bodyLen m a)
    (hd : d ≤ 208) (hj : j < 4) :
    readable m a (addr (directory m a + d)+addr j) := by
  have := he.capacity
  have := he.selector
  unfold directory bodyPos msgPos
  unfold bodyLen rest at *
  apply inView he (by omega) (by omega) hj

theorem listBound (he : Entry m a) (v : Header m a) :
    base m a + extent m a ≤ a.view + size m a := by
  have := he.capacity
  unfold Header at v
  simp only [base,listPos,bodyPos,msgPos,bodyLen,rest,extent] at *
  omega

theorem readTable (he : Entry m a) (v : Header m a) (k : 4 ≤ extent m a) (hj : j < 4) :
    readable m a (addr (base m a)+addr j) :=
  inView he (by unfold base;omega) (by have := listBound he v;omega) hj

theorem readItem (he : Entry m a) (v : Header m a) (k : Directory m a)
    (i : index m a < entries m a) (hj : j < 4) :
    readable m a (addr (item m a)+addr j) := by
  have := listBound he v
  unfold item
  unfold Directory at k
  simp only [width] at *
  apply inView he (by unfold base;omega) (by omega) hj

theorem readNext (he : Entry m a) (v : Header m a) (k : Directory m a)
    (i : index m a + 1 < entries m a) (hj : j < 4) :
    readable m a (addr (item m a+4)+addr j) := by
  have := listBound he v
  unfold item
  unfold Directory at k
  simp only [width] at *
  apply inView he (by unfold base;omega) (by omega) hj

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, readable m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.NodeBodyItem
