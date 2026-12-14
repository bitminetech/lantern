import LanternReference.DbSize
import LanternReference.SeenSize
import EthLib.Serialization.Ssz.Type.Desc

namespace Lantern.Reference.NodeAggregate

open Lantern.Contract Lantern.Models
open EthLib.Serialization.Ssz (bytesPerOffset)

structure Args where
  preset : Preset
  view : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.view,a.out]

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
def inner (m : Memory) (a : Args) := offset m (a.view + msgPos m a + 8)
def position (m : Memory) (a : Args) := msgPos m a + inner m a
def length (m : Memory) (a : Args) := rest m a - inner m a

/-- Locate the suffix. Decoding and consensus validation belong to the caller. -/
def Valid (m : Memory) (a : Args) : Prop :=
  bytesPerOffset ≤ count m a ∧ message m a ≤ count m a ∧
    8 + bytesPerOffset ≤ rest m a ∧ inner m a ≤ rest m a

instance (m : Memory) (a : Args) : Decidable (Valid m a) := by unfold Valid;infer_instance

def ref (m : Memory) (a : Args) : Option (Nat × Nat) :=
  if Valid m a then some (position m a, length m a) else none

structure Entry (m : Memory) (a : Args) : Prop where
  viewAligned : a.view % 8 = 0
  outAligned : a.out % 8 = 0
  viewFits : Fits a.view (size m a)
  outFits : Fits a.out 16
  apart : Apart a.view (size m a) a.out 16
  header : 24 ≤ start m a
  aligned : start m a % 8 = 0
  capacity : start m a + count m a ≤ size m a

def readable (m : Memory) (a : Args) (p : Address) := Within a.view (size m a) p
def writable (_ : Memory) (a : Args) (p : Address) := Within a.out 16 p
def failure : Nat := 2^64 - 1

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  (status = failure ∧ ref m a = none ∧ m' = m) ∨
  (status = Status.OK ∧ ∃ p n, ref m a = some (p,n) ∧ HoldsU64 m' a.out p ∧ HoldsU64 m' (a.out+8) n)

theorem rejected {m m' : Memory} {a : Args} (h : ¬ Valid m a) (same : m' = m) :
    result m a failure m' :=
  Or.inl ⟨rfl,by rw [ref,ite_eq_right h],same⟩

def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 | .riscv64 => 0

def spec : Spec Args where
  name := "lantern_node_aggregate"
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

private theorem readLE_congr {m₁ m₂ : Memory} {base n : Nat}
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

theorem bounds (he : Entry m a) (v : Valid m a) :
    position m a < 2^64 ∧ length m a < 2^64 ∧
    position m a + length m a = start m a + count m a := by
  have := he.capacity
  have h : size m a < 2^64 := DbSize.u64At_lt _ _
  unfold Valid at v
  unfold position length msgPos
  unfold rest at *
  omega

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

theorem innerFit (he : Entry m a) (h : 12 ≤ rest m a) : Fits (a.view + msgPos m a + 8) 4 := by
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
  unfold readable Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem readHeader (he : Entry m a) (hd : d+8 ≤ 24) (hj : j < 8) :
    readable m a (addr (a.view+d) + addr j) :=
  inside he.viewFits (by have := he.header;have := he.capacity;omega) hj

theorem readMessage (he : Entry m a) (h : 4 ≤ count m a) (hj : j < 4) :
    readable m a (addr (payload m a) + addr j) :=
  inView he (by unfold payload;omega) (by have := he.capacity;unfold payload;omega) hj

theorem readInner (he : Entry m a) (h : 12 ≤ rest m a) (hj : j < 4) :
    readable m a (addr (a.view + msgPos m a + 8) + addr j) :=
  inView he (by omega) (by have := he.capacity;unfold rest at h;unfold msgPos;omega) hj

theorem publicInputs (he : Entry m₁ a) (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    count m₁ a = count m₂ a ∧ start m₁ a = start m₂ a ∧
    (4 ≤ count m₁ a → message m₁ a = message m₂ a ∧ rest m₁ a = rest m₂ a ∧
      msgPos m₁ a = msgPos m₂ a ∧ (12 ≤ rest m₁ a → inner m₁ a = inner m₂ a)) := by
  have same (p n : Nat) (rd : ∀ j, j < n → readable m₁ a (addr p + addr j)) :
      readLE m₁ p n = readLE m₂ p n := by
    apply readLE_congr
    intro j hj
    rw [show addr (p+j) = addr p + addr j from BitVec.ofNat_add ..]
    exact agree _ (rd j hj)
  have c : count m₁ a = count m₂ a := same _ 8 (fun _ => readHeader he (d := 16) (by decide))
  have s : start m₁ a = start m₂ a := same _ 8 (fun _ => readHeader he (d := 8) (by decide))
  refine ⟨c,s,?_⟩
  intro h
  have b : message m₁ a = message m₂ a := by
    rw [message,message,offset_eq,offset_eq,← show payload m₁ a = payload m₂ a from congrArg (a.view + ·) s]
    exact same _ 4 (fun _ => readMessage he h)
  have q : msgPos m₁ a = msgPos m₂ a := by rw [msgPos,msgPos,s,b]
  refine ⟨b,by rw [rest,rest,c,b],q,?_⟩
  intro k
  rw [inner,inner,offset_eq,offset_eq,← q]
  exact same _ 4 (fun _ => readInner he k)

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, readable m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.NodeAggregate
