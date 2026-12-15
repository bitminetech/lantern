import EthLib.Consensus.Gossip.Operations
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.SeenSize

namespace Lantern.Reference.ProduceInSlashing

open Lantern.Models Lantern.Contract
open EthLib.Consensus (AttesterSlashing ValidatorIndex slashableIndices)

structure Args where
  index : Nat
  record : Nat
  out : Nat
  first : Nat
  second : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.index,a.record,a.out]
def base (a : Args) := a.record + 16
def mid (a : Args) := 236 + 8*a.first
def total (a : Args) := mid a + 228 + 8*a.second
def extent (a : Args) := 16 + total a
def needle (m : Memory) (a : Args) := u64At m a.index
def value (m : Memory) (a : Args) (d : Nat) := u64At m (base a+d)

def Readable (a : Args) (p : Address) :=
  Within a.index 8 p ∨ Within a.record (extent a) p

/-- Only the SSZ framing of the two IndexedAttestations is required.
The data and signatures are arbitrary. Offsets are from the enclosing container. -/
structure Entry (m : Memory) (a : Args) : Prop where
  indexFit : Fits a.index 8
  indexAligned : a.index % 8 = 0
  recordFit : Fits a.record (extent a)
  recordAligned : a.record % 8 = 0
  outFits : Fits a.out 8
  outAligned : a.out % 8 = 0
  apartIndex : Apart a.out 8 a.index 8
  apartRecord : Apart a.out 8 a.record (extent a)
  small : total a < 2^32
  length : u64At m (a.record+8) = total a
  off1 : u32At m (base a) = 8
  off2 : u32At m (base a+4) = mid a
  data1 : u32At m (base a+8) = 228
  data2 : u32At m (base a+mid a) = 228

def indices (m : Memory) (a : Args) : Nat → Nat → List ValidatorIndex
  | _, 0 => []
  | d, n+1 => UInt64.ofNat (value m a d) :: indices m a (d+8) n

def scan (m : Memory) (a : Args) : Nat → Nat → Bool
  | _, 0 => false
  | d, n+1 => if value m a d = needle m a then true else scan m a (d+8) n

def ref (m : Memory) (a : Args) : Nat :=
  if scan m a 236 a.first then
    if scan m a (mid a+228) a.second then 1 else 0
  else 0

theorem scan_iff (m : Memory) (a : Args) (d n : Nat) :
    scan m a d n = true ↔ UInt64.ofNat (needle m a) ∈ indices m a d n := by
  induction n generalizing d with
  | zero => simp [scan,indices]
  | succ n ih =>
    have h : UInt64.ofNat (needle m a) = UInt64.ofNat (value m a d) ↔ value m a d = needle m a := by
      rw [← UInt64.toNat_inj]
      rw [show (UInt64.ofNat (needle m a)).toNat = needle m a from Nat.mod_eq_of_lt (SeenSize.u64At_lt ..),
        show (UInt64.ofNat (value m a d)).toNat = value m a d from Nat.mod_eq_of_lt (SeenSize.u64At_lt ..)]
      exact eq_comm
    simp only [scan,indices,List.mem_cons,h,← ih]
    split <;> simp_all

theorem corresponds {p f} (m : Memory) (a : Args) (s : AttesterSlashing p f)
    (left : s.attestation1.attestingIndices.data.toList = indices m a 236 a.first)
    (right : s.attestation2.attestingIndices.data.toList = indices m a (mid a+228) a.second) :
    ref m a = 1 ↔ UInt64.ofNat (needle m a) ∈ slashableIndices s := by
  simp only [slashableIndices,left,right,List.mem_eraseDups,List.mem_filter,List.contains_iff_mem,
    ← scan_iff,ref]
  cases scan m a 236 a.first <;> cases scan m a (mid a+228) a.second <;> decide

theorem bound (m : Memory) (a : Args) : ref m a < 2^64 := by
  unfold ref
  cases scan m a 236 a.first <;> cases scan m a (mid a+228) a.second <;> decide

theorem layout {m : Memory} {a : Args} (he : Entry m a) :
    8 < mid a ∧ mid a < total a ∧ total a < 2^32 ∧
    mid a % 4 = 0 ∧ total a % 4 = 0 := by
  have := he.small
  unfold total mid at *
  omega

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a)

def spec : Spec Args where
  name := "lantern_produce_in_slashing"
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

end Lantern.Reference.ProduceInSlashing
