import LanternReference.RlpUint

namespace Lantern.Reference.TrieKey

open Lantern.Contract Lantern.Models
open EthLib.Base.ByteOrder EthLib.Serialization.Rlp

abbrev Args := RlpHeader.Args
abbrev argsList := RlpHeader.argsList

def position (m : Memory) (a : Args) := u64At m a.view
def span (m : Memory) (a : Args) := u64At m (a.view+8)

structure Entry (m : Memory) (a : Args) : Prop where
  viewAligned : a.view % 8 = 0
  outAligned : a.out % 8 = 0
  viewFits : Fits a.view 16
  outFits : Fits a.out 24
  apart : Apart a.view 16 a.out 24
  bounded : position m a < 2^32
  small : span m a ≤ 128
  positive : 0 < span m a

abbrev readable := RlpHeader.readable
def writable (_ : Memory) (a : Args) (p : Address) := Within a.out 24 p

/-- In lexicographic RLP order, the single-byte positive indices precede zero. -/
def original (p n : Nat) := if p+1 < n then p+1 else if p+1 = n then 0 else p
def index (m : Memory) (a : Args) := original (position m a) (span m a)
def ref (m : Memory) (a : Args) := encode (Item.scalar (index m a))
def pack (bytes : ByteArray) := ofBE bytes.data.toList * 256^(8-bytes.size)

def width (i : Nat) := RlpUint.digits i
def aligned (i : Nat) :=
  if i < 128 then RlpUint.lowTag i * 2^56 else
  (128 + width i) * 2^56 + i * 2^(56-8*width i)
def key (m : Memory) (a : Args) := aligned (index m a)
def nibbles (m : Memory) (a : Args) := (width (index m a)+1)*2

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ ∃ bytes, ref m a = .ok bytes ∧
    HoldsU64 m' a.out (pack bytes) ∧ HoldsU64 m' (a.out+8) (bytes.size*2) ∧
    HoldsU64 m' (a.out+16) (index m a)

def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 | .riscv64 => 0

def spec : Spec Args where
  name := "lantern_trie_key"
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
  rw [hr.1]
  decide

variable {m : Memory} {a : Args}

theorem readHeader {d j : Nat} (he : Entry m a) (hd : d+8 ≤ 16) (hj : j < 8) :
    readable m a (addr (a.view+d) + addr j) := RlpHeader.inside he.viewFits hd hj

theorem indexBound (he : Entry m a) : index m a < 2^32 := by
  have := he.bounded
  have := he.small
  unfold index original
  split
  · omega
  split <;> omega

theorem widths {i : Nat} (bound : i < 2^32) :
    width i = if i < 128 then 0 else if i < 256 then 1 else if i < 65536 then 2
      else if i < 16777216 then 3 else 4 := by
  unfold width RlpUint.digits
  split
  · rfl
  split
  · exact byteLength_eq_of_bounds (k := 0) (by omega) (by omega)
  split
  · exact byteLength_eq_of_bounds (k := 1) (by omega) (by omega)
  split
  · exact byteLength_eq_of_bounds (k := 2) (by omega) (by omega)
  · exact byteLength_eq_of_bounds (k := 3) (by omega) (by omega)

theorem keyBounds (he : Entry m a) :
    key m a < 2^64 ∧ nibbles m a < 2^64 ∧ index m a < 2^64 := by
  have bound := indexBound he
  unfold key nibbles aligned RlpUint.lowTag
  rw [widths bound]
  repeat' split
  all_goals omega

set_option maxHeartbeats 950000 in
theorem packed (he : Entry m a) :
    ∃ bytes, ref m a = .ok bytes ∧ pack bytes = key m a ∧ bytes.size*2 = nibbles m a := by
  have bound := indexBound he
  rw [ref,Item.scalar,encode,RlpUint.scalar _ (by omega)]
  refine ⟨_,rfl,?_,?_⟩
  · simp only [pack,key,ByteArray.size,List.size_toArray,
      List.length_cons,ofBE_cons,RlpUint.octets_length]
    have oct (i : Nat) : ofBE (RlpUint.octets i) = i % 256 ^ RlpUint.digits i :=
      ofBE_toBE (RlpUint.digits i) i
    rw [oct,aligned,RlpUint.tag,← show width (index m a) = RlpUint.digits (index m a) from rfl,
      widths bound,show ∀ x, (UInt8.ofNat x).toNat = x % 256 from fun _ => rfl]
    unfold RlpUint.lowTag
    repeat' split
    all_goals omega
  · simp only [ByteArray.size,List.size_toArray,List.length_cons,RlpUint.octets_length]
    rfl

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, readable m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.TrieKey
