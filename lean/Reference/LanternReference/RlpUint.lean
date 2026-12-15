import LanternReference.RlpHeader

namespace Lantern.Reference.RlpUint

open Lantern.Contract Lantern.Models
open EthLib.Base.ByteOrder EthLib.Serialization.Rlp

abbrev Args := RlpHeader.Args
abbrev argsList := RlpHeader.argsList
def value (m : Memory) (a : Args) := u64At m a.view

structure Entry (_ : Memory) (a : Args) : Prop where
  viewAligned : a.view % 8 = 0
  outAligned : a.out % 8 = 0
  viewFits : Fits a.view 8
  outFits : Fits a.out 24
  apart : Apart a.view 8 a.out 24

def readable (_ : Memory) (a : Args) (p : Address) := Within a.view 8 p
abbrev writable := RlpHeader.writable
abbrev cursor (i : Nat) := RlpHeader.cursor true i
abbrev port := RlpHeader.port
abbrev Suffix := RlpHeader.Suffix

def ref (m : Memory) (a : Args) := encode (Item.scalar (value m a))

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ ∃ bytes : ByteArray, ref m a = .ok bytes ∧
    HoldsU64 m' a.out bytes.size ∧ Suffix a m' bytes.data.toList

def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 | .riscv64 => 0

def spec : Spec Args where
  name := "lantern_rlp_uint"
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
  rw [hr.1];decide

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




theorem valueLt (m : Memory) (a : Args) : value m a < 2^64 := DbSize.u64At_lt _ _

def digits (v : Nat) := if v < 128 then 0 else byteLength v
def lowTag (v : Nat) := if v = 0 then 128 else v
def tag (v : Nat) := if v < 128 then lowTag v else 128+digits v
def octets (v : Nat) := toBE.go (digits v) v []

theorem digitsLe (m : Memory) (a : Args) : digits (value m a) ≤ 8 := by
  unfold digits
  split
  · decide
  · exact byteLength_le_of_lt (valueLt m a)

theorem octets_length (v : Nat) : (octets v).length = digits v := by
  simp only [octets,toBE.length_go,List.length_nil,Nat.add_zero]

theorem quotient {v k : Nat} (hv : byteLength v = k+1) : byteLength (v/256) = k :=
  RlpHeader.quotient hv

private theorem singleByte {v : Nat} (width : byteLength v = 1) :
    bigEndian v = ⟨#[UInt8.ofNat v]⟩ := by
  rw [bigEndian,width];rfl

private theorem singleLow {v : Nat} (width : byteLength v = 1) :
    isSingleLowByte (bigEndian v) = decide (v < 128) := by
  have fit := lt_byteLength v
  rw [width] at fit
  rw [singleByte width]
  change decide (UInt8.ofNat v < 128) = _
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq,UInt8.lt_iff_toNat_lt,UInt8.toNat_ofNat]
  change v % (2^8) < 128 ↔ v < 128
  rw [Nat.mod_eq_of_lt (show v < 2^8 from fit)]

private theorem beSize (v : Nat) : (bigEndian v).size = byteLength v := by
  simp [bigEndian,ByteArray.size,toBE,toBE.length_go]

theorem scalar (v : Nat) (bound : v < 2^64) :
    encodeBytes (bigEndian v) = .ok ⟨(UInt8.ofNat (tag v) :: octets v).toArray⟩ := by
  by_cases zero : v = 0
  · subst v;rfl
  by_cases low : v < 128
  · have width : byteLength v = 1 := byteLength_eq_of_bounds (k := 0) (by omega) (by omega)
    rw [encodeBytes,singleLow width,decide_eq_true low,ite_eq_left rfl,singleByte width,
      tag,lowTag,ite_eq_left low,ite_eq_right zero,octets,digits,ite_eq_left low]
    rfl
  · have high : isSingleLowByte (bigEndian v) = false := by
      by_cases width : byteLength v = 1
      · rw [singleLow width,decide_eq_false low]
      · simp [isSingleLowByte,beSize,width]
    have narrow : byteLength v < 56 := by
      have h : byteLength v ≤ 8 := byteLength_le_of_lt bound
      omega
    have prefixOk : lengthPrefix .bytes (bigEndian v).size =
        .ok ⟨#[UInt8.ofNat (128+byteLength v)]⟩ := by
      rw [beSize,lengthPrefix,ite_eq_left narrow];rfl
    rw [encodeBytes,high,ite_eq_right (by decide),prefixOk,tag,ite_eq_right low,octets,digits,ite_eq_right low]
    rfl

theorem ref_eq (m : Memory) (a : Args) :
    ref m a = .ok ⟨(UInt8.ofNat (tag (value m a)) :: octets (value m a)).toArray⟩ := by
  rw [ref,Item.scalar,encode]
  exact scalar _ (valueLt m a)

theorem finished {mem : Memory}
    (word : HoldsU64 mem a.out (cursor (digits (value m a))))
    (data : Suffix a mem (UInt8.ofNat (tag (value m a)) :: octets (value m a))) :
    result m a Status.OK mem := by
  refine ⟨rfl,⟨(UInt8.ofNat (tag (value m a)) :: octets (value m a)).toArray⟩,ref_eq m a,?_,?_⟩
  · simp only [ByteArray.size,List.size_toArray,List.length_cons,octets_length];exact word
  · simpa using data

theorem readHeader (he : Entry m a) (hd : d+8 ≤ 8) (hj : j < 8) :
    readable m a (addr (a.view+d) + addr j) := RlpHeader.inside he.viewFits hd hj

theorem publicValue (he : Entry m₁ a) (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    value m₁ a = value m₂ a := by
  apply readLE_congr
  intro j hj
  rw [show addr (a.view+j) = addr a.view + addr j from BitVec.ofNat_add ..]
  exact agree _ (by simpa using readHeader he (d := 0) (by decide) hj)

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, readable m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.RlpUint
