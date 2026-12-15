import LanternReference.DbSize
import EthLib.Serialization.Rlp.Encode
import EthLib.Base.Proofs.ByteOrder

namespace Lantern.Reference.RlpHeader

open Lantern.Contract Lantern.Models
open EthLib.Base.ByteOrder EthLib.Serialization.Rlp

structure Args where
  preset : Preset
  view : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.view,a.out]


def len (m : Memory) (a : Args) := u64At m a.view
def base (m : Memory) (a : Args) := u64At m (a.view+8)

structure Entry (m : Memory) (a : Args) : Prop where
  viewAligned : a.view % 8 = 0
  outAligned : a.out % 8 = 0
  viewFits : Fits a.view 16
  outFits : Fits a.out 24
  apart : Apart a.view 16 a.out 24
  valid : base m a = 128 ∨ base m a = 192

def readable (_ : Memory) (a : Args) (p : Address) := Within a.view 16 p
def writable (_ : Memory) (a : Args) (p : Address) := Within a.out 24 p

def kind (m : Memory) (a : Args) : PayloadKind :=
  if base m a = 128 then .bytes else .list

def ref (m : Memory) (a : Args) := lengthPrefix (kind m a) (len m a)

def cursor (forward : Bool) (i : Nat) := if forward then i+1 else 23-i

def port (a : Args) (i : Nat) := a.out + (23-i)

def Suffix (a : Args) (mem : Memory) (xs : List UInt8) : Prop :=
  ∀ (i : Nat) (hi : i < xs.length),
    mem (addr (a.out + (24-xs.length) + i)) = xs[i].toBitVec

def result (forward : Bool) (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ ∃ bytes : ByteArray, ref m a = .ok bytes ∧
    HoldsU64 m' a.out (if forward then bytes.size else 24-bytes.size) ∧
    Suffix a m' bytes.data.toList

def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 | .riscv64 => 0

def spec (forward : Bool) : Spec Args where
  name := if forward then "lantern_rlp_head" else "lantern_rlp_prefix"
  entry := Entry
  readable := readable
  writable := writable
  state _ _ _ := False
  resourceFootprint _ _ _ := False
  result := result forward
  sufficient _ _ := True
  secret _ _ _ := False
  callees := []
  effects _ _ _ effs := effs = []
  stackBound isa _ _ := stackBytes isa

theorem capacity (forward : Bool) : (spec forward).CapacityRulesOutTooSmall := by
  intro m a status m' _ _ hr
  change result forward m a status m' at hr
  rw [hr.1];decide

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



theorem lenLt (m : Memory) (a : Args) : len m a < 2^64 := DbSize.u64At_lt _ _
theorem baseLt (m : Memory) (a : Args) : base m a < 2^64 := DbSize.u64At_lt _ _

def digits (v : Nat) := if v < 56 then 0 else byteLength v
def tag (b v : Nat) := if v < 56 then b+v else b+55+digits v
def octets (v : Nat) := toBE.go (digits v) v []

theorem digitsLe (m : Memory) (a : Args) : digits (len m a) ≤ 8 := by
  unfold digits
  split
  · decide
  · exact byteLength_le_of_lt (lenLt m a)

theorem octets_length (v : Nat) : (octets v).length = digits v := by
  simp only [octets,toBE.length_go,List.length_nil,Nat.add_zero]

theorem quotient {v k : Nat} (hv : byteLength v = k+1) :
    byteLength (v/256) = k := by
  have hne : v ≠ 0 := by intro h;rw [h,byteLength_zero] at hv;omega
  have hi := lt_byteLength v
  have lo := pow_byteLength_sub_one_le hne
  rw [hv,Nat.pow_succ] at hi
  rw [hv,Nat.add_sub_cancel] at lo
  cases k with
  | zero =>
    rw [Nat.pow_zero] at hi
    rw [show v/256 = 0 by omega,byteLength_zero]
  | succ n =>
    rw [Nat.pow_succ] at lo
    exact byteLength_eq_of_bounds (by omega) (by omega)

set_option maxHeartbeats 1200000 in
theorem ref_eq (he : Entry m a) :
    ref m a = .ok ⟨(UInt8.ofNat (tag (base m a) (len m a)) :: octets (len m a)).toArray⟩ := by
  have ho : (kind m a).offset = base m a := by
    rcases he.valid with h|h <;> simp [kind,h,PayloadKind.offset]
  unfold ref lengthPrefix
  rw [ho]
  by_cases hs : len m a < 56
  · simp only [ite_eq_left hs,tag,octets,digits,toBE.go]
  · rw [ite_eq_right hs,ite_eq_left (lenLt m a)]
    have sz : (bigEndian (len m a)).size = byteLength (len m a) := by
      simp [bigEndian,ByteArray.size,toBE,toBE.length_go]
    simp only [tag,octets,digits,ite_eq_right hs,sz]
    rfl

theorem finished {mem : Memory} {forward : Bool} (he : Entry m a)
    (word : HoldsU64 mem a.out (cursor forward (digits (len m a))))
    (data : Suffix a mem (UInt8.ofNat (tag (base m a) (len m a)) :: octets (len m a))) :
    result forward m a Status.OK mem := by
  refine ⟨rfl,⟨(UInt8.ofNat (tag (base m a) (len m a)) :: octets (len m a)).toArray⟩,ref_eq he,?_,?_⟩
  · simp only [ByteArray.size,List.size_toArray,List.length_cons,octets_length]
    rw [show 24-(digits (len m a)+1) = 23-digits (len m a) by omega]
    exact word
  · simpa using data

theorem readHeader (he : Entry m a) (hd : d+8 ≤ 16) (hj : j < 8) :
    readable m a (addr (a.view+d) + addr j) := inside he.viewFits hd hj

theorem publicLen (he : Entry m₁ a) (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    len m₁ a = len m₂ a := by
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

end Lantern.Reference.RlpHeader
