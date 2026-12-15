import LanternReference.RlpUint
import EthLib.Execution.Trie.HexPrefix

namespace Lantern.Reference.TrieHp

open Lantern.Contract Lantern.Models
open EthLib.Base.ByteOrder EthLib.Serialization.Rlp EthLib.Execution.Trie

abbrev Args := RlpHeader.Args
abbrev argsList := RlpHeader.argsList
def key (m : Memory) (a : Args) := u64At m a.view
def first (m : Memory) (a : Args) := u64At m (a.view+8)
def stop (m : Memory) (a : Args) := u64At m (a.view+16)
def flag (m : Memory) (a : Args) := u64At m (a.view+24)
def size (m : Memory) (a : Args) := stop m a - first m a

structure Entry (m : Memory) (a : Args) : Prop where
  viewAligned : a.view % 8 = 0
  outAligned : a.out % 8 = 0
  viewFits : Fits a.view 32
  outFits : Fits a.out 16
  apart : Apart a.view 32 a.out 16
  ordered : first m a ≤ stop m a
  bounded : stop m a ≤ 10
  mode : flag m a = 0 ∨ flag m a = 2

def readable (_ : Memory) (a : Args) (p : Address) := Within a.view 32 p
def writable (_ : Memory) (a : Args) (p : Address) := Within a.out 16 p

/-- The selected base-16 digits, starting at the most significant nibble. -/
def slice (k lo n : Nat) := (k * 16^lo % 16^16) / 16^(16-n)
def digits : Nat → Nat → List Nibble
  | 0, _ => []
  | n+1, v => ⟨v / 16^n % 16,Nat.mod_lt _ (by decide)⟩ :: digits n (v % 16^n)

def value (m : Memory) (a : Args) := slice (key m a) (first m a) (size m a)
def ref (m : Memory) (a : Args) :=
  encodeBytes (nibbleListToCompact (digits (size m a) (value m a)) (decide (flag m a = 2)))

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ ∃ bytes, ref m a = .ok bytes ∧
    HoldsU64 m' a.out (ofBE bytes.data.toList) ∧ HoldsU64 m' (a.out+8) bytes.size

def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 | .riscv64 => 0

def spec : Spec Args where
  name := "lantern_trie_hp"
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

theorem readHeader {d j : Nat} (he : Entry m a) (hd : d+8 ≤ 32) (hj : j < 8) :
    readable m a (addr (a.view+d) + addr j) := RlpHeader.inside he.viewFits hd hj

theorem countBound (he : Entry m a) : size m a ≤ 10 := Nat.le_trans (Nat.sub_le ..) he.bounded

theorem sliceLt (k lo : Nat) {n : Nat} (hn : n ≤ 10) : slice k lo n < 16^n := by
  unfold slice
  rw [Nat.div_lt_iff_lt_mul (by exact Nat.pow_pos (by decide)),← Nat.pow_add,
    show n + (16-n) = 16 by omega]
  exact Nat.mod_lt _ (by decide)

def number : List Nibble → Nat
  | [] => 0
  | x :: xs => x.val * 16^xs.length + number xs

theorem digitsLen (n v : Nat) : (digits n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => rw [digits,List.length_cons,ih]

theorem digitsValue {v n : Nat} (h : v < 16^n) : number (digits n v) = v := by
  induction n generalizing v with
  | zero => simp [digits,number];omega
  | succ n ih =>
    rw [digits,number,digitsLen,ih (Nat.mod_lt _ (Nat.pow_pos (by decide)))]
    have lt : v / 16^n < 16 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)),Nat.mul_comm]
      exact h
    change (v / 16^n % 16)*16^n+v%16^n = v
    rw [Nat.mod_eq_of_lt lt,Nat.mul_comm,Nat.div_add_mod]

theorem packFacts (xs : List Nibble) (h : xs.length % 2 = 0) :
    (packNibbles xs h).length = xs.length / 2 ∧ ofBE (packNibbles xs h) = number xs := by
  match xs with
  | [] => exact ⟨rfl,rfl⟩
  | [_] => simp at h
  | x::y::zs =>
    simp only [List.length_cons] at h
    have hz : zs.length % 2 = 0 := by omega
    obtain ⟨l,z⟩ := packFacts zs hz
    rw [packNibbles,List.length_cons,List.length_cons,List.length_cons,l,ofBE_cons,l,z]
    have len : 256^(zs.length / 2) = 16^zs.length := by
      rw [show 256 = 16^2 from rfl,← Nat.pow_mul,show 2*(zs.length/2) = zs.length by omega]
    rw [len,number,number,List.length_cons,Nat.pow_succ,
      show (UInt8.ofNat (16*x.val+y.val)).toNat = 16*x.val+y.val from
        Nat.mod_eq_of_lt (by have := x.isLt;have := y.isLt;omega)]
    constructor
    · omega
    · simp only [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.add_assoc]

def compactWord (v f n : Nat) := (f+n%2)*16*256^(n/2) + v
def header (n : Nat) := if n/2 = 0 then 0 else 129+n/2
def output (v f n : Nat) := (header n * 256 + (f+n%2)*16)*256^(n/2)+v
def length (n : Nat) := n/2 + 1 + (if n/2 = 0 then 0 else 1)

theorem compactFacts {n v f : Nat} (hv : v < 16^n) (hf : f = 0 ∨ f = 2) :
    let c := nibbleListToCompact (digits n v) (decide (f = 2))
    c.size = n/2+1 ∧ ofBE c.data.toList = compactWord v f n := by
  have ev := digitsLen n v
  unfold nibbleListToCompact
  split
  next h =>
    rw [ev] at h
    have hp : 16^n = 256^(n/2) := by
      rw [show 256 = 16^2 from rfl,← Nat.pow_mul,show 2*(n/2) = n by omega]
    simp only [ByteArray.size,List.size_toArray,(packFacts _ _).1,
      (packFacts _ _).2,List.length_cons,ev,number,digitsValue hv,compactWord,h,Nat.pow_succ,hp]
    rcases hf with rfl|rfl <;> simp <;> omega
  next h =>
    rw [ev] at h
    have hn : n % 2 = 1 := by omega
    have hp : 16^n = 16*256^(n/2) := by
      rw [show 256 = 16^2 from rfl,← Nat.pow_mul,← Nat.pow_succ',show (2*(n/2)).succ = n by omega]
    simp only [ByteArray.size,List.size_toArray,(packFacts _ _).1,
      (packFacts _ _).2,List.length_cons,ev,number,digitsValue hv,compactWord,hn,hp]
    rcases hf with rfl|rfl <;> simp <;> omega

private theorem one (c : ByteArray) (h : c.size = 1) (low : ofBE c.data.toList < 128) :
    isSingleLowByte c = true := by
  rcases c with ⟨⟨xs⟩⟩
  change xs.length = 1 at h
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp h
  change ofBE [x] < 128 at low
  rw [ofBE_cons] at low
  change decide (x < 128) = true
  rw [decide_eq_true_eq,UInt8.lt_iff_toNat_lt]
  simpa using low

private theorem prefixed (c : ByteArray) (h : 1 < c.size) (lt : c.size < 56) :
    encodeBytes c = .ok ⟨(UInt8.ofNat (128+c.size) :: c.data.toList).toArray⟩ := by
  have many : isSingleLowByte c = false := by simp [isSingleLowByte,show c.size ≠ 1 by omega]
  rw [encodeBytes,many,ite_eq_right (by decide),lengthPrefix,ite_eq_left lt]
  rfl

set_option maxHeartbeats 900000 in
theorem packedAux (n v f : Nat) (hn : n ≤ 10) (hv : v < 16^n) (hf : f = 0 ∨ f = 2) :
    ∃ b, encodeBytes (nibbleListToCompact (digits n v) (decide (f = 2))) = .ok b ∧
      ofBE b.data.toList = output v f n ∧ b.size = length n := by
  let c := nibbleListToCompact (digits n v) (decide (f = 2))
  obtain ⟨hs,hw⟩ := compactFacts hv hf
  change c.size = n/2+1 at hs
  change ofBE c.data.toList = compactWord v f n at hw
  change ∃ b, encodeBytes c = .ok b ∧ ofBE b.data.toList = output v f n ∧ b.size = length n
  by_cases h : n/2 = 0
  · have low : ofBE c.data.toList < 128 := by
      rw [hw,compactWord,h]
      have cases : n = 0 ∨ n = 1 := by omega
      rcases cases with rfl|rfl <;> omega
    rw [encodeBytes,one c (by omega) low,ite_eq_left rfl]
    refine ⟨c,rfl,?_,?_⟩
    · simp [hw,compactWord,output,header,h]
    · simp [length,hs,h]
  · rw [prefixed c (by omega) (by omega)]
    refine ⟨_,rfl,?_,?_⟩
    · change ofBE (UInt8.ofNat (128+c.size) :: c.data.toList) = _
      rw [ofBE_cons,show (UInt8.ofNat (128+c.size)).toNat = 128+c.size from Nat.mod_eq_of_lt (by omega),
        show c.data.toList.length = c.size from Array.length_toList,hw,hs,output,header,ite_eq_right h,
        compactWord,Nat.pow_succ,show 128+(n/2+1) = 129+n/2 by omega]
      simp only [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.add_assoc]
    · simp only [ByteArray.size,List.size_toArray,List.length_cons,Array.length_toList]
      change c.size+1 = _
      simp [hs,length,h]

theorem packed (he : Entry m a) :
    ∃ b, ref m a = .ok b ∧ ofBE b.data.toList = output (value m a) (flag m a) (size m a) ∧
      b.size = length (size m a) :=
  packedAux _ _ _ (countBound he) (sliceLt _ _ (countBound he)) he.mode

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, readable m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.TrieHp
