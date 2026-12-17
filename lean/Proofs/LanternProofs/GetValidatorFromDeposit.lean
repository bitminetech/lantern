import LanternReference.GetValidatorFromDeposit
import LanternReference.GetMaxPayloadGasLimit

namespace Lantern.Reference.GetValidatorFromDeposit

open Lantern.Models Lantern.Contract
open EthLib.Consensus (Validator getValidatorFromDeposit withdrawalMaxEffectiveBalance getMaxEffectiveBalance)

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
variable {m b f : Memory} {a : Args} {i j k p n : Nat}

def modern (a : Args) : Bool := decide (.pectra ≤ forkToEthLib a.fork)
def tag (m : Memory) (a : Args) := m (addr a.credentials)
def cap (p : Bool) := if p then 2048 else 32
def limit (m : Memory) (a : Args) := if tag m a = 2 then cap (modern a) else 32
def amount (m : Memory) (a : Args) := u64At m a.amount
def units (m : Memory) (a : Args) := amount m a / 1000000000
def balance (m : Memory) (a : Args) := min (units m a) (limit m a) * 1000000000

theorem balance_lt (m : Memory) (a : Args) : balance m a < 2^64 := by
  unfold balance limit cap
  repeat' split
  all_goals omega

private theorem round (x y : Nat) (hx : x < 2^64) (hy : y ≤ 2048) :
    min (UInt64.ofNat x - UInt64.ofNat x % 1000000000) (UInt64.ofNat (y * 1000000000)) =
      UInt64.ofNat (min (x / 1000000000) y * 1000000000) := by
  apply UInt64.toNat_inj.mp
  have h : x % 1000000000 ≤ x := Nat.mod_le _ _
  have r : x - x % 1000000000 = x / 1000000000 * 1000000000 := by omega
  have mn (a b : UInt64) : (min a b).toNat = min a.toNat b.toNat := by
    change (if a ≤ b then a else b).toNat = _
    rw [Nat.min_def];by_cases h : a ≤ b
    · rw [ite_eq_left h,ite_eq_left (UInt64.le_iff_toNat_le.mp h)]
    · rw [ite_eq_right h,ite_eq_right (mt UInt64.le_iff_toNat_le.mpr h)]
  simp only [mn,UInt64.toNat_sub,UInt64.toNat_mod,UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt hx,show (1000000000 : UInt64).toNat = 1000000000 by decide]
  rw [Nat.mod_eq_of_lt (by omega : y*1000000000 < 2^64)]
  have hs : 2^64 - x%1000000000 + x = 2^64 + (x - x%1000000000) := by omega
  rw [hs,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega : x-x%1000000000 < 2^64),r]
  rw [Nat.mod_eq_of_lt (by omega : min (x / 1000000000) y * 1000000000 < 2^64)]
  omega

theorem effective (m : Memory) (a : Args) : (ref m a).effectiveBalance = UInt64.ofNat (balance m a) := by
  let cfg := GetMaxEffectiveBalance.toEthLibPreset a.preset
  let v : Validator := { ref m a with effectiveBalance := 0 }
  have inc : cfg.EFFECTIVE_BALANCE_INCREMENT = 1000000000 := by
    unfold cfg;cases a.preset <;> decide
  have normal : cfg.MAX_EFFECTIVE_BALANCE = 32000000000 := by
    unfold cfg;cases a.preset <;> decide
  have small : cfg.MIN_ACTIVATION_BALANCE = 32000000000 := by
    unfold cfg;cases a.preset <;> decide
  have large : cfg.MAX_EFFECTIVE_BALANCE_ELECTRA = 2048000000000 := by
    unfold cfg;cases a.preset <;> decide
  have check : EthLib.Consensus.hasCompoundingWithdrawalCredential v = decide (tag m a = 2) :=
    IsCompoundingWithdrawalCredential.isCompoundingBool_eq m ⟨a.credentials,a.out⟩
  have maxEq : withdrawalMaxEffectiveBalance cfg (forkToEthLib a.fork) v =
      UInt64.ofNat (limit m a * 1000000000) := by
    unfold withdrawalMaxEffectiveBalance getMaxEffectiveBalance limit cap modern
    rw [normal,small,large,check]
    by_cases e : .pectra ≤ forkToEthLib a.fork <;> by_cases t : tag m a = 2 <;>
      simp only [e,t,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false] <;> rfl
  change min (UInt64.ofNat (amount m a) - UInt64.ofNat (amount m a) % cfg.EFFECTIVE_BALANCE_INCREMENT)
    (withdrawalMaxEffectiveBalance cfg (forkToEthLib a.fork) v) = _
  rw [maxEq,inc]
  exact round _ _ (u64At_lt ..) (by unfold limit cap;repeat' first | split | decide)

def source (a : Args) (i : Nat) :=
  if i < 6 then a.key + 8*i else a.credentials + 8*(i-6)

def value (m : Memory) (a : Args) (i : Nat) :=
  if i < 10 then u64At m (source a i) else if i = 10 then balance m a else if i = 11 then 0 else 2^64-1

theorem value_lt (m : Memory) (a : Args) (i : Nat) : value m a i < 2^64 := by
  unfold value
  repeat' split
  · exact u64At_lt ..
  · exact balance_lt ..
  · decide
  · decide

def Inside (a : Args) (p n : Nat) : Prop :=
  (a.key ≤ p ∧ p+n ≤ a.key+48) ∨ (a.credentials ≤ p ∧ p+n ≤ a.credentials+32) ∨
  (a.amount ≤ p ∧ p+n ≤ a.amount+8)

def Mutable (a : Args) (p n : Nat) : Prop := a.out ≤ p ∧ p+n ≤ a.out+128

theorem Inside.fits (h : Inside a p n) (he : Entry m a) : Fits p n := by
  have := he.keyFit
  have := he.credFit
  have := he.amountFit
  unfold Fits at *
  unfold Inside at h
  omega

theorem Inside.rd (h : Inside a p n) (q : Address) (hq : Within p n q) : Readable a q := by
  unfold Inside at h
  unfold Readable
  unfold Within at *
  omega

theorem Mutable.fits (h : Mutable a p n) (he : Entry m a) : Fits p n := by
  have := he.outFit
  unfold Fits at *
  unfold Mutable at h
  omega

theorem Mutable.wr (h : Mutable a p n) (q : Address) (hq : Within p n q) : Writable a q := by
  unfold Mutable at h
  unfold Writable
  unfold Within at *
  omega

theorem Inside.atByte (h : Inside a p n) (he : Entry m a) (hi : i < n) :
    Readable a (addr p + addr i) := by
  apply h.rd
  have := h.fits he
  unfold Fits at this
  unfold Within
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Mutable.atByte (h : Mutable a p n) (he : Entry m a) (hi : i < n) :
    Writable a (addr p + addr i) := by
  apply h.wr
  have := h.fits he
  unfold Fits at this
  unfold Within
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem srcInside (a : Args) (hi : i < 10) : Inside a (source a i) 8 := by
  unfold Inside source
  split <;> omega

theorem outInside (a : Args) (hi : i < 16) : Mutable a (a.out+8*i) 8 := by
  unfold Mutable
  omega

theorem tagInside (a : Args) : Inside a a.credentials 8 := .inr (.inl ⟨Nat.le_refl _,by omega⟩)
theorem amountInside (a : Args) : Inside a a.amount 8 := .inr (.inr ⟨Nat.le_refl _,Nat.le_refl _⟩)

structure Prefix (m : Memory) (a : Args) (i : Nat) (b : Memory) : Prop where
  written : ∀ j < i, u64At b (a.out+8*j) = value m a j
  frame : ∀ q, ¬Writable a q → b q = m q

theorem start (m : Memory) (a : Args) : Prefix m a 0 m :=
  ⟨fun _ h => False.elim (by omega),fun _ _ => rfl⟩

theorem Prefix.input (h : Prefix m a i b) (he : Entry m a) (inside : Inside a p 8) :
    u64At b p = u64At m p := by
  have f := inside.fits he
  have := he.keyApart
  have := he.credApart
  have := he.amountApart
  unfold Inside at inside
  unfold Apart at *
  unfold Fits at f
  apply GetMaxPayloadGasLimit.u64At_congr
  intro j hj
  apply h.frame
  unfold Writable Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Prefix.next (h : Prefix m a i b) (he : Entry m a) (hi : i < 16)
    (w : Write b (a.out+8*i) (value m a i) f) : Prefix m a (i+1) f := by
  constructor
  · intro j hj
    by_cases eq : j = i
    · subst j;exact w.holds.2
    refine Eq.trans ?_ (h.written j (by omega))
    apply GetMaxPayloadGasLimit.u64At_congr
    intro x hx
    apply w.frame
    have := he.outFit
    unfold Fits at this
    unfold Within
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  · intro q hq
    exact (w.frame q (fun r => hq ((outInside a hi).wr q r))).trans (h.frame q hq)

theorem Prefix.copied (h : Prefix m a 16 b) (i : Nat) (hi : i < 10) (j : Nat) (hj : j < 8) :
    byteAt b (a.out+8*i+j) = byteAt m (source a i+j) := by
  have hw := h.written i (by omega)
  rw [value,ite_eq_left hi] at hw
  exact congrArg UInt8.ofBitVec (AppendPendingDeposit.eqBytes hw j hj)

theorem low (m : Memory) (a : Args) :
    UInt8.ofNat (u64At m a.credentials) = byteAt m a.credentials := by
  simpa only [u64At,Nat.mul_zero,Nat.shiftRight_zero,Nat.add_zero] using
    GetSeed.byteAt_eq_readLE_shift m a.credentials 8 0 (by decide)

theorem lowTag (m : Memory) (a : Args) :
    u64At m a.credentials % 256 = (tag m a).toNat := by
  exact congrArg UInt8.toNat (low m a)

theorem Prefix.finish (h : Prefix m a 16 f) : Post m a 0 f := by
  have key : (Vector.ofFn fun i : Fin 48 => byteAt f (a.out+i.val)) =
      (Vector.ofFn fun i : Fin 48 => byteAt m (a.key+i.val)) := by
    congr 1
    funext i
    have r := h.copied (i.val/8) (by omega) (i.val%8) (by omega)
    rw [source,ite_eq_left (by omega : i.val/8 < 6),
      show a.out+8*(i.val/8)+i.val%8 = a.out+i.val by omega,
      show a.key+8*(i.val/8)+i.val%8 = a.key+i.val by omega] at r
    exact r
  have cred : (Vector.ofFn fun i : Fin 32 => byteAt f (a.out+48+i.val)) =
      (Vector.ofFn fun i : Fin 32 => byteAt m (a.credentials+i.val)) := by
    congr 1
    funext i
    have r := h.copied (6+i.val/8) (by omega) (i.val%8) (by omega)
    rw [source,ite_eq_right (by omega : ¬6+i.val/8 < 6),
      show a.out+8*(6+i.val/8)+i.val%8 = a.out+48+i.val by omega,
      show a.credentials+8*(6+i.val/8-6)+i.val%8 = a.credentials+i.val by omega] at r
    exact r
  have bal : u64At f (a.out+80) = balance m a := h.written 10 (by decide)
  have z : u64At f (a.out+88) = 0 := h.written 11 (by decide)
  have sl : u8At f (a.out+88) = 0 := by
    have r := GetSeed.byteAt_eq_readLE_shift f (a.out+88) 8 0 (by decide)
    unfold u64At at z
    rw [z] at r
    exact congrArg UInt8.toNat r.symm
  have f1 : u64At f (a.out+96) = 2^64-1 := h.written 12 (by decide)
  have f2 : u64At f (a.out+104) = 2^64-1 := h.written 13 (by decide)
  have f3 : u64At f (a.out+112) = 2^64-1 := h.written 14 (by decide)
  have f4 : u64At f (a.out+120) = 2^64-1 := h.written 15 (by decide)
  refine ⟨⟨rfl,?_,⟨by decide,z⟩⟩,h.frame⟩
  unfold HasCompoundingWithdrawalCredential.validatorAt
  rw [key,cred,bal,sl,f1,f2,f3,f4,← effective]
  rfl

theorem sameTag {m' : Memory} (he : Entry m a) (h : ∀ q, Readable a q → m q = m' q) :
    tag m a = tag m' a := by
  apply h
  simpa only [show addr 0 = 0#64 from rfl,BitVec.add_zero] using
    (tagInside a).atByte he (i := 0) (by decide)

theorem sameAmount {m' : Memory} (he : Entry m a) (h : ∀ q, Readable a q → m q = m' q) :
    amount m a = amount m' a := by
  apply GetMaxPayloadGasLimit.u64At_congr
  intro i hi
  apply h
  unfold addr;rw [BitVec.ofNat_add]
  exact (amountInside a).atByte he hi

end Lantern.Reference.GetValidatorFromDeposit
