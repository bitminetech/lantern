import LanternReference.RlpUint256
import LanternReference.GetMaxPayloadGasLimit

namespace Lantern.Proofs.RlpUint256

open Lantern.Reference Lantern.Reference.RlpUint256

variable {m m' m'' : Memory} {a : Args}

structure Store (before after : Memory) (p v : Nat) : Prop where
  value : HoldsU64 after p v
  outside : ∀ q, ¬Within p 8 q → after q = before q

theorem outFit (he : Entry m a) {d : Nat} (h : d+8 ≤ 48) : Fits (a.out+d) 8 := by
  have := he.outFits
  unfold Fits at *
  omega

theorem inOut {d : Nat} (h : d+8 ≤ 48) (q : Address) (hw : Within (a.out+d) 8 q) :
    writable m a q := by
  unfold writable Within at *
  omega

theorem inWord (he : Entry m a) {d j : Nat} (h : d+8 ≤ 48) (hj : j < 8) :
    writable m a (addr (a.out+d)+addr j) :=
  RlpHeader.inside he.outFits h hj

theorem out0 (he : Entry m a) : Fits a.out 8 := outFit he (d := 0) (by decide)

def Framed (m : Memory) (a : Args) (mem : Memory) :=
  ∀ q, ¬writable m a q → mem q = m q

theorem Store.frame {d v : Nat} (h : Store m' m'' (a.out+d) v) (le : d+8 ≤ 48)
    (fr : Framed m a m') : Framed m a m'' :=
  fun q hq => (h.outside q (fun w => hq (inOut le q w))).trans (fr q hq)



structure ByteStore (before after : Memory) (p : Nat) (v : UInt8) : Prop where
  value : after (addr p) = v.toBitVec
  outside : ∀ q, q ≠ addr p → after q = before q

variable {i v : Nat} {xs : List UInt8}

theorem portFit (he : Entry m a) (h : i ≤ 32) : port a i < 2^64 := by
  have := he.outFits
  unfold Fits at this
  unfold port
  omega

theorem inPort (he : Entry m a) (h : i ≤ 32) : writable m a (addr (port a i)) := by
  unfold writable Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (portFit he h)]
  unfold port
  omega

theorem ByteStore.push {x : UInt8} (he : Entry m a) (h : i ≤ 32) (size : xs.length = i)
    (old : Suffix a m' xs) (frame : Framed m a m')
    (store : ByteStore m' m'' (port a i) x) :
    Suffix a m'' (x :: xs) ∧ Framed m a m'' := by
  refine ⟨?_, fun q hq => (store.outside q (by
    intro eq;rw [eq] at hq;exact hq (inPort he h))).trans (frame q hq)⟩
  intro j hj
  rw [List.length_cons] at hj
  have start : 48 - (x :: xs).length = 47-i := by rw [List.length_cons];omega
  cases j with
  | zero =>
    simp only [start,Nat.add_zero,List.getElem_cons_zero]
    exact store.value
  | succ j =>
    simp only [start,List.getElem_cons_succ]
    have eq : a.out+(47-i)+(j+1) = a.out+(48-xs.length)+j := by omega
    rw [eq,store.outside]
    · exact old j (by omega)
    intro eq
    have := congrArg BitVec.toNat eq
    have fit := he.outFits
    unfold Fits at fit
    unfold port at this
    rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at this
    omega

theorem Store.preserves (he : Entry m a) (h : xs.length ≤ 33)
    (old : Suffix a m' xs) (store : Store m' m'' a.out v) : Suffix a m'' xs := by
  intro j hj
  rw [store.outside]
  · exact old j hj
  have fit := he.outFits
  unfold Fits at fit
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem cursorLt (h : i ≤ 32) : cursor i < 2^64 := by
  change i+1 < 2^64
  omega

theorem publish (he : Entry m a)
    (data : Suffix a m' (UInt8.ofNat (tag (value m a)) :: octets (value m a)))
    (frame : Framed m a m')
    (store : Store m' m'' a.out (cursor (digits (value m a)))) :
    result m a 0 m'' ∧ Framed m a m'' := by
  refine ⟨finished store.value (store.preserves he ?_ data),
    store.frame (d := 0) (by decide) frame⟩
  rw [List.length_cons,octets_length]
  have := digitsLe m a
  omega

theorem portNext (a : Args) (h : i < 32) :
    addr (port a i) - 1 = addr (port a (i+1)) := by
  rw [show port a i = port a (i+1)+1 by unfold port;omega,
    show addr (port a (i+1)+1) = addr (port a (i+1)) + 1 from BitVec.ofNat_add ..]
  exact BitVec.add_sub_cancel ..

theorem cursorNext (i : Nat) : addr (cursor i)+1 = addr (cursor (i+1)) :=
  (BitVec.ofNat_add ..).symm

theorem sourceByte (he : Entry m a) (fr : Framed m a m') (hi : i < 32) :
    (m' (addr (a.view+i))).zeroExtend 64 = addr (digit (value m a) i) := by
  have outside : ¬writable m a (addr (a.view+i)) := by
    have h := readByte he hi
    have dis := he.apart
    unfold readable writable Within Apart at *
    omega
  rw [fr _ outside]
  have eq := congrArg UInt8.toBitVec (digitEq m a hi)
  change m (addr (a.view+i)) = _ at eq
  rw [eq]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.zeroExtend,digit,BitVec.toNat_setWidth]

end Lantern.Proofs.RlpUint256
