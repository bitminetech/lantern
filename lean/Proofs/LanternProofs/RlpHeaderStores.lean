import LanternReference.RlpHeader
import LanternReference.GetMaxPayloadGasLimit

namespace Lantern.Proofs.RlpHeader

open Lantern.Reference Lantern.Reference.RlpHeader

variable {m m' m'' : Memory} {a : Args}

structure Store (before after : Memory) (p v : Nat) : Prop where
  value : HoldsU64 after p v
  outside : ∀ q, ¬Within p 8 q → after q = before q

theorem outFit (he : Entry m a) {d : Nat} (h : d+8 ≤ 24) : Fits (a.out+d) 8 := by
  have := he.outFits
  unfold Fits at *
  omega

theorem inOut {d : Nat} (h : d+8 ≤ 24) (q : Address) (hw : Within (a.out+d) 8 q) :
    writable m a q := by
  unfold writable Within at *
  omega

theorem inWord (he : Entry m a) {d j : Nat} (h : d+8 ≤ 24) (hj : j < 8) :
    writable m a (addr (a.out+d)+addr j) :=
  inside he.outFits h hj

theorem out0 (he : Entry m a) : Fits a.out 8 := outFit he (d := 0) (by decide)

def Framed (m : Memory) (a : Args) (mem : Memory) :=
  ∀ q, ¬writable m a q → mem q = m q

theorem Store.frame {d v : Nat} (h : Store m' m'' (a.out+d) v) (le : d+8 ≤ 24)
    (fr : Framed m a m') : Framed m a m'' :=
  fun q hq => (h.outside q (fun w => hq (inOut le q w))).trans (fr q hq)



structure ByteStore (before after : Memory) (p : Nat) (v : UInt8) : Prop where
  value : after (addr p) = v.toBitVec
  outside : ∀ q, q ≠ addr p → after q = before q

variable {i v : Nat} {xs : List UInt8}

theorem portFit (he : Entry m a) (h : i ≤ 8) : port a i < 2^64 := by
  have := he.outFits
  unfold Fits at this
  unfold port
  omega

theorem inPort (he : Entry m a) (h : i ≤ 8) : writable m a (addr (port a i)) := by
  unfold writable Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (portFit he h)]
  unfold port
  omega

theorem ByteStore.push {x : UInt8} (he : Entry m a) (h : i ≤ 8) (size : xs.length = i)
    (old : Suffix a m' xs) (frame : Framed m a m')
    (store : ByteStore m' m'' (port a i) x) :
    Suffix a m'' (x :: xs) ∧ Framed m a m'' := by
  refine ⟨?_, fun q hq => (store.outside q (by
    intro eq;rw [eq] at hq;exact hq (inPort he h))).trans (frame q hq)⟩
  intro j hj
  rw [List.length_cons] at hj
  have start : 24 - (x :: xs).length = 23-i := by rw [List.length_cons];omega
  cases j with
  | zero =>
    simp only [start,Nat.add_zero,List.getElem_cons_zero]
    exact store.value
  | succ j =>
    simp only [start,List.getElem_cons_succ]
    have eq : a.out+(23-i)+(j+1) = a.out+(24-xs.length)+j := by omega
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

theorem Store.preserves (he : Entry m a) (h : xs.length ≤ 9)
    (old : Suffix a m' xs) (store : Store m' m'' a.out v) : Suffix a m'' xs := by
  intro j hj
  rw [store.outside]
  · exact old j hj
  have fit := he.outFits
  unfold Fits at fit
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem cursorLt (forward : Bool) (h : i ≤ 8) : cursor forward i < 2^64 := by
  unfold cursor
  split <;> omega

theorem publish {forward : Bool} (he : Entry m a)
    (data : Suffix a m' (UInt8.ofNat (tag (base m a) (len m a)) :: octets (len m a)))
    (frame : Framed m a m')
    (store : Store m' m'' a.out (cursor forward (digits (len m a)))) :
    result forward m a 0 m'' ∧ Framed m a m'' := by
  refine ⟨finished he store.value (store.preserves he ?_ data),
    store.frame (d := 0) (by decide) frame⟩
  rw [List.length_cons,octets_length]
  have := digitsLe m a
  omega

theorem portNext (a : Args) (h : i < 8) :
    addr (port a i) - 1 = addr (port a (i+1)) := by
  rw [show port a i = port a (i+1)+1 by unfold port;omega,
    show addr (port a (i+1)+1) = addr (port a (i+1)) + 1 from BitVec.ofNat_add ..]
  exact BitVec.add_sub_cancel ..

theorem cursorNext (f : Bool) (h : i < 8) :
    (if f then addr (cursor f i)+1 else addr (cursor f i)-1) = addr (cursor f (i+1)) := by
  cases f
  · change addr (23-i) - 1 = addr (23-(i+1))
    rw [show 23-i = 23-(i+1)+1 by omega,
      show addr (23-(i+1)+1) = addr (23-(i+1)) + 1 from BitVec.ofNat_add ..]
    exact BitVec.add_sub_cancel ..
  · exact (BitVec.ofNat_add ..).symm

theorem shiftOctet (hv : v < 2^64) : addr v >>> 8 = addr (v/256) := by
  rw [← BitVec.toNat_inj,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hv,Nat.mod_eq_of_lt (by omega),Nat.shiftRight_eq_div_pow]

end Lantern.Proofs.RlpHeader
