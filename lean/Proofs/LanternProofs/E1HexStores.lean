import LanternReference.E1Hex

namespace Lantern.Proofs.E1Hex

open Lantern.Reference Lantern.Reference.E1Hex

variable {m m' m'' : Memory} {a : Args} {i j : Nat}

def Framed (m : Memory) (a : Args) (mem : Memory) :=
  ∀ q, ¬writable m a q → mem q = m q

theorem sourceByte (he : Entry m a) (fr : Framed m a m') (hi : i < a.count) :
    (m' (addr (a.view+i))).zeroExtend 64 = octet m a i := by
  have outside : ¬writable m a (addr (a.view+i)) := by
    have h := he.viewFits
    have dis := he.apartView
    unfold Fits at h
    unfold writable Within Apart at *
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  rw [fr _ outside]

theorem inPort (he : Entry m a) (h : j < 2*a.count) :
    writable m a (addr (a.out+j)) := by
  have := he.outFits
  unfold Fits at this
  unfold writable Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

structure ByteStore (before after : Memory) (p : Nat) (v : Address) : Prop where
  value : after (addr p) = v.setWidth 8
  outside : ∀ q, q ≠ addr p → after q = before q

theorem ByteStore.frame {v : Address} (he : Entry m a) (h : j < 2*a.count) (fr : Framed m a m')
    (st : ByteStore m' m'' (a.out+j) v) : Framed m a m'' :=
  fun p hp => (st.outside p (fun eq => hp (eq.symm ▸ inPort he h))).trans (fr p hp)

def Done (m : Memory) (a : Args) (mem : Memory) (n : Nat) :=
  ∀ i, i < n → [mem (addr (a.out+2*i)),mem (addr (a.out+2*i+1))] =
    (ref m a i).map (fun c => BitVec.ofNat 8 c.toNat)

theorem pair {mid : Memory} (he : Entry m a) (hi : i < a.count) (old : Done m a m' i)
    (first : ByteStore m' mid (a.out+2*i) (ascii (high (octet m a i))))
    (last : ByteStore mid m'' (a.out+(2*i+1)) (ascii (low (octet m a i)))) :
    Done m a m'' (i+1) := by
  have fit := he.outFits
  unfold Fits at fit
  have ne (p q : Nat) (lt : p < q) (le : q < 2^64) : addr p ≠ addr q := by
    intro eq
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt le] at eq
    omega
  intro j hj
  by_cases eq : j = i
  · subst j
    rw [Nat.add_assoc,last.value,last.outside _ (ne _ _ (by omega) (by omega)),first.value]
    exact digitPair _
  · rw [last.outside _ (ne _ _ (by omega) (by omega)),last.outside _ (ne _ _ (by omega) (by omega)),
      first.outside _ (ne _ _ (by omega) (by omega)),first.outside _ (ne _ _ (by omega) (by omega))]
    exact old j (by omega)

end Lantern.Proofs.E1Hex
