import LanternReference.NodeEnrPair

namespace Lantern.Reference.NodeEnrPair

open Lantern.Models

def Covers (a : Args) (p n : Nat) :=
  ∀ j < n, Readable a (addr p + addr j)

variable {a : Args} {m t : Memory} {i j n : Nat}

theorem cover {p b sz : Nat} (range : Fits b sz) (lo : b ≤ p) (hi : p+n ≤ b+sz)
    (sub : ∀ q, Within b sz q → Readable a q) : Covers a p n := by
  intro k hk
  apply sub
  unfold Within
  unfold Fits at range
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem pairsRead (h : Entry m a) : Covers a (a.enr+128) 8 :=
  cover h.enrFit (by omega) (by omega) fun _ r => .inl r

theorem lengthRead (h : Entry m a) : Covers a a.query 8 :=
  cover h.queryFit (by omega) (by omega) fun _ r => .inr (.inr r)

theorem rowRead (h : Entry m a) (hi : i < a.count) {p : Nat}
    (lo : row a i ≤ p) (endp : p+n ≤ row a i+24) : Covers a p n := by
  have := h.pairBound
  unfold row at *
  exact cover h.enrFit (by omega) (by omega) fun _ r => .inl r

theorem keyRead (h : Entry m a) (hi : i < a.count) (hj : j < keyLen m a i) :
    Covers a (keyPtr m a i+j) 1 := by
  have := h.keys _ hi
  unfold keyPtr
  exact cover h.bytesFit (by omega) (by omega) fun _ r => .inr (.inl r)

theorem queryRead (h : Entry m a) (hj : j < a.len) : Covers a (a.query+8+j) 1 := by
  have := h.shortKey
  exact cover h.queryFit (by omega) (by omega) fun _ r => .inr (.inr r)

theorem Covers.one {p : Nat} (h : Covers a p 1) : Readable a (addr p) := by
  simpa [addr] using h 0 (by decide)

theorem Covers.eq (hm : ∀ p, Readable a p → m p = t p) {p : Nat} (h : Covers a p n) :
    readLE m p n = readLE t p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have first := h 0 (by omega)
    rw [show addr 0 = 0#64 from rfl,BitVec.add_zero] at first
    rw [readLE,readLE,byteAt,byteAt,hm _ first,ih]
    intro j hj
    rw [← BitVec.ofNat_add,Nat.add_assoc,BitVec.ofNat_add]
    exact h _ (by omega)

structure PublicRow (m t : Memory) (a : Args) (i : Nat) : Prop where
  len : keyLen m a i = keyLen t a i
  ptr : keyPtr m a i = keyPtr t a i
  kindEq : kind m a i = kind t a i
  cmp : ∀ j < a.len, keyLen m a i = a.len → (hit m a i j ↔ hit t a i j)

theorem publicRow (he : Entry m a) (hm : ∀ p, Readable a p → m p = t p) (hi : i < a.count) :
    PublicRow m t a i := by
  have eq : keyPtr m a i = keyPtr t a i := by
    unfold keyPtr keyOff u32At
    rw [Covers.eq hm (rowRead (n := 4) he hi (Nat.le_refl _) (by omega))]
  refine ⟨Covers.eq hm (rowRead he hi (by omega) (by omega)),eq,
    Covers.eq hm (rowRead he hi (by omega) (by omega)),?_⟩
  intro j hj len
  unfold hit
  rw [hm _ (keyRead he hi (len.symm ▸ hj)).one,hm _ (queryRead he hj).one,eq]

theorem PublicRow.matchEq (h : PublicRow m t a i) (len : keyLen m a i = a.len) :
    matchesAt m a i a.len = matchesAt t a i a.len := by
  apply Bool.eq_iff_iff.mpr
  rw [matches_iff,matches_iff]
  exact forall_congr' fun j => forall_congr' fun hj => h.cmp j hj len

theorem u32Bound (m : Memory) (p : Nat) : u32At m p < 2^64 :=
  Nat.lt_trans (U256Lo.readLE_lt _ _ 4) (by decide)

theorem keyFits (he : Entry m a) (i : Nat) :
    keyOff m a i < 2^64 ∧ keyLen m a i < 2^64 ∧ kind m a i < 2^64 ∧
    a.len < 2^64 ∧ a.count < 2^64 :=
  ⟨u32Bound _ _,u32Bound _ _,u32Bound _ _,by have := he.shortKey;omega,by have := he.pairBound;omega⟩

end Lantern.Reference.NodeEnrPair
