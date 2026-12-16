import LanternReference.SeenAddKey
import LanternReference.ProduceCopyBits

namespace Lantern.Reference.SeenProbe

open ProduceCopyBits (Write inRange)
open SeenKeyRoom (readWord readWord_nat)

variable {m f g : Memory} {a : Args} {h : Address} {i j k n v : Nat}

def dest (m : Memory) (a : Args) := row m a (count m a)

theorem Entry.destBounds (he : Entry .add m a) :
    a.seen+112 ≤ keys m a ∧ keys m a ≤ dest m a ∧ dest m a+32 ≤ a.seen+a.extent := by
  obtain ⟨lo,hi,_,hi',_⟩ := he.bounds
  have room := (he.room rfl).2
  unfold dest row at *
  omega

theorem Entry.destFit (he : Entry .add m a) : Fits (dest m a) 32 := by
  have := he.destBounds
  have := he.geom.extentFits
  unfold Fits at *
  omega

theorem Entry.destAligned (he : Entry .add m a) : dest m a % 8 = 0 := by
  have := he.geom.keysAligned
  have := he.geom.baseAligned
  unfold dest row keys
  omega

theorem Entry.destByte (he : Entry .add m a) (hj : j+8 ≤ 32) {q : Address}
    (hq : Within (dest m a+j) 8 q) : Writable .add a q := by
  have := he.destBounds
  change Within a.seen a.extent q
  unfold Within at *
  omega

theorem Entry.destWord (he : Entry .add m a) (hj : j+8 ≤ 32) :
    Fits (dest m a+j) 8 := by
  have := he.destFit
  unfold Fits at *
  omega

theorem Entry.counterFit (he : Entry .add m a) : Fits (a.seen+16) 8 := by
  have := he.geom.extentFits
  have fixed : 112 ≤ a.extent := he.geom.fixedFits
  unfold Fits at *
  omega

theorem Entry.counterByte (he : Entry .add m a) {q : Address}
    (hq : Within (a.seen+16) 8 q) : Writable .add a q :=
  (he.header (by decide : 16+8 ≤ 112) hq).elim id (fun _ => by
    have fixed : 112 ≤ a.extent := he.geom.fixedFits
    change Within a.seen a.extent q
    unfold Within at *
    omega)

theorem Entry.indexByte (he : Entry .add m a) {q : Address} (hq : Within (cell m a h) 4 q) :
    Writable .add a q := by
  have := he.cellBounds h
  have := he.destBounds
  change Within a.seen a.extent q
  unfold Within at *
  omega

theorem Entry.countBound (he : Entry .add m a) : count m a+1 < 2^32 := by
  have := he.bounds.2.2.2.2
  omega

theorem dest_eq (m : Memory) (a : Args) :
    addr (dest m a) = addr (keys m a) + (addr (count m a) <<< 5) := by
  unfold dest row addr
  rw [BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.shiftLeft_eq_mul_twoPow]
  rfl

structure Copy (m : Memory) (a : Args) (f : Memory) (n : Nat) : Prop where
  upto : ∀ j, j+8 ≤ n → j % 8 = 0 → u64At f (dest m a+j) = u64At m (a.key+j)
  frame : ∀ p, ¬Within (dest m a) n p → f p = m p

theorem Copy.zero (m : Memory) (a : Args) : Copy m a m 0 :=
  ⟨by intros; omega,fun _ _ => rfl⟩

theorem wordCongr {p : Nat} (fit : Fits p 8)
    (same : ∀ q, Within p 8 q → f q = m q) :
    u64At f p = u64At m p :=
  GetMaxPayloadGasLimit.readLE_congr fun _ hj => same _ (inRange fit hj)

theorem Copy.source (c : Copy m a f n) (he : Entry .add m a) (le : n+8 ≤ 32) :
    u64At f (a.key+n) = u64At m (a.key+n) := by
  have hk := he.keyFit
  have ha := (he.room rfl).1
  have := he.destBounds
  unfold Fits at hk
  unfold Apart at ha
  apply wordCongr (by unfold Fits;omega)
  intro q hq
  exact c.frame q (by unfold Within at *;omega)

theorem Copy.extend (c : Copy m a f n) (he : Entry .add m a)
    (al : n % 8 = 0) (le : n+8 ≤ 32)
    (w : Write f (dest m a+n) (u64At m (a.key+n)) g) : Copy m a g (n+8) := by
  constructor
  · intro j hj hj8
    by_cases h : j = n
    · subst j;exact w.holds.2
    have lo : j+8 ≤ n := by omega
    refine (wordCongr (he.destWord (by omega : j+8 ≤ 32)) ?_).trans (c.upto j lo hj8)
    intro q hq
    exact w.frame q (by unfold Within at *;omega)
  · intro q hq
    exact (w.frame q (by unfold Within at *;omega)).trans (c.frame q (by unfold Within at *;omega))

structure WriteIndex (m : Memory) (p v : Nat) (f : Memory) : Prop where
  value : u32At f p = v
  frame : ∀ q, ¬Within p 4 q → f q = m q

theorem decodeCongr {p q : Nat} (hw : ∀ j, j+8 ≤ 32 → j % 8 = 0 →
    u64At f (p+j) = u64At m (q+j)) : decode f p = decode m q := by
  simp only [decode,Key.mk.injEq,← UInt64.toNat_inj,readWord_nat]
  exact ⟨hw 0 (by decide) (by decide),hw 8 (by decide) (by decide),
    hw 16 (by decide) (by decide),hw 24 (by decide) (by decide)⟩

theorem finishInsert {u : Memory} (he : Entry .add m a) (p : Seek .add m a (start m a) n h v)
    (c : Copy m a f 32)
    (w : Write f (a.seen+16) (count m a+1) g)
    (x : WriteIndex g (cell m a h) (count m a+1) u) : Post .add m a 0 u := by
  have db := he.destBounds
  have raw := db
  unfold dest at raw
  have cb := he.cellBounds h
  have fit := he.geom.extentFits
  unfold Fits at fit
  have frame (q) (hq : ¬Changes m a h q) : u q = m q := by
    unfold Changes at hq
    exact (x.frame q (fun a => hq (.inr (.inr a)))).trans
      ((w.frame q (fun a => hq (.inl a))).trans (c.frame q (fun a => hq (.inr (.inl a)))))
  have cw : HoldsU64 u (a.seen+16) (count m a+1) :=
    ⟨w.holds.1,(wordCongr he.counterFit (fun q hq => x.frame q (by unfold Within at *;omega))).trans w.holds.2⟩
  have ke : keys u a = keys m a := by
    unfold keys
    exact congrArg _ (wordCongr (by unfold Fits;omega : Fits (a.seen+8) 8)
      (fun q hq => frame q (by unfold Changes Within at *;omega)))
  have old (i : Nat) (hi : i < count m a) : keyAt u a i = keyAt m a i := by
    simp only [keyAt,row,ke]
    apply decodeCongr
    intro j hj _
    unfold dest row at db
    refine wordCongr (by unfold Fits;omega) (fun q hq => frame q ?_)
    unfold Changes row Within at *
    omega
  have last : keyAt u a (count m a) = query m a := by
    simp only [keyAt,row,ke,query]
    apply decodeCongr
    intro j hj al
    refine (wordCongr (he.destWord hj) ?_).trans (c.upto j hj al)
    intro q hq
    exact (x.frame q (by unfold Within at *;omega)).trans (w.frame q (by unfold Within at *;omega))
  have ce : count u a = count m a+1 := cw.2
  have mem : members u a = members m a ++ [query m a] := by
    rw [members,members,ce,List.range_succ,List.map_append,List.map_singleton,last]
    exact congrArg (· ++ [query m a]) (List.map_congr_left fun i hi => old i (List.mem_range.mp hi))
  refine ⟨⟨rfl,cw,mem,n,h,p.add.1,p.add.2.1,x.value,frame⟩,?_⟩
  intro q hq
  exact frame q (fun ch => hq (ch.elim he.counterByte
    (fun alt => alt.elim (fun h' => by change Within a.seen a.extent q;unfold Within at *;omega)
      (fun hc => he.indexByte hc))))

theorem holdsIndex (val : BitVec 32) {p : Nat} (byte : ∀ i, i < 4 →
    f (addr (p+i)) = val.extractLsb' (8*i) 8) : u32At f p = val.toNat := by
  have atByte (i) (hi : i < 4) : (byteAt f (p+i)).toNat =
      (val.toNat / 2^(8*i)) % 256 := by
    change (f (addr (p+i))).toNat = _
    rw [byte i hi,BitVec.extractLsb',BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow]
  change (byteAt f (p+0)).toNat + 256 * ((byteAt f (p+1)).toNat +
    256 * ((byteAt f (p+2)).toNat + 256 * ((byteAt f (p+3)).toNat + 256 * 0))) = _
  rw [atByte 0 (by decide),atByte 1 (by decide),atByte 2 (by decide),atByte 3 (by decide)]
  have := val.isLt
  omega

end Lantern.Reference.SeenProbe
