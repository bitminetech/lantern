import LanternReference.SeenAddBits

namespace Lantern.Reference.SeenAddBits

open ProduceCopyBits (Write inRange)
open SeenKeyRoom (readWord readWord_nat)

variable {m f g : Memory} {a : Args} {i j k n v : Nat}

theorem Entry.destBounds (he : Entry m a) :
    a.seen+112 ≤ table m a ∧ table m a ≤ dest m a ∧ dest m a+320 ≤ a.seen+a.extent := by
  have g := he.geom
  have room := he.room
  have u : 112 ≤ u64At m (a.seen+80) := g.fixedBeforeIndex
  have v := g.indexFits
  have w := g.keysFit
  have x := g.blocksFit
  have y := g.rootsFit
  have z := g.headersFit
  unfold dest table at *
  omega

theorem Entry.destFit (he : Entry m a) : Fits (dest m a) 320 := by
  have := he.destBounds
  have := he.geom.extentFits
  unfold Fits at *
  omega

theorem Entry.destAligned (he : Entry m a) : dest m a % 8 = 0 := by
  have := he.geom.bitsAligned
  have := he.geom.baseAligned
  unfold dest table
  omega

theorem Entry.destByte (he : Entry m a) (hj : j+8 ≤ 320) {q : Address}
    (hq : Within (dest m a+j) 8 q) : Writable a q := by
  have := he.destBounds
  change Within a.seen a.extent q
  unfold Within at *
  omega

theorem Entry.destWord (he : Entry m a) (hj : j+8 ≤ 320) :
    Fits (dest m a+j) 8 := by
  have := he.destFit
  unfold Fits at *
  omega

theorem Entry.counterFit (he : Entry m a) : Fits (a.seen+32) 8 := by
  have := he.geom.extentFits
  have fixed : 112 ≤ a.extent := he.geom.fixedFits
  unfold Fits at *
  omega


theorem Entry.countBound (he : Entry m a) : count m a+1 < 2^64 := by
  have := he.destFit
  unfold Fits dest at *
  omega

theorem Entry.counterByte (he : Entry m a) {q : Address}
    (hq : Within (a.seen+32) 8 q) : Writable a q := by
  have := he.destBounds
  unfold Writable Within at *
  omega

theorem Entry.affected (he : Entry m a) {q : Address} (c : Changes m a q) :
    Writable a q := by
  have := he.destBounds
  unfold Changes Writable Within at *
  omega

theorem Entry.byteFit (he : Entry m a) (h : i < 256) : dest m a+64+i < 2^64 := by
  have := he.destFit
  unfold Fits at *
  omega

theorem Entry.byteOut (he : Entry m a) (h : i < 256) :
    Writable a (addr (dest m a+64+i)) := by
  apply he.affected
  right
  rw [Nat.add_assoc]
  exact inRange he.destFit (by omega)


theorem Entry.header (he : Entry m a) {j : Nat} (le : j+8 ≤ 112)
    {p : Address} (hw : Within (a.seen+j) 8 p) : Readable a p := by
  left
  have g : 112 ≤ a.extent := he.geom.fixedFits
  unfold Within at *
  omega

theorem Entry.bitsByte (he : Entry m a) (hj : j < span a) :
    Readable a (addr (a.bits+j)) :=
  Or.inr (Or.inr (Or.inr (ProduceCopyBits.inRange he.bitsFit hj)))

theorem Entry.spanEq (he : Entry m a) :
    (addr (u64At m (a.selector+24)) + 7) >>> (3 : Nat) = addr (span a) := by
  have := he.limit
  rw [he.sizeEq,show addr a.size + 7 = addr (a.size+7) by unfold addr;rw [BitVec.ofNat_add]; rfl]
  exact ProduceCopyBits.octetIndex (by omega)

theorem dest_eq (m : Memory) (a : Args) :
    addr (dest m a) = addr (table m a) + addr (count m a)*320 := by
  unfold dest addr
  rw [BitVec.ofNat_add,BitVec.ofNat_mul]
  rfl

structure Header (m : Memory) (a : Args) (f : Memory) (n : Nat) : Prop where
  counter : HoldsU64 f (a.seen+32) (count m a+1)
  upto : ∀ j, j+8 ≤ n → j % 8 = 0 → u64At f (dest m a+j) = u64At m (source a j)
  frame : ∀ p, ¬Changes m a p → f p = m p

theorem Header.start (w : Write m (a.seen+32) (count m a+1) f) : Header m a f 0 :=
  ⟨w.holds,by intros;omega,fun p q => w.frame p (fun h => q (.inl h))⟩

theorem wordCongr {p : Nat} (fit : Fits p 8)
    (same : ∀ q, Within p 8 q → f q = m q) : u64At f p = u64At m p :=
  GetMaxPayloadGasLimit.readLE_congr fun _ hj => same _ (inRange fit hj)

theorem Entry.sourceInfo (he : Entry m a) (al : n % 8 = 0) (le : n+8 ≤ 64) :
    Fits (source a n) 8 ∧ Apart (source a n) 8 a.seen a.extent := by
  have := he.selFit
  have := he.rootFit
  have := he.sepSel
  have := he.sepRoot
  unfold Fits Apart source at *
  by_cases h : n = 0
  · simp only [ite_eq_left h];omega
  by_cases lt : n < 40 <;> simp only [ite_eq_right h,lt,ite_true,ite_false] <;> omega

theorem Header.read (c : Header m a f n) (he : Entry m a)
    (al : n % 8 = 0) (le : n+8 ≤ 64) :
    u64At f (source a n) = u64At m (source a n) := by
  obtain ⟨fit,sep⟩ := he.sourceInfo al le
  apply wordCongr fit
  intro p hp
  apply c.frame
  intro ch
  have w := he.affected ch
  unfold Writable Within Apart at *
  omega

theorem Header.extend (c : Header m a f n) (he : Entry m a)
    (al : n % 8 = 0) (le : n+8 ≤ 64)
    (w : Write f (dest m a+n) (u64At m (source a n)) g) : Header m a g (n+8) := by
  have db := he.destBounds
  constructor
  · refine ⟨c.counter.1,(wordCongr he.counterFit ?_).trans c.counter.2⟩
    intro q hq
    exact w.frame q (by unfold Within at *;omega)
  · intro j hj hj8
    by_cases h : j = n
    · subst j;exact w.holds.2
    refine (wordCongr (he.destWord (by omega : j+8 ≤ 320)) ?_).trans (c.upto j (by omega) hj8)
    intro q hq
    exact w.frame q (by unfold Within at *;omega)
  · intro q hq
    exact (w.frame q (by unfold Changes Within at *;omega)).trans (c.frame q hq)

structure Filled (m : Memory) (a : Args) (f : Memory) (i : Nat) : Prop where
  header : Header m a f 64
  bytes : ∀ j < i, f (addr (dest m a+64+j)) = payload m a j

theorem Filled.read (c : Filled m a f i) (he : Entry m a) (hi : i < span a) :
    f (addr (a.bits+i)) = payload m a i := by
  rw [payload,ite_eq_left hi]
  apply c.header.frame
  intro ch
  have w := he.affected ch
  have b := inRange he.bitsFit hi
  have sep := he.sepBits
  unfold Writable Apart Within at *
  omega

theorem Filled.extend (c : Filled m a f i) (he : Entry m a) (hi : i < 256)
    (val : g (addr (dest m a+64+i)) = payload m a i)
    (rest : ∀ q, q ≠ addr (dest m a+64+i) → g q = f q) : Filled m a g (i+1) := by
  have db := he.destBounds
  have eq : (addr (dest m a+64+i)).toNat = dest m a+64+i := by
    rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (he.byteFit hi)]
  refine ⟨⟨⟨c.header.counter.1,(wordCongr he.counterFit ?_).trans c.header.counter.2⟩,?_,?_⟩,?_⟩
  · intro q hq
    exact rest q (by intro h;subst q;unfold Within at *;omega)
  · intro j hj al
    refine (wordCongr (he.destWord (by omega : j+8 ≤ 320)) ?_).trans (c.header.upto j hj al)
    intro q hq
    exact rest q (by intro h;subst q;unfold Within at *;omega)
  · intro q hq
    exact (rest q (by intro h;subst q;unfold Changes Within at *;omega)).trans (c.header.frame q hq)
  · intro j hj
    by_cases h : j = i
    · subst j;exact val
    have eq' : (addr (dest m a+64+j)).toNat = dest m a+64+j := by
      rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (he.byteFit (by omega))]
    exact (rest _ (by intro e; have := congrArg BitVec.toNat e;omega)).trans (c.bytes j (by omega))

theorem Filled.finish (c : Filled m a f 256) (he : Entry m a) : Post m a 0 f := by
  refine ⟨⟨rfl,c.header.counter,?_,c.bytes,c.header.frame⟩,
    fun q hq => c.header.frame q (fun h => hq (he.affected h))⟩
  have w (j : Nat) (hj : j+8 ≤ 64) (ha : j%8 = 0) :
      readWord f (dest m a+j) = readWord m (source a j) := by
    rw [← UInt64.toNat_inj,readWord_nat,readWord_nat,c.header.upto j hj ha]
  unfold atRow ref record
  simp only [w 0 (by decide) (by decide),w 40 (by decide) (by decide),
    w 48 (by decide) (by decide),w 56 (by decide) (by decide),Record.mk.injEq,
    true_and]
  constructor
  · apply congrArg Vector.ofFn
    funext j
    rw [w _ (by omega) (by omega)]
  · rw [SeenKeyRoom.readWord_nat,show source a 56 = a.selector+24 from rfl,he.sizeEq]
    apply List.ext_getElem?
    intro j
    by_cases hj : j < a.size
    · have hu := he.limit
      have hb : j/8 < span a := by unfold span;omega
      rw [SeenSuperset.decode_bit _ _ hj,SeenSuperset.decode_bit _ _ hj]
      simp only [c.bytes _ (by omega : j/8 < 256),payload,ite_eq_left hb]
    · rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by simp;omega)]

end Lantern.Reference.SeenAddBits
