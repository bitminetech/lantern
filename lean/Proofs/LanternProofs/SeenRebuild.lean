import LanternProofs.SeenInsert
import LanternReference.SeenIndex

namespace Lantern.Reference.SeenIndex

open ProduceCopyBits (inRange)
open SeenProbe (WriteIndex wordCongr decodeCongr)

variable {m f g : Memory} {a : Args} {l : Layout} {t u : Index} {i j n v : Nat}

theorem Valid.headByte (hv : Valid l a) (hi : i+8 ≤ 112) {p : Address}
    (hp : Within (a.seen+i) 8 p) : Readable a p := by
  obtain ⟨_,h₁,h₂,h₃,_⟩ := hv
  unfold Layout.row at h₃
  unfold Readable Within at *
  omega

theorem Valid.cellFit (hv : Valid l a) (hi : i < l.slots) : Fits (l.cell i) 4 := by
  obtain ⟨hf,_,hi',hr,_⟩ := hv
  unfold Layout.row at hr
  unfold Layout.cell Fits at *
  omega

theorem Valid.inside (hv : Valid l a) {q : Address} (h : Inside l q) : Readable a q := by
  obtain ⟨_,h₁,h₂,h₃,_⟩ := hv
  unfold Layout.row at h₃
  unfold Inside Readable Within at *
  omega

theorem inCell (hi : i < l.slots) {q : Address} (h : Within (l.cell i) 4 q) : Inside l q := by
  unfold Inside Layout.cell Within at *
  omega

theorem Valid.cellByte (hv : Valid l a) (hi : i < l.slots) {p : Address}
    (hp : Within (l.cell i) 4 p) : Readable a p := hv.inside (inCell hi hp)

theorem Valid.rowByte (hv : Valid l a) (hi : i < l.count) (hj : j+8 ≤ 32)
    {p : Address} (hp : Within (l.row i+j) 8 p) : Readable a p := by
  obtain ⟨_,h₁,h₂,h₃,_⟩ := hv
  unfold Layout.row at *
  unfold Readable Within at *
  omega

def Keep (m : Memory) (l : Layout) (f : Memory) : Prop :=
  ∀ p, ¬Inside l p → f p = m p

theorem Keep.after (kp : Keep m l f) (hi : i < l.slots) (w : WriteIndex f (l.cell i) v g) :
    Keep m l g := fun q hq => (w.frame q (fun h => hq (inCell hi h))).trans (kp q hq)

theorem Keep.head (kp : Keep m l f) (hv : Valid l a) (hi : i+8 ≤ 112) :
    u64At f (a.seen+i) = u64At m (a.seen+i) := by
  obtain ⟨hf,h₁,h₂,h₃,_⟩ := hv
  unfold Layout.row at h₃
  unfold Fits at hf
  refine wordCongr (by unfold Fits;omega) (fun q hq => kp q ?_)
  unfold Inside Within at *
  omega

theorem Keep.word (kp : Keep m l f) (hv : Valid l a) (hi : i < l.count) (hj : j+8 ≤ 32) :
    u64At f (l.row i+j) = u64At m (l.row i+j) := by
  obtain ⟨hf,_,h₂,h₃,_⟩ := hv
  unfold Layout.row at *
  unfold Fits at hf
  refine wordCongr (by unfold Fits;omega) (fun q hq => kp q ?_)
  unfold Inside Within at *
  omega

theorem consistent (he : Entry m a)
    (same : ∀ q, Readable a q → ¬Inside (layout m a) q → f q = m q) :
    layout f a = layout m a ∧ SeenProbe.members f a.base = SeenProbe.members m a.base := by
  have hv := he.valid
  have hd (i) (hi : i+8 ≤ 112) : u64At f (a.seen+i) = u64At m (a.seen+i) := by
    have := hv.fixed
    have fit := he.geom.extentFits
    have fx : 112 ≤ a.extent := he.geom.fixedFits
    unfold Fits at fit
    refine wordCongr (by unfold Fits;omega) (fun q hq => same q (hv.headByte hi hq) ?_)
    unfold Inside Within at *
    omega
  have ec : SeenProbe.count f a.base = SeenProbe.count m a.base := hd 16 (by decide)
  have ek : SeenProbe.keys f a.base = SeenProbe.keys m a.base := congrArg (a.seen + ·) (hd 8 (by decide))
  have es : SeenProbe.slots f a.base = SeenProbe.slots m a.base := hd 88 (by decide)
  have et : SeenProbe.table f a.base = SeenProbe.table m a.base := congrArg (a.seen + ·) (hd 80 (by decide))
  have eq (i) (hi : i < (layout m a).count) : SeenProbe.keyAt f a.base i = SeenProbe.keyAt m a.base i := by
    simp only [SeenProbe.keyAt,SeenProbe.row,ek]
    apply decodeCongr
    intro j hj _
    change u64At f ((layout m a).row i+j) = u64At m ((layout m a).row i+j)
    obtain ⟨hf,_,h₂,h₃,_⟩ := he.valid
    unfold Layout.row at h₃
    unfold Fits at hf
    refine wordCongr (by unfold Fits Layout.row;omega) (fun q hq => same q (hv.rowByte hi hj hq) ?_)
    unfold Inside Within Layout.row at *
    omega
  constructor
  · simp only [layout,ek,ec,et,es,Layout.mk.injEq,true_and]
    funext i
    split
    · rename_i hi;rw [eq i hi]
    · rfl
  · rw [SeenProbe.members,SeenProbe.members,ec]
    exact List.map_congr_left fun i hi => eq i (List.mem_range.mp hi)

theorem shared (he : Entry m a)
    (hm : ∀ p, spec.readable m a p → ¬spec.secret m a p → m p = f p) :
    layout m a = layout f a := (consistent he (fun q hq _ => (hm q hq id).symm)).1.symm

theorem unchanged (hv : Valid l a) (hj : j < l.slots) (ne : j ≠ i)
    (w : WriteIndex f (l.cell i) v g) : u32At g (l.cell j) = u32At f (l.cell j) := by
  apply GetMaxPayloadGasLimit.readLE_congr
  intro k hk
  have := inRange (hv.cellFit hj) hk
  exact w.frame _ (by unfold Layout.cell Within at *;omega)

structure Cleared (m : Memory) (l : Layout) (f : Memory) (lo hi : Nat) : Prop where
  keep : Keep m l f
  zero : ∀ j, lo ≤ j → j < hi → u32At f (l.cell j) = 0

structure Installed (m : Memory) (l : Layout) (f : Memory) (t : Index) : Prop where
  keep : Keep m l f
  data : ∀ j, j < l.slots → u32At f (l.cell j) = t j

theorem Cleared.init (m : Memory) (l : Layout) (i : Nat) : Cleared m l m i i :=
  ⟨fun _ _ => rfl,by intros;omega⟩

theorem Cleared.up (c : Cleared m l f 0 i) (hv : Valid l a) (hi : i < l.slots)
    (w : WriteIndex f (l.cell i) 0 g) : Cleared m l g 0 (i+1) := by
  refine ⟨c.keep.after hi w,?_⟩
  intro j lo hj
  by_cases e : j = i
  · subst j;exact w.value
  exact (unchanged hv (by omega) e w).trans (c.zero j lo (by omega))

theorem Cleared.down (c : Cleared m l f (i+1) l.slots) (hv : Valid l a) (hi : i < l.slots)
    (w : WriteIndex f (l.cell i) 0 g) : Cleared m l g i l.slots := by
  refine ⟨c.keep.after hi w,?_⟩
  intro j lo hj
  by_cases e : j = i
  · subst j;exact w.value
  exact (unchanged hv hj e w).trans (c.zero j (by omega) hj)

theorem Cleared.empty (c : Cleared m l f 0 l.slots) : Installed m l f SeenIndex.empty :=
  ⟨c.keep,fun j hj => c.zero j (Nat.zero_le _) hj⟩

theorem Installed.set (c : Installed m l f t) (hv : Valid l a) (hi : i < l.slots)
    (w : WriteIndex f (l.cell i) v g) : Installed m l g (place t i v) := by
  refine ⟨c.keep.after hi w,?_⟩
  intro j hj
  rw [place]
  split
  · subst j;exact w.value
  · rename_i ne;exact (unchanged hv hj ne w).trans (c.data j hj)

theorem finishIndex {log} (he : Entry m a) (p : Fill (layout m a) 0 empty log t)
    (c : Installed m (layout m a) f t) : Post m a 0 f :=
  ⟨⟨rfl,⟨_,_,p,c.data⟩,(consistent he (fun q _ => c.keep q)).2,c.keep⟩,
    fun q hq => c.keep q (fun hi => hq (he.valid.inside hi))⟩


theorem digest_eq (eq : l = layout m a) (hi : i < l.count) :
    l.digest i = SeenProbe.hash (SeenProbe.decode m (l.row i)) := by
  subst l
  simp only [layout] at hi ⊢
  rw [ite_eq_left hi]
  simp only [SeenProbe.keyAt,SeenProbe.row,Layout.row]

def mix (m : Memory) (p : Nat) : Address :=
  let mul : Address := 0xffffffff9e3779b1
  ((addr (u64At m p) * mul + addr (u64At m (p+24))) * mul +
    addr (u64At m (p+16))) * mul + addr (u64At m (p+8))

theorem digestWord (eq : l = layout m a) (hi : i < l.count) :
    l.digest i = mix m (l.row i) ^^^ (mix m (l.row i) >>> 29) := by
  rw [digest_eq eq hi]
  simp only [SeenProbe.hash,SeenProbe.decode,SeenProbe.queryWord,mix]

theorem cell_eq (l : Layout) (i : Nat) :
    addr (l.cell i) = addr l.table + (addr i <<< 2) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 2 = addr 4 by decide]
  simp only [Layout.cell,addr,BitVec.ofNat_add,BitVec.ofNat_mul]

theorem slot_eq (l : Layout) (h : Address) :
    addr (l.cell (l.slot h).toNat) = addr l.table + (l.slot h <<< 2) := by
  simp only [cell_eq,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem row_succ (l : Layout) (i : Nat) : l.row (i+1) = l.row i+32 := by
  unfold Layout.row
  omega

theorem narrow (f : Memory) (p : Nat) : u32At f p < 2^32 := by
  change (byteAt f (p+0)).toNat + 256 * ((byteAt f (p+1)).toNat +
    256 * ((byteAt f (p+2)).toNat + 256 * ((byteAt f (p+3)).toNat + 256 * 0))) < _
  have h0 := (byteAt f (p+0)).toNat_lt
  have h1 := (byteAt f (p+1)).toNat_lt
  have h2 := (byteAt f (p+2)).toNat_lt
  have h3 := (byteAt f (p+3)).toNat_lt
  omega

theorem Valid.count64 (hv : Valid l a) : l.count < 2^64 := Nat.lt_trans hv.room hv.slotsLt
theorem Valid.index32 (hv : Valid l a) (hi : i < l.count) : i+1 < 2^32 := by
  have := hv.countLt
  omega

end Lantern.Reference.SeenIndex
