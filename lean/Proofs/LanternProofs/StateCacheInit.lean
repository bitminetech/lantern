import LanternProofs.StateCacheSize
import LanternReference.StateCacheInit

namespace Lantern.Reference.StateCacheInit

open Lantern.Models Lantern.Contract

variable {a : Args} {m b c : Memory} {q : Address} {n : Nat} {fill : Bool}

theorem needBounds (a : Args) : 24 < a.need ∧ a.need < 2^61 := by
  have ⟨h,k⟩ := SrLayout.needBounds a.seed.plan
  have ⟨pos,_,_⟩ := SrLayout.tableBounds a.preset a.fork
  change SrLayout.header (SrLayout.tableFor a.preset a.fork) ≤ a.need at h
  unfold SrLayout.header at h
  exact ⟨by omega,k⟩

structure Slot (a : Args) (n : Nat) : Prop where
  fits : Fits n 8
  aligned : n % 8 = 0
  read : ∀ q, Within n 8 q → ¬ Readable a q
  write : ∀ q, Within n 8 q → ¬ Writable a q

def Ready (a : Args) (fill : Bool) := fill = true → a.need ≤ a.room

theorem separate {p k : Nat} (fit : Fits n 8) (other : Fits p k) (positive : 0 < k)
    (away : ∀ q, Within n 8 q → ¬ Within p k q) : Apart n 8 p k := by
  unfold Apart
  unfold Fits at *
  apply Classical.byContradiction
  intro h
  apply away (addr (max n p))
  · unfold Within; rw [SrLayout.addrNat (by omega)]; omega
  · unfold Within; rw [SrLayout.addrNat (by omega)]; omega

theorem readPlan {slot : Nat} : SrLayout.Readable (a.plan slot fill) q → Readable a q :=
  Or.inl

theorem writePlan (ready : Ready a fill) (w : SrLayout.Writable (a.plan n fill) q) :
    Within n 8 q ∨ (Within (a.cache+24) (a.need-24) q ∧ Writable a q) := by
  rcases w with h | h
  · exact Or.inl h
  right
  cases fill
  · exact (Nat.not_lt_zero _ h.2).elim
  have hr := ready rfl
  have := needBounds a
  change Within (a.cache+24) (if a.cache+24 = 0 then 0 else a.need-24) q at h
  rw [ite_eq_right (by omega)] at h
  exact ⟨h,by unfold Writable Within at *;omega⟩

theorem child (he : Entry m a) (sl : Slot a n) (ready : Ready a fill)
    (same : ∀ q, StateCacheSize.Readable a.seed q → b q = m q) :
    SrLayout.Entry b (a.plan n fill) := by
  have h := StateCacheSize.borrow he.input same
  have hc : Fits a.validators 8 := h.countFit
  have ht : Fits a.table (SrLayout.header a.rows) := h.tableFit
  have h1 := separate sl.fits hc (by decide) (fun q g r => sl.read q g (.inl (.inl r)))
  have h2 := separate sl.fits ht (by unfold SrLayout.header;omega) (fun q g r => sl.read q g (.inl (.inr r)))
  have h3 := separate sl.fits he.roomFit (by have := he.extent;omega) sl.write
  have fit := he.roomFit
  have ca : a.cache % 8 = 0 := h.sizeAligned
  have lim := needBounds a
  change 24 < SrLayout.finish a.count (SrLayout.header (SrLayout.tableFor a.preset a.fork))
    (SrLayout.tableFor a.preset a.fork) ∧ _ at lim
  have c := he.apartCount
  have t := he.apartTable
  have sz : fill = true → SrLayout.finish a.count (SrLayout.header (SrLayout.tableFor a.preset a.fork))
      (SrLayout.tableFor a.preset a.fork) ≤ a.room := ready
  refine ⟨hc,ht,sl.fits,?_,?_,h.countAligned,h.tableAligned,sl.aligned,?_,h1,h2,
    ?_,?_,?_,h.valid,h.countEq,h.tableEq,h.reserved,h.encoded⟩
  all_goals
    change Apart a.cache a.room a.table (SrLayout.header (SrLayout.tableFor a.preset a.fork)) at t
    unfold Apart at h3 c t
    unfold Fits at fit
    cases fill <;> simp [Args.plan,SrLayout.Args.extent,Fits,Apart,SrLayout.Args.need,SrLayout.Args.rows] at sz ⊢ <;> omega


theorem Entry.inputApart (he : Entry m a) (h : StateCacheSize.Readable a.seed q) :
    ¬Writable a q := by
  have c := he.apartCount
  have t := he.apartTable
  change Within a.validators 8 q ∨ Within a.table (SrLayout.header a.rows) q at h
  unfold Apart at c t
  unfold Writable Within at *
  omega

theorem failure (he : Entry m a) (small : a.room < a.need)
    (keep : ∀ q, Writable a q → b q = m q) :
    result m a Status.BUFFER_TOO_SMALL b := by
  rw [result,ite_eq_right (by omega)]
  exact ⟨rfl,SrLayout.Preserves.bytes keep he.roomFit⟩

theorem transport {pos : Nat} {rs : List SrLayout.Row} (he : Entry m a)
    (enough : a.need ≤ a.room) (lo : 24 ≤ pos) (lim : SrLayout.finish a.count pos rs = a.need)
    (saved : ∀ q, Writable a q → a.cache+24 ≤ q.toNat → b q = m q)
    (h : SrLayout.Contents b c a.cache a.count pos rs) :
    SrLayout.Contents m c a.cache a.count pos rs := by
  have fit := he.roomFit
  unfold Fits at fit
  have region {s n : Nat} (low : 24 ≤ s) (high : s+n ≤ a.need)
      (same : SameBytes b c (a.cache+s) n) : SameBytes m c (a.cache+s) n := by
    intro j hj
    have v := SrLayout.addrNat (n := a.cache+s+j) (by omega)
    exact (same j hj).trans (saved _ (by unfold Writable Within;omega) (by omega))
  induction rs generalizing pos with
  | nil => trivial
  | cons r rs ih =>
    rw [SrLayout.finish] at lim
    have mx := SrLayout.finishMono a.count (r.next a.count pos) rs
    rw [lim] at mx
    have ⟨h₁,h₂,h₃⟩ := r.bounds a.count pos
    exact ⟨region lo (by unfold SrLayout.Row.dirty at h₁ h₂;omega) h.1,h.2.1,
      region (by omega) (by unfold SrLayout.Row.next at mx;omega) h.2.2.1,
      ih (by omega) lim h.2.2.2⟩

structure Prepared (m : Memory) (a : Args) (b : Memory) : Prop where
  count : u64At b (a.cache+8) = a.count
  pool : u64At b (a.cache+16) = 0
  rest : ∀ q, Writable a q → ¬ Within (a.cache+8) 16 q → b q = m q

theorem Prepared.move (p : Prepared m a b) (he : Entry m a) (enough : a.need ≤ a.room)
    (keep : ∀ q, Writable a q → c q = b q) : Prepared m a c := by
  have fit := he.roomFit
  have := needBounds a
  unfold Fits at fit
  have eq : SrLayout.Preserves b c a.cache a.room := keep
  refine ⟨?_,?_,fun q h w => (keep _ h).trans (p.rest _ h w)⟩
  · exact ((eq.sub (by omega) (by omega)).word (by unfold Fits;omega)).trans p.count
  · exact ((eq.sub (by omega) (by omega)).word (by unfold Fits;omega)).trans p.pool

theorem success {v : Nat} (he : Entry m a) (enough : a.need ≤ a.room)
    (p : Prepared m a b) (hr : SrLayout.result b (a.plan n true) v c)
    (rest : ∀ q, Writable a q → ¬ Within (a.cache+24) (a.need-24) q → c q = b q) :
    result m a v c := by
  have fit := he.roomFit
  have := needBounds a
  unfold Fits at fit
  have copy : SrLayout.Preserves b c a.cache 24 := by
    intro q g
    apply rest <;> unfold Writable Within at * <;> omega
  have keep : SrLayout.Preserves m b a.cache 8 := by
    intro q g
    apply p.rest <;> unfold Writable Within at * <;> omega
  obtain ⟨written,contents⟩ := hr.2.2 (show a.cache+24 ≠ 0 by omega)
  change SrLayout.Contents b c (a.cache+24-24) a.count (SrLayout.header a.rows) a.rows at contents
  rw [Nat.add_sub_cancel] at contents
  have cnt : a.count ≤ 2^40 := he.input.countBound
  rw [result,ite_eq_left enough]
  refine ⟨hr.1,⟨he.roomEq.1,?_⟩,⟨by omega,?_⟩,⟨by decide,?_⟩,written,?_,?_⟩
  · exact ((copy.sub (i:=a.cache) (by omega) (by omega)).word he.input.sizeFit).trans
      ((keep.word he.input.sizeFit).trans he.roomEq.2)
  · exact ((copy.sub (by omega) (by omega)).word (by unfold Fits;omega)).trans p.count
  · exact ((copy.sub (by omega) (by omega)).word (by unfold Fits;omega)).trans p.pool
  · exact transport he enough (by unfold SrLayout.header;omega) rfl
      (fun q g hi => p.rest q g (by unfold Within;omega)) contents
  · apply SrLayout.Preserves.bytes _ (by unfold Fits;omega)
    intro q h
    have w : Writable a q := by unfold Writable Within at *;omega
    exact (rest _ w (by unfold Within at *;omega)).trans (p.rest _ w (by unfold Within at *;omega))

end Lantern.Reference.StateCacheInit
