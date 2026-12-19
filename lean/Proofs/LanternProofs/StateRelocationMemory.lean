import LanternProofs.StateRelocationSpan
import LanternProofs.StoreResizeMemory

namespace Lantern.Proofs.BeaconStateCopy

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.BeaconStateCopy
open Lantern.Reference.StateCopySize (Part Cursor required tableBytes spaceAtLeast lower cap byteIn)

set_option maxHeartbeats 2600000
set_option maxRecDepth 20000

variable {m b c d : Memory} {a : Args} {pos i j k n h p : Nat} {z : Part} {rs : List Part}

open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.Proofs.StoreCopy (Moved)
variable {src dst len : Nat}

def Stable (m : Memory) (a : Args) (b : Memory) :=
  ∀ q, ¬Writable a q → b q = m q

theorem Stable.read (he : Entry m a) (st : Stable m a b) (fit : Fits p 8)
    (rd : ∀ q, Within p 8 q → Readable a q) : u64At b p = u64At m p := by
  apply GetMaxPayloadGasLimit.readLE_congr
  intro j hj
  exact st _ (separate he (rd _ (byteIn fit hj)))

theorem Stable.capacity (he : Entry m a) (st : Stable m a b) :
    u64At b a.out = a.capacity :=
  (st.read he he.layout.sizeFit (fun _ h => .inr h)).trans he.capacity

theorem Transfer.fits (he : Entry m a) (v : Transfer a src dst len) :
    Fits src len ∧ Fits dst len ∧ Apart src len dst len := by
  have ss : a.state + a.extent ≤ 2^64 := he.layout.stateFit
  have ds : a.out + a.capacity ≤ 2^64 := he.outFit
  have := he.apartState
  obtain ⟨_,_,_,_,_,_⟩ := v
  unfold Fits Apart at *
  omega

theorem Stable.move (st : Stable m a b) (v : Transfer a src dst len)
    (mv : Moved b c src dst len) : Stable m a c := by
  intro q hq
  have := v.dest
  have := v.endPos
  exact (mv.frame q (by unfold Writable Within at *; omega)).trans (st q hq)

theorem copied (he : Entry m a) (st : Stable m a b) (v : Transfer a src dst len)
    (mv : Moved b c src dst len) : Copied m c src dst len := by
  intro j hj
  have := byteIn (v.fits he).1 hj
  have := v.source
  have := v.limit
  apply (mv.copied j hj).trans
  apply st
  apply separate he
  exact .inl (.inl (by unfold Within at *; omega))

structure Update (m b c : Memory) (a : Args) (z : Part) (pos : Nat) : Prop where
  field : u64At c (a.out+z.row.field) = pos
  moved : Copied m c (a.state+z.offset) (a.out+pos) z.used
  frame : ∀ j, j < pos → j < z.row.field ∨ z.row.field+8 ≤ j →
    c (addr (a.out+j)) = b (addr (a.out+j))

theorem update (he : Entry m a) (u : Place m a h pos (z::rs))
    (ok : pos+z.used ≤ a.capacity) (st : Stable m a b)
    (w : Wrote b c (a.out+z.row.field) 8 pos)
    (mv : Moved c d (a.state+z.offset) (a.out+pos) z.used) :
    Stable m a d ∧ Update m b d a z pos := by
  have := u.field
  have := u.lo
  have := he.outFit
  unfold Fits at this
  have mid : Stable m a c := by
    intro q nq
    exact (w.frame q (by unfold Writable Within at *;omega)).trans (st q nq)
  have tr := u.transfer he ok
  refine ⟨mid.move tr mv,?_,copied he mid tr mv,?_⟩
  · exact (mv.frame.read (by unfold Fits;omega) (.inl (by omega))).trans w.value
  · intro j hj outside
    have := byteIn he.outFit (show j < a.capacity by omega)
    have hx := StateCopySize.addrNat (show a.out + j < 2^64 by omega)
    rw [mv.frame _ (by unfold Within;omega),w.frame _ (by unfold Within;omega)]

structure Done (m b c : Memory) (a : Args) (pos : Nat) (rs : List Part) : Prop where
  kept : ∀ j, j < pos → Outside rs j → c (addr (a.out+j)) = b (addr (a.out+j))
  moved : Relocated m c a pos rs

theorem doneNil (m b : Memory) (a : Args) (pos : Nat) : Done m b b a pos [] :=
  ⟨fun _ _ _ => rfl,trivial⟩

theorem Done.cons (u : Place m a h pos (z::rs)) (x : Update m b c a z pos)
    (r : Done m c d a (pos+z.space) rs) : Done m b d a pos (z::rs) := by
  have := u.lo
  have := u.field
  have := u.covers
  refine ⟨?_,?_,?_,r.moved⟩
  · intro j hj outside
    exact (r.kept j (by omega) (fun y hy => outside y (.tail _ hy))).trans
      (x.frame j hj (outside z (.head _)))
  · apply Eq.trans _ x.field
    apply GetMaxPayloadGasLimit.readLE_congr
    intro j hj
    rw [Nat.add_assoc]
    apply r.kept _ (by omega)
    intro y hy
    have before := (List.pairwise_cons.mp u.order).1 y hy
    exact .inl (by omega)
  · intro j hj
    apply Eq.trans _ (x.moved j hj)
    rw [Nat.add_assoc]
    apply r.kept _ (by omega)
    intro y hy
    have valid : ∀ {i ps}, Cursor m a.plan i ps → y ∈ ps → y.row.field+16 ≤ a.fixed := by
      intro i ps cur mem
      induction ps generalizing i with
      | nil => cases mem
      | cons q qs ih =>
        rcases List.mem_cons.mp mem with rfl|tail
        · exact cur.valid.fieldFit
        exact ih cur.next tail
    have := valid u.cur.next hy
    exact .inr (by omega)

theorem complete (mv : Moved m b (a.state+8) (a.out+8) (a.fixed-8))
    (done : Done m b c a a.fixed a.parts) : Complete m c a := by
  refine ⟨?_,done.moved⟩
  intro j lo hi out
  rw [done.kept j hi out]
  have h := mv.copied (j-8) (by omega)
  rwa [show a.out+8+(j-8) = a.out+j by omega,show a.state+8+(j-8) = a.state+j by omega] at h

end Lantern.Proofs.BeaconStateCopy
