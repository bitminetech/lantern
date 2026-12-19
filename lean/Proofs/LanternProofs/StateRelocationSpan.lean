import LanternReference.BeaconStateCopy
import LanternProofs.StateCopySize.Math

namespace Lantern.Proofs.BeaconStateCopy

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.BeaconStateCopy
open Lantern.Reference.StateCopySize (Part Cursor required tableBytes spaceAtLeast lower cap byteIn)

set_option maxHeartbeats 2600000
set_option maxRecDepth 20000

variable {m b c d : Memory} {a : Args} {pos i j k n h p : Nat} {z : Part} {rs : List Part}

def InOrder (rs : List Part) :=
  rs.Pairwise fun x y => x.row.field + 8 ≤ y.row.field

theorem ordered (he : Entry m a) : InOrder a.parts := by
  have order : (StateCopySize.rows a.preset a.fork).Pairwise
      (fun x y => x.field + 8 ≤ y.field) := by
    cases a.preset <;> cases a.fork <;> decide
  rw [← he.layout.fields,List.pairwise_map] at order
  exact order

theorem fixed (a : Args) : 8 ≤ a.fixed ∧ a.fixed%8 = 0 := by
  change 8 ≤ StateCopySize.fixed a.preset a.fork ∧ StateCopySize.fixed a.preset a.fork % 8 = 0
  cases a.preset <;> cases a.fork <;> decide

structure Place (m : Memory) (a : Args) (h pos : Nat) (rs : List Part) : Prop where
  cur : Cursor m a.plan h rs
  order : InOrder rs
  lo : a.fixed ≤ pos
  aligned : pos%8 = 0
  finalSize : required pos rs = a.need

theorem initial (he : Entry m a) : Place m a 8 a.fixed a.parts :=
  ⟨he.layout.start,ordered he,Nat.le_refl _,(fixed a).2,rfl⟩

theorem Place.next (u : Place m a h pos (z::rs)) :
    Place m a (h+48) (pos+z.space) rs := by
  have al : z.space%8 = 0 := by rw [StateCopySize.spaceEq];omega
  exact ⟨u.cur.next,(List.pairwise_cons.mp u.order).2,
    Nat.le_trans u.lo (Nat.le_add_right _ _),by have := u.aligned;omega,u.finalSize⟩

theorem Place.covers (u : Place m a h pos (z::rs)) :
    pos + z.used ≤ pos + z.space ∧ pos + z.space ≤ a.need := by
  have := spaceAtLeast z
  unfold StateCopySize.Part.allotted at this
  exact ⟨by omega,u.next.finalSize ▸ lower (pos + z.space) rs⟩

theorem Place.field (u : Place m a h pos (z::rs)) :
    8 ≤ z.row.field ∧ z.row.field+8 ≤ a.fixed ∧ z.row.field%8 = 0 := by
  have := u.cur.valid.nonzero
  have := u.cur.valid.fieldAligned
  have fit : z.row.field + 16 ≤ a.fixed := u.cur.valid.fieldFit
  omega

theorem capLt (he : Entry m a) : a.capacity < cap :=
  he.capacity ▸ SaturatingSub.u64At_lt m _

theorem separate (he : Entry m a) {q : Address} (rd : Readable a q) :
    ¬ Writable a q := by
  have := he.apartState
  have := he.apartRoom
  have := he.apartTable
  unfold Readable StateCopySize.Readable Within at rd
  unfold Writable Within
  unfold Apart at *
  omega

structure Transfer (a : Args) (src dst len : Nat) : Prop where
  source : a.state ≤ src
  limit : src + len ≤ a.state + a.extent
  dest : a.out+8 ≤ dst
  endPos : dst + len ≤ a.out + a.capacity
  sourceAligned : src % 8 = 0
  destAligned : dst % 8 = 0

theorem moveFixed (he : Entry m a) (ok : a.fixed ≤ a.capacity) :
    Transfer a (a.state+8) (a.out+8) (a.fixed-8) := by
  have := fixed a
  have h : a.fixed ≤ a.extent := he.layout.prefixFits
  have := he.layout.stateAligned
  have ha : a.out%8 = 0 := he.layout.sizeAligned
  constructor <;> omega

theorem Place.transfer (he : Entry m a) (u : Place m a h pos (z::rs))
    (ok : pos+z.used ≤ a.capacity) :
    Transfer a (a.state+z.offset) (a.out+pos) z.used := by
  have := fixed a
  have := u.lo
  have := u.aligned
  have h : z.offset + z.used ≤ a.extent := u.cur.valid.covers
  have := u.cur.valid.aligned
  have := he.layout.stateAligned
  have ha : a.out%8 = 0 := he.layout.sizeAligned
  constructor <;> omega

end Lantern.Proofs.BeaconStateCopy
