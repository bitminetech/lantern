import LanternReference.BeaconStateCopyTrace
import LanternProofs.StateRelocationAccess

namespace Lantern.Proofs.BeaconStateCopy
open Lantern.Models Lantern.Contract Lantern.Reference Lantern.Reference.BeaconStateCopy

theorem Grant.byte {a : Args} {p n j : Nat} {w : Bool} (g : Grant a w p n) (lt : j < n) :
    if w then Writable a (addr p + addr j) else Readable a (addr p + addr j) := by
  rw [← BitVec.ofNat_add]
  exact g.inside _ (StateCopySize.byteIn g.fits lt)

theorem Grant.back {a : Args} {p : Nat} {w : Bool} (g : Grant a w p 32) :
    Grant a w (p+16) 16 := by
  have := g.fits
  unfold Fits at this
  exact ⟨by unfold Fits;omega,fun q hq => g.inside _ (by unfold Within at *;omega)⟩

theorem resultFits (a : Args) : status a.need a.capacity < StateCopySize.cap := by
  unfold status
  split
  · decide
  · split <;> decide

end Lantern.Proofs.BeaconStateCopy
