import LanternProofs.StateRelocationAccess
import LanternProofs.ForkDataRoot

namespace Lantern.Proofs.BeaconStateCopy

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.BeaconStateCopy
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.Proofs.StoreCopy (Moved readLE_inj)
open Lantern.Reference.StateCopySize (byteIn)
variable {m b c d : Memory} {a : Args} {p n i j k src dst len : Nat}

theorem Transfer.small (v : Transfer a src dst len) (he : Entry m a) : len < 2^64 := by
  have := v.endPos
  have := v.dest
  have := capLt he
  unfold StateCopySize.cap at *
  omega

theorem plusAddr (x y z : Nat) (h : x+y = z) : addr x + addr y = addr z :=
  (StateCopySize.addrPlus ..).trans (congrArg _ h)

theorem Transfer.join (he : Entry m a) (v : Transfer a src dst len) (hi : i+n+k ≤ len)
    (x : Moved b c (src+i) (dst+i) n) (y : Moved c d (src+(i+n)) (dst+(i+n)) k) :
    Moved b d (src+i) (dst+i) (n+k) := by
  have ⟨sf,df,sep⟩ := v.fits he
  rw [← Nat.add_assoc,← Nat.add_assoc] at y
  exact x.append y (by unfold Fits at *;omega) (by unfold Fits at *;omega)
    (by unfold Apart at *;omega)

theorem copiedMore (he : Entry m a) (v : Transfer a src dst len) (hi : i+n+k ≤ len)
    (x : Moved b c (src+i) (dst+i) n)
    (cp : Copied b d (src+(i+n)) (dst+(i+n)) k)
    (fr : Lantern.Proofs.StoreCopy.Outside c d (dst+(i+n)) k) : Moved b d (src+i) (dst+i) (n+k) := by
  apply v.join he hi x
  refine ⟨?_,fr⟩
  intro l hl
  rw [cp l hl]
  have sep := (v.fits he).2.2
  have := byteIn (source (p:=src+(i+n)) (n:=k) v he (by omega) (by omega)).fits hl
  exact (x.frame _ (by unfold Within Apart at *;omega)).symm

theorem wordMore (he : Entry m a) (v : Transfer a src dst len) (hi : i+n+8 ≤ len)
    (x : Moved b c (src+i) (dst+i) n)
    (w : Wrote c d (dst+(i+n)) 8 (u64At b (src+(i+n)))) :
    Moved b d (src+i) (dst+i) (n+8) :=
  copiedMore he v hi x (readLE_inj _ _ _ _ 8 w.value) w.frame

theorem decWidth (hi : i+k ≤ n) : addr (n-i)-addr k = addr (n-(i+k)) := by
  rw [StateCopySize.addrMinus (by omega : k ≤ n-i),Nat.sub_sub]

end Lantern.Proofs.BeaconStateCopy
