import LanternReference.StoreCopy
import LanternProofs.ForkDataRoot
import LanternProofs.StoreResizeSchedule

namespace Lantern.Proofs.StoreCopy

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.StoreCopy
open Lantern.Reference.StoreSize (nodeStride validatorStride fixedBytes)
open Lantern.Reference.ForkDataRoot (Wrote)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m b c : Memory} {a : Args} {p n i j k : Nat}


variable {r : Region} {d : Memory}

theorem Valid.join (he : Entry m a) (v : Valid a r) (hi : i+n+k ≤ r.len)
    (x : Moved b c (r.src+i) (r.dst+i) n) (y : Moved c d (r.src+(i+n)) (r.dst+(i+n)) k) :
    Moved b d (r.src+i) (r.dst+i) (n+k) := by
  have ⟨sf,df,_⟩ := v.fits he
  have sep := v.sep he
  rw [← Nat.add_assoc,← Nat.add_assoc] at y
  exact x.append y (by unfold Fits at *;omega) (by unfold Fits at *;omega)
    (by unfold Apart at *;omega)

theorem copiedMore (he : Entry m a) (v : Valid a r) (hi : i+n+k ≤ r.len)
    (x : Moved b c (r.src+i) (r.dst+i) n)
    (cp : Copied b d (r.src+(i+n)) (r.dst+(i+n)) k)
    (fr : Outside c d (r.dst+(i+n)) k) : Moved b d (r.src+i) (r.dst+i) (n+k) := by
  apply v.join he hi x
  refine ⟨?_,fr⟩
  intro l hl
  rw [cp l hl]
  have sep := v.sep he
  have := AddBuilderToRegistry.atByte (v.source he (i:=i+n) (n:=k) hi).1 hl
  exact (x.frame _ (by unfold Within Apart at *;omega)).symm

theorem wordMore (he : Entry m a) (v : Valid a r) (hi : i+n+8 ≤ r.len)
    (x : Moved b c (r.src+i) (r.dst+i) n)
    (w : Wrote c d (r.dst+(i+n)) 8 (u64At b (r.src+(i+n)))) :
    Moved b d (r.src+i) (r.dst+i) (n+8) :=
  copiedMore he v hi x (readLE_inj _ _ _ _ 8 w.value) w.frame

theorem decWidth (hi : i+k ≤ n) : addr (n-i)-addr k = addr (n-(i+k)) := by
  rw [AddBuilderToRegistry.addrDiff (by omega : k ≤ n-i),Nat.sub_sub]

end Lantern.Proofs.StoreCopy
