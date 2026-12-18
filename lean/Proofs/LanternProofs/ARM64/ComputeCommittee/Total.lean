import LanternProofs.ComputeCommitteeBounds
import LanternProofs.ARM64.ComputeCommittee.Bounds
import LanternProofs.ARM64.ComputeCommittee.Bounded

namespace Lantern.ARM64.ComputeCommittee

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ComputeCommittee
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_short
  (linkedWords linkedArr linkedWords_length shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)



variable {xs : List Event}
theorem sizeBound (he : Entry m a) (ha : admitted e m a) (v : Valid m a)
    (hist : Layout m a → History e m a (width m a) xs) :
    Bounded e a (afterSize e m a xs) (32+perItem a*width m a) := by
  have hd := (sizeSafe ha he).bound (n := 6) rfl
  unfold afterSize
  split
  · rename_i cap
    have l : Layout m a := ⟨he,v,cap⟩
    have body : Bounded e a xs (perItem a*width m a) := ⟨(History.bounds l ha (hist l) le_rfl).1,
      (History.bounds l ha (hist l) le_rfl).2⟩
    have endLoop : Bounded e a (testEvents e) 2 := ⟨((quietSafe ha 37).join (quietSafe ha 38)),le_rfl⟩
    have header := (headerSafe ha l).bound (n := 4) rfl
    exact (hd.join (header.join ((body.join endLoop).join (exitSafe0 ha)))).relax (by omega)
  · exact (hd.join (exitSafe1 ha)).relax (by omega)

theorem rangeBound (he : Entry m a) (ha : admitted e m a) (g : Good m a)
    (hist : Layout m a → History e m a (width m a) xs) :
    Bounded e a (afterDivide e m a xs) (42+perItem a*width m a) := by
  have hd := ((((((quietSafe ha 19).join (quietSafe ha 20)).join (quietSafe ha 21)).join (quietSafe ha 22)).join (quietSafe ha 23)).join (quietSafe ha 24)).bound (n := 6) rfl
  unfold afterDivide
  split
  · rename_i eq
    exact (hd.join (sizeBound he ha (validRange g (.inl eq)) hist)).relax (by omega)
  · have more := hd.join (((quietSafe ha 25).join (quietSafe ha 26)).bound (n := 2) rfl)
    unfold afterRange
    split
    · exact (more.join (exitSafe5 ha)).relax (by omega)
    · rename_i le
      exact (more.join (sizeBound he ha (validRange g (.inr (Nat.le_of_not_lt le))) hist)).relax (by omega)

theorem traceBounds (he : Entry m a) (ha : admitted e m a)
    (hist : Layout m a → History e m a (width m a) xs) :
    Bounded e a (expected e m a xs) (stepBound m a) := by
  change Bounded _ _ _ (100+perItem a*width m a)
  have pre := ((preSafe ha he).join (quietSafe ha 14)).bound (n := 15) rfl
  unfold expected
  split
  · exact (pre.join (exitSafe5 ha)).relax (by omega)
  rename_i nz
  have pre2 := pre.join (((quietSafe ha 15).join (quietSafe ha 16)).bound (n := 2) rfl)
  unfold afterCount
  split
  · rename_i ix
    have pre3 := pre2.join (((quietSafe ha 17).join (quietSafe ha 18)).bound (n := 2) rfl)
    unfold afterIndex
    split
    · rename_i ok
      exact (pre3.join (rangeBound he ha ⟨nz,ix,ok⟩ hist)).relax (by omega)
    · exact (pre3.join (exitSafe4 ha)).relax (by omega)
  · exact (pre2.join (exitSafe4 ha)).relax (by omega)

end Lantern.ARM64.ComputeCommittee
