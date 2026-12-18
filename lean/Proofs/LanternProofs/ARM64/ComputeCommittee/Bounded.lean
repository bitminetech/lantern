import LanternProofs.ComputeCommitteeBounds
import LanternProofs.ARM64.ComputeCommittee.Local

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


structure Bounded (e : Env) (a : Args) (l : List Event) (n : Nat) : Prop where
  safe : Safe e a l
  size : l.length ≤ n
variable {xs ys : List Event} {b d : Nat}
theorem Bounded.join (h : Bounded e a xs b) (g : Bounded e a ys d) :
    Bounded e a (xs++ys) (b+d) :=
  ⟨h.safe.join g.safe,by rw [List.length_append];exact Nat.add_le_add h.size g.size⟩
theorem Bounded.relax (h : Bounded e a xs b) (le : b ≤ d) : Bounded e a xs d :=
  ⟨h.safe,h.size.trans le⟩
theorem Safe.bound {n : Nat} (h : Safe e a xs) (z : xs.length = n) : Bounded e a xs n := ⟨h,z.le⟩
theorem exitSafe0 (ha : admitted e m a) : Bounded e a (exit0 e) 8 :=
  ⟨(quietSafe ha 54).join (restoreSafe ha),le_rfl⟩
theorem exitSafe4 (ha : admitted e m a) : Bounded e a (exit4 e) 9 :=
  ⟨((quietSafe ha 62).join (quietSafe ha 63)).join (restoreSafe ha),le_rfl⟩
theorem exitSafe5 (ha : admitted e m a) : Bounded e a (exit5 e) 9 :=
  ⟨((quietSafe ha 64).join (quietSafe ha 65)).join (restoreSafe ha),le_rfl⟩
theorem exitSafe1 (ha : admitted e m a) : Bounded e a (exit1 e) 9 :=
  ⟨((quietSafe ha 66).join (quietSafe ha 67)).join (restoreSafe ha),le_rfl⟩


end Lantern.ARM64.ComputeCommittee
