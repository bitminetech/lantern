import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Link

import LanternProofs.GetCommitteeCountPerSlot.Entries
import LanternProofs.ARM64.ActivationChurn.Witness
import LanternProofs.ARM64.lantern_compute_fork_data_root.Equal

namespace Lantern.Proofs.ARM64.GetCommitteeCountPerSlot

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_get_committee_count_per_slot

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000



structure Admitted (e : Setup) (m : Lantern.Reference.Memory) (a : Args) : Prop where
  preset : e.pr = a.preset
  layout : Ordered e.layout e.pr
  targets : Targets e.layout e.pr
  linked : Loaded e.layout e.pr e.state
  entry : Admissible (argsList a) 976 (Readable a) (Within a.out 8) e.env m
  scratch : ∀ p, Within a.scratch a.room p → ¬stack e.env p ∧ ¬image e.env p
  cache : ∀ p, Within a.cache a.cacheBytes p → ¬image e.env p

def machine : Lantern.Contract.Machine Args where
  Env := Setup
  Final := State
  admissible := Admitted
  stack e := stack e.env
  exec e := Exec e.env
  returned e := Returned e.env
  samePublic e f := e.layout = f.layout ∧ SamePublic e.env f.env

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  1100 + 12 * total m a + Lantern.ARM64.lantern_get_seed.stepBound m (seedArgs a 0)

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
