import LanternProofs.ARM64.GetCommitteeCountPerSlot.Program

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



theorem bodySize (pr : Preset) (c : Calls) :
    (body pr c).size = length pr / 4 := Array.size_ofFn

theorem fetchDecode (pr : Preset) (c : Calls) (i : Nat) (hi : i < length pr / 4) :
    decode ((body pr c)[i]'(by rw [bodySize]; exact hi)) = some (opAt pr c i) := by
  simp only [body, Array.getElem_ofFn]
  exact linkedDecode pr c ⟨i,hi⟩

theorem reaches (site dest : BitVec 64)
    (range : ((imm (dest-site)).signExtend 64 <<< 2) = dest-site) :
    site + ((imm (dest-site)).signExtend 64 <<< 2) = dest := by
  rw [range]
  bv_omega

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
