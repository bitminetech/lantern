import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.StackOps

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


open Lantern.ARM64.ForkDataRoot (Stable)
open Lantern.Proofs.ARM64.lantern_app_store_slot (getPutSame getPutOther getNext getPc)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t u : State} {i j p n : Nat}


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 8000000

theorem savePair (ha : Admitted e m a) (h : Ready e i s) (sp : s.sp = addr (frame e))
    (snap : Snapshot e m s.mem.read8 0 j) (lt : j+1 < 12)
    (hi : i < length e.pr / 4) (x y : Nat)
    (op : inst e i = storePair x y .sp (addr (8*j)))
    (hx : get s x = savedWord e j) (hy : get s y = savedWord e (j+1)) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [ev e i (wr (slot e j) 8 ++ wr (slot e j+8) 8)] ∧
      Snapshot e m t.mem.read8 0 (j+2) ∧ t.sp = addr (frame e) ∧ ∀ k, get t k = get s k := by
  have ptr : s.readReg64 .sp + addr (8*j) = addr (slot e j) := by
    change s.sp + _ = _
    rw [sp,← BitVec.ofNat_add];rfl
  have repr (j : Nat) : savedWord e j = addr (savedWord e j).toNat := by
    unfold addr;rw [BitVec.ofNat_toNat];rfl
  obtain ⟨t,b,ht,w,w₁,w₂,regs,same⟩ := storeBoth ha h hi sp x y .sp (8*j) op
    (inFrameAligned ha sp) ptr (by unfold slot;omega) (by unfold slot;omega)
    (savedWord e j).isLt (savedWord e (j+1)).isLt (hx.trans (repr _)) (hy.trans (repr _))
  rw [show slot e j+8 = slot e (j+1) by unfold slot;omega] at w₂
  exact ⟨t,ht,w,(snap.add ha w₁ (by omega)).add ha w₂ lt,same.trans sp,regs⟩


end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
