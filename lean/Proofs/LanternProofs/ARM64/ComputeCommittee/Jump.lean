import LanternProofs.ComputeCommitteeBounds
import LanternProofs.ARM64.ComputeCommittee.Load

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



theorem goto53 (ha : admitted e m a) (h : Ready e 53 s) :
    ∃ t, Ready e 37 t ∧ Segment e s t [ev e 53] ∧ t.mem = s.mem ∧ ∀ k, get t k = get s k := by
  let t := s.setPC (atPC e 37)
  have ht : Ready e 37 t := ⟨rfl,h.running,h.sp,h.fp,h.saved,h.stable⟩
  have pc : s.pc+(-64#64) = atPC e 37 := by rw [h.pc,atPC,atPC,BitVec.add_assoc];rfl
  have w := one ha h (by decide) (op := .b (-64)) rfl rfl rfl (congrArg s.setPC pc) []
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  exact ⟨_,ht,w,rfl,fun _ => rfl⟩

theorem goto63 (ha : admitted e m a) (h : Ready e 63 s) :
    ∃ t, Ready e 55 t ∧ Segment e s t [ev e 63] ∧ t.mem = s.mem ∧ ∀ k, get t k = get s k := by
  let t := s.setPC (atPC e 55)
  have ht : Ready e 55 t := ⟨rfl,h.running,h.sp,h.fp,h.saved,h.stable⟩
  have pc : s.pc+(-32#64) = atPC e 55 := by rw [h.pc,atPC,atPC,BitVec.add_assoc];rfl
  have w := one ha h (by decide) (op := .b (-32)) rfl rfl rfl (congrArg s.setPC pc) []
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  exact ⟨_,ht,w,rfl,fun _ => rfl⟩

theorem goto65 (ha : admitted e m a) (h : Ready e 65 s) :
    ∃ t, Ready e 55 t ∧ Segment e s t [ev e 65] ∧ t.mem = s.mem ∧ ∀ k, get t k = get s k := by
  let t := s.setPC (atPC e 55)
  have ht : Ready e 55 t := ⟨rfl,h.running,h.sp,h.fp,h.saved,h.stable⟩
  have pc : s.pc+(-40#64) = atPC e 55 := by rw [h.pc,atPC,atPC,BitVec.add_assoc];rfl
  have w := one ha h (by decide) (op := .b (-40)) rfl rfl rfl (congrArg s.setPC pc) []
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  exact ⟨_,ht,w,rfl,fun _ => rfl⟩

theorem goto67 (ha : admitted e m a) (h : Ready e 67 s) :
    ∃ t, Ready e 55 t ∧ Segment e s t [ev e 67] ∧ t.mem = s.mem ∧ ∀ k, get t k = get s k := by
  let t := s.setPC (atPC e 55)
  have ht : Ready e 55 t := ⟨rfl,h.running,h.sp,h.fp,h.saved,h.stable⟩
  have pc : s.pc+(-48#64) = atPC e 55 := by rw [h.pc,atPC,atPC,BitVec.add_assoc];rfl
  have w := one ha h (by decide) (op := .b (-48)) rfl rfl rfl (congrArg s.setPC pc) []
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  exact ⟨_,ht,w,rfl,fun _ => rfl⟩

end Lantern.ARM64.ComputeCommittee
