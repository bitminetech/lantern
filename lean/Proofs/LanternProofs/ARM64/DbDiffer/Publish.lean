import LanternProofs.ARM64.DbDiffer.Ops

namespace Lantern.ARM64.DbDiffer

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.DbDiffer
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep conditionZero conditionLo retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

open Lantern.Proofs.ARM64.lantern_node_size (lsl lsr lslStep lsrStep)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}

def resultLog (e : Env) (a : Args) := quiet e 27 :: quiet e 28 :: finishLog e a

theorem publishFlag (he : Entry m a) (ha : admitted e m a)
    (h : Ready e a 27 s) (v : BitVec 64) (val : get s 13 = v)
    (eq : flag v = ref m a) : Runs e m a s (ref m a) (resultLog e a) := by
  let t := (s.setPState (AddWithCarry64 v (~~~0) true).2).advancePC
  have w : Fragment e s t (quiet e 27) :=
    one (i := ⟨27,by decide⟩) ha.1 (h.mem.symm ▸ ha.2.loaded) h.running h.pc rfl rfl
      (by change e.prog.evalInst testZero s = _;rw [testStep,val])
      (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  have ht : Ready e a 28 t :=
    ⟨advancePcAt (s := s.setPState _) h.pc,h.running,h.mem,h.sp,h.fp,h.out,h.saved⟩
  refine extend w ?_
  refine putStep ha ht setNe (by decide) rfl rfl rfl 13 (by decide) (by decide) (addr (flag v))
    (quiet e 28) (neStep _ _ v rfl) (Event.mk.injEq .. |>.mpr ⟨ht.pc,ht.sp,rfl,rfl⟩) _ ?_
  intro b hb result _
  rw [← eq]
  exact finish he ha b hb _ (flag_bound v) result

end Lantern.ARM64.DbDiffer
