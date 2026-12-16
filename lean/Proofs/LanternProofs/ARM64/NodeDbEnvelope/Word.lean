import LanternProofs.ARM64.NodeDbEnvelope.Tag

namespace Lantern.ARM64.NodeDbEnvelope

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeDbEnvelope
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep conditionZero conditionLo retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

open Lantern.Proofs.ARM64.lantern_node_size (lsl lsr lslStep lsrStep multiply lowStep)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {i : Nat}

theorem checkZero (p : Program) (s : State) (offset : BitVec 64) :
    p.evalInst (.cbz .W64 false (r 9) offset) s =
      if get s 9 = 0 then s.setPC (s.pc + offset) else s.advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.readReg, beq_iff_eq]


def wordLog (e : Env) (a : Args) :=
  quiet e 15 :: if a.value = 0 then finishLog e a else tagLog e a

theorem selectWord (he : Entry m a) (ha : admitted e m a)
    (h : Ready e a 15 s)
    (queryVal : get s 10 = addr a.slot) (wordVal : get s 9 = addr a.value)
    (live : a.live) :
    Runs e m a s (ref m a) (wordLog e a) := by
  have hv := (he.inside live).2.2

  have eq : (get s 9 = 0) ↔ a.value = 0 := by
    rw [wordVal,← BitVec.toNat_inj]
    simp only [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hv];rfl
  unfold wordLog
  by_cases nz : a.value = 0
  · rw [ite_eq_left nz]
    refine extend ?_ (finish he ha _ (h.jump 23 32 rfl) _ (refBound m a) ?_)
    · apply one (i := ⟨15,by decide⟩) ha.1 (h.mem.symm ▸ ha.2.loaded) h.running h.pc rfl rfl
      · change e.prog.evalInst (.cbz .W64 false (r 9) 32) s = _
        rw [checkZero,ite_eq_left (eq.mpr nz)]
      · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩
    · rw [getPc,wordVal,reference he,ite_eq_right (Nat.not_lt.mpr live.1),
        ite_eq_right (Nat.not_le.mpr live.2),recordId,ite_eq_left nz,nz]
  · rw [ite_eq_right nz]
    have H : Ready e a 16 s.advancePC :=
      ⟨advancePcAt h.pc,h.running,h.mem,h.sp,h.fp,h.out,h.saved⟩
    refine extend ?_ (encode he ha H (by rw [getNext,queryVal]) (by rw [getNext,wordVal]) live nz)
    apply one (i := ⟨15,by decide⟩) ha.1 (h.mem.symm ▸ ha.2.loaded) h.running h.pc rfl rfl
    · change e.prog.evalInst (.cbz .W64 false (r 9) 32) s = _
      rw [checkZero,ite_eq_right (mt eq.mp nz)]
    · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩

end Lantern.ARM64.NodeDbEnvelope
