import LanternProofs.ARM64.DbDiffer.Publish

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

def fastLog (e : Env) (a : Args) :=
  quiet e 7 :: readLog e 8 (a.state+a.start) :: quiet e 9 :: readLog e 10 (a.base+a.start) ::
  quiet e 11 :: quiet e 12 :: resultLog e a

theorem fast (he : Entry m a) (ha : admitted e m a) (hf : a.start+8 ≤ a.common)
    (h : Ready e a 7 s) (ix : get s 11 = addr a.start)
    (base : get s 0 = addr a.base) (state : get s 1 = addr a.state) :
    Runs e m a s (ref m a) (fastLog e a) := by
  have := he.shorter
  refine putStep ha h (regOp .ADD (r 13) (r 1) (r 11)) (by decide) rfl rfl rfl 13 (by decide) (by decide)
    (addr (a.state+a.start)) (quiet e 7) ?_ (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩) _ ?_
  · rw [addRegStep,show get s 1 = _ from state,show get s 11 = _ from ix,← BitVec.ofNat_add]
  intro s1 h1 val1 keep1
  have fits8 : Fits (a.state+a.start) 8 := by have hf := he.stateFit;unfold Fits at hf ⊢;omega
  have ptr1 : get s1 13 + 0#64 = addr (a.state+a.start) := by
    rw [show get s1 13 = _ from val1,BitVec.add_zero]
  refine putStep ha h1 (field 13 13 0) (by decide) rfl rfl rfl 13 (by decide) (by decide)
    (addr (u64At m (a.state+a.start))) (readLog e 8 (a.state+a.start)) ?_ (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,congrArg (fun q => [DataAccess.mk false q 8]) ptr1,rfl⟩) _ ?_
  · exact readStep ha h1 _ _ _ _ ptr1 fits8 (fun q hq => .inl (.inr (by unfold Within at hq ⊢;omega)))
  intro s2 h2 val2 keep2
  refine putStep ha h2 (regOp .ADD (r 14) (r 0) (r 11)) (by decide) rfl rfl rfl 14 (by decide) (by decide)
    (addr (a.base+a.start)) (quiet e 9) ?_ (Event.mk.injEq .. |>.mpr ⟨h2.pc,h2.sp,rfl,rfl⟩) _ ?_
  · rw [addRegStep,show get s2 0 = _ from ((keep2 0 (by decide)).trans ((keep1 0 (by decide)).trans base)),show get s2 11 = _ from ((keep2 11 (by decide)).trans ((keep1 11 (by decide)).trans ix)),← BitVec.ofNat_add]
  intro s3 h3 val3 keep3
  have fits10 : Fits (a.base+a.start) 8 := by have hf := he.baseFit;unfold Fits at hf ⊢;omega
  have ptr3 : get s3 14 + 0#64 = addr (a.base+a.start) := by
    rw [show get s3 14 = _ from val3,BitVec.add_zero]
  refine putStep ha h3 (field 14 14 0) (by decide) rfl rfl rfl 14 (by decide) (by decide)
    (addr (u64At m (a.base+a.start))) (readLog e 10 (a.base+a.start)) ?_ (Event.mk.injEq .. |>.mpr ⟨h3.pc,h3.sp,congrArg (fun q => [DataAccess.mk false q 8]) ptr3,rfl⟩) _ ?_
  · exact readStep ha h3 _ _ _ _ ptr3 fits10 (fun q hq => .inl (.inl (by unfold Within at hq ⊢;omega)))
  intro s4 h4 val4 keep4
  refine putStep ha h4 (eor 13 14) (by decide) rfl rfl rfl 13 (by decide) (by decide)
    (addr (u64At m (a.state+a.start)) ^^^ addr (u64At m (a.base+a.start))) (quiet e 11) ?_ (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩) _ ?_
  · rw [xorStep,show get s4 13 = _ from ((keep4 13 (by decide)).trans ((keep3 13 (by decide)).trans val2)),show get s4 14 = _ from val4]
  intro s5 h5 val5 keep5
  have w : Fragment e s5 (s5.setPC (s5.pc+60)) (quiet e 12) :=
    one (i := ⟨12,by decide⟩) ha.1 (h5.mem.symm ▸ ha.2.loaded) h5.running h5.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨h5.pc,h5.sp,rfl,rfl⟩)
  exact extend w (publishFlag he ha (h5.jump 27 60 rfl) _ val5 (full he hf))

end Lantern.ARM64.DbDiffer
