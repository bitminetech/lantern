import LanternProofs.ARM64.ConsolidationUpdate.Store
import LanternProofs.ARM64.ConsolidationUpdate.Calc

namespace Lantern.Proofs.ARM64.ConsolidationUpdate

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ChurnUpdate Lantern.Proofs.ChurnUpdate
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64


def okLog (e : Env) (a : Args) :=
  [ev e 40 (pair (queue .consolidation a) true),ev e 41 (wr a.out 8),ev e 42 (wr a.verdict 8),ev e 43]
def badLog (e : Env) (a : Args) := [ev e 44,ev e 45 (wr a.verdict 8)]

structure Exit (e : Env) (m : Reference.Memory) (a : Args) (t : State) : Prop where
  ready : Ready e 46 t
  saved : savedRegs e t.mem.read8
  frame : Frame e a m t.mem.read8

theorem written (ha : admitted e m a) (he : Entry .consolidation m a) (h : Data e m a s 40)
    {left epoch : Nat} (l6 : get s 6 = addr left) (e3 : get s 3 = addr epoch)
    (lf : left < 2^64) (ef : epoch < 2^64) :
    ∃ t, Exit e m a t ∧ Segment e s t (okLog e a) ∧ accepted .consolidation a t.mem.read8 epoch left := by
  obtain ⟨u,hu,wu,ul,ue,su,fu,ru⟩ := pairWrite ha he h l6 e3 lf ef
  obtain ⟨v,hv,wv,vo,sv,fv,av,rv⟩ := publish ha hu (by decide) (outFit he)
    (fun _ z => .inr (.inl z)) 3 4 rfl ((ru 4).trans h.out) ef ((ru 3).trans e3) su fu
  obtain ⟨w,hw,ww,wv',sw,fw,aw,_⟩ := publish ha hv (by decide) he.verdictFit
    (fun _ z => .inr (.inr z)) 31 5 rfl ((rv 5).trans ((ru 5).trans h.verdict))
    (v:=0) (by decide) rfl sv fv
  let t := w.setPC (atPC e 46)
  have cpu : e.prog.evalInst (.b 12) w = t := by
    change w.setPC (w.pc + 12#64) = _
    rw [hw.pc,atPC,BitVec.add_assoc];rfl
  have wt := one ha hw (by decide) (op:=.b 12) rfl rfl rfl cpu []
    (Event.mk.injEq .. |>.mpr ⟨hw.pc,hw.sp,rfl,rfl⟩)
  have seq (q : Reference.Address) (hq : Within (queue .consolidation a) 16 q) : w.mem.read8 q = u.mem.read8 q := by
    have hs := queueIn he hq
    have ho := outState he
    have hv' := he.stateVerdict
    exact (aw _ (by unfold Apart Within at *;omega)).trans (av _ (by unfold Apart Within at *;omega))
  have keep (p : Nat) (h1 : queue .consolidation a ≤ p) (h2 : p+8 ≤ queue .consolidation a+16) :
      u64At w.mem.read8 p = u64At u.mem.read8 p :=
    wordEq (Nat.le_trans h2 (queueFit he)) (fun q hq => seq q (by unfold Within at *;omega))
  have out : u64At w.mem.read8 a.out = epoch := by
    have ap := he.outVerdict
    exact (wordEq (outFit he) (fun q hq => aw q (by unfold Apart Within at *;omega))).trans vo.2
  exact ⟨t,⟨⟨rfl,hw.running,hw.sp,hw.saved,hw.stable⟩,sw,fw⟩,wu.join (wv.join (ww.join wt)),
    wv',⟨ef,out⟩,⟨lf,(keep _ (by omega) (by omega)).trans ul.2⟩,
    ⟨ef,(keep _ (by omega) (by omega)).trans ue.2⟩⟩

theorem failWrite {l : Site} (ha : admitted e m a) (he : Entry .consolidation m a) (hl : Layout e a l)
    (h : Base e m a s 44) :
    ∃ t, Exit e m a t ∧ Segment e s t (badLog e a) ∧ rejected m a t.mem.read8 := by
  obtain ⟨u,hu,wu,u10,ru,mu⟩ := register ha h.ready (by decide) (op:=movZ 10 4) rfl rfl rfl
    10 (by decide) _ (movZStep _ _ _ _) [] (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.ready.sp,rfl,rfl⟩)
  have frame : Frame e a m u.mem.read8 := by rw [mu];exact fun q _ ns => h.outside q ns
  obtain ⟨t,ht,wt,val,st,ft,at',_⟩ := publish ha hu (by decide) he.verdictFit
    (fun _ z => .inr (.inr z)) 10 5 rfl ((ru 5 (by decide) (by decide)).trans h.verdict)
    (v:=Status.INVALID_OVERFLOW) (by decide) u10 (mu.symm ▸ h.saved) frame
  refine ⟨t,⟨ht,st,ft⟩,wu.join wt,val,?_,?_⟩
  · intro q hq
    have ap := he.stateVerdict
    rw [at' q (by unfold Apart Within at *;omega),mu]
    exact h.outside q (hl.separate q (.inl (.inl (.inl hq))))
  · intro q hq
    have ap := he.outVerdict
    rw [at' q (by unfold Apart Within at *;omega),mu]
    exact h.outside q (hl.separate q (.inl (.inl (.inr (.inr hq)))))

end Lantern.Proofs.ARM64.ConsolidationUpdate
