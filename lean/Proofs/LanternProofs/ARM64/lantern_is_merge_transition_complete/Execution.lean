import LanternProofs.ARM64.lantern_is_merge_transition_complete.Enter
import LanternProofs.ARM64.lantern_is_merge_transition_complete.Finish

/-! The Bellatrix ARM64 entry runs to the real caller return with the pinned result. -/
namespace Lantern.Proofs.ARM64.lantern_is_merge_transition_complete

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.IsMergeTransitionComplete
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

theorem savedSurvive {e m a} {s t : State} (ha : Admit e m a) (hf : FrameBytes e s t)
    (hs : SavedWords e s 12) : SavedWords e t 12 := by
  intro k hk
  rw [← hs k hk]
  apply readWordAgree
  intro j hj
  have hfit := slotFits ha (k := 8*k) (by omega)
  have hh := within_addr hfit hj
  apply hf
  all_goals
    simp only [lenSlot, flagSlot, Within] at *
    omega

theorem outputSlotSurvives {e m a} {s t : State} (ha : Admit e m a) (hf : FrameBytes e s t) :
    t.mem.read64 (addr (outSlot e)) = s.mem.read64 (addr (outSlot e)) := by
  apply readWordAgree
  intro j hj
  have hh := within_addr (slotFits ha (k := 96) (by decide)) hj
  apply hf
  all_goals
    simp only [lenSlot, flagSlot, outSlot, Within] at *
    omega

noncomputable def fullTrace (e : Env) (m : Lantern.Reference.Memory) (a : Args) : List Event :=
  (((entryTrace e a ++ coreTrace e m a) ++ finishTrace e a) ++ restoreTrace e a.preset 5) ++ returnTrace e a.preset

structure Executed (e : Env) (m : Lantern.Reference.Memory) (a : Args) (f : State) (ev : List Event) : Prop where
  walked : DWalk e.prog e.mkEvent 0 e.state f ev
  returned : Returned e f
  floating : lantern_all_zero.floatingState f = lantern_all_zero.floatingState e.state
  status : f.readReg64 (.gpr 0#5) = 0#64
  output : f.mem.read64 (addr a.out) = addr (flag m a)
  memory : ∀ q, ¬stack e q → ¬writable m a q → f.mem.read8 q = m q
  steps : ev.length ≤ 2754
  trace : ev = fullTrace e m a

theorem execution {e m a} (he : Entry m a) (ha : Admit e m a) :
    ∃ f ev, Executed e m a f ev := by
  obtain ⟨s, es, hs, hsl, hsf, hsp, hss, hso, hse⟩ := establishFrame he ha
  obtain ⟨t, et, ht, htl, htf, htm, htv, htp, hte⟩ := completeScans he ha hsf hsp
  have htSave := savedSurvive ha htm hss
  have htOut := (outputSlotSurvives ha htm).trans hso
  obtain ⟨u, eu, hu, hul, hup, hum, huf, husp, hus, hur, huv, hu18, hufp, hue⟩ :=
    writeResult he ha htf htSave htp htOut htv
  obtain ⟨v, ev, hv, hvl, hvp, hvm, hvsp, hvr, hvreg, hvfp, hve⟩ :=
    restoreRun ha huf hus husp hur hup 5 (by decide)
  have hpp : v.pc = wrapperPC e (atMain a.preset 0xe0) := by
    have h : atMain a.preset 0xcc + 4 * 5 = atMain a.preset 0xe0 := by cases a.preset <;> decide
    rwa [h] at hvp
  have hvSave : SavedWords e v 12 := by
    intro j hj
    rw [hvm, hus _ hj]
  have hvRegs (r : BitVec 5) (hr₀ : 18 ≤ r.toNat) (hr₁ : r.toNat ≤ 28) :
      v.readReg64 (.gpr r) = e.state.readReg64 (.gpr r) := by
    rw [hvreg]
    by_cases h : r.toNat = 18
    · have hh : r = 18#5 := BitVec.eq_of_toNat_eq h
      rw [hh, ite_eq_right (by decide)]
      exact hu18
    · rw [ite_eq_left (by omega : 29-2*5 ≤ r.toNat ∧ r.toNat ≤ 28)]
  obtain ⟨f, ef, hf, hfl, hfr, hfm, hfv, hfp, hfe⟩ :=
    closeAndReturn ha (hvm ▸ huf) hvSave (hvsp.trans husp) hvr hpp hvRegs
  have hzero : v.readReg64 (.gpr 0#5) = 0#64 := by
    rw [hvreg, ite_eq_right (by decide), huv]
  refine ⟨f, (((es ++ et) ++ eu) ++ ev) ++ ef, ⟨(((hs.append ht).append hu).append hv) f ef hf,
    hfr, hfp.trans (hvfp.trans hufp), hfv.trans hzero, ?_, ?_, ?_, ?_⟩⟩
  · rw [hfm, hvm, hum, readStored _ _ _ he.outFits]
  · intro q hq ho
    rw [hfm, hvm, hum, read8_write64_outside _ _ he.outFits _ _ ho]
    exact htf.preserved q hq
  · simp only [List.length_append, hul, hvl, hfl]
    omega
  · rw [hse, hte, hue, hve, hfe, fullTrace]

end Lantern.Proofs.ARM64.lantern_is_merge_transition_complete
