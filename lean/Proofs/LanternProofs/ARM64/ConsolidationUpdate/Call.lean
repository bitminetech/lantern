import LanternProofs.ARM64.ConsolidationUpdate.Save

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


def before (e : Env) (a : Args) := prep e ++ [Event.mk (atPC e 7) (addr (low e)) [] (some (target e a))]

structure Call (e : Env) (m : Reference.Memory) (a : Args) (s : State) : Prop where
  running : s.status = .Running
  sp : s.sp = addr (low e)
  stable : Stable e s.mem
  pc : s.pc = target e a
  link : get s 30 = atPC e 8
  x0 : get s 0 = addr a.state
  x1 : get s 1 = addr a.config
  x2 : get s 2 = addr a.scratch
  x3 : get s 3 = addr (tmp e)
  saved : Saved e s.mem.read8
  outside : Original e m s.mem.read8
  rest : ∀ j, 18 ≤ j → j ≤ 28 → get s j = get e.state j
  lift : ∀ ⦃f log⦄, DWalk e.prog e.mkEvent 1 s f log → DWalk e.prog e.mkEvent 0 e.state f (before e a ++ log)

theorem invoke (ha : admitted e m a) : ∃ t, Call e m a t := by
  obtain ⟨s,hp⟩ := prepare ha
  have h := hp.ready
  let off := (callImm (e.base+28#64) (target e a)).signExtend 64 <<< 2
  let t := (put s 30 (atPC e 8)).setPC (target e a)
  have back : atPC e 7 + off = target e a := by
    change e.base+28#64+((callImm (e.base+28#64) (target e a)).signExtend 64 <<< 2) = _
    have reach : CallReach (e.base + 28#64) (target e a) := ha.1.reach
    rw [reach]
    bv_omega
  have pc : s.pc + off = target e a := h.pc.symm ▸ back
  have cpu : e.prog.evalInst (.bl off) s = t := by
    change (s.writeReg64 .lr (s.pc+4#64)).setPC (s.pc+off) = _
    rw [pc,show s.pc+4#64 = atPC e 8 from forward h.pc]
    rfl
  have other (j : Nat) (hj : j < 30) : get t j = get s j := by
    change get (put s 30 (atPC e 8)) j = _
    apply getPutOther
    intro hyp
    have := congrArg BitVec.toNat hyp
    simp only [BitVec.toNat_ofNat] at this
    omega
  refine ⟨t,h.running,h.sp,h.stable,rfl,rfl,(other 0 (by decide)).trans hp.x0,
    (other 1 (by decide)).trans hp.x1,(other 2 (by decide)).trans hp.x2,
    (other 3 (by decide)).trans hp.x3,hp.saved,hp.outside,
    fun j l u => (other j (by omega)).trans (h.saved j l u),?_⟩
  intro f log w
  have hf : e.prog.fetchMem s.mem s.pc = some (.bl off) := fetch ha.1 (h.loaded ha) ⟨7,by decide⟩ h.pc
  have obs : e.mkEvent (.bl off) s = Event.mk (atPC e 7) (addr (low e)) [] (some (target e a)) := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,congrArg some pc⟩
  rw [before,List.append_assoc,List.singleton_append,← obs]
  exact hp.path (.step h.running hf (by simp [isReturn]) (cpu.symm ▸ w))

theorem Call.inputs (ha : admitted e m a) (he : Entry .consolidation m a) (h : Call e m a s) :
    SameConsolidation m s.mem.read8 a :=
  sameConsolidation he (fun p hp => (h.outside p (fun hs => (ha.2.stackApart p hs).2.1 hp)).symm)

theorem tmpSlot (ha : admitted e m a) (he : Entry .consolidation m a)
    (sep : ∀ p, argumentByte a p → ¬stack e p) :
    ActivationCall.Slot a.toLimit (tmp e) := by
  have ft : Fits (tmp e) 8 := localFit ha (i:=48) (by decide)
  have ts : ∀ p, Within (tmp e) 8 p → stack e p :=
    fun _ h => localByte ha (i:=48) (by decide) h
  have len := slotInside he
  have scr := scratchHeader he
  have align : tmp e % 8 = 0 := by have := lowAligned ha;unfold tmp;omega
  refine ⟨⟨align,ft,?_,?_⟩,?_⟩
  · exact BalanceChurn.apart_of_not_both_within ft (stateFit he) (by decide) (by omega)
      (fun p h u => sep p (.inl (.inl (.inl u))) (ts p h))
  · exact BalanceChurn.apart_of_not_both_within ft (scratchFit he) (by decide) (by omega)
      (fun p h u => sep p (.inl (.inl (.inr (.inl u)))) (ts p h))
  · exact BalanceChurn.apart_of_not_both_within ft (cfgFit he) (by decide) (by decide)
      (fun p h u => sep p (.inl (.inr u)) (ts p h))

end Lantern.Proofs.ARM64.ConsolidationUpdate
