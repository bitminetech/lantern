import LanternProofs.GetBuildersSweepWithdrawals
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.Safe

namespace Lantern.Proofs.ARM64.GetBuildersSweepWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetBuildersSweepWithdrawals
open Lantern.Proofs.GetBuildersSweepWithdrawals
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

open Lantern.ARM64.ForkDataRoot (Stable platform store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64



variable {idx : Nat}

abbrev Walk (e : Env) := DWalk e.prog e.mkEvent 0

theorem ready0 (ha : admitted e m a) : Ready e 0 e.state := by
  exact ⟨by rw [ha.2.pc,ha.1.offset],ha.2.running,rfl,fun _ _ _ => rfl,
    ⟨fun _ _ => rfl,fun _ => rfl,fun _ hz => hz⟩⟩

theorem finish (ha : admitted e m a) (h : Ready e i s) (last : i = 141 ∨ i = 143 ∨ i = 145 ∨ i = 147 ∨ i = 149) :
    ∃ f, Walk e s f [ev e i] ∧ Returned e f ∧ f.mem = s.mem ∧ get f 0 = get s 0 := by
  have hf : e.prog.fetchMem s.mem s.pc = some retInst := by
    have f := fetch (s := s) ha.1 (h.loaded ha) ⟨i,by omega⟩ h.pc
    exact f.trans (by rcases last with rfl|rfl|rfl|rfl|rfl <;> rfl)
  have run : Walk e s (s.setPC (get s 30)) [ev e i] := by
    have evr : e.mkEvent retInst s = ev e i := by
      rw [ha.1.mkEvent]
      exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩
    rw [← evr,← retStep e.prog s]
    exact .last h.running hf rfl h.running
  exact ⟨_,run,⟨h.saved 30 (by decide) (by decide),h.sp,
    fun j lo hi => h.saved j (by omega) (by omega),h.saved 18 (by decide) (by decide)⟩,rfl,rfl⟩

theorem lastAt (last : EndAt) :
    returnAt last = 141 ∨ returnAt last = 143 ∨ returnAt last = 145 ∨ returnAt last = 147 ∨ returnAt last = 149 := by
  cases last <;> decide

def trace (e : Env) (a : Args) (last : EndAt) (path : Tape) :=
  eventsLog e a path ++ [ev e (returnAt last)]
theorem length (e : Env) {last : EndAt} {path : Tape} (sched : Schedule m a last path) :
    (trace e a last path).length ≤ 16*(80*visits a+9)+1 := by
  have h := sched.bounds.2
  have w := eventBound e a path
  rw [trace,List.length_append]
  change (eventsLog e a path).length + 1 ≤ _
  omega

theorem safe (ha : admitted e m a) (he : Entry m a) {last : EndAt} {path : Tape}
    (sched : Schedule m a last path) : Safe e a (trace e a last path) := by
  refine (safeRoute ha he sched.bounds.1).join ?_
  apply localSafe ha <;> simp [ev,calls]




end Lantern.Proofs.ARM64.GetBuildersSweepWithdrawals
