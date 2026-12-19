import LanternProofs.AddBuilderScan
import LanternProofs.AddBuilderToRegistry
import LanternProofs.ARM64.AddBuilderToRegistry.Safe

namespace Lantern.Proofs.ARM64.AddBuilderToRegistry

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.AddBuilderToRegistry
open Lantern.Proofs.AddBuilderToRegistry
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

theorem finish (ha : admitted e m a) (h : Ready e i s) (last : i = 91 ∨ i = 93) :
    ∃ f, Walk e s f [ev e i] ∧ Returned e f ∧ f.mem = s.mem ∧ get f 0 = get s 0 := by
  have hf : e.prog.fetchMem s.mem s.pc = some retInst := by
    have f := fetch (s := s) ha.1 (h.loaded ha) ⟨i,by omega⟩ h.pc
    exact f.trans (by rcases last with rfl|rfl <;> rfl)
  have run : Walk e s (s.setPC (get s 30)) [ev e i] := by
    have evr : e.mkEvent retInst s = ev e i := by
      rw [ha.1.mkEvent]
      exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩
    rw [← evr,← retStep e.prog s]
    exact .last h.running hf rfl h.running
  exact ⟨_,run,⟨h.saved 30 (by decide) (by decide),h.sp,
    fun j lo hi => h.saved j (by omega) (by omega),h.saved 18 (by decide) (by decide)⟩,rfl,rfl⟩

theorem lastAt (m : Reference.Memory) (a : Args) :
    returnAt m a = 91 ∨ returnAt m a = 93 := by
  unfold returnAt;split <;> simp

def trace (e : Env) (m : Reference.Memory) (a : Args) :=
  routeLog e m a ++ [ev e (returnAt m a)]
theorem length (e : Env) (m : Reference.Memory) (a : Args) : (trace e m a).length ≤ 112+12*a.count := by
  have h := limit e m a 0 a.count
  simp only [trace,routeLog,initLog,List.length_append,List.length_cons,List.length_nil]
  omega

theorem safe (ha : admitted e m a) (he : Entry m a) : Safe e a (trace e m a) := by
  refine (safeRoute ha he).join ?_
  apply localSafe ha <;> simp [ev,calls]



end Lantern.Proofs.ARM64.AddBuilderToRegistry
