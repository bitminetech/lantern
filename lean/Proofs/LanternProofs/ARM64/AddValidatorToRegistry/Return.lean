import LanternProofs.ARM64.AddValidatorToRegistry.Tail
import LanternProofs.ARM64.AddValidatorToRegistry.Small
import LanternProofs.AddValidatorToRegistry.Finish
import LanternProofs.ARM64.AddValidatorToRegistry.Basic

namespace Lantern.Proofs.ARM64.AddValidatorToRegistry

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.AddValidatorToRegistry
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
open Lantern.Proofs.AddBuilderToRegistry (first diff byte64 written)
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64

abbrev Walk (e : Env) := DWalk e.prog e.mkEvent 0

theorem ready0 (ha : admitted e m a) : Ready e 0 e.state := by
  exact ⟨by rw [ha.2.pc,ha.1.offset],ha.2.running,rfl,fun _ _ _ => rfl,
    ⟨fun _ _ => rfl,fun _ => rfl,fun _ hz => hz⟩⟩

theorem finish (ha : admitted e m a) (h : Ready e i s) (last : i = 108) :
    ∃ f, Walk e s f [ev e i] ∧ Returned e f ∧ f.mem = s.mem ∧ get f 0 = get s 0 := by
  have hf : e.prog.fetchMem s.mem s.pc = some retInst := by
    have f := fetch (s := s) ha.1 (h.loaded ha) ⟨i,by omega⟩ h.pc
    exact f.trans (by subst i;rfl)
  have run : Walk e s (s.setPC (get s 30)) [ev e i] := by
    have evr : e.mkEvent retInst s = ev e i := by
      rw [ha.1.mkEvent]
      exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩
    rw [← evr,← retStep e.prog s]
    exact .last h.running hf rfl h.running
  exact ⟨_,run,⟨h.saved 30 (by decide) (by decide),h.sp,
    fun j lo hi => h.saved j (by omega) (by omega),h.saved 18 (by decide) (by decide)⟩,rfl,rfl⟩


def Complete (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State) (l : List Event) :=
  ∃ f, Walk e s f l ∧ Returned e f ∧ result m a (get f 0).toNat f.mem.read8

theorem prepend {l r : List Event} (p : Segment e s t l) (q : Complete e m a t r) :
    Complete e m a s (l++r) := by
  obtain ⟨f,w,o⟩ := q
  exact ⟨f,p w,o⟩

end Lantern.Proofs.ARM64.AddValidatorToRegistry
