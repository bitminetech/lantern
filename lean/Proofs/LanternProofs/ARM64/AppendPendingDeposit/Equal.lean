import LanternProofs.ARM64.AppendPendingDeposit.Audit

namespace Lantern.ARM64.AppendPendingDeposit

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AppendPendingDeposit
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 12000
set_option maxHeartbeats 3800000




theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  obtain ⟨t,walk,retOk,postOk,frame⟩ := execution ha he
  refine ⟨⟨t, project e t (footprint e a),footprint e a,walk,rfl⟩,?_⟩
  intro f run ex
  obtain ⟨trace,hw,rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := DWalk.unique hw walk
  refine ⟨⟨postOk,fun q hq => Or.inl (access e he true q hq),
    fun q hq => Or.inl (access e he false q hq),fun q hq _ _ => frame q hq,
    fun hn q _ => rollback postOk frame hn q,fun _ => rfl,?_,?_,?_,rfl⟩,retOk⟩
  · intro c hc
    change c ∈ calls e (footprint e a) at hc
    rw [callFree e he] at hc
    exact (List.not_mem_nil hc).elim
  · exact Nat.le_of_eq (stackZero e he)
  · exact bound e a

theorem publicTrace : (spec).PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ hp _ ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution ha₁ he₁
  obtain ⟨_, hw₂, _⟩ := execution ha₂ he₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  rcases hp with ⟨hb, hz, _, hk, _, hs, _⟩

  have hd (w : Bool) : dataBytes e₁ w (footprint e₁ a) = dataBytes e₂ w (footprint e₂ a) := by
    rw [sameLog a hb hs]
    simp only [dataBytes,stack,image,hb,hz,hk,hs]
  refine ⟨hd false,hd true,(callFree e₁ he₁).trans (callFree e₂ he₂).symm,rfl,?_⟩
  exact congrArg List.length (sameLog a hb hs)

def controlExecution (e : Env) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace, DWalk e.prog e.mkEvent 0 e.state f trace ∧ pcs = trace.map Event.pc

abbrev ControlTrace := Lantern.Reference.AppendPendingDeposit.ControlTrace (machine) controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp _ ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution ha₁ he₁
  obtain ⟨_, hw₂, _⟩ := execution ha₂ he₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  rw [sameLog a hp.1 hp.2.2.2.2.2.1]

end Lantern.ARM64.AppendPendingDeposit
