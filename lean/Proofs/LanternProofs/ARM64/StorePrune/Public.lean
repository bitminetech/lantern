import LanternProofs.ARM64.StorePrune.Observe

namespace Lantern.Proofs.ARM64.StorePrune

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_store_prune

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000



open Lantern.ARM64.ForkDataRoot (Stable)
open Lantern.Proofs.ARM64.lantern_app_store_slot (getPutSame getPutOther getNext getPc)
open Lantern.Reference.GetCommitteeCountPerSlot (Stored sameRead Before)
variable {e : Setup} {m : Lantern.Reference.Memory} {a : Args} {s t : State} {p i j k n : Nat}
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false


theorem noCalls {xs : List Event} (ok : Safe e a xs) : calls e.env xs = [] := by
  cases h : calls e.env xs with
  | nil => rfl
  | cons x xs => exact False.elim (List.not_mem_nil (ok.names x (by rw [h];simp)))


structure Agreement (e d : Setup) (l k : List Event) : Prop where
  pc : l.map Event.pc = k.map Event.pc
  data : ∀ w, dataBytes e.env w l = dataBytes d.env w k
  names : calls e.env l = calls d.env k

theorem traceAgreement {e d : Setup} {m b : Lantern.Reference.Memory} {a : Args}
    {f g : State} {l k : List Event}
    (he : Entry m a) (hf : Entry b a) (ha : Admitted e m a) (hb : Admitted d b a)
    (pub : machine.samePublic e d) (bytes : ∀ p, Readable a p → m p = b p)
    (runf : DWalk e.env.prog e.env.mkEvent 0 e.state f l)
    (rung : DWalk d.env.prog d.env.mkEvent 0 d.state g k) :
    Agreement e d l k := by

  have rel := related ha hb pub
  obtain ⟨hp,ho⟩ := commonPath he hf bytes
  have same := sameEvents rel hp ho

  obtain ⟨_,x,ok₁,_⟩ := executed ha he
  obtain ⟨_,y,ok₂,_⟩ := executed hb hf
  rw [(DWalk.unique runf x).2,(DWalk.unique rung y).2]

  exact ⟨congrArg (List.map Event.pc) same,fun w => sameData rel w same,
    (noCalls ok₁).trans (noCalls ok₂).symm⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e d m b a f g r v he hf ha hb pub bytes ex ey
  obtain ⟨_,u,rfl⟩ := ex
  obtain ⟨_,w,rfl⟩ := ey
  have h := traceAgreement (e := e) (d := d) (f := f) (g := g) he hf ha hb pub
    (fun p hp => bytes p hp id) u w
  exact ⟨h.data false,h.data true,h.names,rfl,
    by simpa only [Contract.project,List.length_map] using congrArg List.length h.pc⟩

def controlExecution (e : Setup) (f : State) (pcs : List (BitVec 64)) : Prop :=
  ∃ tr, DWalk e.env.prog e.env.mkEvent 0 e.state f tr ∧ pcs = tr.map Event.pc

theorem controlTrace :
    ∀ (e d : machine.Env) (m b : Lantern.Reference.Memory) (a : Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      spec.entry m a → spec.entry b a →
      machine.admissible e m a → machine.admissible d b a → machine.samePublic e d →
      (∀ p, spec.readable m a p → ¬spec.secret m a p → m p = b p) →
      controlExecution e f xs → controlExecution d g ys → xs = ys := by
  intro e d m b a f g xs ys he hf ha hb pub bytes ex ey
  obtain ⟨_,u,rfl⟩ := ex
  obtain ⟨_,w,rfl⟩ := ey
  exact (traceAgreement (e := e) (d := d) (f := f) (g := g) he hf ha hb pub
    (fun p hp => bytes p hp id) u w).pc

end Lantern.Proofs.ARM64.StorePrune
