import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Agreement

import LanternProofs.GetCommitteeCountPerSlot.Entries
import LanternProofs.ARM64.ActivationChurn.Witness
import LanternProofs.ARM64.lantern_compute_fork_data_root.Equal

namespace Lantern.Proofs.ARM64.GetCommitteeCountPerSlot

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_get_committee_count_per_slot

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000


open Lantern.ARM64.ForkDataRoot (Stable)
open Lantern.Proofs.ARM64.lantern_app_store_slot (getPutSame getPutOther getNext getPc)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t u : State} {i j p n : Nat}


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 8000000

theorem traceAgreement {e d : Setup} {m b : Lantern.Reference.Memory} {a : Args}
    {f g : State} {l k : List Event}
    (he : Entry m a) (hf : Entry b a) (ha : Admitted e m a) (hb : Admitted d b a)
    (pub : machine.samePublic e d) (bytes : ∀ p, Readable a p → m p = b p)
    (runf : DWalk e.env.prog e.env.mkEvent 0 e.state f l)
    (rung : DWalk d.env.prog d.env.mkEvent 0 d.state g k) :
    Paired e d l k := by
  have eq : Related e d := ⟨pub.1,ha.preset.trans hb.preset.symm,pub.2.2.2.2.2.2.1⟩
  obtain ⟨_,_,w₁,x,_⟩ := executed ha he
  obtain ⟨_,_,w₂,y,_⟩ := executed hb hf
  rw [(DWalk.unique runf w₁).2,(DWalk.unique rung w₂).2]
  exact pairExecution ha hb he hf eq (shared he bytes) x y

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

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
