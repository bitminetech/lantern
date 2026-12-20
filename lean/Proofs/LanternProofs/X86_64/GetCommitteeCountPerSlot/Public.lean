import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Agreement

import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.GetCommitteeCountPerSlot

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000


open lantern_get_seed (fnAccessList fnAccessOf span_iff)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t b : Cpu} {i j p n : Nat}


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 8000000

theorem traceAgreement {e d : Setup} {m b : Lantern.Reference.Memory} {a : Args}
    {f g : Cpu} {l k : Log}
    (he : Entry m a) (hf : Entry b a) (ha : Admitted e m a) (hb : Admitted d b a)
    (pub : machine.samePublic e d) (bytes : ∀ p, Readable a p → m p = b p)
    (runf : Run (fetch e) e.cpu l f) (clf : closes 0 l = true)
    (rung : Run (fetch d) d.cpu k g) (clg : closes 0 k = true) :
    Paired e d e.cpu d.cpu l k := by
  have eq : Related e d := ⟨pub.1,ha.preset.trans hb.preset.symm,pub.2.2.2.2.2.2.1⟩
  obtain ⟨_,_,w₁,c₁,x,_⟩ := executed ha he
  obtain ⟨_,_,w₂,c₂,y,_⟩ := executed hb hf
  rw [(closes_unique runf clf w₁ c₁).1,(closes_unique rung clg w₂ c₂).1]
  exact pairExecution ha hb he hf eq (shared he bytes) x y

theorem publicTrace : spec.PublicTrace machine := by
  intro e d m b a f g r v he hf ha hb pub bytes ex ey
  obtain ⟨_,u,cl,rfl⟩ := ex
  obtain ⟨_,w,ck,rfl⟩ := ey
  have h := traceAgreement (e := e) (d := d) (f := f) (g := g) he hf ha hb pub
    (fun p hp => bytes p hp id) u cl w ck
  exact ⟨h.data false,h.data true,h.names,rfl,
    by simpa only [lantern_get_seed.fnProject,List.length_map] using congrArg List.length h.pc⟩

def controlExecution (e : Setup) (f : Cpu) (pcs : List (BitVec 64)) : Prop :=
  ∃ tr, Run (fetch e) e.cpu tr f ∧ closes 0 tr = true ∧ pcs = tr.map Prod.fst

theorem controlTrace :
    ∀ (e d : machine.Env) (m b : Lantern.Reference.Memory) (a : Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      spec.entry m a → spec.entry b a →
      machine.admissible e m a → machine.admissible d b a → machine.samePublic e d →
      (∀ p, spec.readable m a p → ¬spec.secret m a p → m p = b p) →
      controlExecution e f xs → controlExecution d g ys → xs = ys := by
  intro e d m b a f g xs ys he hf ha hb pub bytes ex ey
  obtain ⟨_,u,cl,rfl⟩ := ex
  obtain ⟨_,w,ck,rfl⟩ := ey
  exact (traceAgreement (e := e) (d := d) (f := f) (g := g) he hf ha hb pub
    (fun p hp => bytes p hp id) u cl w ck).pc

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
