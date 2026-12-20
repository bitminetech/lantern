import LanternProofs.X86_64.StorePrune.Observe

namespace Lantern.Proofs.X86_64.StorePrune

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000



open lantern_get_seed (fnAccessList fnAccessOf span_iff)
open Lantern.Reference.GetCommitteeCountPerSlot (Stored sameRead Before)
variable {e : Setup} {m : Lantern.Reference.Memory} {a : Args} {s t : Cpu} {p i j k n : Nat}
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false

open lantern_get_seed (fnDataBytes)

theorem noCalls {xs : Events} (ok : Safe e a xs) : calls e.env xs = [] := by
  cases h : calls e.env xs with
  | nil => rfl
  | cons x xs => exact False.elim (List.not_mem_nil (ok.names x (by rw [h];simp)))


structure Agreement (e d : Setup) (s t : Cpu) (l k : Log) : Prop where
  pc : l.map Prod.fst = k.map Prod.fst
  data : ∀ w, fnDataBytes e.env w (obs s l) = fnDataBytes d.env w (obs t k)
  names : calls e.env (obs s l) = calls d.env (obs t k)

theorem traceAgreement {e d : Setup} {m b : Lantern.Reference.Memory} {a : Args}
    {f g : Cpu} {l k : Log}
    (he : Entry m a) (hf : Entry b a) (ha : Admitted e m a) (hb : Admitted d b a)
    (pub : machine.samePublic e d) (bytes : ∀ p, Readable a p → m p = b p)
    (runf : Run (fetch e) e.cpu l f) (clf : closes 0 l = true)
    (rung : Run (fetch d) d.cpu k g) (clg : closes 0 k = true) :
    Agreement e d e.cpu d.cpu l k := by

  have rel := related ha hb pub
  obtain ⟨hp,ho⟩ := commonPath he hf bytes
  have same := sameEvents rel hp ho

  obtain ⟨_,x,c₁,ok₁,a₁,_⟩ := executed ha he
  obtain ⟨_,y,c₂,ok₂,a₂,_⟩ := executed hb hf
  rw [(closes_unique runf clf x c₁).1,(closes_unique rung clg y c₂).1]
  exact ⟨congrArg (List.map Prod.fst) same,
    fun w => sameData rel w (a₁.trans ((sameAccess rel hp).trans a₂.symm)),
    (noCalls ok₁).trans (noCalls ok₂).symm⟩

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

end Lantern.Proofs.X86_64.StorePrune
