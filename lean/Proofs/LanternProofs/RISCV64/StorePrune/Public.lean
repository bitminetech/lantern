import LanternProofs.RISCV64.StorePrune.Observe

noncomputable section
namespace Lantern.Proofs.RISCV64.StorePrune

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)


open Lantern.RISCV64.lantern_get_seed (isRetInst)
open Lantern.Reference.GetCommitteeCountPerSlot (Before Stored sameRead)
variable {e : Setup} {m : Lantern.Reference.Memory} {a : Args} {s t : Final} {p i j k n : Nat}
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
    {f g : Final} {l k : List Event}
    (he : Entry m a) (hf : Entry b a) (ha : Admitted e m a) (hb : Admitted d b a)
    (pub : machine.samePublic e d) (bytes : ∀ p, Readable a p → m p = b p)
    (runf : Walk e.sail e.cpu f.sail f.cpu l)
    (rung : Walk d.sail d.cpu g.sail g.cpu k) :
    Agreement e d l k := by

  have rel := related ha hb pub
  obtain ⟨hp,ho⟩ := commonPath he hf bytes
  have same := sameEvents rel hp ho

  obtain ⟨_,x,ok₁,_⟩ := executed ha he
  obtain ⟨_,y,ok₂,_⟩ := executed hb hf
  rw [(Walk.unique runf x).2.2,(Walk.unique rung y).2.2]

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

def controlExecution (e : Setup) (f : Final) (pcs : List (BitVec 64)) : Prop :=
  ∃ tr, Walk e.sail e.cpu f.sail f.cpu tr ∧ pcs = tr.map Event.pc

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

end Lantern.Proofs.RISCV64.StorePrune
