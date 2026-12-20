import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Edges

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

structure Chain (e : Setup) (a : Args) (s t : Cpu) (l : Log) : Prop where
  safe : Safe e a (obs s l)
  split : ∀ r, obs s (l++r) = obs s l ++ obs t r

variable {l k : Log}

theorem Chain.join (h : Chain e a s t l) (g : Chain e a t b k) : Chain e a s b (l++k) := by
  refine ⟨by rw [h.split];exact h.safe.join g.safe,?_⟩
  intro r
  rw [List.append_assoc,h.split,g.split,h.split,List.append_assoc]

theorem Segment.chain {ds : List DataAccess} (h : Segment e s t l ds) (ok : All e a ds) :
    Chain e a s t l := ⟨h.good ok,h.observed⟩

theorem SeedEvidence.chain (ha : Admitted e m a) (he : Entry m a)
    (h : SeedEvidence e m a s t l) : Chain e a s t (seedStage e l) := by
  refine ⟨h.safe ha he,?_⟩
  obtain ⟨c,d,f,start,visit,last⟩ := h
  intro r
  have link : seedLog e l = [entry e (seedPC e) (relCall (deltas e.layout e.pr).seed)] ++ l := rfl
  unfold seedStage
  simp only [link,List.append_assoc,start.observed,observed visit.move,
    observed visit.receipt.execution,last.observed]

theorem KeyEvidence.chain (ha : Admitted e m a) (he : Entry m a)
    (h : KeyEvidence e m a s t l) : Chain e a s t (keyStage e l) := by
  refine ⟨h.safe ha he,?_⟩
  obtain ⟨c,d,f,start,visit,last⟩ := h
  intro r
  have link : keyLog e l = [entry e (keyPC e) (relCall (deltas e.layout e.pr).key)] ++ l := rfl
  unfold keyStage
  simp only [link,List.append_assoc,start.observed,observed visit.move,
    observed visit.receipt.execution,last.observed]

theorem FindEvidence.chain (ha : Admitted e m a) (he : Entry m a) (hc : Cache m a)
    (h : FindEvidence e m a s t i l) : Chain e a s t (findStage e l) := by
  refine ⟨h.safe ha he hc,?_⟩
  obtain ⟨c,d,f,start,visit,rfl,_⟩ := h
  intro r
  have link : findLog e l = [entry e (findPC e) (relCall (deltas e.layout e.pr).find)] ++ l := rfl
  unfold findStage
  simp only [link,List.append_assoc,start.observed,observed visit.move,
    observed visit.receipt.execution]

theorem Ended.safe (ha : Admitted e m a) (he : Entry m a)
    {bad : Bool} (h : Ended e a s bad) : Safe e a (obs s (endLog e a bad ++ returnLog e bad)) := by
  obtain ⟨t,seg,acc,calls,depth⟩ := h.proof
  rw [seg.observed]
  apply (seg.good (safeEnd ha he bad)).join
  apply localSafe depth acc
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    rw [show e.cpu.regs.get .rsp = addr (slot e 6) from returnTop ha]
    exact framePermitted ha false (by unfold slot;omega) (by unfold slot;omega)
  · rw [calls];simp

theorem Computation.chain (ha : Admitted e m a) (he : Entry m a)
    (c : Computation e m a s t l) : Chain e a s t l := by
  cases c with
  | direct _ check endRun =>
    exact (check.chain (by simp [All])).join (endRun.chain (safeFallback ha he))
  | overflow _ _ check seeded endRun =>
    exact ((check.chain (by simp [All])).join (seeded.chain ha he)).join (endRun.chain (safeFallback ha he))
  | checked present _ check seeded keyed searched pick endRun =>
    have hc : Cache m a := by simpa only [ite_eq_right present] using he.cache
    exact ((((check.chain (by simp [All])).join (seeded.chain ha he)).join
      (keyed.chain ha he)).join (searched.chain ha he hc)).join (endRun.chain (safeLookup ha he pick))

theorem Execution.safe (ha : Admitted e m a) (he : Entry m a)
    (h : Execution e m a l) : Safe e a (obs e.cpu l) := by
  cases h with
  | short _ start done =>
    rw [start.observed]
    exact (start.good (safeBegin ha he)).join (done.safe ha he)
  | full _ start performed done =>
    have c := performed.chain ha he
    rw [start.observed,c.split]
    exact (start.good (safeBegin ha he)).join (c.safe.join (done.safe ha he))

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
