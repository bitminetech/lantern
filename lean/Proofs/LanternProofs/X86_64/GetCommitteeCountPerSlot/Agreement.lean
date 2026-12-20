import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Compose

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

variable {d : Setup} {b : Lantern.Reference.Memory} {l k : Log}
  {s' t' : Cpu}

theorem pairComputation (ha : Admitted e m a) (hb : Admitted d b a) (he : Entry m a) (hf : Entry b a)
    (eq : Related e d) (data : Shared m b a)
    (x : Computation e m a s t l) (y : Computation d b a s' t' k) :
    Paired e d s s' l k := by
  have failed : failedSeed b a = failedSeed m a := by unfold failedSeed;rw [data.seedEq he]
  cases x with
  | direct absent₁ check₁ last₁ =>
    cases y with
    | direct absent₂ check₂ last₂ =>
      have start := pairSegment eq check₁ check₂ eq.testCacheLogEq rfl
      have last := pairSegment eq last₁ last₂ (eq.fallbackEq he data) (fallbackAccessEq he data)
      exact start.join last (check₁.observed _) (check₂.observed _)
    | overflow present₂ flag₂ check₂ seeded₂ last₂ => exact (present₂ absent₁).elim
    | checked present₂ flag₂ check₂ seeded₂ keyed₂ searched₂ pick₂ last₂ => exact (present₂ absent₁).elim
  | overflow present₁ flag₁ check₁ seeded₁ last₁ =>
    cases y with
    | direct absent₂ check₂ last₂ => exact (present₁ absent₂).elim
    | overflow present₂ flag₂ check₂ seeded₂ last₂ =>
      have sd := pairSeedStage ha hb he hf eq data seeded₁ seeded₂
      have start := pairSegment eq check₁ check₂ eq.testCacheLogEq rfl
      have last := pairSegment eq last₁ last₂ (eq.fallbackEq he data) (fallbackAccessEq he data)
      simp only [List.append_assoc]
      refine start.join ?_ (check₁.observed _) (check₂.observed _)
      exact sd.join last ((seeded₁.chain ha he).split _) ((seeded₂.chain hb hf).split _)
    | checked present₂ flag₂ check₂ seeded₂ keyed₂ searched₂ pick₂ last₂ => rw [failed,flag₁] at flag₂;contradiction
  | checked present₁ flag₁ check₁ seeded₁ keyed₁ searched₁ pick₁ last₁ =>
    cases y with
    | direct absent₂ check₂ last₂ => exact (present₁ absent₂).elim
    | overflow present₂ flag₂ check₂ seeded₂ last₂ => rw [failed,flag₁] at flag₂;contradiction
    | checked present₂ flag₂ check₂ seeded₂ keyed₂ searched₂ pick₂ last₂ =>
      obtain ⟨idx,find⟩ := pairFindStage ha hb he hf eq data present₁ searched₁ searched₂
      subst_vars
      have sd := pairSeedStage ha hb he hf eq data seeded₁ seeded₂
      have ky := pairKeyStage ha hb he hf eq data keyed₁ keyed₂
      have start := pairSegment eq check₁ check₂ eq.testCacheLogEq rfl
      have last := pairSegment eq last₁ last₂ (eq.lookupEq he data pick₁) (eq.lookupAccessEq he data)
      simp only [List.append_assoc]
      refine start.join ?_ (check₁.observed _) (check₂.observed _)
      refine sd.join ?_ ((seeded₁.chain ha he).split _) ((seeded₂.chain hb hf).split _)
      refine ky.join ?_ ((keyed₁.chain ha he).split _) ((keyed₂.chain hb hf).split _)
      exact find.join last ((searched₁.chain ha he pick₁.cache).split _)
        ((searched₂.chain hb hf pick₂.cache).split _)

theorem pairExecution (ha : Admitted e m a) (hb : Admitted d b a) (he : Entry m a) (hf : Entry b a)
    (eq : Related e d) (data : Shared m b a)
    (x : Execution e m a l) (y : Execution d b a k) :
    Paired e d e.cpu d.cpu l k := by
  have req := (stateHeader he data.state).2.2
  cases x with
  | short lt start done =>
    cases y with
    | full le _ _ _ => omega
    | short _ start' done' =>
      exact (pairSegment eq start start' (eq.beginLogEq a) (eq.beginAccessEq a)).join
        (pairEnd eq done done') (start.observed _) (start'.observed _)
  | full le start run done =>
    cases y with
    | short lt _ _ => omega
    | full _ start' run' done' =>
      have inner := pairComputation ha hb he hf eq data run run'
      exact (pairSegment eq start start' (eq.beginLogEq a) (eq.beginAccessEq a)).join
        (inner.join (pairEnd eq done done') ((run.chain ha he).split _) ((run'.chain hb hf).split _))
        (start.observed _) (start'.observed _)

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
