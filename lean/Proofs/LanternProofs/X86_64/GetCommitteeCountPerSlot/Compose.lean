import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.MatchLogs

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


open lantern_get_seed (fnDataBytes)

theorem Paired.join {l' k' : Log} (x : Paired e d s s' l k) (y : Paired e d t t' l' k')
    (hx : obs s (l++l') = obs s l ++ obs t l')
    (hy : obs s' (k++k') = obs s' k ++ obs t' k') : Paired e d s s' (l++l') (k++k') := by
  refine ⟨by rw [List.map_append,List.map_append,x.pc,y.pc],fun w => ?_,?_⟩
  · have h := x.data w
    have h' := y.data w
    rw [hx,hy]
    simp only [fnDataBytes,fnAccessList,List.flatMap_append,List.filter_append] at h h' ⊢
    rw [h,h']
  · have h := x.names
    have h' := y.names
    rw [hx,hy]
    simp only [calls,List.filterMap_append] at h h' ⊢
    rw [h,h']

theorem pairSegment {ds ds' : List DataAccess} (eq : Related e d)
    (x : Segment e s t l ds) (y : Segment d s' t' k ds') (log : l = k) (acc : ds = ds') :
    Paired e d s s' l k :=
  ⟨congrArg _ log,eq.data _ _ _ _ (x.accesses.trans (acc.trans y.accesses.symm)),
    x.silent.trans y.silent.symm⟩

theorem pairCall {i j u v : Val} (eq : Related e d)
    (x : Run (fetch e) s [(i,relCall u)] t) (y : Run (fetch d) s' [(j,relCall v)] t')
    (sp : s.regs.get .rsp = addr (frame e)) (sp' : s'.regs.get .rsp = addr (frame d))
    (logs : [(i,relCall u)] = [(j,relCall v)]) :
    Paired e d s s' [(i,relCall u)] [(j,relCall v)] := by
  have pc {s t : Cpu} {e : Setup} {p : Val} {op : Instr} (r : Run (fetch e) s [(p,op)] t) :
      s.rip = p := by cases r;rfl
  have ip := pc x
  have ip' := pc y
  have regs := sp.trans (by rw [eq.frameEq];exact sp'.symm : _ = s'.regs.get .rsp)
  refine ⟨congrArg _ logs,eq.data _ _ _ _ ?_,?_⟩
  · rw [logs]
    exact congrArg (fun p => [DataAccess.mk true (p - 8#64) 8]) regs
  · have ij := congrArg Prod.fst (List.cons.inj logs).1
    change i = j at ij
    rw [logs]
    change [e.layout.names .x86_64 (s.rip + 5 + v)] =
      [d.layout.names .x86_64 (s'.rip + 5 + v)]
    rw [ip,ip',ij,eq.base]

theorem pairEnd {bad : Bool} (eq : Related e d) (x : Ended e a s bad) (y : Ended d a s' bad) :
    Paired e d s s' (endLog e a bad ++ returnLog e bad) (endLog d a bad ++ returnLog d bad) := by
  obtain ⟨_,p,acc,cs,_⟩ := x.proof
  obtain ⟨_,q,acc',cs',_⟩ := y.proof
  refine (pairSegment eq p q (eq.endLogEq a bad) (eq.endAccessEq a bad)).join
    ?_ (p.observed _) (q.observed _)
  exact ⟨congrArg _ (eq.returnLogEq bad),eq.data _ _ _ _ (acc.trans (eq.returnAccessEq.trans acc'.symm)),
    cs.trans cs'.symm⟩

theorem pairSeedStage (ha : Admitted e m a) (hb : Admitted d b a) (he : Entry m a) (hf : Entry b a)
    (eq : Related e d) (data : Shared m b a)
    (x : SeedEvidence e m a s t l) (y : SeedEvidence d b a s' t' k) :
    Paired e d s s' (seedStage e l) (seedStage d k) := by
  obtain ⟨_,_,_,px,vx,rx⟩ := x
  obtain ⟨_,_,_,py,vy,ry⟩ := y
  have pair := relatedSeed ha hb he hf eq data vx vy
  have head₁ : seedLog e l = [entry e (seedPC e) (relCall (deltas e.layout e.pr).seed)] ++ l := rfl
  have head₂ : seedLog d k = [entry d (seedPC d) (relCall (deltas d.layout d.pr).seed)] ++ k := rfl
  unfold seedStage
  rw [head₁,head₂,List.append_assoc (setupSeedLog e),List.append_assoc (setupSeedLog d)]
  have call := pairCall eq vx.move vy.move vx.sp vy.sp eq.seedHead
  refine (pairSegment eq px py eq.setupSeedLogEq eq.setupSeedAccessEq).join
    ?_ (px.observed _) (py.observed _)
  rw [List.append_assoc,List.append_assoc]
  refine call.join ?_ (observed vx.move _) (observed vy.move _)
  exact pair.join (pairSegment eq rx ry eq.testSeedLogEq rfl)
    (observed vx.receipt.execution _) (observed vy.receipt.execution _)

theorem pairKeyStage (ha : Admitted e m a) (hb : Admitted d b a) (he : Entry m a) (hf : Entry b a)
    (eq : Related e d) (data : Shared m b a)
    (x : KeyEvidence e m a s t l) (y : KeyEvidence d b a s' t' k) :
    Paired e d s s' (keyStage e l) (keyStage d k) := by
  obtain ⟨_,_,_,px,vx,rx⟩ := x
  obtain ⟨_,_,_,py,vy,ry⟩ := y
  have pair := relatedKey ha hb he hf eq data vx vy
  have head₁ : keyLog e l = [entry e (keyPC e) (relCall (deltas e.layout e.pr).key)] ++ l := rfl
  have head₂ : keyLog d k = [entry d (keyPC d) (relCall (deltas d.layout d.pr).key)] ++ k := rfl
  unfold keyStage
  rw [head₁,head₂,List.append_assoc (setupKeyLog e),List.append_assoc (setupKeyLog d)]
  have call := pairCall eq vx.move vy.move vx.sp vy.sp eq.keyHead
  refine (pairSegment eq px py eq.setupKeyLogEq rfl).join
    ?_ (px.observed _) (py.observed _)
  rw [List.append_assoc,List.append_assoc]
  refine call.join ?_ (observed vx.move _) (observed vy.move _)
  exact pair.join (pairSegment eq rx ry eq.testKeyLogEq rfl)
    (observed vx.receipt.execution _) (observed vy.receipt.execution _)

theorem pairFindStage (ha : Admitted e m a) (hb : Admitted d b a) (he : Entry m a) (hf : Entry b a)
    (eq : Related e d) (data : Shared m b a) (present : a.cache ≠ 0)
    (x : FindEvidence e m a s t i l) (y : FindEvidence d b a s' t' j k) :
    i = j ∧ Paired e d s s' (findStage e l) (findStage d k) := by
  obtain ⟨_,_,_,px,vx,rfl,hx⟩ := x
  obtain ⟨_,_,_,py,vy,rfl,hy⟩ := y
  obtain ⟨pair,idx⟩ := relatedFind ha hb he hf eq data present vx vy
  refine ⟨hx.trans (idx.trans hy.symm),?_⟩
  have head₁ : findLog e l = [entry e (findPC e) (relCall (deltas e.layout e.pr).find)] ++ l := rfl
  have head₂ : findLog d k = [entry d (findPC d) (relCall (deltas d.layout d.pr).find)] ++ k := rfl
  unfold findStage
  rw [head₁,head₂]
  have call := pairCall eq vx.move vy.move vx.sp vy.sp eq.findHead
  refine (pairSegment eq px py eq.probeLogEq (eq.probeAccessEq a)).join
    ?_ (px.observed _) (py.observed _)
  exact call.join pair (observed vx.move _) (observed vy.move _)

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
