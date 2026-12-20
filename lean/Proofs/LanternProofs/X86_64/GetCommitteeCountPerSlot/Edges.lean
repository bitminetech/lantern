import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.ChildSafe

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

theorem observed {l : Log} {f : Cpu → Option Instr} (h : Run f s l t) (r : Log) :
    obs s (l++r) = obs s l ++ obs t r := by
  rw [obs,List.map_append,observe_append,run_foldl_eq h]

theorem safeBranch (ha : Admitted e m a) (i : Nat) (delta dest : Val)
    (known : dest = e.layout.seed ∨ dest = e.layout.key ∨ dest = e.layout.find)
    (target : origin e + addr i + 5 + delta = dest)
    (go : Run (fetch e) s [entry e i (relCall delta)] t)
    (sp : s.regs.get .rsp = addr (frame e)) (depth : shallow e s) :
    Safe e a (obs s [entry e i (relCall delta)]) := by
  have rip : s.rip = origin e + addr i := by
    have head {pc : Val} {op : Instr} (r : Run (fetch e) s [(pc,op)] t) : s.rip = pc := by
      cases r;rfl
    exact head go
  have lim := limits ha
  have ft : Fits (frame e-8) 8 := by unfold frame Fits;omega
  have slot : s.regs.get .rsp - 8#64 = addr (frame e-8) := by
    rw [sp]
    have back : addr (frame e-8) + 8#64 = addr (frame e) :=
      (BitVec.ofNat_add ..).symm.trans (congrArg addr (Nat.sub_add_cancel (by unfold frame;omega)))
    rw [← back,BitVec.add_sub_cancel]
  apply localSafe (ds := [wr (frame e-8) 8])
  · intro x hx;obtain rfl := List.mem_singleton.mp hx;exact depth
  · exact congrArg (fun p => [DataAccess.mk true p 8]) slot
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    intro q hq ns
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    have hi := within_of_add ft (List.mem_range.mp hj)
    apply False.elim
    apply ns
    apply (stackRange ha).2
    change top e - 1072 ≤ (addr (frame e-8) + addr j).toNat ∧ (addr (frame e-8)+addr j).toNat < top e
    unfold Within at hi
    unfold frame addr at hi ⊢
    omega
  · intro c hc
    have eq : c = e.env.calleeName (s.rip + 5 + delta) := List.mem_singleton.mp hc
    rw [eq,rip,target]
    exact named e _ (by tauto)

theorem SeedEvidence.safe (ha : Admitted e m a) (he : Entry m a)
    {l : Log} (h : SeedEvidence e m a s t l) :
    Safe e a (obs s (seedStage e l)) := by
  obtain ⟨c,d,f,start,visit,last⟩ := h
  have branch := safeBranch ha (seedPC e) _ _ (.inl rfl)
    (seedTarget _ _ ha.targets) visit.move visit.sp visit.depth
  have inside := visit.receipt.safe ha
  have link : seedLog e l = [entry e (seedPC e) (relCall (deltas e.layout e.pr).seed)] ++ l := rfl
  unfold seedStage
  rw [link,List.append_assoc,start.observed,List.append_assoc,observed visit.move,observed visit.receipt.execution]
  exact (start.good (safeSetupSeed ha he)).join
    (branch.join (inside.join (last.good (by simp [All]))))

theorem KeyEvidence.safe (ha : Admitted e m a) (he : Entry m a)
    {l : Log} (h : KeyEvidence e m a s t l) :
    Safe e a (obs s (keyStage e l)) := by
  obtain ⟨c,d,f,start,visit,last⟩ := h
  have branch := safeBranch ha (keyPC e) _ _ (.inr (.inl rfl))
    (keyTarget _ _ ha.targets) visit.move visit.sp visit.depth
  have inside := visit.receipt.safe ha he
  have link : keyLog e l = [entry e (keyPC e) (relCall (deltas e.layout e.pr).key)] ++ l := rfl
  unfold keyStage
  rw [link,List.append_assoc,start.observed,List.append_assoc,observed visit.move,observed visit.receipt.execution]
  exact (start.good (by simp [All])).join
    (branch.join (inside.join (last.good (by simp [All]))))

theorem FindEvidence.safe (ha : Admitted e m a) (he : Entry m a) (hc : Cache m a)
    {l : Log} (h : FindEvidence e m a s t i l) :
    Safe e a (obs s (findStage e l)) := by
  obtain ⟨c,d,f,start,visit,rfl,_⟩ := h
  have branch := safeBranch ha (findPC e) _ _ (.inr (.inr rfl))
    (findTarget _ _ ha.targets) visit.move visit.sp visit.depth
  have inside := visit.receipt.safe ha hc
  have link : findLog e l = [entry e (findPC e) (relCall (deltas e.layout e.pr).find)] ++ l := rfl
  unfold findStage
  rw [link,start.observed,observed visit.move]
  exact (start.good (safeProbe ha he hc)).join
    (branch.join inside)

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
