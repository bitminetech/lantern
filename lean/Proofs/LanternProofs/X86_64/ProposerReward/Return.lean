import LanternProofs.X86_64.ProposerReward.Store

namespace Lantern.Proofs.X86_64.ProposerReward

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetProposerReward
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false
open BaseReward (rsp slot bytesLoaded_of_agree val_sub_toNat_lt run_append run_mono
  readSize_eq_of_agree readSize_q_writeN_self writeN_q_unchanged Trace obs visible Outside Saved keep
  visibleOne step_mov_store_rsp_disp step_call_rel rootBytes images)
variable {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}

open Lantern.Reference (Memory)

def tailTrace (e : Contract.Env) (l : Site) (m : Memory) (a : Args) :=
  branchTrace e l ++ (if good m a then calcTrace e ++ storeTrace e l else []) ++ lastTrace e l

def stores (viewer : Contract.Env) (m : Memory) (a : Args) :=
  if good m a then visible viewer (addr a.out) else []

set_option linter.constructorNameAsVariable false
structure Exit (e : Contract.Env) (m : Memory) (a : Args) (l : Site) (t f : Cpu) : Prop where
  part : Chunk e e t f (tailTrace e l m a) [] (stores e m a) []
  ret : Returned e f
  live : f.ms = none
  stable : Stable e m a f
  result : GetProposerReward.result m a (f.regs.get .rax).toNat f.mem.read

theorem complete (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (r : Resume e m a l t) : ∃ f, Exit e m a l t f := by
  have incl : ∀ p, stack e p → stack e p := fun _ st => st
  obtain ⟨u,b,ready,mem,regs⟩ := branch (viewer := e) h v t r
  by_cases ok : good m a
  · rw [ite_eq_left ok] at ready
    obtain ⟨q,readyQ,cp,mq,amt⟩ := compute h v u r ok ready mem
    obtain ⟨y,store,readyY,code,stable,caller,held⟩ := write h v incl ent r q readyQ mq amt
    obtain ⟨f,ep,ret,live,mf,cf⟩ := leave h v incl y readyY caller
    refine ⟨f,?_,ret,live,?_,?_⟩
    · simpa only [tailTrace,stores,ok,↓reduceIte,List.append_nil,List.nil_append,List.append_assoc]
        using (b.join (cp.join store)).join ep
    · unfold Stable; rw [mf]; exact stable
    · rw [mf,cf]
      change GetBaseReward.code m a = Status.OK at ok
      with_reducible refine Lantern.Reference.GetProposerReward.finish (f := y.mem.read) ent (code.trans (Eq.symm ok)) ?_ ?_
      · exact fun no => (no code).elim
      · exact fun _ => held
  · rw [ite_eq_right ok] at ready
    obtain ⟨f,ep,ret,live,mf,cf⟩ := leave h v incl u ready (by rw [mem,r.caller])
    have same : Outside e f.mem := by rw [mf,mem]; exact r.outside
    have status : (f.regs.get .rax).toNat = GetBaseReward.code m a := by
      rw [cf,regs,r.status]
    refine ⟨f,?_,ret,live,fun p _ ns => (same p ns).trans (v.memory p),?_⟩
    · simpa only [tailTrace,stores,ok,↓reduceIte,List.append_nil] using b.join ep
    · with_reducible refine Lantern.Reference.GetProposerReward.finish (f := f.mem.read) ent status ?_ ?_
      · intro _ p hp
        exact (same p (fun hs => (v.stackApart p hs).2.2 hp)).trans (v.memory p)
      · exact fun zero => (ok (status.symm.trans zero)).elim


theorem fullClose {xs : Trace} (e : Contract.Env) (l : Site) (m : Memory) (a : Args)
    (closed : closes 0 xs = true) :
    closes 0 (firstTrace e l ++ (xs ++ tailTrace e l m a)) = true := by
  have post : closes 0 (tailTrace e l m a) = true := by unfold tailTrace;split <;> rfl
  let before : Trace := [(e.base + 0#64,i0),(e.base+4#64,i4),(e.base+8#64,i8)]
  let call := (e.base + 13#64,i13 (disp e l))
  have no : ∀ x ∈ before, isCall x.2 = false ∧ isReturn x.2 = false := by
    intro x hx
    simp only [before,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩
  exact BaseReward.closes_call_compose (tC:=xs) (tPost:=tailTrace e l m a) (pCall:=call) no rfl rfl closed post

end Lantern.Proofs.X86_64.ProposerReward
