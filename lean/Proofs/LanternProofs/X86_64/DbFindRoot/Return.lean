import LanternProofs.X86_64.DbFindRoot.Compute

namespace Lantern.Proofs.X86_64.DbFindRoot

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.DbFindRoot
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
  loadTrace e ++ branchTrace e ++ (if found m a = missing then [] else calcTrace e) ++
    storeTrace e l ++ lastTrace e l

def tailReads (e : Contract.Env) (m : Memory) (a : Args) :=
  visible e (addr a.out) ++ (if found m a = missing then [] else visible e (addr (a.table+8)))

theorem complete (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (ready : Ready e l t 18) (r : Resume e m a t) :
    ∃ f, Chunk e e t f (tailTrace e l m a) (tailReads e m a) (visible e (addr a.out)) [] ∧
      Returned e f ∧ Stable e m a f ∧ result m a (f.regs.get .rax).toNat f.mem.read := by
  obtain ⟨u,load,ru,mu,idx⟩ := getIndex h v ready r
  obtain ⟨s,branch,rs,ms,x⟩ := branch h v ent ru idx
  have mem := ms.trans mu
  have select : ∃ f, Chunk e e s f (if found m a = missing then [] else calcTrace e)
      (if found m a = missing then [] else visible e (addr (a.table+8))) [] [] ∧
      Ready e l f 40 ∧ f.mem = t.mem ∧ f.regs.get .rax = addr (ref m a) := by
    rw [expected]
    by_cases miss : found m a = missing
    · rw [ite_eq_left miss] at rs
      simp only [miss,↓reduceIte]
      exact ⟨s,⟨.nil _,rfl,rfl,rfl,by intro y hy;cases hy⟩,rs,mem,by rw [x,miss]⟩
    rw [ite_eq_right miss] at rs
    simp only [miss,↓reduceIte]
    exact compute h v ent r rs mem x
  obtain ⟨q,cp,rq,mq,amt⟩ := select
  have incl : ∀ p, stack e p → stack e p := fun _ st => st
  obtain ⟨y,store,ry,code,stable,caller,held⟩ := write h v incl ent r q rq mq
    (by rw [amt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ent.refLt])
  obtain ⟨f,ep,ret,_,mf,cf⟩ := leave h v incl y ry caller
  refine ⟨f,?_,ret,?_,?_⟩
  · simpa only [tailTrace,tailReads,List.append_nil,List.nil_append] using
      ((((load.join branch).join cp).join store).join ep)
  · unfold Stable;rw [mf];exact stable
  · rw [cf,mf];exact ⟨code,held⟩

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

end Lantern.Proofs.X86_64.DbFindRoot
