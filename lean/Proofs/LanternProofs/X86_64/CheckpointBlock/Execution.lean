import LanternProofs.X86_64.BuilderPaymentQuorum.Steps
import LanternProofs.X86_64.CheckpointBlock.Finish


namespace Lantern.Proofs.X86_64.CheckpointBlock

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.CheckpointBlock
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


open Lantern.Reference.Ancestor (Args argsList Shape Readable Writable)
open Lantern.Reference.GetAncestor (Slots loc word byte address location)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open Lantern.Reference.Ancestor (index target)
open BuilderPaymentQuorum (Clean Saved run_mono run_append bytesLoaded_of_agree offset_lt)
open Lantern.X86_64.Ancestor (floatingState)
variable {g : Bool} {e : Contract.Env} {m : Memory} {a : Args} {c : Val}
  {s t f : Cpu} {xs : List (Nat × Val)}


def log (g : Bool) (e : Contract.Env) (m : Memory) (a : Args) (c : Val) (s : Cpu) : Log :=
  if high m a = 0 then preLog g e c ++ (subLog g e a c s ++ tailLog false e)
  else early g e ++ tailLog true e

def items (g : Bool) (e : Contract.Env) (m : Memory) (a : Args) (c : Val) (s : Cpu) :=
  if high m a = 0 then preData g e a ++ (subData g e a c s ++ tailData e)
  else [⟨false,addr a.slot,8⟩] ++ tailData e

def names (m : Memory) (a : Args) : List String :=
  if high m a = 0 then ["lantern_ancestor"] else []

theorem closed (e : Contract.Env) (c : Val)
    {tr : Log} (cl : closes 0 tr = true) :
    closes 0 (preLog g e c ++ (tr ++ tailLog false e)) = true := by
  have last : closes 0 (tailLog false e) = true := rfl
  cases g
  · refine BuilderPaymentQuorum.closes_call_compose (tC := tr) (tPost := tailLog false e) (tPre := [(e.base + addr 0,f0), (e.base + addr 4,f4), (e.base + addr 7,f7), (e.base + addr 10,f10), (e.base + addr 14,f14), (e.base + addr 16,f16), (e.base + addr 20,f20), (e.base + addr 24,f24)])
      (pCall := (e.base + addr 27,f27 (disp false e c))) ?_ rfl rfl cl last
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩
  · refine BuilderPaymentQuorum.closes_call_compose (tC := tr) (tPost := tailLog false e) (tPre := [(e.base + addr 0,t0), (e.base + addr 4,t4), (e.base + addr 7,t7), (e.base + addr 10,t10), (e.base + addr 14,t14), (e.base + addr 16,t16), (e.base + addr 20,t20), (e.base + addr 24,t24)])
      (pCall := (e.base + addr 27,t27 (disp true e c))) ?_ rfl rfl cl last
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩

theorem short (g : Bool) (e : Contract.Env) (m : Memory) (a : Args) (c : Val) (s : Cpu) :
    (log g e m a c s).length ≤ stepBound m a := by
  have l := (Lantern.X86_64.Ancestor.short (child e c a s) s.mem.read (inner a (tmp g e))).1
  change (subLog g e a c s).length ≤ 8 * (inner a (tmp g e)).size + 9 at l
  change (subLog g e a c s).length ≤ 8 * a.size + 9 at l
  cases g <;> simp [log,preLog,early,tailLog,stepBound] <;> split <;> simp <;> omega

theorem execution (h : Layout g e a c) (v : Valid e m a) (he : Entry m a) :
    ∃ s f, (high m a = 0 → Pre g e m a c s) ∧ Final e m a f ∧
      Chunk g e e.cpu f (log g e m a c s) (items g e m a c s) (names m a) ∧
      closes 0 (log g e m a c s) = true := by
  by_cases test : high m a = 0
  · have existsPre : ∃ s, Pre g e m a c s := by
      cases g
      · exact beginfalse h v he test
      · exact begintrue h v he test
    obtain ⟨s,pre⟩ := existsPre
    obtain ⟨t,res,call,cl⟩ := invoke h v he test pre
    have inp := (prepared test h v he pre.cells).1
    have done : Ready false g e m a t :=
      ⟨res.live,res.pc,res.sp,res.df,res.fp,res.save,res.ret,res.frame,
       inp.finish he test res.post.1
         fun x w => pre.cells.outside x (fun st => (v.stackApart _ st).2.2 w)⟩
    have endPath : ∃ f, Final e m a f ∧ Chunk g e t f (tailLog false e) (tailData e) [] := by
      cases g
      · exact returnfalsefalse h v done
      · exact returntruefalse h v done
    obtain ⟨f,ok,tail⟩ := endPath
    simp only [log,items,names,ite_eq_left test]
    exact ⟨s,f,fun _ => pre,ok,pre.chunk.join (call.join tail),closed e c cl⟩
  · have existsBad : ∃ s, Bad g e m a s := by
      cases g
      · exact overfalse h v he test
      · exact overtrue h v he test
    obtain ⟨s,pr⟩ := existsBad
    have done : Ready true g e m a s := by
      refine ⟨pr.live,pr.pc,pr.sp,pr.df,pr.fp,pr.save,?_,fun p _ => pr.cells.outside p,?_⟩
      · apply BuilderPaymentQuorum.readSize_eq_of_agree
        intro j hj
        rw [← topLoc g e]
        have eq := atByte (d := depth g - 8) h v (by unfold depth;decide) hj
        apply pr.cells.outer
        unfold addr at *;unfold depth at *; omega
      · rw [pr.status]
        exact overflow he test fun x w => pr.cells.outside x (fun st => (v.stackApart _ st).2.2 w)
    have endPath : ∃ f, Final e m a f ∧ Chunk g e s f (tailLog true e) (tailData e) [] := by
      cases g
      · exact returnfalsetrue h v done
      · exact returntruetrue h v done
    obtain ⟨f,ok,tail⟩ := endPath
    simp only [log,items,names,ite_eq_right test]
    exact ⟨s,f,fun h0 => (test h0).elim,ok,pr.chunk.join tail,by cases g <;> rfl⟩

end Lantern.Proofs.X86_64.CheckpointBlock
