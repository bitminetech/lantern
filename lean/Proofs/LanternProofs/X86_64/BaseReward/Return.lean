import LanternProofs.X86_64.BaseReward.Leave

namespace Lantern.Proofs.X86_64.BaseReward

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBaseRewardPerIncrement
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


variable {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}

def tailTrace (e : Contract.Env) (l : Site) (m : Memory) (a : Args) (ys : Trace) :=
  branchTrace e ++ (if good m a then
    rootTrace e l ++ (ys ++ (calcTrace e ++ storeTrace e)) else []) ++ lastTrace e

def rootCalls (m : Memory) (a : Args) :=
  if good m a then ["lantern_integer_squareroot"] else []

def stores (viewer : Contract.Env) (m : Memory) (a : Args) :=
  if good m a then visible viewer (addr a.out) else []

set_option linter.constructorNameAsVariable false in
structure Exit (e viewer : Contract.Env) (m : Memory) (a : Args) (l : Site) (t f : Cpu) (ys : Trace) : Prop where
  part : Chunk e viewer t f (tailTrace e l m a ys) [] (stores viewer m a) (rootCalls m a)
  path : good m a → ys.map Prod.fst = lantern_integer_squareroot.pcs l.root (total m a)
  bounded : ys.length ≤ 652
  closed : good m a → closes 0 ys = true
  ret : Returned e f
  live : f.ms = none
  stable : Stable e m a f
  result : GetBaseRewardPerIncrement.result m a (f.regs.get .rax).toNat f.mem.read

set_option linter.constructorNameAsVariable false in
theorem complete (h : Layout e a l) (v : Valid e m a)
    (incl : ∀ p, stack e p → stack viewer p) (ent : Entry m a)
    (r : Resume e m a t) : ∃ f ys, Exit e viewer m a l t f ys := by
  obtain ⟨u,b,ready,mem,regs⟩ := branch (viewer := viewer) h v t r
  by_cases ok : good m a
  · rw [ite_eq_left ok] at ready
    obtain ⟨s,ld,pre⟩ := callRoot h v incl ready
    obtain ⟨p,ys,root,closed,path,bound,post⟩ := rootRun h v incl pre r mem ok
    obtain ⟨q,cp,readyQ,mq,amt⟩ := compute h v incl post
    obtain ⟨y,store,readyY,code,stable,caller,held⟩ := write h v incl ent post q readyQ mq amt
    obtain ⟨f,ep,ret,live,mf,cf⟩ := leave h v incl y readyY caller
    refine ⟨f,ys,?_,fun _ => path,bound,fun _ => closed,ret,live,?_,?_⟩
    · simpa only [tailTrace,rootCalls,stores,ok,↓reduceIte,List.append_nil,List.nil_append,List.append_assoc]
        using (b.join (((ld.join root).join cp).join store)).join ep
    · unfold Stable; rw [mf]; exact stable
    · rw [mf,cf]
      unfold good at ok
      with_reducible refine Lantern.Reference.GetBaseRewardPerIncrement.finish (f := y.mem.read) (code.trans (Eq.symm ok)) ?_ ?_
      · exact fun no => (no code).elim
      · exact fun _ => held
  · rw [ite_eq_right ok] at ready
    obtain ⟨f,ep,ret,live,mf,cf⟩ := leave h v incl u ready (by rw [mem,r.caller])
    have same : Outside e f.mem := by rw [mf,mem]; exact r.outside
    have status : (f.regs.get .rax).toNat = Lantern.Reference.BalanceCall.status m a := by
      rw [cf,regs,r.status]
    refine ⟨f,[],?_,fun yes => (ok yes).elim,by decide,fun yes => (ok yes).elim,ret,live,fun p _ ns => (same p ns).trans (v.memory p),?_⟩
    · simpa only [tailTrace,rootCalls,stores,ok,↓reduceIte,List.append_nil] using b.join ep
    · with_reducible refine Lantern.Reference.GetBaseRewardPerIncrement.finish (f := f.mem.read) status ?_ ?_
      · intro _ p hp
        exact (same p (fun hs => (v.stackApart p hs).2.2 hp)).trans (v.memory p)
      · exact fun zero => (ok (status.symm.trans zero)).elim

theorem fullClose {xs ys : Trace} (e : Contract.Env) (l : Site) (m : Memory) (a : Args)
    (closed : closes 0 xs = true) (root : good m a → closes 0 ys = true) :
    closes 0 (firstTrace e l ++ (xs ++ tailTrace e l m a ys)) = true := by
  have post : closes 0 (tailTrace e l m a ys) = true := by
    unfold tailTrace
    split
    next ok =>
      rw [List.append_assoc, List.append_assoc, List.append_assoc]
      let before : Trace := [(e.base+18#64,i18),(e.base+21#64,i21),(e.base+23#64,i23),(e.base+28#64,i28)]
      let call := (e.base+33#64,i33 (rootDisp e l))
      have no : ∀ x ∈ before, isCall x.2 = false ∧ isReturn x.2 = false := by
        intro x hx
        simp only [before,List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩
      exact closes_call_compose (tC := ys) (tPost := (calcTrace e ++ storeTrace e) ++ lastTrace e)
        (pCall := call) no rfl rfl (root ok) rfl
    next => rfl
  let before : Trace := [(e.base + 0#64,i0),(e.base+4#64,i4),(e.base+8#64,i8)]
  let call := (e.base + 13#64,i13 (disp e l))
  have no : ∀ x ∈ before, isCall x.2 = false ∧ isReturn x.2 = false := by
    intro x hx
    simp only [before,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩
  exact closes_call_compose (tC := xs) (tPost := tailTrace e l m a ys) (pCall := call) no rfl rfl closed post

end Lantern.Proofs.X86_64.BaseReward
