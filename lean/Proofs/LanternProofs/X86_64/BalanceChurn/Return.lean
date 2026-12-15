import LanternProofs.X86_64.BalanceChurn.Store
import LanternProofs.X86_64.BalanceChurn.Calculate
import LanternProofs.X86_64.BalanceChurn.Leave

namespace Lantern.Proofs.X86_64.BalanceChurn

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.BalanceChurn
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


variable {k : Kind} {e d : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


def tailTrace (e : Contract.Env) (k : Kind) (m : Memory) (a : Args) :=
  branchTrace e ++ (if good m a then
    loadTrace e ++ calcTrace k e ++ roundTrace e ++ storeTrace e else []) ++ lastTrace e

def added (e : Contract.Env) (k : Kind) (m : Memory) (a : Args) :=
  if good m a then extraReads e k a else []

def stores (e : Contract.Env) (m : Memory) (a : Args) :=
  if good m a then visible e (addr a.out) else []

set_option linter.constructorNameAsVariable false in
structure Exit (k : Kind) (e : Contract.Env) (m : Memory) (a : Args) (t f : Cpu) : Prop where
  part : Chunk e t f (tailTrace e k m a) (added e k m a) (stores e m a) []
  ret : Returned e f
  stable : Stable e m a f
  result : result k m a (f.regs.get .rax).toNat f.mem.read

set_option linter.constructorNameAsVariable false in
theorem complete (h : Layout k e a l) (v : Valid k e m a) (ent : Entry k m a)
    (r : Resume e m a t) : ∃ f, Exit k e m a t f := by
  obtain ⟨u,b,ready,mem,regs⟩ := branch h v t r
  by_cases ok : good m a
  · rw [ite_eq_left ok] at ready
    obtain ⟨p,ld,readyP,mp,cfg,z,total⟩ := load h v r ok u ready mem
    obtain ⟨q,cp,readyQ,mq,amt⟩ := compute h v ent r p readyP mp cfg z total
    obtain ⟨w,round,readyW,mw,value⟩ := roundDown h v q readyQ amt
    obtain ⟨y,store,readyY,code,stable,caller,held⟩ :=
      write h v ent r w readyW (mw.trans mq) value
    obtain ⟨f,ep,ret,mf,cf⟩ := leave h v y readyY caller
    refine ⟨f,?_,ret,?_,?_⟩
    · simpa only [tailTrace,added,stores,ok,↓reduceIte,List.append_nil,List.nil_append,List.append_assoc]
        using (b.join (((ld.join cp).join round).join store)).join ep
    · unfold Stable; rw [mf]; exact stable
    · rw [mf,cf]
      unfold good at ok
      with_reducible refine Lantern.Reference.BalanceCall.finish (f := y.mem.read) (code.trans (Eq.symm ok)) ent ?_ ?_
      · exact fun no => (no code).elim
      · exact fun _ => held
  · rw [ite_eq_right ok] at ready
    obtain ⟨f,ep,ret,mf,cf⟩ := leave h v u ready (by rw [mem,r.caller])
    have same : Outside e f.mem := by rw [mf,mem]; exact r.outside
    have status : (f.regs.get .rax).toNat = Lantern.Reference.BalanceCall.status m a.toBalance := by
      rw [cf,regs,r.status]
    refine ⟨f,?_,ret,fun p _ ns => (same p ns).trans (v.memory p),?_⟩
    · simpa only [tailTrace,added,stores,ok,↓reduceIte,List.append_nil] using b.join ep
    · with_reducible refine Lantern.Reference.BalanceCall.finish (f := f.mem.read) status ent ?_ ?_
      · intro _ p hp
        exact (same p (fun hs => (v.stackApart p hs).2.2 hp)).trans (v.memory p)
      · exact fun zero => (ok (status.symm.trans zero)).elim

theorem fullClose {xs : Trace} (e : Contract.Env) (l : Site) (k : Kind) (m : Memory)
    (a : Args) (closed : closes 0 xs = true) :
    closes 0 (firstTrace e l ++ (xs ++ tailTrace e k m a)) = true := by
  have post : closes 0 (tailTrace e k m a) = true := by
    unfold tailTrace
    split <;> rfl
  let before : Trace := [(e.base + 0#64, i0),
    (e.base + 4#64, i4),
    (e.base + 8#64, i8),
    (e.base + 13#64, i13),
    (e.base + 16#64, i16)]
  let call := (e.base + 21#64,i21 (disp e l))
  have no : ∀ x ∈ before, isCall x.2 = false ∧ isReturn x.2 = false := by
    intro x hx
    simp only [before,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩
  exact closes_call_compose (tC := xs) (tPost := tailTrace e k m a) (pCall := call) no rfl rfl closed post

end Lantern.Proofs.X86_64.BalanceChurn
