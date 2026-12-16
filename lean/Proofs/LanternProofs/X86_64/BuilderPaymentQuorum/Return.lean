import LanternProofs.X86_64.BuilderPaymentQuorum.Store
import LanternProofs.X86_64.BuilderPaymentQuorum.Calculate
import LanternProofs.X86_64.BuilderPaymentQuorum.Leave

namespace Lantern.Proofs.X86_64.BuilderPaymentQuorum

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.BuilderPaymentQuorum
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


variable {k : Preset} {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


def tailTrace (e : Contract.Env) (k : Preset) (m : Memory) (a : Args) :=
  branchTrace e ++ (if good m a then
    calcTrace k e ++ storeTrace e else []) ++ lastTrace e

def stores (viewer : Contract.Env) (m : Memory) (a : Args) :=
  if good m a then visible viewer (addr a.out) else []

set_option linter.constructorNameAsVariable false in
structure Exit (k : Preset) (e viewer : Contract.Env) (m : Memory) (a : Args) (t f : Cpu) : Prop where
  part : Chunk e viewer t f (tailTrace e k m a) [] (stores viewer m a) []
  ret : Returned e f
  live : f.ms = none
  stable : Stable e m a f
  result : result m a (f.regs.get .rax).toNat f.mem.read

set_option linter.constructorNameAsVariable false in
theorem complete (h : Layout k e a l) (v : Valid k e m a)
    (incl : ∀ p, stack e p → stack viewer p) (ent : Entry m a)
    (r : Resume e m a t) : ∃ f, Exit k e viewer m a t f := by
  obtain ⟨u,b,ready,mem,regs⟩ := branch (viewer := viewer) h v t r
  by_cases ok : good m a
  · rw [ite_eq_left ok] at ready
    obtain ⟨q,cp,readyQ,mq,dest,amt⟩ := compute h v incl r ok u ready mem (by rw [regs,r.out])
    obtain ⟨y,store,readyY,code,stable,caller,spills,held⟩ := write (viewer := viewer) h v ent r q readyQ mq dest amt
    obtain ⟨f,ep,ret,live,mf,cf⟩ := leave h v incl y readyY spills caller
    refine ⟨f,?_,ret,live,?_,?_⟩
    · simpa only [tailTrace,stores,ok,↓reduceIte,List.append_nil,List.nil_append,List.append_assoc]
        using (b.join (cp.join store)).join ep
    · unfold Stable; rw [mf]; exact stable
    · rw [mf,cf]
      unfold good at ok
      with_reducible refine Lantern.Reference.BuilderPaymentQuorum.finish (f := y.mem.read) (code.trans (Eq.symm ok)) ?_ ?_
      · exact fun no => (no code).elim
      · exact fun _ => held
  · rw [ite_eq_right ok] at ready
    obtain ⟨f,ep,ret,live,mf,cf⟩ := leave h v incl u ready (by rw [mem]; exact r.spills) (by rw [mem,r.caller])
    have same : Outside e f.mem := by rw [mf,mem]; exact r.outside
    have status : (f.regs.get .rax).toNat = Lantern.Reference.BalanceCall.status m a := by
      rw [cf,regs,r.status]
    refine ⟨f,?_,ret,live,fun p _ ns => (same p ns).trans (v.memory p),?_⟩
    · simpa only [tailTrace,stores,ok,↓reduceIte,List.append_nil] using b.join ep
    · with_reducible refine Lantern.Reference.BuilderPaymentQuorum.finish (f := f.mem.read) status ?_ ?_
      · intro _ p hp
        exact (same p (fun hs => (v.stackApart p hs).2.2 hp)).trans (v.memory p)
      · exact fun zero => (ok (status.symm.trans zero)).elim

theorem fullClose {xs : Trace} (e : Contract.Env) (l : Site) (k : Preset) (m : Memory)
    (a : Args) (closed : closes 0 xs = true) :
    closes 0 (firstTrace e l ++ (xs ++ tailTrace e k m a)) = true := by
  have post : closes 0 (tailTrace e k m a) = true := by
    unfold tailTrace
    split <;> rfl
  let before : Trace := [(e.base + 0#64,i0),
    (e.base + 1#64,i1),
    (e.base + 2#64,i2),
    (e.base + 4#64,i4),
    (e.base + 6#64,i6),
    (e.base + 8#64,i8),
    (e.base + 10#64,i10),
    (e.base + 14#64,i14),
    (e.base + 17#64,i17)]
  let call := (e.base + 22#64,i22 (disp e l))
  have no : ∀ x ∈ before, isCall x.2 = false ∧ isReturn x.2 = false := by
    intro x hx
    simp only [before,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩
  exact closes_call_compose (tC := xs) (tPost := tailTrace e k m a) (pCall := call) no rfl rfl closed post

end Lantern.Proofs.X86_64.BuilderPaymentQuorum
