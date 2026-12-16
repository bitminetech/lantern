import LanternProofs.X86_64.NodeEntryServing.Retry

namespace Lantern.Proofs.X86_64.NodeEntryServing

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.NodeEntryServing
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

set_option linter.unusedSimpArgs false
open BaseReward (rsp slot bytesLoaded_of_agree val_sub_toNat_lt run_append run_mono
  readSize_eq_of_agree readSize_q_writeN_self writeN_q_unchanged Trace obs visible Outside Saved keep
  visibleOne step_mov_store_rsp_disp step_call_rel rootBytes images)
variable {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


open Lantern.Reference (Memory)

def trace (e : Contract.Env) (m : Memory) (a : Args) (l : Site) :=
  firstTrace e l ++ (body e l m a 72 ++ (testTrace e ++
    (if NodeServing.ref m (query a 72) = 0 then retryTrace e l ++ (body e l m a 216 ++ lastTrace e l)
     else lastTrace e l)))

def extra (e : Contract.Env) (m : Memory) (a : Args) (l : Site) (w : Bool) :=
  if NodeServing.ref m (query a 72) = 0 then shownBytes e w (data e l m a 216) else []

def reads (e : Contract.Env) (m : Memory) (a : Args) (l : Site) :=
  shownBytes e false (data e l m a 72) ++ (visible e (addr a.out) ++ extra e m a l false)

def stores (e : Contract.Env) (m : Memory) (a : Args) (l : Site) :=
  shownBytes e true (data e l m a 72) ++ extra e m a l true

def names (m : Memory) (a : Args) :=
  [firstName] ++ (if NodeServing.ref m (query a 72) = 0 then [firstName] else [])

theorem firstClose (e : Contract.Env) (l : Site) {xs ys : Trace}
    (cl : closes 0 xs = true) (post : closes 0 ys = true) :
    closes 0 (firstTrace e l ++ (xs ++ ys)) = true := by
  let pre : Trace := [word e 0 i0,word e 4 i4,word e 8 i8,word e 13 i13,word e 18 i18,word e 23 i23]
  have no : ∀ x ∈ pre, isCall x.2 = false ∧ isReturn x.2 = false := by
    intro x hx
    simp only [pre,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩
  exact BaseReward.closes_call_compose (tC:=xs) (tPost:=ys) (pCall:=word e 27 (i27 (disp e l))) no rfl rfl cl post

theorem secondClose (e : Contract.Env) (l : Site) {xs ys : Trace}
    (cl : closes 0 xs = true) (post : closes 0 ys = true) :
    closes 0 (testTrace e ++ (retryTrace e l ++ (xs ++ ys))) = true := by
  let pre : Trace := [word e 32 i32,word e 37 i37,word e 40 i40,word e 43 i43,word e 45 i45,word e 49 i49,word e 54 i54,word e 59 i59]
  have no : ∀ x ∈ pre, isCall x.2 = false ∧ isReturn x.2 = false := by
    intro x hx
    simp only [pre,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩
  exact BaseReward.closes_call_compose (tC:=xs) (tPost:=ys) (pCall:=word e 66 (i66 (disp e l))) no rfl rfl cl post


structure Observed (e : Contract.Env) (m : Memory) (a : Args) (l : Site) (f : Cpu) (tr : Trace) : Prop where
  part : Chunk e e e.cpu f tr (reads e m a l) (stores e m a l) (names m a)
  closed : closes 0 tr = true
  exactTrace : tr = trace e m a l

theorem complete (h : Layout e a l) (v : Valid e m a) (ent : Entry m a) :
    ∃ f, Observed e m a l f (trace e m a l) ∧ Returned e f ∧
      result m a (f.regs.get .rax).toNat f.mem.read ∧
      ∀ q, ¬Within a.out 8 q → ¬stack e q → f.mem.read q = m q := by
  have incl : ∀ q, stack e q → stack e q := fun _ x => x
  obtain ⟨s,p⟩ := beginCall h v incl
  obtain ⟨t,c,out,ok,cl,call⟩ := resume h v ent (.inl rfl) (.inl rfl) p.ready p.slots p.saved
  have small (k : Nat) : NodeServing.ref m (query a k) < 2^64 := by rcases flag m (query a k) with h|h <;> rw [h] <;> decide
  obtain ⟨y,cy,py,mem,st,dst⟩ := test h v c (small 72) out
  have finish {z : Cpu} (cz : Cursor e a z 71) (code : (z.regs.get .rax).toNat = Status.OK)
      (val : z.mem.readSize .q (addr a.out) = addr (ref m a)) :
      ∃ f, Chunk e e z f (lastTrace e l) [] [] [] ∧ Returned e f ∧
        result m a (f.regs.get .rax).toNat f.mem.read ∧
        ∀ q, ¬Within a.out 8 q → ¬stack e q → f.mem.read q = m q := by
    obtain ⟨f,run,ret,_,mf,cf⟩ := leave h v incl z cz cz.slots.caller
    have lt : ref m a < 2^64 := by unfold ref;split;exact small _;decide
    refine ⟨f,run,ret,⟨by rw [cf,code],lt,?_⟩,?_⟩
    · rw [mf,← readSize_q_u64At z.mem _ _ (fun _ => rfl) ent.outFits,val,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt]
    · intro q nw ns;rw [mf,cz.outside q ns nw,v.memory]
  by_cases miss : NodeServing.ref m (query a 72) = 0
  · rw [ite_eq_left miss] at cy
    obtain ⟨b,ready,save,slots,go⟩ := retry h v cy dst
    obtain ⟨z,cz,val,code,cl2,c2⟩ := resume h v ent (.inr rfl) (.inr rfl) ready slots save
    obtain ⟨f,ep,ret,r,stable⟩ := finish cz code (by rw [ref,ite_eq_left miss];exact val)
    refine ⟨f,⟨?_,?_,rfl⟩,ret,r,stable⟩
    · have all := p.chunk.join (call.join (py.join (go.join (c2.join ep))))
      simp only [List.append_nil,List.nil_append] at all
      simp only [trace,reads,stores,extra,names,ite_eq_left miss];exact all
    · unfold trace;rw [ite_eq_left miss];exact firstClose e l cl (secondClose e l cl2 rfl)
  · rw [ite_eq_right miss] at cy
    have hit := (flag m (query a 72)).resolve_left miss
    obtain ⟨f,ep,ret,r,stable⟩ := finish cy (by rw [st,ok]) (by rw [ref,ite_eq_right miss,mem,out,hit])
    refine ⟨f,⟨?_,?_,rfl⟩,ret,r,stable⟩
    · have all := p.chunk.join (call.join (py.join ep))
      simp only [List.append_nil,List.nil_append] at all
      simp only [trace,reads,stores,extra,names,ite_eq_right miss,List.append_nil];exact all
    · unfold trace;rw [ite_eq_right miss];exact firstClose e l cl rfl

end Lantern.Proofs.X86_64.NodeEntryServing
