import LanternProofs.X86_64.ValidatorReward.Leave

namespace Lantern.Proofs.X86_64.ValidatorReward

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBaseReward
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


def rootPart (e : Contract.Env) (l : Site) (ys : Trace) :=
  if l.k then rootTrace e l ++ ys else []

def extra (l : Site) := if l.k then ["lantern_integer_squareroot"] else []

theorem prepare (h : Layout e a l) (v : Valid e m a)
    (incl : ∀ p, stack e p → stack viewer p) (ready : Ready e l s 36)
    (r : Resume e m a l t) (mem : s.mem = t.mem) (ok : good m a) :
    ∃ p ys, Chunk e viewer s p (rootPart e l ys) [] [] (extra l) ∧
      (l.k = true → closes 0 ys = true) ∧
      (l.k = true → ys.map Prod.fst = lantern_integer_squareroot.pcs l.root (total m a)) ∧
      ys.length ≤ 652 ∧ RootDone e m a l p := by
  cases old : l.k
  · refine ⟨s,[],?_,by simp [old],by simp [old],by decide,later h v old ready r mem ok⟩
    simp only [rootPart,extra,old,Bool.false_eq_true,↓reduceIte]
    exact ⟨.nil _,rfl,rfl,rfl,fun _ hx => by cases hx⟩
  · obtain ⟨u,ld,pre⟩ := callRoot h v incl old ready
    obtain ⟨p,ys,root,closed,path,bound,post⟩ := rootRun h v old incl pre r mem ok
    refine ⟨p,ys,?_,fun _ => closed,fun _ => path,bound,post⟩
    simpa only [rootPart,extra,old,↓reduceIte,List.append_nil] using ld.join root

def tailReads (viewer : Contract.Env) (m : Memory) (a : Args) :=
  if good m a then lookupReads viewer m a else []

def tailTrace (e : Contract.Env) (l : Site) (m : Memory) (a : Args) (ys : Trace) :=
  branchTrace e l ++ (if good m a then
    rootPart e l ys ++ (lookupTrace e l ++ (calcTrace e l ++ storeTrace e l)) else []) ++ lastTrace e l

def rootCalls (l : Site) (m : Memory) (a : Args) :=
  if good m a then extra l else []

def stores (viewer : Contract.Env) (m : Memory) (a : Args) :=
  if good m a then visible viewer (addr a.out) else []

set_option linter.constructorNameAsVariable false in
structure Exit (e viewer : Contract.Env) (m : Memory) (a : Args) (l : Site) (t f : Cpu) (ys : Trace) : Prop where
  part : Chunk e viewer t f (tailTrace e l m a ys) (tailReads viewer m a) (stores viewer m a) (rootCalls l m a)
  path : good m a → l.k = true → ys.map Prod.fst = lantern_integer_squareroot.pcs l.root (total m a)
  bounded : ys.length ≤ 652
  closed : good m a → l.k = true → closes 0 ys = true
  ret : Returned e f
  live : f.ms = none
  stable : Stable e m a f
  result : GetBaseReward.result m a (f.regs.get .rax).toNat f.mem.read

set_option linter.constructorNameAsVariable false in
theorem complete (h : Layout e a l) (v : Valid e m a)
    (incl : ∀ p, stack e p → stack viewer p) (ent : Entry m a)
    (r : Resume e m a l t) : ∃ f ys, Exit e viewer m a l t f ys := by
  obtain ⟨u,b,ready,mem,regs⟩ := branch (viewer := viewer) h v t r
  by_cases ok : good m a
  · rw [ite_eq_left ok] at ready
    obtain ⟨p,ys,stage,closed,path,bound,post⟩ := prepare h v incl ready r mem ok
    obtain ⟨w,start,reads,wm,eff⟩ := lookup h v ent incl post
    have step : ∃ q, Ready e l q (storePC l) ∧ Chunk e viewer w q (calcTrace e l) [] [] [] ∧
        q.mem = p.mem ∧ (q.regs.get .rax).toNat = reward m a := by
      cases hk : l.k
      · exact compute_later h v incl hk ok post start wm eff
      · exact compute_phase0 h v incl hk ent post start wm eff
    obtain ⟨q,readyQ,cp,mq,amt⟩ := step
    obtain ⟨y,store,readyY,code,stable,caller,held⟩ := write h v incl ent post q readyQ mq amt
    obtain ⟨f,ep,ret,live,mf,cf⟩ := leave h v incl y readyY caller
    refine ⟨f,ys,?_,fun _ => path,bound,fun _ => closed,ret,live,?_,?_⟩
    · simpa only [tailTrace,rootCalls,tailReads,stores,ok,↓reduceIte,List.append_nil,List.nil_append,List.append_assoc]
        using (b.join (((stage.join reads).join cp).join store)).join ep
    · unfold Stable; rw [mf]; exact stable
    · rw [mf,cf]
      change GetBaseReward.code m a = Status.OK at ok
      with_reducible refine Lantern.Reference.GetBaseReward.finish (f := y.mem.read) ent (code.trans (Eq.symm ok)) ?_ ?_
      · exact fun no => (no code).elim
      · exact fun _ => held
  · rw [ite_eq_right ok] at ready
    obtain ⟨f,ep,ret,live,mf,cf⟩ := leave h v incl u ready (by rw [mem,r.caller])
    have same : Outside e f.mem := by rw [mf,mem]; exact r.outside
    have status : (f.regs.get .rax).toNat = GetBaseReward.code m a := by
      rw [cf,regs,r.status]
    refine ⟨f,[],?_,fun yes => (ok yes).elim,by decide,fun yes => (ok yes).elim,ret,live,fun p _ ns => (same p ns).trans (v.memory p),?_⟩
    · simpa only [tailTrace,rootCalls,tailReads,stores,ok,↓reduceIte,List.append_nil] using b.join ep
    · with_reducible refine Lantern.Reference.GetBaseReward.finish (f := f.mem.read) ent status ?_ ?_
      · intro _ p hp
        exact (same p (fun hs => (v.stackApart p hs).2.2 hp)).trans (v.memory p)
      · exact fun zero => (ok (status.symm.trans zero)).elim

theorem fullClose {xs ys : Trace} (e : Contract.Env) (l : Site) (m : Memory) (a : Args)
    (closed : closes 0 xs = true) (root : good m a → l.k = true → closes 0 ys = true) :
    closes 0 (firstTrace e l ++ (xs ++ tailTrace e l m a ys)) = true := by
  have post : closes 0 (tailTrace e l m a ys) = true := by
    unfold tailTrace
    split
    next ok =>
      unfold rootPart calcTrace
      cases hk : l.k
      · rfl
      simp only [↓reduceIte,List.append_assoc]
      let before : Trace := branchTrace e l ++ [(e.base+36#64,i36),(e.base+41#64,i41)]
      let call := (e.base+46#64,i46 (rootDisp e l))
      have no : ∀ x ∈ before, isCall x.2 = false ∧ isReturn x.2 = false := by
        intro x hx
        simp only [before,branchTrace,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩
      have fin : closes 0 (lookupTrace e l ++ (calcTrace e l ++ (storeTrace e l ++ lastTrace e l))) = true := by
        unfold calcTrace;rw [hk];rfl
      unfold calcTrace at fin
      rw [hk] at fin
      exact BaseReward.closes_call_compose (tC := ys) (pCall := call) no rfl rfl (root ok hk) fin
    next => rfl
  let before : Trace := [(e.base + 0#64,i0 l.k),(e.base+4#64,i4),(e.base+8#64,i8),
    (e.base+13#64,i13),(e.base+18#64,i18),(e.base+21#64,i21)]
  let call := (e.base + 26#64,i26 (disp e l))
  have no : ∀ x ∈ before, isCall x.2 = false ∧ isReturn x.2 = false := by
    intro x hx
    simp only [before,branchTrace,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩
  exact BaseReward.closes_call_compose (tC := xs) (tPost := tailTrace e l m a ys) (pCall := call) no rfl rfl closed post

end Lantern.Proofs.X86_64.ValidatorReward
