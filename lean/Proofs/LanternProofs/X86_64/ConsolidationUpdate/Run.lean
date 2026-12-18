import LanternProofs.X86_64.ConsolidationUpdate.Exit

namespace Lantern.Proofs.X86_64.ConsolidationUpdate

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ChurnUpdate
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ChurnUpdate
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 4200000
variable {l : Site} {f : Cpu} {v w : Log} {xs ys : List DataAccess}

structure Done (e : Env) (m : Memory) (a : Args) (s f : Cpu) (l : Log) (xs : List DataAccess) : Prop where
  run : Run e.fetch s l f
  closed : closes 0 l = true
  ret : Returned e f
  live : f.ms = none
  frame : Frame e a f
  res : result .consolidation m a (f.regs.get .rax).toNat f.mem.read
  accesses : accessList (obs s l) = xs
  calls : Contract.calls e (obs s l) = []
  bound : ∀ x ∈ obs s l, shallow e x.1

theorem Done.prepend (h : Segment e s t v xs) (d : Done e m a t f w ys) :
    Done e m a s f (v++w) (xs++ys) := by
  refine ⟨h.run.append d.run,h.close d.closed,d.ret,d.live,d.frame,d.res,?_,?_,?_⟩
  · rw [h.observed,accessList,List.flatMap_append,← h.accesses,← d.accesses];rfl
  · rw [h.observed,calls_append,h.silent,d.calls];rfl
  · rw [h.observed]
    exact fun _ mem => (List.mem_append.mp mem).elim (h.sp _) (d.bound _)

def returnLog (e : Env) := [entry e 203 i203] ++ recover e
def updateLog (e : Env) (m : Memory) (a : Args) :=
  readLog e a ++ calcLog e (x m a) ++
    (match (x m a).evaluate with | .error _ => badLog e | .ok _ => okLog e a)
def updateData (e : Env) (m : Memory) (a : Args) :=
  readData e a ++ (match (x m a).evaluate with | .error _ => badData a | .ok _ => okData e a)
def tailLog (e : Env) (m : Memory) (a : Args) :=
  gateLog e m a ++ if codeAt m a = Status.BUFFER_TOO_SMALL then recover e else
    (if codeAt m a = Status.OK then updateLog e m a else badLog e) ++ returnLog e
def tailData (e : Env) (m : Memory) (a : Args) :=
  gateData e m a ++ if codeAt m a = Status.BUFFER_TOO_SMALL then retAcc e else
    (if codeAt m a = Status.OK then updateData e m a else badData a) ++ retAcc e

theorem doneOk (ha : admitted e m a) (h : Ready e a s 203)
    (res : result .consolidation m a Status.OK s.mem.read) :
    ∃ f, Done e m a s f (returnLog e) (retAcc e) := by
  let s203 := s
  have h203 : Ready e a s203 203 := h
  generalize st203 : step i203 s203 = s205
  obtain ⟨pc203,l203,df203,m203,x203,r203⟩ := exec203 h203.live st203.symm
  have p203 := single ha h203 i203 rfl (by decide) (by decide) st203.symm (xs:=[]) rfl
  have h205 : Ready e a s205 205 := h203.move pc203 l203 df203 m203 .rax (by simp [sysvCalleeSaved]) r203 (by rw [r203 _ (by decide)];exact h203.slot)

  obtain ⟨f,wf,cl,ret,live,fr,mf,f0,acc,ca,bd⟩ := finish ha h205
  have d : Done e m a s205 f (recover e) (retAcc e) :=
    ⟨wf,cl,ret,live,fr,by rw [mf,m203,f0,x203];exact res,acc,ca,bd⟩
  exact ⟨f,Done.prepend p203 d⟩

theorem update (ha : admitted e m a) (he : Entry .consolidation m a) (hl : Layout e a l)
    (ok : codeAt m a = Status.OK) (h : Base e m a s 63) (sv : Saved e s.mem.read)
    (val : HoldsU64 s.mem.read (tmp e) (x m a).rate) :
    ∃ t, Ready e a t 203 ∧ Segment e s t (updateLog e m a) (updateData e m a) ∧
      result .consolidation m a Status.OK t.mem.read := by
  obtain ⟨u,wu,hu,u3,u7,u6⟩ := readQueue ha he h sv val
  obtain ⟨v,wv,hv⟩ := compute ha (bounded he (isOk.mp ok).2) hu u3 u7 u6
  unfold Computed at hv
  unfold updateLog updateData
  cases eq : (x m a).evaluate with
  | error err =>
    rw [eq] at hv
    obtain ⟨t,ht,wt,r⟩ := failWrite ha he hl hv
    exact ⟨t,ht,(wu.join wv).join wt,errorResult (b:=t.mem.read) he ok eq r⟩
  | ok pair =>
    rcases pair with ⟨ep,left⟩
    rw [eq] at hv
    obtain ⟨t,ht,wt,r⟩ := written ha he hv.1 hv.2.2.1 hv.2.1 hv.2.2.2.2 hv.2.2.2.1
    exact ⟨t,ht,(wu.join wv).join wt,successResult (epoch:=ep) (left:=left) (b:=t.mem.read) he ok eq r⟩

theorem afterCall (ha : admitted e m a) (he : Entry .consolidation m a) (hl : Layout e a l)
    (h : Resume e m a s) : ∃ f, Done e m a s f (tailLog e m a) (tailData e m a) := by
  obtain ⟨u,wu,hu⟩ := gate ha h
  unfold Gate at hu
  unfold tailLog tailData
  by_cases small : codeAt m a = Status.BUFFER_TOO_SMALL
  · rw [ite_eq_left small] at hu ⊢
    rw [ite_eq_left small]
    obtain ⟨f,wf,cl,ret,live,fr,mf,f0,acc,ca,bd⟩ := finish ha hu.1
    refine ⟨f,Done.prepend wu ⟨wf,cl,ret,live,fr,?_,acc,ca,bd⟩⟩
    rw [mf,f0,hu.2.2]
    exact shortResult (b:=u.mem.read) .consolidation small (fun q hq => hu.2.1 q (fun hs => hl.separate q hq (inStack ha hs)))
  rw [ite_eq_right small] at hu ⊢
  rw [ite_eq_right small]
  by_cases ok : codeAt m a = Status.OK
  · rw [ite_eq_left ok] at hu ⊢
    rw [ite_eq_left ok]
    obtain ⟨t,ht,wt,res⟩ := update ha he hl ok hu.1 hu.2.1 hu.2.2
    obtain ⟨f,d⟩ := doneOk (s:=t) ha ht res
    exact ⟨f,Done.prepend wu (Done.prepend wt d)⟩
  · rw [ite_eq_right ok] at hu ⊢
    rw [ite_eq_right ok]
    obtain ⟨t,ht,wt,r⟩ := failWrite ha he hl hu
    obtain ⟨f,d⟩ := doneOk (s:=t) ha ht (invalidResult (b:=t.mem.read) .consolidation small ok r)
    exact ⟨f,Done.prepend wu (Done.prepend wt d)⟩

end Lantern.Proofs.X86_64.ConsolidationUpdate
