import LanternProofs.X86_64.BuilderPaymentQuorum.Steps
import LanternProofs.X86_64.GetAncestor.Branch


namespace Lantern.Proofs.X86_64.GetAncestor

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetAncestor
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


open Lantern.Reference.Ancestor (Args argsList Shape)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open Lantern.Reference.Ancestor (index target)
open BuilderPaymentQuorum (Clean Saved run_mono run_append bytesLoaded_of_agree offset_lt)
open Lantern.X86_64.Ancestor (floatingState)
variable {g : Bool} {e : Contract.Env} {m : Memory} {a : Args} {c : Val}
  {s t f : Cpu} {xs : List (Nat × Val)}


def endLog (g : Bool) (e : Contract.Env) (m : Memory) (a : Args) : Log :=
  if g then tailLog true e else
    (if Ancestor.code (ref m a) = 0 then hitLog e else missLog e) ++ tailLog false e

def endData (g : Bool) (e : Contract.Env) (m : Memory) (a : Args) : List DataAccess :=
  if g then tailData e else
    (if Ancestor.code (ref m a) = 0 then hitData e a else missData e a) ++ tailData e

theorem endPath (h : Layout g e a c) (v : Valid e m a) (he : Entry m a) (pre : Pre g e m a c s)
    (res : Resume g e m a s t) :
    ∃ f, Final e m a f ∧ Chunk g e t f (endLog g e m a) (endData g e m a) [] := by
  have inp := (prepared h.chosen h v he pre.cells).1
  cases g
  · have eq := res.post.1.1
    rw [inp.answer he] at eq
    simp only [endLog,endData,Bool.false_eq_true,↓reduceIte,← eq]
    by_cases hz : (t.regs.get .rax).toNat = 0
    · simp only [hz,↓reduceIte]
      obtain ⟨u,w,r⟩ := hit h v he pre res hz
      obtain ⟨f,ok,b⟩ := returnfalse h v w
      exact ⟨f,ok,r.join b⟩
    · simp only [hz,↓reduceIte]
      obtain ⟨u,w,r⟩ := miss h v he pre res hz
      obtain ⟨f,ok,b⟩ := returnfalse h v w
      exact ⟨f,ok,r.join b⟩
  · have isG : a.fork = .gloas := by simpa using h.chosen.symm
    exact returntrue h v ⟨res.live,res.pc,res.sp,res.df,res.fp,res.save,res.ret,res.frame,
      inp.gloas he isG res.post.1
        fun x w => pre.cells.outside x (fun st => (v.stackApart _ st).2.2 w)⟩

def log (g : Bool) (e : Contract.Env) (m : Memory) (a : Args) (c : Val) (s : Cpu) : Log :=
  preLog g e c ++ (subLog g e a c s ++ endLog g e m a)

def items (g : Bool) (e : Contract.Env) (m : Memory) (a : Args) (c : Val) (s : Cpu) :=
  preData g e a ++ (subData g e a c s ++ endData g e m a)

theorem closed (e : Contract.Env) (m : Memory) (a : Args) (c : Val)
    {tr : Log} (cl : closes 0 tr = true) :
    closes 0 (preLog g e c ++ (tr ++ endLog g e m a)) = true := by
  have last : closes 0 (endLog g e m a) = true := by
    cases g
    · simp only [endLog,Bool.false_eq_true,↓reduceIte];split <;> rfl
    · rfl
  cases g
  · refine BuilderPaymentQuorum.closes_call_compose (tC := tr) (tPost := endLog false e m a) (tPre := [(e.base + addr 0,f0), (e.base + addr 4,f4), (e.base + addr 9,f9), (e.base + addr 12,f12), (e.base + addr 15,f15), (e.base + addr 19,f19), (e.base + addr 28,f28), (e.base + addr 33,f33), (e.base + addr 37,f37), (e.base + addr 42,f42)])
      (pCall := (e.base + addr 47,f47 (disp false e c))) ?_ rfl rfl cl last
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩
  · refine BuilderPaymentQuorum.closes_call_compose (tC := tr) (tPost := endLog true e m a) (tPre := [(e.base + addr 0,t0)])
      (pCall := (e.base + addr 4,t4 (disp true e c))) ?_ rfl rfl cl last
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl <;> exact ⟨rfl,rfl⟩

theorem short (g : Bool) (e : Contract.Env) (m : Memory) (a : Args) (c : Val) (s : Cpu) :
    (log g e m a c s).length ≤ stepBound m a := by
  have l := (Lantern.X86_64.Ancestor.short (child e c a s) s.mem.read (inner a (tmp g e))).1
  change (subLog g e a c s).length ≤ 8 * (inner a (tmp g e)).size + 9 at l
  rw [size] at l
  have start : (preLog g e c).length ≤ 11 := by cases g <;> simp [preLog]
  have last : (endLog g e m a).length ≤ 10 := by
    cases g
    · simp only [endLog,Bool.false_eq_true,↓reduceIte];split <;> simp [hitLog,missLog,tailLog]
    · simp [endLog,tailLog]
  simp only [log,List.length_append,stepBound]
  omega

theorem execution (h : Layout g e a c) (v : Valid e m a) (he : Entry m a) :
    ∃ s f, Pre g e m a c s ∧ Final e m a f ∧
      Chunk g e e.cpu f (log g e m a c s) (items g e m a c s) ["lantern_ancestor"] ∧
      closes 0 (log g e m a c s) = true := by
  have existsPre : ∃ s, Pre g e m a c s := by
    cases g
    · exact beginfalse h v he
    · exact begintrue h v he
  obtain ⟨s,pre⟩ := existsPre
  obtain ⟨t,res,call,cl⟩ := invoke h v he pre
  obtain ⟨f,ok,tail⟩ := endPath h v he pre res
  exact ⟨s,f,pre,ok,pre.chunk.join (call.join tail),closed e m a c cl⟩

end Lantern.Proofs.X86_64.GetAncestor
