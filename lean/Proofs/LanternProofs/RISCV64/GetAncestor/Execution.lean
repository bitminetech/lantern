import LanternProofs.RISCV64.GetAncestor.Branch


noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.GetAncestor

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.GetAncestor

open Lantern.Reference.Ancestor (Args argsList Shape)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall mkEvent)
open Lantern.Reference.Ancestor (index target)
set_option maxRecDepth 120000


open _root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum (cpuPut_reg_ne cpuPut_reg_eq canReadSpan_of Saved regKept)
variable {g : Bool} {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site}
  {u w z : SailMachine} {s t f : CPU} {xs : List (Nat × Addr)}

def completed (m : Lantern.Reference.Memory) (a : Args) := decide (Ancestor.code (ref m a) = 0)

def afterLog (g : Bool) (e : Env) (a : Args) (ok : Bool) : List Event :=
  if g then lastLog true e else (if ok then hitLog e a else missLog e a) ++ lastLog false e

theorem endPath (h : Layout g e a l) (v : Valid g e m a) (he : Entry m a)
    (pre : Pre g e m a l u s) (res : Resume g e m a s w t) :
    ∃ z f, ReturnedOK e m a f ∧ Walk e.canRead w t z f (afterLog g e a (completed m a)) := by
  have inp := (prepared h.chosen v he pre.cells).1
  cases g
  · have eq := res.post.1.1
    rw [inp.answer he] at eq
    simp only [afterLog,completed,Bool.false_eq_true,↓reduceIte,← eq,decide_eq_true_eq]
    by_cases hz : (t.reg 10#5).toNat = 0
    · simp only [hz,↓reduceIte]
      obtain ⟨w',t',done,r⟩ := hit h v he pre res hz
      obtain ⟨z,f,ok,b⟩ := finishfalse h v done
      exact ⟨z,f,ok,r b⟩
    · simp only [hz,↓reduceIte]
      obtain ⟨w',t',done,r⟩ := miss h v he pre res hz
      obtain ⟨z,f,ok,b⟩ := finishfalse h v done
      exact ⟨z,f,ok,r b⟩
  · have isG : a.fork = .gloas := by simpa using h.chosen.symm
    exact finishtrue h v ⟨res.board,res.view,res.pc,res.sp,res.kept,savedRA v res,res.frame,
      inp.gloas he isG res.post.1
        fun x w => pre.cells.outside x (fun st => (v.stackApart _ st).2.2 w)⟩

def trace (g : Bool) (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site)
    (u : SailMachine) (s : CPU) :=
  preLog g e a l ++ (subLog g e a l u s ++ afterLog g e a (completed m a))

theorem execution (h : Layout g e a l) (v : Valid g e m a) (he : Entry m a) :
    ∃ u s z f, Pre g e m a l u s ∧ ReturnedOK e m a f ∧
      Walk e.canRead e.sail e.cpu z f (trace g e m a l u s) := by
  have ex : ∃ u s, Pre g e m a l u s := by
    cases g
    · exact beginfalse h v he
    · exact begintrue h v he
  obtain ⟨u,s,pre⟩ := ex
  obtain ⟨w,t,res,call⟩ := invoke h v he pre
  obtain ⟨z,f,ok,tail⟩ := endPath h v he pre res
  exact ⟨u,s,z,f,pre,ok,pre.lift call tail⟩

end Lantern.Proofs.RISCV64.GetAncestor
