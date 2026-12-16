import LanternProofs.RISCV64.CheckpointBlock.Finish


noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.CheckpointBlock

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

open Lantern.Reference.CheckpointBlock

open Lantern.Reference.Ancestor (Args argsList Shape Readable Writable)
open Lantern.Reference.GetAncestor (Slots loc word byte address location)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall mkEvent)
open Lantern.Reference.Ancestor (index target)
set_option maxRecDepth 120000


open _root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum (cpuPut_reg_ne cpuPut_reg_eq canReadSpan_of Saved regKept)
variable {g : Bool} {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site}
  {u w z : SailMachine} {s t f : CPU} {xs : List (Nat × Addr)}


def names (m : Lantern.Reference.Memory) (a : Args) : List String :=
  if high m a = 0 then ["lantern_ancestor"] else []

def trace (g : Bool) (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site)
    (u : SailMachine) (s : CPU) :=
  if high m a = 0 then preLog g e a l ++ (subLog g e a l u s ++ lastLog false g e)
  else early g e a ++ lastLog true g e

theorem finish (bad : Bool) (h : Layout g e a l) (v : Valid g e m a) (d : Ready bad g e m a u s) :
    ∃ w t, ReturnedOK e m a t ∧ Walk e.canRead u s w t (lastLog bad g e) := by
  cases g <;> cases bad
  · exact finishfalsefalse h v d
  · exact finishfalsetrue h v d
  · exact finishtruefalse h v d
  · exact finishtruetrue h v d

theorem execution (h : Layout g e a l) (v : Valid g e m a) (he : Entry m a) :
    ∃ u s z f, (high m a = 0 → Pre g e m a l u s) ∧ ReturnedOK e m a f ∧
      Walk e.canRead e.sail e.cpu z f (trace g e m a l u s) := by
  by_cases test : high m a = 0
  · have ex : ∃ u s, Pre g e m a l u s := by
      cases g
      · exact beginfalse h v he test
      · exact begintrue h v he test
    obtain ⟨u,s,pre⟩ := ex
    obtain ⟨w,t,res,call⟩ := invoke h v he test pre
    have inp := (prepared test v he pre.cells).1
    obtain ⟨z,f,ok,tail⟩ := finish false h v (s := t) (u := w)
      ⟨res.board,res.view,res.pc,res.sp,res.kept,savedRA v res,res.frame,
       inp.finish he test res.post.1
         fun x w => pre.cells.outside x (fun st => (v.stackApart _ st).2.2 w)⟩
    refine ⟨u,s,z,f,fun _ => pre,ok,?_⟩
    rw [trace,ite_eq_left test]
    exact pre.lift call tail
  · have ex : ∃ u s, Bad g e m a u s := by
      cases g
      · exact overfalse h v he test
      · exact overtrue h v he test
    obtain ⟨u,s,pr⟩ := ex
    have d : Ready true g e m a u s := by
      refine ⟨pr.board,pr.view,pr.pc,pr.sp,pr.kept,?_,fun x _ => pr.cells.outside x,?_⟩
      · exact slotRead (lowFit v) (by unfold depth;decide) pr.cells.saved (by simp [saved])
      · rw [pr.status]
        exact overflow he test fun x w => pr.cells.outside x (fun st => (v.stackApart _ st).2.2 w)
    obtain ⟨z,f,ok,tail⟩ := finish true h v d
    refine ⟨u,s,z,f,fun h0 => (test h0).elim,ok,?_⟩
    rw [trace,ite_eq_right test]
    exact pr.lift tail

end Lantern.Proofs.RISCV64.CheckpointBlock
