import LanternProofs.RISCV64.GloasConsolidation.Resume

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.GloasConsolidation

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

open Lantern.Reference.GloasConsolidation

variable {k : Kind} {e d viewer : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}


set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 1600000 in
theorem resume (viewer : Env) (h : Layout k e a l) (v : Valid k e m a) (ent : Entry k m a) (pre : Pre e a l u s)
    (xs : List Event) (walk : SailDWalk e.canRead 0 u s w t xs)
    (board : ScalarBoard w) (ret : Returned (child e l u s) ⟨w,t⟩)
    (ok : Lantern.Reference.GetTotalActiveBalance.spec.Guarantees .riscv64 _root_.Lantern.RISCV64.lantern_get_total_active_balance.stepBound (stack (child e l u s))
      s.mem (args e a) (_root_.Lantern.RISCV64.lantern_get_total_active_balance.projectFor (child e l u s) viewer t xs)) :
    Resume e m a t ∧ Ready k e l w t 20 := by
  have unch : ∀ p, ¬Within (tmp e) 8 p → ¬stack (child e l u s) p → t.mem p = s.mem p :=
    fun p nw ns => ok.unchanged p nw (fun z => z) ns
  have out : Outside e t := by
    intro p np
    exact (unch p (fun hp => np (cellIn v 16 (by decide) p hp))
      (fun sc => np (substack v pre.stack l u p sc).1)).trans (pre.outside _ np)
  have res := ok.result
  with_reducible
    simp only [Lantern.Reference.GetTotalActiveBalance.spec,_root_.Lantern.RISCV64.lantern_get_total_active_balance.projectFor,args] at res
  have one := (inputEq v ent pre).returned (tmp := tmp e) (code := (t.reg 10).toNat) (f := t.mem) res
  refine ⟨⟨out,?_,?_,?_,one.1,fun hg => one.2 (one.1.trans hg)⟩,
    board,agreed walk,ret.1.trans pre.ra,?_,?_,textOf h v out⟩
  · exact (restore v pre (t := t) unch 0 (.inl rfl)).trans pre.cfg
  · exact (restore v pre (t := t) unch 8 (.inr (.inl rfl))).trans pre.out
  · exact (restore v pre (t := t) unch 32 (.inr (.inr rfl))).trans pre.caller
  · exact (ret.2 2 (by decide)).trans pre.stack
  · exact fun r hr ne => (ret.2 r hr).trans (pre.saved r hr ne)

set_option linter.constructorNameAsVariable false in
theorem invoke (sub : ∀ p, stack e p → stack viewer p) (h : Layout k e a l) (v : Valid k e m a) (ent : Entry k m a) (pre : Pre e a l u s) :
    ∃ w t xs, Invoked k e viewer m a l w t xs := by
  have inp := inputEq v ent pre
  have same : Lantern.Reference.BalanceCall.Inputs m s.mem (args e a) :=
    Lantern.Reference.BalanceCall.inputs (relocated h v ent) fun p hp =>
      ((pre.outside p (fun st => (v.stackApart p st).2.1 (.inl hp))).trans (v.memory p)).symm
  have incl : ∀ p, stack (child e l u s) p → stack e p := fun p hp => (substack v pre.stack l u p hp).1
  obtain ⟨w,t,xs,walk,board,pcs,ok,ret,rd,wr,calls,_⟩ :=
    _root_.Lantern.RISCV64.lantern_get_total_active_balance.evalIn (child e l u s) viewer (fun p st => sub p (incl p st)) s.mem (args e a) (inp.enter ent.balance (slot h v ent))
      (enter h v ent pre) l.epoch l.slot (link h v pre)
  obtain ⟨post,ready⟩ := resume viewer h v ent pre xs (t := t) (w := w) walk board ret ok
  refine ⟨w,t,xs,?_,post,ready,pcs.trans (_root_.Lantern.RISCV64.lantern_get_total_active_balance.pcs_congr same _ _ _).symm,?_,
    liftDepth pre ok.stack,?_,?_,calls⟩
  · intro z f ys tail
    exact pre.lift (nested (s := s) (u := u) walk tail)
  · unfold _root_.Lantern.RISCV64.lantern_get_total_active_balance.stepBound
    rw [inp.count]
    exact ok.steps
  · unfold readsAt
    rw [activeReadsEq same]
    exact rd
  · rw [wr]
    split
    · rfl
    · change span8 viewer (addr (tmp e)) = []
      rw [addrNat]
      exact masked sub v 16 (by decide)

end Lantern.Proofs.RISCV64.GloasConsolidation
