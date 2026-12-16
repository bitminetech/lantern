import LanternProofs.RISCV64.EarlierConsolidation.Resume

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.EarlierConsolidation

open Lantern.Proofs.RISCV64.BalanceChurn (SailDWalk)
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

open Lantern.Reference.EarlierConsolidation

variable {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}


set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 1600000 in

theorem resume (h : Layout e a l) (v : Valid e m a) (ent : Entry m a) (pre : Pre e a l u s)
    (xs : List Event) (walk : SailDWalk e.canRead 0 u s w t xs)
    (board : ScalarBoard w) (ret : Returned (child e l u s) ⟨w,t⟩)
    (en : Lantern.Reference.BalanceChurn.Entry .balance s.mem (args e a))
    (ok : Lantern.Proofs.RISCV64.BalanceChurn.Post .balance (child e l u s) s.mem (args e a) t) :
    Resume e m a t ∧ Ready e l w t (body + 8) := by
  have unch : ∀ p, ¬Within (tmp e) 8 p → ¬stack (child e l u s) p → t.mem p = s.mem p :=
    ok.outside
  have out : Outside e t := by
    intro p np
    exact (unch p (fun hp => np (cellIn v (bias + 16) (by decide) p hp))
      (fun sc => np (substack v pre.stack l u p sc).1)).trans (pre.outside _ np)
  have one : (t.reg 10#5).toNat = Lantern.Reference.BalanceCall.status m a.toBalance ∧
      ((t.reg 10#5).toNat = Status.OK → HoldsU64 t.mem (tmp e) (Lantern.Reference.BalanceChurn.rounded .balance m a)) := by
    have res := ok.result
    with_reducible
      simp only [args] at res en
      exact (inputEq v ent pre).returned (tmp := tmp e) (code := (t.reg 10#5).toNat) (f := t.mem) en res
  refine ⟨⟨out,?_,?_,?_,one.1,fun hg => one.2 (one.1.trans hg)⟩,
    board,agreed walk,ret.1.trans pre.ra,?_,?_,textOf h v out⟩
  · exact (restore v pre (t := t) unch (bias) (.inl rfl)).trans pre.cfg
  · exact (restore v pre (t := t) unch (bias + 8) (.inr (.inl rfl))).trans pre.out
  · exact (restore v pre (t := t) unch 32 (.inr (.inr rfl))).trans pre.caller
  · exact (ret.2 2 (by decide)).trans pre.stack
  · exact fun r hr ne => (ret.2 r hr).trans (pre.saved r hr ne)

set_option linter.constructorNameAsVariable false in

theorem invoke (h : Layout e a l) (v : Valid e m a) (ent : Entry m a) (pre : Pre e a l u s) :
    ∃ w t xs, Invoked e m a l w t xs := by
  have inp := inputEq v ent pre
  have hi : Lantern.Reference.ActivationCall.Inputs .balance m s.mem (args e a) := atArgs inp _
  have incl : ∀ p, stack (child e l u s) p → stack e p := fun p hp => (substack v pre.stack l u p hp).1
  obtain ⟨en,v',h'⟩ := enter h v ent pre
  obtain ⟨w,t,xs,walk,ret,board,ok,pcs,rd,wr,calls,stack,len⟩ := Lantern.Proofs.RISCV64.BalanceChurn.evalIn incl h' v' en
  obtain ⟨post,ready⟩ := resume h v ent pre xs (t := t) (w := w) walk board ret en ok
  refine ⟨w,t,xs,?_,post,ready,?_,?_,liftDepth pre stack,?_,?_,calls⟩
  · intro z f ys tail
    exact pre.lift (nested (s := s) (u := u) walk tail)
  · exact pcs.trans (congrPC (targetEnv e l) (child e l u s) l.chain rfl
      (targetSP.trans pre.stack.symm) hi).symm
  · unfold Lantern.Proofs.RISCV64.BalanceChurn.stepBound _root_.Lantern.RISCV64.lantern_get_total_active_balance.stepBound at len ⊢
    rw [inp.base.count]
    exact len
  · have tmpEq : Lantern.Proofs.RISCV64.BalanceChurn.tmp (child e l u s) = (frame e - 48#64 + 16#64).toNat := by
      change (s.reg 2#5 - 48#64 + 16#64).toNat = _
      rw [pre.stack]
    have st : Lantern.Proofs.RISCV64.BalanceChurn.good m (args e a) = Lantern.Proofs.RISCV64.BalanceChurn.good s.mem (args e a) := by
      unfold Lantern.Proofs.RISCV64.BalanceChurn.good; rw [hi.base.status_eq]
    rw [rd]
    unfold Lantern.Proofs.RISCV64.BalanceChurn.accesses Lantern.Proofs.RISCV64.BalanceChurn.args subReads Lantern.Proofs.RISCV64.BalanceChurn.readsAt
    simp only [tmpEq,st,Lantern.Proofs.RISCV64.BalanceChurn.activeReadsEq (shifted hi.base (frame e - 48#64 + 16#64).toNat)]
    rfl
  · rw [wr]
    unfold Lantern.Proofs.RISCV64.BalanceChurn.stores
    split
    · change span8 e (addr (tmp e)) = []
      rw [addrNat]
      exact masked v (bias + 16) (by decide)
    · rfl

end Lantern.Proofs.RISCV64.EarlierConsolidation
