import LanternProofs.RISCV64.ConsolidationUpdate.Checked

noncomputable section
namespace Lantern.Proofs.RISCV64.ConsolidationUpdate

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ChurnUpdate
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ChurnUpdate

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}

variable {l : Site} {xs : List Event}
def childSteps (a : Args) (b : Reference.Memory) (t : Nat) :=
  Lantern.Proofs.RISCV64.EarlierConsolidation.stepBound b (childArgs a t)

structure Ran (e : Env) (m : Reference.Memory) (a : Args) (l : Site)
    (u : SailMachine) (s : CPU) (v : SailMachine) (t : CPU) (xs : List Event) : Prop where
  walk : Lantern.Proofs.RISCV64.BalanceChurn.SailDWalk e.canRead 0 u s v t xs
  ret : Returned (sub e a l u s) ⟨v,t⟩
  board : ScalarBoard v
  frame : ∀ q, ¬Within (tmp e) 8 q → ¬stack (sub e a l u s) q → t.mem q = s.mem q
  status : (t.reg 10).toNat = BalanceCall.status m a.toBalance
  val : (t.reg 10).toNat = Status.OK → HoldsU64 t.mem (tmp e) (rate .consolidation m a)
  readsOk : ∀ p ∈ dataBytes (sub e a l u s) false xs,
    reads a s.mem (tmp e) p ∨ Within (tmp e) 8 p
  writesOk : ∀ p ∈ dataBytes (sub e a l u s) true xs, Within (tmp e) 8 p
  callsOk : ∀ c ∈ calls e xs, c ∈ (spec .consolidation).callees
  shallow : stackUse (sub e a l u s) xs ≤ 224
  steps : xs.length ≤ childSteps a s.mem (tmp e)

set_option linter.constructorNameAsVariable false in
theorem runLimit (ha : admitted e m a) (he : Entry .consolidation m a) (hl : Layout e a l)
    (h : Call e m a u s) : ∃ v t xs, Ran e m a l u s v t xs := by
  have inp := h.inputs ha he
  have ent := inp.enter he (tmpSlot ha he hl.separate)
  have adm := enter ha he hl h
  have layer := nestedLayout ha hl h

  unfold layers at layer
  unfold Valid sub depth reads at adm
  have ee := ent
  unfold Lantern.Reference.GetConsolidationChurnLimit.Entry at ent
  unfold Lantern.Reference.GetConsolidationChurnLimit.readable at adm
  rw [show (childArgs a (tmp e)).fork = a.fork from rfl] at ent adm
  by_cases g : a.fork = .gloas
  · have gl : later a = true := decide_eq_true g
    rw [ite_eq_left g] at ent
    simp only [ite_eq_left gl,ite_eq_left g] at adm layer
    obtain ⟨v,t,xs,walk,bd,ret,_,ok⟩ := Lantern.Proofs.RISCV64.GloasConsolidation.evaluateBoard layer adm ent
    have st : (t.reg 10).toNat = BalanceCall.status m a.toBalance ∧
        ((t.reg 10).toNat = Status.OK → HoldsU64 t.mem (tmp e) (rate .consolidation m a)) := by
      have res := ok.result
      dsimp only [Lantern.Reference.GloasConsolidation.spec,Contract.project,Lantern.Reference.GloasConsolidation.result] at res
      with_reducible exact inp.returned (tmp:=tmp e) (code:=(t.reg 10).toNat) (b:=t.mem) ee res
    refine ⟨v,t,xs,walk,?_,bd,?_,st.1,st.2,?_,?_,?_,?_,?_⟩
    · rw [sub,ite_eq_left gl];exact ret
    · rw [sub,ite_eq_left gl]
      exact fun q nw ns => ok.unchanged q nw (fun z => z) ns
    · rw [sub,ite_eq_left gl]
      intro q hq
      unfold reads Lantern.Reference.GetConsolidationChurnLimit.readable
      rw [ite_eq_left (show (childArgs a (tmp e)).fork = .gloas from g)]
      exact (ok.reads q hq).imp id (fun h => h.elim id (fun f => f.elim))
    · rw [sub,ite_eq_left gl]
      exact fun q hq => (ok.writes q hq).elim id (fun f => f.elim)
    · intro c hc
      have hc' : c ∈ (Lantern.Reference.GloasConsolidation.spec a.preset).callees := ok.calls c hc
      simp only [spec,Lantern.Reference.GloasConsolidation.spec,Lantern.Reference.EarlierConsolidation.spec,Lantern.Reference.GetConsolidationChurnLimit.spec,Lantern.Reference.ActivationChurn.spec,Lantern.Reference.BalanceChurn.spec,GetTotalActiveBalance.spec,List.mem_cons,List.not_mem_nil,or_false] at hc' ⊢
      exact .inr (.inr (.inr hc'))
    · rw [sub,ite_eq_left gl]
      exact Nat.le_trans ok.stack (by change 176 ≤ 224;decide)
    · exact Nat.le_trans ok.steps (Nat.le_add_left _ 21)
  · have gl : ¬later a = true := by simp [later,g]
    rw [ite_eq_right g] at ent
    simp only [ite_eq_right gl,ite_eq_right g] at adm layer
    obtain ⟨v,t,xs,walk,bd,ret,_,ok⟩ := Lantern.Proofs.RISCV64.EarlierConsolidation.evaluateBoard layer adm ⟨ent,g⟩
    have st : (t.reg 10).toNat = BalanceCall.status m a.toBalance ∧
        ((t.reg 10).toNat = Status.OK → HoldsU64 t.mem (tmp e) (rate .consolidation m a)) := by
      have res := ok.result
      dsimp only [Lantern.Reference.EarlierConsolidation.spec,Lantern.Reference.GetConsolidationChurnLimit.spec,Contract.project,Lantern.Reference.EarlierConsolidation.result] at res
      with_reducible exact inp.returned (tmp:=tmp e) (code:=(t.reg 10).toNat) (b:=t.mem) ee res
    refine ⟨v,t,xs,walk,?_,bd,?_,st.1,st.2,?_,?_,?_,?_,?_⟩
    · rw [sub,ite_eq_right gl];exact ret
    · rw [sub,ite_eq_right gl]
      exact fun q nw ns => ok.unchanged q nw (fun z => z) ns
    · rw [sub,ite_eq_right gl]
      intro q hq
      unfold reads Lantern.Reference.GetConsolidationChurnLimit.readable
      rw [ite_eq_right (show (childArgs a (tmp e)).fork ≠ .gloas from g)]
      exact (ok.reads q hq).imp id (fun h => h.elim id (fun f => f.elim))
    · rw [sub,ite_eq_right gl]
      exact fun q hq => (ok.writes q hq).elim id (fun f => f.elim)
    · intro c hc
      have hc' : c ∈ (Lantern.Reference.EarlierConsolidation.spec).callees := ok.calls c hc
      simp only [spec,Lantern.Reference.GloasConsolidation.spec,Lantern.Reference.EarlierConsolidation.spec,Lantern.Reference.GetConsolidationChurnLimit.spec,Lantern.Reference.ActivationChurn.spec,Lantern.Reference.BalanceChurn.spec,GetTotalActiveBalance.spec,List.mem_cons,List.not_mem_nil,or_false] at hc' ⊢
      exact .inr (.inr hc')
    · rw [sub,ite_eq_right gl]
      exact Nat.le_trans ok.stack (by change 224 ≤ 224;decide)
    · exact ok.steps

end Lantern.Proofs.RISCV64.ConsolidationUpdate
