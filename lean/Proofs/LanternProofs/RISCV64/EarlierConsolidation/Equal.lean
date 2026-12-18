import LanternProofs.RISCV64.EarlierConsolidation.Trace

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

theorem configFit (ent : Entry m a) (off : Nat) (ok : off = capOffset .balance) :
    Fits (a.config + off) 8 := by
  have cfg : a.config + 1928 ≤ 2^64 := ent.cfg
  have ub : capOffset .balance ≤ 1384 := by decide
  unfold Fits
  omega


theorem spanWithin {b : Nat} {p : Addr} (fit : Fits b 8) (hp : p ∈ span8 e (addr b)) :
    Within b 8 p := by
  simp only [span8,List.mem_filter,List.mem_map,List.mem_range] at hp
  obtain ⟨⟨j,hj,rfl⟩,_⟩ := hp
  unfold Within addr
  unfold Fits at fit
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

private theorem checkReads (h : Layout e a l) (v : Valid e m a) (he : Entry m a) (p : BitVec 64)
    (hp : p ∈ accesses e m a) : readable m a p := by
  unfold accesses at hp
  rcases List.mem_append.mp hp with before|after
  · left
    unfold subReads at before
    rcases List.mem_append.mp before with rd|cfg
    · obtain ⟨u,s,pre⟩ := beginCall h v
      obtain ⟨en,v',h'⟩ := enter h v he pre
      have loc := Lantern.Proofs.RISCV64.BalanceChurn.slot h' v' en
      have tmpEq : Lantern.Proofs.RISCV64.BalanceChurn.tmp (child e l u s) = (frame e - 48#64 + 16#64).toNat := by
        change (s.reg 2#5 - 48#64 + 16#64).toNat = _
        rw [pre.stack]
      rw [tmpEq] at loc
      have same := Lantern.Reference.ActivationCall.inputs (n := m) he.toEntry (fun _ _ => rfl)
      have ag : Lantern.Reference.BalanceChurn.Entry .balance m (args e a) := same.enter he.toEntry (slot h v he)
      have inp := Lantern.Reference.BalanceCall.inputs (m₂ := m) ag.balance (fun _ _ => rfl)
      have gt := inp.enter ag.balance loc
      have read := _root_.Lantern.RISCV64.lantern_get_total_active_balance.observedReads e m _ gt p rd
      exact (same.readable_iff (tmp e) p).mp (.inl ((inp.readable_iff _ p).mp read))
    · split at cfg
      · rcases List.mem_append.mp cfg with left|right
        · exact .inr (.inl (Lantern.Proofs.RISCV64.BalanceChurn.spanWithin (Lantern.Proofs.RISCV64.BalanceChurn.configFit he.toEntry _ (.inl rfl)) left))
        · exact .inr (.inr (Lantern.Proofs.RISCV64.BalanceChurn.spanWithin (Lantern.Proofs.RISCV64.BalanceChurn.configFit he.toEntry _ (.inr rfl)) right))
      · cases cfg
  · split at after
    · exact .inr (spanWithin (configFit he _ rfl) after)
    · cases after

private theorem checkWrites (he : Entry m a) (e : Contract.Env) (p : BitVec 64)
    (hp : p ∈ stores e m a) : Within a.out 8 p := by
  unfold stores at hp
  split at hp
  · exact spanWithin he.balance.2.2.2.2.2.2.2.1 hp
  · cases hp


structure Observed (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site)
    (tr : List Event) : Prop where
  pcs : tr.map Event.pc = control e m a l
  reads : dataBytes e false tr = accesses e m a
  writes : dataBytes e true tr = stores e m a
  calls : Contract.calls e tr = (spec).callees

set_option linter.constructorNameAsVariable false in
theorem checkedRun (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    {tr : List Event} (obs : Observed e m a l tr) (post : Post e m a f)
    (bound : stackUse e tr ≤ 224) (len : tr.length ≤ stepBound m a) :
    (spec).Guarantees .riscv64 stepBound (stack e) m a (project e f tr) := by
  refine {
    result := ?_
    writes := fun p hp => .inl (checkWrites ent e p (obs.writes ▸ hp))
    reads := fun p hp => .inl (checkReads h v ent p (obs.reads ▸ hp))
    unchanged := fun p nw _ ns => post.outside p nw ns
    rollback := fun _ _ hp => hp.elim
    noFailedEffects := fun _ => rfl
    calls := fun c hc => obs.calls ▸ hc
    stack := bound
    steps := len
    effects := rfl }
  with_reducible
    simp only [spec,GetConsolidationChurnLimit.spec,project]
    rw [show (10 : Reg) = 10#5 from rfl]
    exact post.result

set_option linter.constructorNameAsVariable false in
theorem evaluate (h : Layout e a l) (v : Valid e m a) (ent : Entry m a) :
    ∃ z f tr, SailDWalk e.canRead 0 e.sail e.cpu z f tr ∧ Returned e ⟨z,f⟩ ∧
      Observed e m a l tr ∧ (spec).Guarantees .riscv64 stepBound (stack e) m a (project e f tr) := by
  obtain ⟨_,_,pre⟩ := beginCall h v
  obtain ⟨_,_,xs,inv⟩ := invoke h v ent pre
  obtain ⟨z,f,walk,ret,_,post⟩ := afterCall h v ent inv.post inv.ready
  obtain ⟨rd,wr⟩ := visibleTrace v inv
  have cl := callTrace h inv
  have obs : Observed e m a l (trace e m a l xs) := by
    refine ⟨?_,rd,wr,cl⟩
    simp only [trace,List.map_append,inv.pcs,control]
  exact ⟨z,f,trace e m a l xs,inv.lift walk,ret,obs,checkedRun h v ent obs post
    (stackTrace inv) (stepsTrace inv)⟩

theorem equal : (spec).Equal .riscv64 stepBound (machine) := by
  intro e m a ent adm
  obtain ⟨v,l,h⟩ : Valid e m a ∧ ∃ l, Layout e a l := adm
  obtain ⟨z,f,xs,walk,ret,_,ok⟩ := evaluate h v ent
  refine ⟨⟨⟨z,f⟩,project e f xs,xs,h.run.symm ▸ walk,rfl⟩,?_⟩
  intro g run ex
  obtain ⟨ys,other,rfl⟩ := ex
  rw [h.run] at other
  obtain ⟨rfl,rfl,rfl⟩ := _root_.Lantern.RISCV64.lantern_get_total_active_balance.SailDWalk.unique walk other
  exact ⟨ok,ret⟩

end Lantern.Proofs.RISCV64.EarlierConsolidation
