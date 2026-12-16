import LanternProofs.RISCV64.BaseReward.Trace

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.BaseReward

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

open Lantern.Reference.GetBaseRewardPerIncrement

variable {e d viewer : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}

theorem spanWithin {b : Nat} {p : Addr} (fit : Fits b 8) (hp : p ∈ span8 e (addr b)) :
    Within b 8 p := by
  simp only [span8,List.mem_filter,List.mem_map,List.mem_range] at hp
  obtain ⟨⟨j,hj,rfl⟩,_⟩ := hp
  unfold Within addr
  unfold Fits at fit
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

private theorem checkReads (h : Layout e a l) (v : Valid e m a) (he : Entry m a) (p : BitVec 64)
    (hp : p ∈ accesses e e m a) : readable m a p := by
  have inp := Lantern.Reference.BalanceCall.inputs (m₂ := m) he.balance (fun _ _ => rfl)
  exact (inp.readable_iff (tmp e) p).mp (_root_.Lantern.RISCV64.lantern_get_total_active_balance.observedReads e m (args e a)
    (relocated h v he) p hp)

private theorem checkWrites (he : Entry m a) (e : Contract.Env) (p : BitVec 64)
    (hp : p ∈ stores e m a) : Within a.out 8 p := by
  unfold stores at hp
  split at hp
  · exact spanWithin he.balance.2.2.2.2.2.2.2.1 hp
  · cases hp


structure Observed (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site)
    (tr : List Event) : Prop where
  pcs : tr.map Event.pc = control e m a l
  reads : dataBytes e false tr = accesses e e m a
  writes : dataBytes e true tr = stores e m a
  calls : Contract.calls e tr = names m a

set_option linter.constructorNameAsVariable false in
theorem checkedRun (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    {tr : List Event} (obs : Observed e m a l tr) (post : Post e m a f)
    (bound : stackUse e tr ≤ 176) (len : tr.length ≤ stepBound m a) :
    spec.Guarantees .riscv64 stepBound (stack e) m a (project e f tr) := by
  refine {
    result := ?_
    writes := fun p hp => .inl (checkWrites ent e p (obs.writes ▸ hp))
    reads := fun p hp => .inl (checkReads h v ent p (obs.reads ▸ hp))
    unchanged := fun p nw _ ns => post.outside p nw ns
    rollback := fun _ _ hp => hp.elim
    noFailedEffects := fun _ => rfl
    calls := by
      intro c hc
      change c ∈ Contract.calls e _ at hc
      rw [obs.calls] at hc
      unfold names at hc
      split at hc <;> simp [spec,GetTotalActiveBalance.spec] at hc ⊢
      · exact hc
      · rcases hc with rfl|rfl|rfl <;> simp
    stack := bound
    steps := len
    effects := rfl }
  with_reducible
    simp only [spec,project]
    rw [show (10 : Reg) = 10#5 from rfl]
    exact post.result

set_option linter.constructorNameAsVariable false in
theorem evalIn (incl : ∀ p, stack e p → stack viewer p) (h : Layout e a l) (v : Valid e m a) (ent : Entry m a) :
    ∃ z f tr, SailDWalk e.canRead 0 e.sail e.cpu z f tr ∧ Returned e ⟨z,f⟩ ∧
      ScalarBoard z ∧ Post e m a f ∧ tr.map Event.pc = control e m a l ∧
      dataBytes viewer false tr = accesses e viewer m a ∧ dataBytes viewer true tr = stores viewer m a ∧
      calls e tr = names m a ∧ stackUse e tr ≤ 176 ∧ tr.length ≤ stepBound m a := by
  obtain ⟨_,_,pre⟩ := beginCall h v
  obtain ⟨_,_,xs,inv⟩ := invoke incl h v ent pre
  obtain ⟨z,f,ys,path,walk,ret,board,post⟩ := afterCall h v ent inv.post inv.ready
  obtain ⟨rd,wr⟩ := visibleTrace incl v inv path
  have cl := callTrace h inv path
  refine ⟨z,f,trace e m a l xs ys,inv.lift walk,ret,board,post,?_,rd,wr,cl,stackTrace inv path,stepsTrace inv path⟩
  simp only [trace,List.map_append,inv.pcs,control,restEv,tailPCs]
  split
  · simp only [List.map_append,List.map_cons,List.map_nil,path.path (by assumption)]
  · simp only [List.map_cons,List.map_nil]

set_option linter.constructorNameAsVariable false in
theorem evaluate (h : Layout e a l) (v : Valid e m a) (ent : Entry m a) :
    ∃ z f tr, SailDWalk e.canRead 0 e.sail e.cpu z f tr ∧ Returned e ⟨z,f⟩ ∧
      Observed e m a l tr ∧ spec.Guarantees .riscv64 stepBound (stack e) m a (project e f tr) := by
  obtain ⟨z,f,tr,walk,ret,_,post,pcs,rd,wr,cl,stack,len⟩ := evalIn (viewer := e) (fun _ st => st) h v ent
  have obs : Observed e m a l tr := ⟨pcs,rd,wr,cl⟩
  exact ⟨z,f,tr,walk,ret,obs,checkedRun h v ent obs post stack len⟩

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a ent adm
  obtain ⟨v,l,h⟩ : Valid e m a ∧ ∃ l, Layout e a l := adm
  obtain ⟨z,f,xs,walk,ret,_,ok⟩ := evaluate h v ent
  refine ⟨⟨⟨z,f⟩,project e f xs,xs,h.run.symm ▸ walk,rfl⟩,?_⟩
  intro g run ex
  obtain ⟨ys,other,rfl⟩ := ex
  rw [h.run] at other
  obtain ⟨rfl,rfl,rfl⟩ := _root_.Lantern.RISCV64.lantern_get_total_active_balance.SailDWalk.unique walk other
  exact ⟨ok,ret⟩

end Lantern.Proofs.RISCV64.BaseReward
