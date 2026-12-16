import LanternProofs.RISCV64.ValidatorReward.Bounds

noncomputable section
namespace Lantern.Proofs.RISCV64.ValidatorReward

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

open Lantern.Reference.GetBaseReward

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option maxRecDepth 120000
set_option linter.unusedSimpArgs false

open _root_.Lantern.Proofs.RISCV64.BaseReward (access0_of_mod2_local sail_update_even retire_store_8_expanded signExtend_auipc_shift
  read64Mem_congr read64Mem_store64Mem apart_of_not_both_within apart_zero_of_mod8 addr_add_nat pc_step
  cpuPut_reg_ne cpuPut_reg_eq lp64d_preserved_ne mask1_eq_of_even canReadSpan_of ramWindow_of_canRead8
  byteIn Saved)
open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall SailDWalk iAuipc iJalr)
variable {e d viewer : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}

open _root_.Lantern.Proofs.RISCV64.BaseReward (visible span8 readsAt activeReadsEq mem_stackUse_le_of_foldl agreed)

open BalanceCall (Inputs inputs status)

open GetTotalActiveBalance (validatorsOffset validatorsCountOffset validatorsPartOffset)

open _root_.Lantern.Proofs.RISCV64.BaseReward (spanWithin)

private theorem checkReads (h : Layout e a l) (v : Valid e m a) (he : Entry m a) (p : Addr)
    (hp : p ∈ accesses e e m a l) : readable m a p := by
  rcases List.mem_append.mp hp with helper|localReads
  · exact .inl (feedReadable (_root_.Lantern.RISCV64.lantern_get_total_active_balance.observedReads
      e m (feed e a l) (feedEntry h v he) p helper))
  split at localReads
  · simp only [extra,List.mem_append] at localReads
    rcases localReads with ix|count|part|value
    · exact .inr (spanWithin he.fits ix)
    · have room := fieldAccess he 8 (by simp)
      exact room.2.2 p (spanWithin room.1 count)
    · have room := fieldAccess he 0 (by simp)
      exact room.2.2 p (spanWithin room.1 part)
    · exact location_read he p (spanWithin (location_fit he) value)
  · cases localReads

private theorem checkWrites (he : Entry m a) (e : Contract.Env) (p : BitVec 64)
    (hp : p ∈ stores e m a) : Within a.out 8 p := by
  unfold stores at hp
  split at hp
  · exact spanWithin he.balance.2.2.2.2.2.2.2.1 hp
  · cases hp


structure Observed (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site)
    (tr : List Event) : Prop where
  pcs : tr.map Event.pc = control e m a l
  reads : dataBytes e false tr = accesses e e m a l
  writes : dataBytes e true tr = stores e m a
  calls : Contract.calls e tr = names l m a

set_option linter.constructorNameAsVariable false in
theorem checkedRun (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    {tr : List Event} (obs : Observed e m a l tr) (post : Post e m a f)
    (bound : stackUse e tr ≤ depth a) (len : tr.length ≤ stepBound m a) :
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
      change c ∈ spec.callees
      cases hk : l.k <;> simp [names,helperNames,BaseReward.names,hk,spec,GetBaseRewardPerIncrement.spec,
        GetTotalActiveBalance.spec] at hc ⊢ <;> grind
    stack := by
      change stackUse e tr ≤ (if a.fork = .phase0 then 64 else 48 + 48) + 128
      unfold depth early at bound
      by_cases old : a.fork = .phase0 <;> simp [old] at bound ⊢ <;> exact bound
    steps := len
    effects := rfl }
  with_reducible
    simp only [spec,project]
    rw [show (10 : Reg) = 10#5 from rfl]
    exact post.result

set_option linter.constructorNameAsVariable false in
theorem evalIn (incl : ∀ p, stack e p → stack viewer p) (h : Layout e a l) (v : Valid e m a) (ent : Entry m a) :
    ∃ z f tr, Walk e.canRead e.sail e.cpu z f tr ∧ Returned e ⟨z,f⟩ ∧
      ScalarBoard z ∧ Post e m a f ∧ tr.map Event.pc = control e m a l ∧
      dataBytes viewer false tr = accesses e viewer m a l ∧ dataBytes viewer true tr = stores viewer m a ∧
      calls e tr = names l m a ∧ stackUse e tr ≤ depth a ∧ tr.length ≤ stepBound m a := by
  obtain ⟨_,_,pre⟩ := beginCall h v
  obtain ⟨_,_,xs,inv⟩ := invoke incl h v ent pre
  obtain ⟨z,f,ys,path,walk,ret,board,post⟩ := afterCall h v ent inv.post inv.ready
  obtain ⟨rd,wr⟩ := visibleTrace incl v inv path
  have cl := callTrace h inv path
  refine ⟨z,f,trace e m a l xs ys,inv.lift walk,ret,board,post,?_,rd,wr,cl,stackTrace inv path,stepsTrace inv path⟩
  simp only [trace,List.map_append,inv.pcs,control,restEv,tailPCs]
  split
  next ok =>
    unfold rootPart
    split
    next old => simp only [List.map_append,List.map_cons,List.map_nil,path.path ok old]
    next => simp only [List.map_append,List.map_cons,List.map_nil]
  next => simp only [List.map_cons,List.map_nil]

set_option linter.constructorNameAsVariable false in
theorem evaluate (h : Layout e a l) (v : Valid e m a) (ent : Entry m a) :
    ∃ z f tr, Walk e.canRead e.sail e.cpu z f tr ∧ Returned e ⟨z,f⟩ ∧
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
  obtain ⟨rfl,rfl,rfl⟩ := unique walk other
  exact ⟨ok,ret⟩

end Lantern.Proofs.RISCV64.ValidatorReward
