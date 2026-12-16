import LanternProofs.RISCV64.NodeEntryServing.Trace

noncomputable section
namespace Lantern.Proofs.RISCV64.NodeEntryServing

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

open Lantern.Reference.NodeEntryServing

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option maxRecDepth 120000
set_option linter.unusedSimpArgs false

open _root_.Lantern.Proofs.RISCV64.BaseReward (access0_of_mod2_local sail_update_even retire_store_8_expanded signExtend_auipc_shift
  read64Mem_congr read64Mem_store64Mem apart_of_not_both_within apart_zero_of_mod8 addr_add_nat pc_step
  cpuPut_reg_ne cpuPut_reg_eq lp64d_preserved_ne mask1_eq_of_even canReadSpan_of ramWindow_of_canRead8
  byteIn Saved)
open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall SailDWalk iAuipc iJalr)

variable {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}

open _root_.Lantern.Proofs.RISCV64.BaseReward (visible span8 readsAt activeReadsEq mem_stackUse_le_of_foldl agreed)

open Lantern.Reference (Memory)

theorem evaluate (h : Layout e a l) (v : Valid e m a) (ent : Entry m a) :
    ∃ z f xs, Walk e.canRead e.sail e.cpu z f xs ∧ Returned e ⟨z,f⟩ ∧
      xs = trace e m a l ∧ spec.Guarantees .riscv64 stepBound (stack e) m a (project e f xs) := by
  obtain ⟨z,f,walkAll,ret,_,post⟩ := complete h v ent
  refine ⟨z,f,trace e m a l,walkAll,ret,rfl,?_⟩
  have rd := access (l:=l) v ent false
  have wr := access (l:=l) v ent true
  have cls := callTrace h ent
  have stk := stackTrace l v ent
  have len := stepsTrace e l ent
  generalize trace e m a l = xs at rd wr cls stk len ⊢
  refine ⟨post.result,?_,?_,fun q nw _ ns => post.outside q nw ns,

    fun _ _ h => h.elim,fun _ => rfl,?_,stk,len,rfl⟩
  · exact fun q hq => Or.inl (wr q hq)
  · intro q hq
    rcases rd q hq with r|w
    · exact .inl r
    · exact .inr (.inl w)
  · intro c hc
    change c ∈ calls e xs at hc
    rw [cls] at hc
    change c ∈ ["lantern_node_serving"]
    split at hc <;> simp_all only [List.mem_append,List.mem_singleton,List.not_mem_nil,or_false,or_self]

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

end Lantern.Proofs.RISCV64.NodeEntryServing
