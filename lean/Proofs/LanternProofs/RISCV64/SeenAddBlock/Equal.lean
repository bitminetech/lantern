import LanternProofs.RISCV64.SeenAddBlock.Trace

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenAddBlock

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

open Lantern.Reference.SeenAddBlock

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



theorem evaluate (h : Layout e a l) (v : Valid e m a) (ent : Entry m a) :
    ∃ u s z f xs, Ready e m a l u s ∧
      Walk e.canRead e.sail e.cpu z f xs ∧ Returned e ⟨z,f⟩ ∧
      xs = trace e m a l u s ∧ spec.Guarantees .riscv64 stepBound (stack e) m a (project e f xs) := by
  obtain ⟨u,s,p⟩ := beginCall h v ent
  obtain ⟨w,t,r,lift⟩ := resume h v ent p
  obtain ⟨z,f,walk,ret,res⟩ := afterCall h v ent r
  have walkAll := lift _ _ _ walk
  refine ⟨u,s,z,f,trace e m a l u s,p.ready,walkAll,ret,rfl,?_⟩
  have rd := access v ent p.ready false
  have wr := access v ent p.ready true
  have cls := callTrace h ent p.ready
  have stk := stackTrace v ent p.ready
  have len := stepsTrace ent p.ready
  generalize trace e m a l u s = xs at rd wr cls stk len ⊢
  refine ⟨res.valid,?_,?_,fun q nw _ ns => res.outside q ns nw,?_,fun _ => rfl,?_,stk,len,rfl⟩
  · exact fun q hq => Or.inl (wr q hq)
  · exact fun q hq => Or.inl (rd q hq)
  · intro fail q state
    have ns : ¬stack e q := fun hs => (v.stackApart _ hs).2.1 (.inl state)
    apply res.outside q ns
    intro ww
    have ok := res.valid
    change result m a (f.reg 10#5).toNat (f.mem) at ok
    simp only [result,ref,ite_eq_left ww.1] at ok
    exact fail ok.1
  · intro c hc
    change c ∈ calls e xs at hc
    rw [cls] at hc;exact hc

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a ent adm
  obtain ⟨v,l,h⟩ : Valid e m a ∧ ∃ l, Layout e a l := adm
  obtain ⟨_,_,z,f,xs,_,walk,ret,_,ok⟩ := evaluate h v ent
  refine ⟨⟨⟨z,f⟩,project e f xs,xs,h.run.symm ▸ walk,rfl⟩,?_⟩
  intro g run ex
  obtain ⟨ys,other,rfl⟩ := ex
  rw [h.run] at other
  obtain ⟨rfl,rfl,rfl⟩ := unique walk other
  exact ⟨ok,ret⟩

end Lantern.Proofs.RISCV64.SeenAddBlock
