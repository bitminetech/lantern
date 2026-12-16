import LanternProofs.RISCV64.NodeEntryServing.Retry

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
set_option maxHeartbeats 2200000

set_option maxRecDepth 120000
set_option linter.unusedSimpArgs false

open _root_.Lantern.Proofs.RISCV64.BaseReward (access0_of_mod2_local sail_update_even retire_store_8_expanded signExtend_auipc_shift
  read64Mem_congr read64Mem_store64Mem apart_of_not_both_within apart_zero_of_mod8 addr_add_nat pc_step
  cpuPut_reg_ne cpuPut_reg_eq lp64d_preserved_ne mask1_eq_of_even canReadSpan_of ramWindow_of_canRead8
  byteIn Saved)
open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall SailDWalk iAuipc iJalr)

variable {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}


def trace (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site) :=
  firstTrace e a l ++ (body e l m a 72 ++ (testTrace e a ++
    (if NodeServing.ref m (query a 72) = 0 then retryTrace e a l ++ (body e l m a 216 ++ epiEv e a l)
     else epiEv e a l)))

theorem complete (h : Layout e a l) (v : Valid e m a) (ent : Entry m a) :

    ∃ w f, Walk e.canRead e.sail e.cpu w f (trace e m a l) ∧ Returned e ⟨w,f⟩ ∧ ScalarBoard w ∧ Post e m a f := by
  obtain ⟨u,s,p⟩ := beginCall h v ent
  obtain ⟨w,t,c,slots,out,held,ok,call⟩ := invoke h v ent (.inl rfl) p.ready p.ra p.slots p.saved
  obtain ⟨x,y,py,cy,mem,st,dst⟩ := test h v ent slots c held
  have sy : Slots e a y := ⟨by rw [mem,slots.table],by rw [mem,slots.layout],by rw [mem,slots.entry],
    by rw [mem,slots.out],by rw [mem,slots.caller]⟩
  have oy : Stable e a y := by unfold Stable;rw [mem];exact out
  have select : ∃ u' z, Cursor e a l u' z 52 ∧ Post e m a z ∧
      ∀ {r f}, Walk e.canRead u' z r f (epiEv e a l) → Walk e.canRead e.sail e.cpu r f (trace e m a l) := by
    unfold trace
    by_cases miss : NodeServing.ref m (query a 72) = 0
    · rw [ite_eq_left miss] at cy
      rw [ite_eq_left miss]
      obtain ⟨b,g,cg,save,ra,sg,go⟩ := retry h v cy sy oy dst
      obtain ⟨u',z,cz,sz,oz,val,code,c2⟩ := invoke h v ent (.inr rfl) cg ra sg save
      refine ⟨u',z,cz,⟨sz.caller,fun q nw ns => (oz q ns nw).trans (v.memory q),code,?_⟩,
        fun w => p.lift call (py (go c2 w))⟩
      rw [ref,ite_eq_left miss];exact val
    · rw [ite_eq_right miss] at cy
      rw [ite_eq_right miss]
      have hit := (flag m (query a 72)).resolve_left miss
      refine ⟨x,y,cy,⟨sy.caller,fun q nw ns => (oy q ns nw).trans (v.memory q),by rw [st];exact ok,?_⟩,
        fun w => p.lift call (py w)⟩
      rw [ref,ite_eq_right miss,mem,← hit];exact held
  obtain ⟨b,g,cg,pg,run⟩ := select
  obtain ⟨z,f,walk,ret,board,post⟩ := leaveFrame h v cg pg
  exact ⟨z,f,run walk,ret,board,post⟩

end Lantern.Proofs.RISCV64.NodeEntryServing
