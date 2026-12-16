import LanternProofs.RISCV64.DbFindRoot.Bounds

noncomputable section
namespace Lantern.Proofs.RISCV64.DbFindRoot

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

open Lantern.Reference.DbFindRoot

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

def Ordinary (a : Args) (x : DataAccess) :=
  x = ⟨false,addr a.out,8⟩ ∨ x = ⟨true,addr a.out,8⟩ ∨
    (∃ d, d+8 ≤ a.extent ∧ x = ⟨false,addr (a.table+d),8⟩) ∨
    ∃ d, d+8 ≤ 32 ∧ x = ⟨false,addr (a.query+d),8⟩

theorem permitted (v : Valid e m a) (ent : Entry m a) (x : DataAccess)
    (hx : x ∈ (trace e m a l).flatMap Event.accesses) :
    Ordinary a x ∨ ∀ j < x.bytes, stack e (x.address + addr j) := by
  have safe := DbFind.safety (model e a l) m a ent.toEntry
  have load : Ordinary a ⟨false,addr (a.table+8),8⟩ :=
    .inr (.inr (.inl ⟨8,by have := ent.headerFit;omega,rfl⟩))
  have out : Ordinary a ⟨false,addr a.out,8⟩ := .inl rfl
  have dst : Ordinary a ⟨true,addr a.out,8⟩ := .inr (.inl rfl)

  have slot (k : Nat) (hk : k + 8 ≤ 32) : ∀ j < 8, stack e (cell e a k + addr j) :=
    fun _ hj => cellIn v k hk _ (byteIn (cellWin v k hk) hj)
  simp only [trace,List.flatMap_append,List.mem_append] at hx
  rcases hx with (before|inside)|after
  · simp only [firstTrace,restEv,testTrace,calcTrace,reload,storeEv,epiEv,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at before
    rcases before with rfl|rfl|rfl <;> right <;>
      first | exact slot 0 (by decide) | exact slot 8 (by decide) | exact slot 16 (by decide)
  · exact .inl (.inr (safe.accesses _ inside))
  · revert after
    by_cases ok : found m a = missing <;>
      simp only [firstTrace,restEv,testTrace,calcTrace,reload,storeEv,epiEv,ok,ite_true,ite_false,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false,or_imp] <;>
      repeat' first | apply And.intro | (rintro rfl; first | exact Or.inl load | exact Or.inl out | exact Or.inl dst | exact Or.inr (slot 0 (by decide)) | exact Or.inr (slot 8 (by decide)) | exact Or.inr (slot 16 (by decide)))

theorem access (v : Valid e m a) (ent : Entry m a)
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w (trace e m a l)) :
    if w then Writable a q else Readable a q := by
  have outside := (List.mem_filter.mp h).2
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  have lt := List.mem_range.mp hj
  rcases permitted v ent x hx with (rfl | rfl | ⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩) | st
  · exact Or.inr (addr_within_sub ent.outFits (by decide : 0 + 8 ≤ 8) lt)
  · exact addr_within_sub ent.outFits (by decide : 0 + 8 ≤ 8) lt
  · exact Or.inl (Or.inl (addr_within_sub ent.tableFit hd lt))
  · exact Or.inl (Or.inr (addr_within_sub ent.queryFit hd lt))
  · have eq := st j lt
    unfold addr at eq
    simp [eq] at outside

end Lantern.Proofs.RISCV64.DbFindRoot
