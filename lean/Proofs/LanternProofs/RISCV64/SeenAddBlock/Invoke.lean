import LanternProofs.RISCV64.SeenAddBlock.Enter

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


def body (e : Env) (a : Args) (l : Site) (u : SailMachine) (s : CPU) :=
  RootLookup.footprint (child e l u s) s.mem (callee e a)

theorem invoke (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (p : Ready e m a l u s) :
    ∃ f : Final, RootLookup.SailWalk e.canRead u s f.sail f.cpu (body e a l u s) ∧
      Returned (child e l u s) f ∧ SystemRegistersAgree u f.sail ∧
      HoldsU64 f.cpu.mem (output e a) (found m a) ∧
      (∀ q, ¬Within (output e a) 8 q → f.cpu.mem q = s.mem q) ∧
      ScalarBoard f.sail ∧ StateAgrees e.canRead f.sail f.cpu := by
  obtain ⟨r⟩ := RootLookup.replay _ _ _ (enter ent h v p) (p.data.entry ent)
  refine ⟨r.final,r.walk,r.returnAbi.1,r.returnAbi.2,?_,r.frame,r.board,r.agreement⟩
  rw [← p.data.same ent (output e a)]
  exact r.written.2


theorem bodyAgree (ent : Entry m a) (p : Ready e m a l u s) (r : Ready d n a l w t)
    (same : query e a = query d a ∧ output e a = output d a) (spEq : frame e a = frame d a)
    (pub : ∀ x, Readable a x → m x = n x) :
    body e a l u s = body d a l w t := by
  have reg : (child e l u s).cpu.reg 2 = (child d l w t).cpu.reg 2 :=
    p.stack.trans (spEq.trans r.stack.symm)
  have qr := r.data
  rw [← same.1,← same.2] at qr
  unfold body callee
  rw [← same.1,← same.2]
  exact RootLookup.sameLogAt (p.data.entry ent) rfl reg
    (fun x hx _ => p.data.agree qr ent pub x hx)

end Lantern.Proofs.RISCV64.SeenAddBlock
