import LanternProofs.RISCV64.SeenAddBlock.Pre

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



structure Resume (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site) (u : SailMachine) (s : CPU) : Prop where
  board : ScalarBoard u
  view : StateAgrees e.canRead u s
  pc : s.pc = e.base + 88#64
  stack : s.reg 2#5 = frame e a
  saved : Saved e s
  outside : Outside e s
  code : Loaded e l s
  caller : read64Mem s.mem (cell e a 96) = e.cpu.reg 1#5
  result : read64Mem s.mem (cell e a 80) = addr (found m a)
  seen : read64Mem s.mem (cell e a 0) = addr a.seen
  root : read64Mem s.mem (cell e a 8) = addr a.root
  payload : read64Mem s.mem (cell e a 16) = addr (u64At m a.payload)
  slot : read64Mem s.mem (cell e a 24) = addr (u64At m a.slot)
  tablePtr : read64Mem s.mem (cell e a 88) = addr (table a)

theorem resume (h : Layout e a l) (v : Valid e m a) (ent : Entry m a) (p : Pre e m a l u s) :
    ∃ w t, Resume e m a l w t ∧
      ∀ z f ys, Walk e.canRead w t z f ys →
        Walk e.canRead e.sail e.cpu z f (firstTrace e a l ++ body e a l u s ++ ys) := by
  obtain ⟨r,walk,ret,_,wr,keep,board,view⟩ := invoke h v ent p.ready
  have outside : Outside e r.cpu := by
    intro q ns
    exact (keep q (fun within => ns (cellIn v 80 (by unfold own;decide) q within))).trans (p.ready.outside q ns)
  have same (j : Nat) (hj : j+8 ≤ 112) (sep : 80+8 ≤ j ∨ j+8 ≤ 80) :
      read64Mem r.cpu.mem (cell e a j) = read64Mem s.mem (cell e a j) := by
    apply read64Mem_congr
    intro i hi
    apply keep
    have wh := byteIn (cellWin v j hj) hi
    unfold output; unfold Within at wh ⊢
    rw [cellNat v j hj] at wh
    rw [cellNat v 80 (by unfold own;decide)]
    omega
  refine ⟨r.sail,r.cpu,⟨board,view,ret.1.trans p.ready.ra,(ret.2 2 (by decide)).trans p.ready.stack,
    fun k hk nk => (ret.2 k hk).trans (p.saved k hk nk),outside,textOf h v outside,
    (same 96 (by decide) (by decide)).trans p.caller,?_,
    (same 0 (by decide) (by decide)).trans p.packed.seen,
    (same 8 (by decide) (by decide)).trans p.packed.root,
    (same 16 (by decide) (by decide)).trans p.packed.payload,
    (same 24 (by decide) (by decide)).trans p.packed.slot,
    (same 88 (by decide) (by decide)).trans p.packed.tablePtr⟩,?_⟩
  · have val := read64Mem_eq_ofNat_u64At r.cpu.mem _ (cellFits v 80 (by unfold own;decide))
    rw [addrNat] at val
    exact val.trans (congrArg addr wr.2)
  · intro z f ys tail
    rw [List.append_assoc];exact p.lift walk tail

end Lantern.Proofs.RISCV64.SeenAddBlock
