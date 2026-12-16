import LanternProofs.RISCV64.SeenAddBlock.Execute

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

theorem readOriginal (h : Layout e a l) (v : Valid e m a) (ho : Outside e s)
    (p : Nat) (w : InputWord a p) :
    RAMWindow (addr p) 8 ∧ (addr p).toNat % 8 = 0 ∧
    canReadSpan e.canRead (addr p) 8 = true ∧ read64Mem s.mem (addr p) = addr (u64At m p) := by
  have fit := w.fit
  unfold Fits at fit
  have rd (j : Nat) (hj : j < 8) : Readable a (addr p + addr j) := by
    apply w.rd
    rw [← BitVec.ofNat_add]
    unfold Within
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  have can := canReadSpan_of (canRead:=e.canRead) (a:=addr p) (k:=8) (fun j hj => v.readPerm _ (rd j hj))
  refine ⟨?_,?_,can,?_⟩
  · exact ramWindow_of_canRead8 e.canRead h.ram w.fit (fun j hj => v.readPerm _ (rd j hj))
  · rw [show (addr p).toNat = p from Nat.mod_eq_of_lt (by omega)];exact w.aligned
  · refine Eq.trans ?_ (read64Mem_eq_ofNat_u64At m p w.fit)
    apply read64Mem_congr
    intro j hj
    exact (ho _ (fun hs => (v.stackApart _ hs).2.1 (rd j hj))).trans (v.memory _)

theorem cellRead (v : Valid e m a) (d : Nat) (hd : d+8 ≤ 48) (val : Addr)
    (eq : read64Mem s.mem (cell e a (32+d)) = val) :
    u64At s.mem (query e a + d) = val.toNat := by
  have := dims a
  have b : query e a + d = (cell e a (32+d)).toNat := by
    unfold query;rw [cellNat v 32 (by omega),cellNat v _ (by omega)];omega
  rw [b,← read64Mem_eq_u64At s.mem _ (cellFits v _ (by omega)),addrNat,eq]

structure Packed (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : CPU) : Prop where
  seen : read64Mem s.mem (cell e a 0) = addr a.seen
  root : read64Mem s.mem (cell e a 8) = addr a.root
  payload : read64Mem s.mem (cell e a 16) = addr (u64At m a.payload)
  slot : read64Mem s.mem (cell e a 24) = addr (u64At m a.slot)
  k0 : read64Mem s.mem (cell e a 32) = addr (u64At m (a.root+0))
  k8 : read64Mem s.mem (cell e a 40) = addr (u64At m (a.root+8))
  k16 : read64Mem s.mem (cell e a 48) = addr (u64At m (a.root+16))
  k24 : read64Mem s.mem (cell e a 56) = addr (u64At m (a.root+24))
  count : read64Mem s.mem (cell e a 64) = addr a.count
  stride : read64Mem s.mem (cell e a 72) = 48
  tablePtr : read64Mem s.mem (cell e a 88) = addr (table a)

theorem Packed.prepare (v : Valid e m a) (ent : Entry m a)
    (b : Packed e m a s) (ho : Outside e s) :
    Query m s.mem a (query e a) (output e a) := by

  have := dims a
  have lo : 0x80000000 + depth a ≤ (sp e).toNat := v.stackRAM.1
  have hi : (sp e).toNat ≤ 0x100000000 := v.stackRAM.2
  have qv : query e a = (sp e).toNat - own a + 32 := cellNat v 32 (by omega)
  have pv : output e a = (sp e).toNat - own a + 80 := cellNat v 80 (by omega)
  refine Query.make ent (stack e) (by unfold Fits;omega) (cellAligned v 32 (by omega) (by decide))
    (cellFits v 80 (by omega)) (cellAligned v 80 (by omega) (by decide)) (by omega)
    (cellIn v 80 (by omega)) (fun x hx => (v.stackApart x hx).2.1)
    (fun x hx => (ho x hx).trans (v.memory x)) ?_ ?_ ?_ ?_ ?_ ?_
  · exact (cellRead (s:=s) v 0 (by decide) _ b.k0).trans (Lantern.Reference.RootLookup.word ..)
  · exact (cellRead (s:=s) v 8 (by decide) _ b.k8).trans (Lantern.Reference.RootLookup.word ..)
  · exact (cellRead (s:=s) v 16 (by decide) _ b.k16).trans (Lantern.Reference.RootLookup.word ..)
  · exact (cellRead (s:=s) v 24 (by decide) _ b.k24).trans (Lantern.Reference.RootLookup.word ..)
  · exact (cellRead (s:=s) v 32 (by decide) _ b.count).trans (Nat.mod_eq_of_lt ent.countLt)
  · exact (cellRead (s:=s) v 40 (by decide) _ b.stride).trans rfl

end Lantern.Proofs.RISCV64.SeenAddBlock
