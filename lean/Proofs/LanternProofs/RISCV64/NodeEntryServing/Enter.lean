import LanternProofs.RISCV64.NodeEntryServing.Frame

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

variable {off : Nat}
structure Ready (e : Env) (a : Args) (l : Site) (off : Nat) (u : SailMachine) (s : CPU) : Prop where
  board : ScalarBoard u
  view : StateAgrees e.canRead u s
  pc : s.pc = l.target
  stack : s.reg 2#5 = frame e a
  even : (s.reg 1#5).toNat % 2 = 0
  table : s.reg 10#5 = addr a.table
  layout : s.reg 11#5 = addr a.layout
  key : s.reg 12#5 = addr (a.block+off)
  dst : s.reg 13#5 = addr a.out
  outside : ∀ p, ¬Contract.stack e p → ¬Within a.out 8 p → s.mem p = e.cpu.mem p

theorem inputEq (v : Valid e m a) (ent : Entry m a) (pre : Ready e a l off u s) :
    ∀ p, Readable a p → m p = s.mem p :=
  fun p hp =>
    ((pre.outside p (fun st => (v.stackApart p st).2.1 hp) (ent.apart hp)).trans (v.memory p)).symm

theorem enter (h : Layout e a l) (v : Valid e m a)
    (ent : Entry m a) (key : off = 72 ∨ off = 216) (pre : Ready e a l off u s) : NodeServing.admitted (child e l u s) s.mem (query a off) := by
  have dim := dims a
  have noStack (p : Addr) (hs : stack (child e l u s) p) : False := by
    change (s.reg 2).toNat - 0 ≤ p.toNat ∧ p.toNat < (s.reg 2).toNat at hs
    omega
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,h.ram,rfl⟩, {
      board := pre.board
      view := pre.view
      placed := ⟨h.win,h.aligned,?_,fun p hp => (h.perm p hp).1⟩
      imageRead := fun p hp => (h.perm p hp).1
      memory := fun _ => rfl
      pc := by simp [child,pre.pc]
      argCount := v.argCount
      argRegs := ?_
      argFit := childFit ent key v.argFit
      spAligned := ?_
      stackBound := rfl
      stackRAM := ?_
      raEven := pre.even
      stackApart := fun p hp => (noStack p hp).elim
      dataApart := fun p hp im => (h.perm p im).2.2.2 (v.writePerm p hp).2
      stackPerm := fun p hp => (noStack p hp).elim
      readPerm := fun p hp => v.readPerm p (readable key hp)
      writePerm := v.writePerm },h.table,h.layout,?_,h.out⟩
  · intro i hi
    have perm := h.perm _ (byteIn h.win hi)
    exact (pre.outside _ perm.2.1 (fun ww => perm.2.2.2 (v.writePerm _ ww).2)).trans (h.bytes i hi)
  · intro i hi
    change i < 4 at hi
    match i with
    | 0 => exact pre.table
    | 1 => exact pre.layout
    | 2 => exact pre.key
    | 3 => exact pre.dst
    | r+4 => omega
  · change (s.reg 2#5).toNat % 16 = 0
    rw [pre.stack,frameNat v]
    have := v.stackRAM.1
    have al : (sp e).toNat % 16 = 0 := v.spAligned
    change 0x80000000 + depth a ≤ (sp e).toNat at this
    omega
  · change 0x80000000 + 0 ≤ (s.reg 2#5).toNat ∧ (s.reg 2#5).toNat ≤ 0x100000000
    rw [pre.stack,frameNat v]
    have lo : 0x80000000 + depth a ≤ (sp e).toNat := v.stackRAM.1
    have hi : (sp e).toNat ≤ 0x100000000 := v.stackRAM.2
    omega
  · have win := h.block
    have := ent.blockFit
    unfold Fits at this
    change RAMWindow (addr (a.block+off)) 8
    unfold RAMWindow at *
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.block < 2^64)] at win
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.block+off < 2^64)]
    omega

end Lantern.Proofs.RISCV64.NodeEntryServing
