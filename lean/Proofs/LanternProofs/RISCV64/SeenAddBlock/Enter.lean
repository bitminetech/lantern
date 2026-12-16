import LanternProofs.RISCV64.SeenAddBlock.Frame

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


def query (e : Env) (a : Args) := (cell e a 32).toNat
def output (e : Env) (a : Args) := (cell e a 80).toNat
def callee (e : Env) (a : Args) := lookupArgs a (query e a) (output e a)

structure Ready (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site) (u : SailMachine) (s : CPU) : Prop where
  board : ScalarBoard u
  view : StateAgrees e.canRead u s
  pc : s.pc = l.target
  stack : s.reg 2#5 = frame e a
  ra : s.reg 1#5 = e.base + 88#64
  state : s.reg 10#5 = addr (table a)
  index : s.reg 11#5 = cell e a 32
  scratch : s.reg 12#5 = cell e a 80
  outside : Outside e s
  data : Query m s.mem a (query e a) (output e a)

theorem enter (ent : Entry m a) (h : Layout e a l) (v : Valid e m a)
    (pre : Ready e m a l u s) : RootLookup.admitted (child e l u s) s.mem (callee e a) := by
  have dim := dims a
  have noStack (p : Addr) (hs : stack (child e l u s) p) : False := by
    change (s.reg 2).toNat - 0 ≤ p.toNat ∧ p.toNat < (s.reg 2).toNat at hs
    omega
  have lo : 0x80000000 + depth a ≤ (sp e).toNat := v.stackRAM.1
  have hi : (sp e).toNat ≤ 0x100000000 := v.stackRAM.2
  have inp (x) (hx : Within (query e a) 48 x) : stack e x := by
    unfold query Within at hx
    rw [cellNat v 32 (by change 40 ≤ 112;decide)] at hx
    unfold stack
    rw [v.stackBound]
    change (sp e).toNat - depth a ≤ x.toNat ∧ x.toNat < (sp e).toNat
    omega
  have out (x) (hx : Within (output e a) 8 x) := cellIn v 80 (by change 88 ≤ 112;decide) x hx
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,h.ram,rfl⟩, {
      board := pre.board
      view := pre.view
      placed := ⟨h.win,h.aligned,?_,fun p hp => (h.perm p hp).1⟩
      imageRead := fun p hp => (h.perm p hp).1
      memory := fun _ => rfl
      pc := by simp [child,pre.pc]
      argCount := by change 3 ≤ 8;decide
      argRegs := ?_
      argFit := pre.data.argFit
      spAligned := ?_
      stackBound := rfl
      stackRAM := ?_
      raEven := ?_
      stackApart := fun p hp => (noStack p hp).elim
      dataApart := fun p hp im => (h.perm p im).2.2.2 (v.stackPerm p (out p hp)).2
      stackPerm := fun p hp => (noStack p hp).elim
      readPerm := fun p hp => hp.elim (fun t => v.readPerm p (ent.readTable t)) (fun t => (v.stackPerm p (inp p t)).1)
      writePerm := fun p hp => v.stackPerm p (out p hp) },?_,?_,?_⟩
  · intro i hi
    exact (pre.outside _ (h.perm _ (byteIn h.win hi)).2.1).trans (h.bytes i hi)
  · intro i hi
    change i < 3 at hi
    match i with
    | 0 => exact pre.state.trans (addrNat _).symm
    | 1 => exact pre.index.trans (addrNat _).symm
    | 2 => exact pre.scratch.trans (addrNat _).symm
    | r+3 => omega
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
  · change (s.reg 1#5).toNat % 2 = 0
    rw [pre.ra]
    have al := (placed h v).2.1
    bv_omega

  · change RAMWindow (addr (addr (table a)).toNat) (a.count*48)
    rw [addrNat]
    have win := h.seen
    have fit := ent.seenFit
    have := ent.endBound
    have := ent.fixed
    have := ent.room
    unfold RAMWindow at *
    unfold Fits at fit
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at win
    unfold table
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    constructor <;> omega
  · change RAMWindow (addr (cell e a 32).toNat) 48
    rw [addrNat]
    unfold RAMWindow
    rw [cellNat v 32 (by change 40 ≤ 112;decide)]
    constructor <;> omega
  · change RAMWindow (addr (cell e a 80).toNat) 8
    rw [addrNat]
    exact cellWin v 80 (by change 88 ≤ 112;decide)

end Lantern.Proofs.RISCV64.SeenAddBlock
