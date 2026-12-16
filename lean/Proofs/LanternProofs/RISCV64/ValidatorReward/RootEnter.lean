import LanternProofs.RISCV64.ValidatorReward.Root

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
structure AtRoot (e : Env) (a : Args) (l : Site) (u : SailMachine) (s : CPU) : Prop where
  board : ScalarBoard u
  view : StateAgrees e.canRead u s
  pc : s.pc = l.root
  stack : s.reg 2#5 = frame e a
  saved : Saved e s
  ra : s.reg 1#5 = e.base + 36#64
  n : s.reg 10#5 = cell e a 24
  dest : s.reg 11#5 = cell e a 32
  outside : Outside e s

theorem rootFix : lantern_integer_squareroot.fixEnv (rootEnv e l u s) :=
  ⟨rfl,rfl,Iff.rfl,Iff.rfl,Iff.rfl,Iff.rfl,rfl⟩

theorem rootAdmissible (h : Layout e a l) (v : Valid e m a) (pre : AtRoot e a l u s) :
    Admissible (IntegerSquareroot.argList (rootArgs e a)) 0
      (IntegerSquareroot.spec.readable s.mem (rootArgs e a))
      (IntegerSquareroot.spec.writable s.mem (rootArgs e a)) (rootEnv e l u s) s.mem := by
  have dim := dims a
  have no (p : Addr) (hp : stack (rootEnv e l u s) p) : False := by
    change (s.reg 2).toNat - 0 ≤ p.toNat ∧ p.toNat < (s.reg 2).toNat at hp
    omega
  refine {
    board := rootBoard h pre.board
    view := ⟨pre.view.regs,pre.view.ram⟩
    placed := ⟨h.rootAlign,h.rootWin.noWrap⟩
    imageRead := ?_
    memory := fun _ => rfl
    pc := by simp [rootEnv,pre.pc]
    argCount := by simp [IntegerSquareroot.argList]
    argRegs := ?_
    argFit := ?_
    spAligned := ?_
    stackBound := rfl
    stackRAM := ?_
    raEven := ?_
    stackApart := fun p hp => (no p hp).elim
    dataApart := ?_
    stackPerm := fun p hp => (no p hp).elim
    readPerm := fun p hp => (v.stackPerm p (cellIn v 24 (by omega) p hp)).1
    writePerm := fun p hp => v.stackPerm p (cellIn v 32 (by omega) p hp) }
  · refine ⟨s.mem (l.root + BitVec.ofNat 64 50),s.mem (l.root + BitVec.ofNat 64 51),?_⟩
    intro i hi
    have perm := h.rootPerm _ (byteIn h.rootWin hi)
    rw [pre.view.ram _ perm.1]
    by_cases lt : i < 50
    · rw [pre.outside _ perm.2.1,h.rootCode i lt]
      simp [lantern_integer_squareroot.paddedByte,show i ≠ 50 by omega,show i ≠ 51 by omega]
    · rcases (show i = 50 ∨ i = 51 by omega) with rfl|rfl <;> rfl
  · intro i hi
    change i < 2 at hi
    match i with
    | 0 => exact pre.n.trans (addrNat _).symm
    | 1 => exact pre.dest.trans (addrNat _).symm
    | k+2 => omega
  · intro z hz
    change z ∈ [(cell e a 24).toNat,(cell e a 32).toNat] at hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl <;> exact BitVec.isLt _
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
  · intro p hp im
    change Within l.root.toNat 50 p at im
    have within : Within l.root.toNat 52 p := by unfold Within at *; omega
    exact (h.rootPerm p within).2.1 (cellIn v 32 (by omega) p hp)

end Lantern.Proofs.RISCV64.ValidatorReward
