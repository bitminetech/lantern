import LanternProofs.RISCV64.ProposerReward.Pre

noncomputable section
namespace Lantern.Proofs.RISCV64.ProposerReward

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

open Lantern.Reference.GetProposerReward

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

variable {viewer : Env}
theorem inputEq (v : Valid e m a) (ent : Entry m a) (pre : Pre e a l u s) :
    Same m s.mem a :=
  same ent fun p hp =>
    ((pre.outside p (fun st => (v.stackApart p st).2.1 hp)).trans (v.memory p)).symm

theorem slotAbove (v : Valid e m a) (pre : Pre e a l u s)
    (j : Nat) (hj : j + 8 ≤ own a) (p : Addr) (hp : Within (cell e a j).toNat 8 p) :
    ¬stack (child e l u s) p := by
  intro bad
  have lt := (substack v pre.stack l u p bad).2
  rw [frameNat v] at lt
  rw [cellNat v j hj] at hp
  unfold Within at hp
  omega

theorem enter (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (pre : Pre e a l u s) : ValidatorReward.Valid (child e l u s) s.mem (args e a) := by
  have dim := dims a
  have early : GetBaseReward.early (args e a) = true := decide_eq_true ent.fork
  have dep : ValidatorReward.depth (args e a) = 192 := by rw [ValidatorReward.depth,early];rfl
  unfold ValidatorReward.Valid
  rw [dep]
  have inp := inputEq v ent pre
  have sub := substack v pre.stack l u
  have noImg (p : Addr) (st : stack e p) : ¬image (child e l u s) p :=
    fun im => (h.perm p (by change Within l.target.toNat l.base.width p at im;unfold Within at *;omega)).2.1 st
  refine {
      board := pre.board
      view := pre.view
      placed := ⟨h.win,h.aligned,?_⟩
      imageRead := fun p hp => (h.perm p hp).1
      memory := fun _ => rfl
      pc := by simp [child,pre.pc]
      argCount := by simp [GetBaseReward.argsList]
      argRegs := ?_
      argFit := ?_
      spAligned := ?_
      stackBound := rfl
      stackRAM := ?_
      raEven := ?_
      stackApart := fun p hp => ⟨noImg p (sub _ hp).1,
        fun rd => (v.stackApart p (sub p hp).1).2.1 ((inp.readableEq _).mpr rd),
        fun wh => slotAbove v pre 8 (by omega) p wh hp⟩
      dataApart := fun p hp => noImg p (cellIn v 8 (by omega) p hp)
      stackPerm := fun p hp => v.stackPerm p (sub p hp).1
      readPerm := fun p hp => v.readPerm p ((inp.readableEq _).mpr hp)
      writePerm := fun p hp => v.stackPerm p (cellIn v 8 (by omega) p hp) }
  · intro i hi
    have lt : i < l.base.width + 2 := Nat.lt_of_lt_of_le hi (Nat.le_add_right _ 2)
    exact (pre.outside _ (h.perm _ (byteIn h.win lt)).2.1).trans (h.bytes i hi)
  · intro i hi
    change i < 4 at hi
    match i with
    | 0 => exact pre.state
    | 1 => exact pre.index
    | 2 => exact pre.scratch
    | 3 => exact pre.dest
    | r+4 => omega
  · intro z hz
    change z ∈ [a.state,a.index,a.scratch,tmp e a] at hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact v.argFit _ (by simp [argsList,GetBaseReward.argsList])
    · exact v.argFit _ (by simp [argsList,GetBaseReward.argsList])
    · exact v.argFit _ (by simp [argsList,GetBaseReward.argsList])
    · exact BitVec.isLt _
  · change (s.reg 2#5).toNat % 16 = 0
    rw [pre.stack,frameNat v]
    have := v.stackRAM.1
    have al : (sp e).toNat % 16 = 0 := v.spAligned
    change 0x80000000 + depth a ≤ (sp e).toNat at this
    omega
  · change 0x80000000 + 192 ≤ (s.reg 2#5).toNat ∧ (s.reg 2#5).toNat ≤ 0x100000000
    rw [pre.stack,frameNat v]
    have lo : 0x80000000 + depth a ≤ (sp e).toNat := v.stackRAM.1
    have hi : (sp e).toNat ≤ 0x100000000 := v.stackRAM.2
    omega
  · change (s.reg 1#5).toNat % 2 = 0
    rw [pre.ra]
    have al := (placed h v).2.1
    bv_omega

end Lantern.Proofs.RISCV64.ProposerReward
