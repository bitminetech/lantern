import LanternProofs.RISCV64.ValidatorReward.Enter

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
variable {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}


theorem incBelow (v : Valid e m a) (h : Layout e a l) (late : l.k = false) (pre : Pre e a l u s)
    (p : Addr) (hp : stack (incEnv e l u s) p) : stack e p ∧ p.toNat < (frame e a).toNat := by
  change (s.reg 2#5).toNat - 176 ≤ p.toNat ∧ p.toNat < (s.reg 2#5).toNat at hp
  rw [pre.stack] at hp
  refine ⟨?_,hp.2⟩
  rw [frameNat v] at hp
  unfold stack;rw [v.stackBound]
  change (sp e).toNat - depth a ≤ p.toNat ∧ p.toNat < (sp e).toNat
  unfold own at hp;unfold depth
  rw [← h.fork,late] at hp ⊢
  simp only [Bool.false_eq_true,↓reduceIte] at hp ⊢
  exact ⟨by omega,by omega⟩
theorem incAbove (h : Layout e a l) (late : l.k = false) (v : Valid e m a) (pre : Pre e a l u s)
    (j : Nat) (hj : j + 8 ≤ own a) (p : Addr) (hp : Within (cell e a j).toNat 8 p) :
    ¬stack (incEnv e l u s) p := by
  intro bad
  have lt := (incBelow v h late pre p bad).2
  rw [frameNat v] at lt
  rw [cellNat v j hj] at hp
  unfold Within at hp
  omega


theorem incValid (h : Layout e a l) (late : l.k = false) (v : Valid e m a) (ent : Entry m a)
    (pre : Pre e a l u s) : BaseReward.Valid (incEnv e l u s) s.mem (args e a) := by
  have dim := dims a
  have own48 : own a = 48 := by unfold own;rw [← h.fork,late];rfl
  have deep : depth a = 224 := by unfold depth;rw [← h.fork,late];rfl
  have inp := inputEq v ent pre
  have sub := incBelow v h late pre
  have noImg (p : Addr) (st : stack e p) : ¬image (incEnv e l u s) p :=
    fun im => (h.incPerm late p (show Within l.inc.toNat 62 p from ⟨im.1,by have := im.2;change p.toNat < l.inc.toNat + 60 at this;omega⟩)).2.1 st
  · refine {
      board := pre.board
      view := pre.view
      placed := ⟨h.incWin late,h.incAlign late,?_⟩
      imageRead := fun p hp => (h.incPerm late p hp).1
      memory := fun _ => rfl
      pc := by simp [incEnv,pre.pc,target,late]
      argCount := by change 3 ≤ 8;decide
      argRegs := ?_
      argFit := ?_
      spAligned := ?_
      stackBound := rfl
      stackRAM := ?_
      raEven := ?_
      stackApart := fun p hp => ⟨noImg p (sub _ hp).1,
        fun rd => (v.stackApart p (sub p hp).1).2.1 (.inl ((inp.readable_iff _ _).mp rd)),
        fun wh => incAbove h late v pre 24 (by omega) p wh hp⟩
      dataApart := fun p hp => noImg p (cellIn v 24 (by omega) p hp)
      stackPerm := fun p hp => v.stackPerm p (sub p hp).1
      readPerm := fun p hp => v.readPerm p (.inl ((inp.readable_iff _ _).mp hp))
      writePerm := fun p hp => v.stackPerm p (cellIn v 24 (by omega) p hp) }
    · intro i hi
      have lt : i < 62 := by omega
      exact (pre.outside _ (h.incPerm late _ (byteIn (h.incWin late) lt)).2.1).trans (h.incCode late i hi)
    · intro i hi
      change i < 3 at hi
      match i with
      | 0 => exact pre.state
      | 1 => exact pre.scratch
      | 2 => exact pre.dest
      | r+3 => omega
    · intro z hz
      change z ∈ [a.state,a.scratch,tmp e a] at hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl
      · exact v.argFit _ (by simp [argsList])
      · exact v.argFit _ (by simp [argsList])
      · exact BitVec.isLt _
    · change (s.reg 2#5).toNat % 16 = 0
      rw [pre.stack,frameNat v]
      have := v.stackRAM.1
      have al : (sp e).toNat % 16 = 0 := v.spAligned
      change 0x80000000 + depth a ≤ (sp e).toNat at this
      omega
    · change 0x80000000 + 176 ≤ (s.reg 2#5).toNat ∧ (s.reg 2#5).toNat ≤ 0x100000000
      rw [pre.stack,frameNat v]
      have lo : 0x80000000 + depth a ≤ (sp e).toNat := v.stackRAM.1
      have hi : (sp e).toNat ≤ 0x100000000 := v.stackRAM.2
      omega
    · change (s.reg 1#5).toNat % 2 = 0
      rw [pre.ra]
      have al := (placed h v).2.1
      bv_omega

end Lantern.Proofs.RISCV64.ValidatorReward
