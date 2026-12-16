import LanternProofs.RISCV64.ValidatorReward.Pre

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

theorem inputEq (v : Valid e m a) (ent : Entry m a) (pre : Pre e a l u s) :
    Lantern.Reference.BalanceCall.Inputs m s.mem a.toArgs :=
  Lantern.Reference.BalanceCall.inputs ent.balance fun p hp =>
    ((pre.outside p (fun st => (v.stackApart p st).2.1 (.inl hp))).trans (v.memory p)).symm

theorem relocated (h : Layout e a l) (v : Valid e m a) (ent : Entry m a) :
    Lantern.Reference.GetTotalActiveBalance.entry m (args e a) :=
  (Lantern.Reference.BalanceCall.inputs (m₂ := m) ent.balance (fun _ _ => rfl)).enter ent.balance (slot h v ent)

theorem link (h : Layout e a l) (v : Valid e m a) (pre : Pre e a l u s) :
    _root_.Lantern.RISCV64.lantern_get_total_active_balance.LinkedAt (child e l u s) (args e a).preset l.epoch l.slot := by
  change _root_.Lantern.RISCV64.lantern_get_total_active_balance.LinkedAt _ a.preset _ _
  rw [← h.preset]
  have sub := substack v pre.stack l u
  refine ⟨l.hi1,l.hi3,l.lo1,l.lo3,h.name1,h.name3,h.epoch,h.slot,rfl,
    h.win1,h.al1,?_,?_,?_,h.win3,h.al3,?_,?_,?_⟩
  · exact fun _ hi => (h.perm1 _ (byteIn h.win1 hi)).1
  · intro p hp
    obtain ⟨rd,st,im,wr,_⟩ := h.perm1 p hp
    exact ⟨rd,fun x => st (sub p x).1,im,wr⟩
  · intro i hi
    have lt : i < 24 := Nat.lt_of_lt_of_le hi (by decide)
    exact (pre.outside _ (h.perm1 _ (byteIn h.win1 lt)).2.1).trans (h.code1 i hi)
  · exact fun _ hi => (h.perm3 _ (byteIn h.win3 hi)).1
  · intro p hp
    obtain ⟨rd,st,im,sep,wr,_⟩ := h.perm3 p hp
    exact ⟨rd,fun x => st (sub p x).1,im,sep,wr⟩
  · intro i hi
    have lt : i < 12 := Nat.lt_of_lt_of_le hi (by cases l.preset <;> decide)
    exact (pre.outside _ (h.perm3 _ (byteIn h.win3 lt)).2.1).trans (h.code3 i hi)

theorem slotAbove (v : Valid e m a) (pre : Pre e a l u s)
    (j : Nat) (hj : j + 8 ≤ own a) (p : Addr) (hp : Within (cell e a j).toNat 8 p) :
    ¬stack (child e l u s) p := by
  intro bad
  have lt := (substack v pre.stack l u p bad).2
  rw [frameNat v] at lt
  rw [cellNat v j hj] at hp
  unfold Within at hp
  omega

theorem enter (earlyFork : l.k = true) (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (pre : Pre e a l u s) : _root_.Lantern.RISCV64.lantern_get_total_active_balance.machine.admissible (child e l u s) s.mem (args e a) := by
  have dim := dims a
  have preset : _root_.Lantern.RISCV64.lantern_get_total_active_balance.HasCalleePreset (child e l u s) (args e a).preset := by
    refine ⟨?_,rfl,rfl,rfl,rfl,h.ram,rfl,l.epoch,l.slot,link h v pre⟩
    change _root_.Lantern.RISCV64.lantern_get_total_active_balance.fetchTextBytes l.preset = _root_.Lantern.RISCV64.lantern_get_total_active_balance.fetchTextBytes a.preset
    rw [h.preset]
  have inp := inputEq v ent pre
  have sub := substack v pre.stack l u
  have noImg (p : Addr) (st : stack e p) : ¬image (child e l u s) p :=
    fun im => (h.perm p im).2.1 st
  refine ⟨⟨⟨(args e a).preset,preset⟩,?_⟩,preset,?_⟩
  · refine {
      board := pre.board
      view := pre.view
      placed := ⟨h.win,h.aligned,?_⟩
      imageRead := fun p hp => (h.perm p hp).1
      memory := fun _ => rfl
      pc := by simp [child,BaseReward.child,pre.pc,target,earlyFork]
      argCount := by simp [_root_.Lantern.RISCV64.lantern_get_total_active_balance.argsList,Lantern.Reference.GetTotalActiveBalance.argsList]
      argRegs := ?_
      argFit := ?_
      spAligned := ?_
      stackBound := rfl
      stackRAM := ?_
      raEven := ?_
      stackApart := fun p hp => ⟨noImg p (sub _ hp).1,
        fun rd => (v.stackApart p (sub p hp).1).2.1 (.inl ((inp.readable_iff _ _).mp rd)),
        fun wh => slotAbove v pre 24 (by omega) p wh hp⟩
      dataApart := fun p hp => noImg p (cellIn v 24 (by omega) p hp)
      stackPerm := fun p hp => v.stackPerm p (sub p hp).1
      readPerm := fun p hp => v.readPerm p (.inl ((inp.readable_iff _ _).mp hp))
      writePerm := fun p hp => v.stackPerm p (cellIn v 24 (by omega) p hp) }
    · intro i hi
      have lt : i < l.size := Nat.lt_of_lt_of_le hi (Nat.le_add_right _ 2)
      exact (pre.outside _ (h.perm _ (byteIn h.win lt)).2.1).trans (h.active i hi)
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
    · change 0x80000000 + 128 ≤ (s.reg 2#5).toNat ∧ (s.reg 2#5).toNat ≤ 0x100000000
      rw [pre.stack,frameNat v]
      have lo : 0x80000000 + depth a ≤ (sp e).toNat := v.stackRAM.1
      have hi : (sp e).toNat ≤ 0x100000000 := v.stackRAM.2
      omega
    · change (s.reg 1#5).toNat % 2 = 0
      rw [pre.ra]
      have al := (placed h v).2.1
      bv_omega
  · refine ⟨h.state,h.scratch,?_,?_,h.sr,h.sw⟩
    · intro p arg st
      rcases arg with state|scratch|out
      · exact h.separate p (.inl (.inl state)) (sub p st).1
      · exact h.separate p (.inl (.inr (.inl scratch))) (sub p st).1
      · exact slotAbove v pre 24 (by omega) p out st
    · exact fun p hp im => (h.perm p im).2.2.2 (h.sw p hp).2

end Lantern.Proofs.RISCV64.ValidatorReward
