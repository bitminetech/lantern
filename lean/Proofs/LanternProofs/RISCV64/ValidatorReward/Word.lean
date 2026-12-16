import LanternProofs.RISCV64.ValidatorReward.RootRun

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

open GetTotalActiveBalance (validatorsOffset validatorsCountOffset validatorsPartOffset)

theorem Ready.act {off : Nat} (rd : Ready e a l u s off) (h : Layout e a l) (v : Valid e m a) :
    Active e l u s := active h v rd.board rd.view rd.code

theorem putStep {off n pc : Nat} {i : instruction} (h : Layout e a l) (v : Valid e m a)
    (ready : Ready e a l u s off) (atPc : At l off n i) (ret : Retires e n i u s)
    (r : Reg) (x : Addr) (ds : List DataAccess)
    (free : r = 1#5 ∨ r = 5#5 ∨ r = 6#5 ∨ r = 7#5 ∨ r = 10#5 ∨ r = 11#5 ∨
      r = 12#5 ∨ r = 13#5 ∨ r = 17#5 ∨ r = 28#5 ∨ r = 2#5)
    (nz : r ≠ 0#5) (ns : r ≠ 2#5)
    (nc : isCall i = false) (nr : isRet i = false)
    (step : cpuStep s i = cpuPut (cpuAdvance s n) r x)
    (ev : mkEvent s i = ⟨s.pc,s.reg 2#5,ds,none⟩) (next : off + n = pc) :
    ∃ w t, Ready e a l w t pc ∧
      Segment e u s w t [⟨e.base + addr off,frame e a,ds,none⟩] ∧ t.mem = s.mem ∧
      t.reg r = x ∧ ∀ j, j ≠ 0#5 → j ≠ r → t.reg j = s.reg j := by
  obtain ⟨w,run,b,ag⟩ := execute (ready.act h v) ready.pc atPc ret
  have one := Segment.one (e := e) nc nr run (s := s) rfl ag
  rw [step,ev,ready.pc,ready.stack] at one
  rw [step] at ag
  let t := cpuPut (cpuAdvance s n) r x
  have keep : ∀ j, j ≠ 0#5 → j ≠ r → t.reg j = s.reg j :=
    fun _ zero ne => cpuPut_reg_ne (cpuAdvance s n) zero ne x
  refine ⟨w,t,⟨b,ag,?_,(keep _ (by decide) (Ne.symm ns)).trans ready.stack,
    regKept free ready.saved keep,?_⟩,one,?_,cpuPut_reg_eq _ nz x,keep⟩
  · rw [show t.pc = (cpuAdvance s n).pc by unfold t;rw [cpuPut_pc]]
    change s.pc + addr n = _
    rw [ready.pc,pc_step,next]
  · unfold Loaded t;rw [cpuPut_mem];exact ready.code
  · unfold t;rw [cpuPut_mem];rfl

theorem publicWord (h : Layout e a l) (v : Valid e m a) {b : Nat} (out : Outside e s)
    (ft : Fits b 8) (al : b % 8 = 0) (rd : ∀ p, Within b 8 p → readable m a p) :
    RAMWindow (addr b) 8 ∧ (addr b).toNat % 8 = 0 ∧ canReadSpan e.canRead (addr b) 8 = true ∧
    read64Mem s.mem (addr b) = addr (u64At m b) := by
  have ok (i : Nat) (hi : i < 8) : readable m a (addr b + BitVec.ofNat 64 i) := by
    apply rd
    unfold Fits at ft
    unfold Within addr
    rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  have perm := fun i hi => v.readPerm _ (ok i hi)
  refine ⟨ramWindow_of_canRead8 e.canRead h.ram ft perm,?_,canReadSpan_of perm,?_⟩
  · unfold Fits at ft
    rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : b < 2^64)];exact al
  · have same : read64Mem s.mem (addr b) = read64Mem m (addr b) := by
      apply read64Mem_congr
      intro i hi
      exact (out _ (fun st => (v.stackApart _ st).2.1 (ok i hi))).trans (v.memory _)
    rw [same]
    apply BitVec.eq_of_toNat_eq
    have he := read64Mem_eq_u64At m b ft
    rw [addr,BitVec.toNat_ofNat,← he,Nat.mod_eq_of_lt (BitVec.isLt _)]

end Lantern.Proofs.RISCV64.ValidatorReward
