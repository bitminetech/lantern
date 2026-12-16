import LanternProofs.RISCV64.SidecarFulu.Ready
noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.SidecarFulu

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

open Lantern.Reference.VerifyDataColumnSidecar
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall mkEvent)
set_option maxRecDepth 120000

open Lantern.RISCV64.lantern_get_builder_bid_limit (adjustFrame retireAdjustFrame retireSaveSlot
  retireLoadSlot retireFrameReturn)
open Lantern.Reference (Address)

variable {g : Bool} {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site}
    {u v w : SailMachine} {s t f : CPU} {i n : Nat}

theorem Ready.even (r : Ready g e m a l u s i) (lt : i < 138) (hi : i%2 = 0) :
    s.pc.toNat % 2 = 0 := by
  have h := r.act.window.noWrap
  change e.base.toNat+140 ≤ 2^64 at h
  have := r.act.aligned
  rw [r.pc,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega : e.base.toNat + i < 2^64)]
  omega

theorem retireBEQ (m : SailMachine) (s : CPU) (b : ScalarBoard m) (h : StateAgrees ramWindowPred m s)
    (hp : s.pc.toNat % 2 = 0) : Retires 4 i50 m s := by
  let pc := (cpuAdvance s 4).pc
  let next := setNextPC m pc
  obtain ⟨m',hr,hb,ha,sys⟩ := SeenAddBits.retire_branch_system m s h b 4 i50
    (decide (s.reg 5 = s.reg 0)) (s.pc + (60 : BitVec 13).signExtend 64)
    (by simpa only [decide_eq_true_eq,next,pc,i50,lantern_store_size.br] using run_BTYPE_BEQ next s (h.regs.next pc) (b.of_system (SystemRegistersAgree.setNextPC m pc)) 5 0 60 (by decide) hp)
  exact ⟨m',hr,hb,by simpa only [decide_eq_true_eq,cpuStep,i50,lantern_store_size.br] using ha,sys⟩

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have hb : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  exact congrArg BitVec.ofBool hb


theorem retireBLT (m : SailMachine) (s : CPU) (b : ScalarBoard m) (h : StateAgrees ramWindowPred m s)
    (hp : s.pc.toNat % 2 = 0) : Retires 4 i84 m s := by
  have al : (s.pc + (26#13).signExtend 64).toNat%2 = 0 := by
    change (s.pc + 26#64).toNat%2 = 0
    rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64),Nat.add_mod,hp];decide
  obtain ⟨w,hr,hb,ha,sys⟩ := lantern_store_size.retireBltu m s h b 6 5 26 (access0_of_mod2 al)
  refine ⟨w,hr,hb,?_,sys⟩
  have eq : cpuStep s i84 = lantern_store_size.cpuStep s i84 := by
    by_cases c : (s.reg 6#5).toNat < (s.reg 5#5).toNat <;>
      simp [cpuStep,i84,lantern_store_size.br,lantern_store_size.cpuStep,c,cpuAdvance]
  rw [eq];exact ha

theorem retireNE (m : SailMachine) (s : CPU) (b : ScalarBoard m) (h : StateAgrees ramWindowPred m s)
    (imm : BitVec 13) (hi : (imm.signExtend 64).toNat % 2 = 0) (hp : s.pc.toNat % 2 = 0) :
    Retires 4 (lantern_store_size.br 6 5 imm .BNE) m s := by
  obtain ⟨w,hr,hb,ha,sys⟩ := lantern_store_size.retireBne m s h b 6 5 imm hi hp
  refine ⟨w,hr,hb,?_,sys⟩
  have eq : cpuStep s (lantern_store_size.br 6 5 imm .BNE) =
      lantern_store_size.cpuStep s (lantern_store_size.br 6 5 imm .BNE) := by
    by_cases c : s.reg 6#5 = s.reg 5#5 <;>
      simp [cpuStep,lantern_store_size.br,lantern_store_size.cpuStep,c,cpuAdvance]
  rw [eq];exact ha

def DoneStep (g : Bool) (base : Addr) (l : Site) (u : SailMachine) (s : CPU) (op : instruction) :=
  ∃ v, Active g base l v (cpuStep s op) ∧ Segment u s v (cpuStep s op) [mkEvent s op]

end Lantern.Proofs.RISCV64.SidecarFulu
