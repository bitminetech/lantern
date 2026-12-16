import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_node_size.Retire
import LanternProofs.RISCV64.SidecarGloas.Finish

noncomputable section

namespace Lantern.Proofs.RISCV64.SidecarGloas

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.VerifyDataColumnSidecar
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 460000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
open lantern_store_size (accesses retireBne retireBltu retireAdd alu)


theorem placed {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {u : SailMachine} {s : CPU} {i : Nat}
    (h : Ready e a i u s) : Placed a.preset e.canRead e.base s.mem := by
  have code : Placed a.preset e.canRead e.base e.cpu.mem := ha.1.placed ▸ ha.2.1.placed
  apply keepCode ha code
  intro q hq
  rw [h.mem]
  exact store64Mem_outside _ _ _ he.outFit _ hq
theorem found {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a)
    (mL : SailMachine) (sL : CPU) (init : Ready e a 42 mL sL)
    (n : Nat) (bound : n < 2^64) (len : sL.reg 5 = addr n) :
    Runs e m a mL sL n (finishLog e a 42) := by
  have h := ha.2.1
  have outOk : a.out < 2^64 := by
    have := he.outFit
    unfold Fits at this
    omega

  have code : Placed a.preset e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have output : e.cpu.reg 12 = addr a.out := h.argRegs 2 (by simp [argsList])
  let val := addr n
  have agL := init.agree
  have bdL := init.board
  have pcL := init.pc
  have keep (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 11) : sL.reg r = e.cpu.reg r :=
    init.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2
  have outL := (keep 12 (by decide)).trans output
  have spL := keep 2 (by decide)
  have memLast := init.mem
  let post := store64Mem sL.mem (addr a.out) val
  let s1 := { cpuAdvance sL 4 with mem := post }

  have frame (q) (hq : ¬contract.writable m a q) : post q = e.cpu.mem q := by
    unfold post
    rw [store64Mem_outside _ _ _ he.outFit _ hq,memLast,store64Mem_outside _ _ _ he.outFit _ hq]
  have updated := keepCode ha code frame
  have align : (sL.reg 12).toNat % 8 = 0 := by
    rw [outL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt outOk]
    exact he.outAlign
  obtain ⟨m1,rt0,bd1,ag1,sys0⟩ := retireWrite mL sL agL bdL 5 (outL.symm ▸ ha.2.2.2.2) align
  have step0 := step32 agL bdL (placed he ha init) 42 (by decide) (by decide) pcL
    (publish 5) (by cases a.preset <;> decide) (decode42 a.preset mL bdL) rt0
  have ptr : sL.reg 12 + (0#12).signExtend 64 = addr a.out := (BitVec.add_zero _).trans outL
  have cpu0 : cpuStep sL (publish 5) = s1 := by
    change { cpuAdvance sL 4 with mem := store64Mem sL.mem (sL.reg 12 + (0#12).signExtend 64) (sL.reg 5) } = _
    rw [ptr, len]
  change StateAgrees e.canRead m1 (cpuStep sL (publish 5)) at ag1
  rw [cpu0] at ag1
  have pc1 : s1.pc = pcAt e 46 := advanceAt (s := sL) (i := 42) pcL 4
  have obs0 : (⟨sL.pc, sL.reg 2, accesses sL (publish 5), none⟩ : Event) = ⟨pcAt e 42,e.cpu.reg 2,[⟨true,addr a.out,8⟩],none⟩ :=
    Event.mk.injEq .. |>.mpr ⟨pcL, spL, congrArg (fun p => [DataAccess.mk true p 8]) ptr, rfl⟩

  obtain ⟨f,w,abi,sys,rest⟩ := finish ha m1 s1 ag1 bd1 updated pc1 keep n
    (by
      have hv : val.toNat = n := Nat.mod_eq_of_lt bound
      rw [← hv]
      exact ⟨val.isLt,u64At_store64Mem _ _ _ he.outFit⟩)
    (fun q hq => (frame q hq).trans (h.memory q))
  exact ⟨f,toNext (e := e) step0 ag1 cpu0 rfl obs0 w,abi,sys0.trans sys,rest⟩

end Lantern.Proofs.RISCV64.SidecarGloas
