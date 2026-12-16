import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_node_size.Retire
import LanternProofs.RISCV64.SidecarGloas.Steps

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


theorem finish {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (m1 : SailMachine) (s1 : CPU)
    (ag1 : StateAgrees e.canRead m1 s1) (bd1 : ScalarBoard m1)
    (updated : Placed a.preset e.canRead e.base s1.mem) (pc1 : s1.pc = pcAt e 46)
    (keep : ∀ r : Reg, r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 11 → s1.reg r = e.cpu.reg r)
    (n : Nat) (holds : HoldsU64 s1.mem a.out n)
    (frame : ∀ q, ¬contract.writable m a q → s1.mem q = m q) :
    Runs e m a m1 s1 n [quiet e 46,quiet e 48] := by
  have h := ha.2.1
  have spL := keep 2 (by decide)
  let s2 := cpuPut (cpuAdvance s1 2) 10 0
  obtain ⟨m2,rt1,bd2,ag2,sys1⟩ := retireStatus m1 s1 ag1 bd1 0 (by decide)
  have step1 := step16 ag1 bd1 updated 46 (by decide) (by decide) pc1 (by decide)
    (cStatus 0) (by cases a.preset <;> decide) (decode46 a.preset m1 bd1) rt1
  have cpu1 : cpuStep s1 (cStatus 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (cStatus 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 48 := advanceAt (s := s1) (i := 46) pc1 2
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 11) : s2.reg r = e.cpu.reg r :=
    (putOther s1 2 10 r 0 hr.1).trans (keep r hr)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireReturn m2 s2 ag2 bd2 even
  have step2 := step16 ag2 bd2 updated 48 (by decide) (by decide) pc2 (by decide)
    returnInst (by cases a.preset <;> decide) (decode48 a.preset m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 returnInst⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (cStatus 0), none⟩ : Event) = quiet e 46 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 returnInst, none⟩ : Event) = quiet e 48 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [quiet e 48] := by
    rw [← obs2]
    exact .last rfl step2 rfl ag3

  have tail := toNext (e := e) step1 ag2 cpu1 rfl obs1 last
  refine ⟨final,tail,⟨?_,?_⟩,sys1.trans sys2,?_,holds,frame⟩
  · change s2.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [evenMask _ even, saved 1 (by decide)]
  · intro r hr
    apply saved
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact avoid ⟨i,hi⟩
  · have hz : final.cpu.reg 10 = 0 := putSelf s1 2 10 0 (by decide)
    rw [hz]; rfl

theorem reject {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) {u : SailMachine} {s : CPU}
    (h : Ready e a 46 u s) : Runs e m a u s 0 [quiet e 46,quiet e 48] := by
  have eq : ∀ q, ¬contract.writable m a q → s.mem q = e.cpu.mem q := by
    intro q hq
    rw [h.mem]
    exact store64Mem_outside _ _ _ he.outFit _ hq
  have code : Placed a.preset e.canRead e.base e.cpu.mem := ha.1.placed ▸ ha.2.1.placed
  refine finish ha u s h.agree h.board (keepCode ha code eq) h.pc ?_ 0 ?_ ?_
  · intro r hr; exact h.saved r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2
  · rw [h.mem]; exact ⟨by decide,u64At_store64Mem _ _ 0 he.outFit⟩
  · exact fun q hq => (eq q hq).trans (ha.2.1.memory q)

end Lantern.Proofs.RISCV64.SidecarGloas
