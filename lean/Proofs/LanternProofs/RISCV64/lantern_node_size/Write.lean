import LanternProofs.RISCV64.lantern_node_size.Points

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_size

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.NodeSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

theorem placeWord {e : Env} {a : Args} {off : Nat} {path : List Event} (p : Point e off path)
    (i : instruction) (reg : Reg) (v : Addr) (hoff : off + 4 ≤ 542) (he : off % 2 = 0)
    (hw : isRVC (half off) = false) (hd : Dec32 p.cursor.m off i)
    (hs : cpuStep p.cursor.s i = cpuPut (cpuAdvance p.cursor.s 4) reg v)
    (hr : Retired e.canRead p.cursor.m p.cursor.s 4 i) (hret : isRetIns i = false)
    (ha : accesses p.cursor.s i = (atOffset e a off).accesses)
    (hreg : reg = 5 ∨ reg = 6 ∨ reg = 7 ∨ reg = 28 ∨ reg = 10) :
    ∃ q : Point e (off + 4) (path ++ [atOffset e a off]),
      q.cursor.s = cpuPut (cpuAdvance p.cursor.s 4) reg v := by
  obtain ⟨t⟩ := transition32 p.cursor i (o' := off + 4) he hoff hw hd hr
    (by rw [hs, cpuPut_pc]; exact advanceAt p.cursor.pc 4)
    (by rw [hs, cpuPut_mem, cpuAdvance_mem]; exact p.cursor.placed)
  exact ⟨p.advance t hret ha (hs.symm ▸ p.walked.regs.put 4 _ _ hreg)
    (by rw [hs, cpuPut_mem, cpuAdvance_mem]), t.cpu.trans hs⟩

theorem placeHalf {e : Env} {a : Args} {off : Nat} {path : List Event} (p : Point e off path)
    (i : instruction) (reg : Reg) (v : Addr) (hoff : off + 2 ≤ 542) (he : off % 2 = 0)
    (hroom : off + 4 ≤ 544 ∨ off % 4 = 2) (hw : isRVC (half off) = true) (hd : Dec16 p.cursor.m off i)
    (hs : cpuStep p.cursor.s i = cpuPut (cpuAdvance p.cursor.s 2) reg v)
    (hr : Retired e.canRead p.cursor.m p.cursor.s 2 i) (hret : isRetIns i = false)
    (ha : accesses p.cursor.s i = (atOffset e a off).accesses)
    (hreg : reg = 5 ∨ reg = 6 ∨ reg = 7 ∨ reg = 28 ∨ reg = 10) :
    ∃ q : Point e (off + 2) (path ++ [atOffset e a off]),
      q.cursor.s = cpuPut (cpuAdvance p.cursor.s 2) reg v := by
  obtain ⟨t⟩ := transition16 p.cursor i (o' := off + 2) he hoff hroom hw hd hr
    (by rw [hs, cpuPut_pc]; exact advanceAt p.cursor.pc 2)
    (by rw [hs, cpuPut_mem, cpuAdvance_mem]; exact p.cursor.placed)
  exact ⟨p.advance t hret ha (hs.symm ▸ p.walked.regs.put 2 _ _ hreg)
    (by rw [hs, cpuPut_mem, cpuAdvance_mem]), t.cpu.trans hs⟩

end Lantern.Proofs.RISCV64.lantern_node_size
