import LanternProofs.RISCV64.SidecarFulu.Restore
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
def returnEvents (base : Addr) (frame : Nat) : List Event :=
  [row base (addr frame) 134, row base (addr (frame+128)) 136]

theorem closeAndReturn {g base l frame sm s} (h : Active g base l sm s)
    (hpc : s.pc = base+addr 134)
    (hsp : s.reg 2#5 = addr frame) (hra : (s.reg 1#5).toNat%2 = 0) :
    ∃ u f, Active g base l u f ∧
      f.pc = s.reg 1#5 ∧ f.mem = s.mem ∧ f.reg 2#5 = addr (frame+128) ∧
      (∀ r, r ≠ 2#5 → f.reg r = s.reg r) ∧ Walk ramWindowPred sm s u f (returnEvents base frame) ∧ SystemRegistersAgree sm u := by
  let t := cpuStep s (adjustFrame 8#6)

  obtain ⟨v, hr, ht, hsys⟩ := h.step16 hpc (i := i134)
    (by change 136 ≤ 138;decide) (by decide)
    (by cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte])
    (deci134 sm h.board g _ _) (retireAdjustFrame sm s h.board h.view 8#6) h.loaded
  have hp : t.pc = base+addr 136 := by
    change s.pc + addr 2 = _
    rw [hpc,pcAdvance]
  have hh (r : Reg) (h : r ≠ 2#5) : t.reg r = s.reg r := by
    change (cpuPut (cpuAdvance s 2) 2#5 _).reg r = _
    rw [cpuPut_reg]
    by_cases hz : r = 0
    · subst r; rfl
    · rw [ite_eq_right hz, ite_eq_right h, cpuAdvance_reg]
  have hra' : (t.reg 1#5).toNat%2 = 0 := by rw [hh _ (by decide)]; exact hra

  obtain ⟨u, he, hu, hrecep⟩ := ht.step16 hp (i := i136)
    (by change 138 ≤ 138;decide) (by decide)
    (by cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte])
    (deci136 v ht.board g _ _) (retireFrameReturn v t ht.board ht.view hra') ht.loaded
  refine ⟨u, cpuStep t i136, hu, ?_, rfl, ?_, hh, ?_, hsys.trans hrecep⟩
  · change t.reg 1#5 &&& ~~~(1 : Addr) = _
    rw [hh _ (by decide)]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not]
    by_cases hz : i = 0
    · subst i
      have h0 : (s.reg 1#5)[0] = false := by
        simpa [BitVec.getElem_eq_testBit_toNat] using Nat.mod_two_eq_zero_iff_testBit_zero.mp hra
      simp [h0]
    · simp [hz, hi]
  · change (cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + 128#64)).reg 2#5 = _
    rw [cpuPut_reg, ite_eq_right (by decide), ite_eq_left rfl, hsp, frameAddr]

  · have hst : t.reg 2#5 = addr (frame+128) := by
      change (cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + 128#64)).reg 2#5 = _
      rw [cpuPut_reg, ite_eq_right (by decide), ite_eq_left rfl, hsp, frameAddr]

    have ev : mkEvent s i134 = row base (addr frame) 134 := by
      change Event.mk s.pc (s.reg 2#5) [] none = _
      rw [hpc,hsp];rfl
    have ev' : mkEvent t i136 = row base (addr (frame+128)) 136 := by
      change Event.mk t.pc (t.reg 2#5) [] none = _
      rw [hp,hst];rfl
    rw [returnEvents,←ev,←ev']
    exact .next rfl rfl hr rfl ht.view (.last rfl he rfl hu.view)

end Lantern.Proofs.RISCV64.SidecarFulu
