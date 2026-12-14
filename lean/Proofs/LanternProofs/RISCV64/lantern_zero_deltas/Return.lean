import LanternProofs.RISCV64.lantern_zero_deltas.Capacity

namespace Lantern.Proofs.RISCV64.lantern_zero_deltas

open LeanRV64D LeanRV64D.Functions
open Lantern.Reference Lantern.Reference.ZeroDeltas Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail

noncomputable section

set_option maxHeartbeats 2400000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
attribute [local irreducible] count

abbrev sRestore (s : CPU) := cpuStep s (crestore 1 1)
abbrev sPop (s : CPU) := cpuStep (sRestore s) (caddi 16 2)
abbrev sFinal (s : CPU) := cpuStep (sPop s) ret

def returnEvents (s : CPU) : List Event :=
  [stepEvent false s (crestore 1 1), stepEvent false (sRestore s) (caddi 16 2),
    stepEvent false (sPop s) ret]

theorem savedWord {e m a c hi lo} (h : Ctx e m a c hi lo) :
    read64Mem (sSave e).mem (saveRA e) = e.cpu.reg 1#5 := by
  have hfit : Fits (saveRA e).toNat 8 := ((frameWindow h).offset (by decide : 8 + 8 ≤ 16)).noWrap
  have haddr : addr (saveRA e).toNat = saveRA e := by simp only [addr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hread := read64Mem_eq_ofNat_u64At (sSave e).mem (saveRA e).toNat hfit
  have hstore := u64At_store64Mem e.cpu.mem (saveRA e).toNat (e.cpu.reg 1#5) hfit
  rw [haddr] at hread hstore
  rw [hread, savedMem, hstore, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem savedWordAgree {e m a c hi lo} (h : Ctx e m a c hi lo) (s : CPU)
    (hkeep : ∀ p, Within (saveRA e).toNat 8 p → s.mem p = (sSave e).mem p) :
    read64Mem s.mem (saveRA e) = e.cpu.reg 1#5 := by
  have hfit : Fits (saveRA e).toNat 8 := ((frameWindow h).offset (by decide : 8 + 8 ≤ 16)).noWrap
  have haddr : addr (saveRA e).toNat = saveRA e := by simp only [addr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have he : u64At s.mem (saveRA e).toNat = u64At (sSave e).mem (saveRA e).toNat := by
    apply AllZero.readLE_agree
    intro i hi'
    apply hkeep
    simpa only [Nat.add_zero, ← BitVec.ofNat_add] using addr_within_sub (off := 0) hfit (by decide) hi'
  rw [← haddr, read64Mem_eq_ofNat_u64At _ _ hfit, he, ← read64Mem_eq_ofNat_u64At _ _ hfit, haddr]
  exact savedWord h

theorem sRestoreMem (s : CPU) : (sRestore s).mem = s.mem := by
  change (prep s 1#5 _).mem = _
  rw [cpuPut_mem, cpuAdvance_mem]

theorem sPopMem (s : CPU) : (sPop s).mem = s.mem := by
  change (prep (sRestore s) 2#5 _).mem = _
  rw [cpuPut_mem, cpuAdvance_mem, sRestoreMem]

theorem sFinalMem (s : CPU) : (sFinal s).mem = s.mem := sPopMem s

theorem finalReg (s : CPU) (r : Reg) (h1 : r ≠ 1#5) (h2 : r ≠ 2#5) :
    (sFinal s).reg r = s.reg r := by
  change (prep (prep s 1#5 _) 2#5 _).reg r = _
  rw [reg_writeRegCpu_other _ h2, cpuAdvance_reg, reg_writeRegCpu_other _ h1, cpuAdvance_reg]

theorem finalSP (e : Env) (s : CPU) (h : s.reg 2#5 = frame e) :
    (sFinal s).reg 2#5 = e.cpu.reg 2#5 := by
  change (prep (sRestore s) 2#5 ((sRestore s).reg 2#5 + 16#64)).reg 2#5 = _
  rw [regSame _ 2#5 _ (by decide)]
  change (prep s 1#5 _).reg 2#5 + 16#64 = _
  rw [reg_writeRegCpu_other _ (show (2#5) ≠ 1#5 by decide), cpuAdvance_reg, h]
  exact BitVec.sub_add_cancel _ _

theorem finalPC {e m a c hi lo} (h : Ctx e m a c hi lo) (s : CPU) (hsp : s.reg 2#5 = frame e)
    (hkeep : ∀ p, Within (saveRA e).toNat 8 p → s.mem p = (sSave e).mem p) :
    (sFinal s).pc = e.cpu.reg 1#5 := by
  change (prep (sRestore s) 2#5 ((sRestore s).reg 2#5 + 16#64)).reg 1#5 = _
  rw [reg_writeRegCpu_other _ (show (1#5) ≠ 2#5 by decide), cpuAdvance_reg]
  change (prep s 1#5 (read64Mem s.mem (s.reg 2#5 + 8#64))).reg 1#5 = _
  rw [regSame _ 1#5 _ (by decide), hsp]
  exact savedWordAgree h s hkeep

theorem returnSuffix {e m a c hi lo} (h : Ctx e m a c hi lo) {mS : SailMachine} {s : CPU}
    (hb : Ready e hi lo mS s) (hp : s.pc = pcAt e 58) (hsp : s.reg 2#5 = frame e)
    (hkeep : ∀ p, Within (saveRA e).toNat 8 p → s.mem p = (sSave e).mem p) :
    ∃ fS, Walk e.canRead false mS s fS (sFinal s) (returnEvents s) ∧ SystemRegistersAgree mS fS := by
  have hd : DataReady e.canRead s (crestore 1 1) := by
    apply singleData (d := ⟨false, saveRA e, 8⟩)
    · change [DataAccess.mk false (s.reg 2#5 + 8#64) 8] = _
      rw [hsp]
    · exact stackWordReady h 8 (by decide) (by decide)
  obtain ⟨m₁, hw₁, hb₁, ha₁, hs₁⟩ := executeShort h.linked hb
    (entry := (58, 0x60a2, crestore 1 1)) (by simp [shortInstructions]) hp hd (fun h => Bool.noConfusion h)
  have hp₁ : (sRestore s).pc = pcAt e 60 := by
    change (prep s 1#5 _).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, hp, pcAdd]
  have hr₁ : Ready e hi lo m₁ (sRestore s) := ⟨hb₁, ha₁, by
    intro i hi'; rw [sRestoreMem]; exact hb.loaded i hi', hb.executable⟩
  obtain ⟨m₂, hw₂, hb₂, ha₂, hs₂⟩ := executeShort h.linked hr₁
    (entry := (60, 0x0141, caddi 16 2)) (by simp [shortInstructions]) hp₁ (quietData rfl) (fun h => Bool.noConfusion h)
  have hp₂ : (sPop s).pc = pcAt e 62 := by
    change (prep (sRestore s) 2#5 _).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, hp₁, pcAdd]
  have hr₂ : Ready e hi lo m₂ (sPop s) := ⟨hb₂, ha₂, by
    intro i hi'; rw [sPopMem]; exact hb.loaded i hi', hb.executable⟩
  have hra : (sPop s).reg 1#5 = e.cpu.reg 1#5 := finalPC h s hsp hkeep
  have hal : ((sPop s).reg 1#5).toNat % 2 = 0 := by
    rw [hra]
    exact h.admissible.raEven
  obtain ⟨fS, hw₃, _, ha₃, hs₃⟩ := executeShort h.linked hr₂
    (entry := (62, 0x8082, ret)) (by simp [shortInstructions]) hp₂ (quietData rfl) (fun _ => hal)
  have hw₃' : Walk e.canRead false m₂ (sPop s) fS (sFinal s) [stepEvent false (sPop s) ret] :=
    Walk.last (by decide) hw₃ rfl ha₃
  have hw₂' : Walk e.canRead false m₁ (sRestore s) fS (sFinal s)
      (stepEvent false (sRestore s) (caddi 16 2) :: [stepEvent false (sPop s) ret]) :=
    Walk.step (Or.inr rfl) hw₂ rfl ha₂ hw₃'
  exact ⟨fS, Walk.step (Or.inr rfl) hw₁ rfl ha₁ hw₂', (hs₁.trans hs₂).trans hs₃⟩

end

end Lantern.Proofs.RISCV64.lantern_zero_deltas
