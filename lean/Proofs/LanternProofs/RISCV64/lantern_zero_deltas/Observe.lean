import LanternProofs.RISCV64.lantern_zero_deltas.Result

namespace Lantern.Proofs.RISCV64.lantern_zero_deltas

open LeanRV64D LeanRV64D.Functions
open Lantern.Reference Lantern.Reference.ZeroDeltas Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

noncomputable section

set_option maxHeartbeats 420000
set_option maxRecDepth 100000
attribute [local irreducible] count

def eventAt (e : Env) (off : Nat) (data : List DataAccess := []) (target : Option Addr := none) : Event :=
  ⟨pcAt e off, frame e, data, target⟩

def countTrace (e : Env) (a : Args) : List Event :=
  [⟨pcAt e 0, e.cpu.reg 2#5, [], none⟩, eventAt e 2 [⟨true, saveRA e, 8⟩],
   eventAt e 4 [⟨false, addr a.countPtr, 8⟩], eventAt e 6, eventAt e 8, eventAt e 10]

def capacityTrace (e : Env) (a : Args) : List Event :=
  [eventAt e 14, eventAt e 18, eventAt e 22 [⟨false, addr a.list, 8⟩], eventAt e 24]

def callTrace (e : Env) (a : Args) (c : Addr) : List Event :=
  [eventAt e 28, eventAt e 30 [⟨true, addr (a.list + 8), 8⟩],
   eventAt e 32 [⟨true, addr (a.list + 16), 8⟩], eventAt e 34 [⟨true, frame e, 8⟩],
   eventAt e 36, eventAt e 38, eventAt e 40, eventAt e 44 [] (some c)]

def returnTrace (e : Env) : List Event :=
  [eventAt e 58 [⟨false, saveRA e, 8⟩], eventAt e 60, ⟨pcAt e 62, e.cpu.reg 2#5, [], none⟩]

def canonicalTrace (e : Env) (m : Lantern.Reference.Memory) (a : Args) (c : Addr) : List Event :=
  countTrace e a ++
    (if validatorLimit < count m a then [eventAt e 50, eventAt e 54]
     else capacityTrace e a ++
       (if a.extent < required m a then [eventAt e 56]
        else callTrace e a c ++ calleeEvents e m a c ++ [eventAt e 48])) ++ returnTrace e

theorem eventOf (e : Env) {s : CPU} {i : instruction} {off : Nat} {d : List DataAccess} {q : Option Addr}
    (hp : s.pc = pcAt e off) (hs : s.reg 2#5 = frame e) (hd : accesses s i = d)
    (ht : (if instCall i then some (cpuStep s i).pc else none) = q) :
    stepEvent false s i = eventAt e off d q := by
  simp only [stepEvent, Bool.false_eq_true, ite_false, eventAt, hp, hs, hd, ht]

theorem countTrace_eq {e m a c hi lo} (h : Ctx e m a c hi lo) : countEvents e = countTrace e a := by
  have hp₂ : (sFrame e).pc = pcAt e 2 := by
    change (prep e.cpu 2#5 _).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, h.start, pcAdd]
  have hp₄ : (sSave e).pc = pcAt e 4 := by
    change (cpuAdvance (sFrame e) 2).pc = _
    rw [cpuAdvance_pc, hp₂, pcAdd]
  have hp₆ : (sLoadCount e).pc = pcAt e 6 := by
    change (prep (sSave e) 12#5 _).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, hp₄, pcAdd]
  have hp₈ : (sOne e).pc = pcAt e 8 := by
    change (prep (sLoadCount e) 13#5 _).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, hp₆, pcAdd]
  have hn : (sSave e).reg 10#5 = addr a.countPtr := (frameRegs e).2.2.1.trans h.argCount
  have hs₄ : (sSave e).reg 2#5 = frame e := (frameRegs e).1
  have hs₆ : (sLoadCount e).reg 2#5 = frame e := by
    change (prep (sSave e) 12#5 _).reg _ = _
    rw [reg_writeRegCpu_other _ (show 2#5 ≠ 12#5 by decide), cpuAdvance_reg, hs₄]
  have hs₈ : (sOne e).reg 2#5 = frame e := by
    change (prep (sLoadCount e) 13#5 _).reg _ = _
    rw [reg_writeRegCpu_other _ (show 2#5 ≠ 13#5 by decide), cpuAdvance_reg, hs₆]
  have hs₁₀ : (sLimit e).reg 2#5 = frame e := by
    change (prep (sOne e) 13#5 _).reg _ = _
    rw [reg_writeRegCpu_other _ (show 2#5 ≠ 13#5 by decide), cpuAdvance_reg, hs₈]
  have hhead : stepEvent false e.cpu (caddi 0x30 2) = ⟨pcAt e 0, e.cpu.reg 2#5, [], none⟩ := by
    change (⟨e.cpu.pc, e.cpu.reg 2#5, [], none⟩ : Event) = _
    rw [h.start]
  have hsave : accesses (sFrame e) (csave 1 1) = [⟨true, saveRA e, 8⟩] := by
    change [DataAccess.mk true ((sFrame e).reg 2#5 + 8#64) 8] = _
    rw [(frameRegs e).1]
  have hload : accesses (sSave e) (cload 0 2 4) = [⟨false, addr a.countPtr, 8⟩] := by
    change [DataAccess.mk false ((sSave e).reg 10#5 + 0#64) 8] = _
    rw [hn, BitVec.add_zero]
  rw [countEvents, countTrace, hhead,
    eventOf e (i := (csave 1 1)) (q := none) hp₂ (frameRegs e).1 hsave rfl, eventOf e (i := (cload 0 2 4)) (q := none) hp₄ hs₄ hload rfl,
    eventOf e (i := (cimm 1 13)) (d := []) (q := none) hp₆ hs₆ rfl rfl, eventOf e (i := (cshift 40 13)) (d := []) (q := none) hp₈ hs₈ rfl rfl, eventOf e (i := (compare 40 13 12)) (d := []) (q := none) (entryLimitPC h) hs₁₀ rfl rfl]

theorem capacityTrace_eq {e m a c hi lo} (h : Ctx e m a c hi lo) (hn : count m a ≤ validatorLimit) :
    capacityEvents e = capacityTrace e a := by
  obtain ⟨hp₁, hp₂, hp₃, hp₄⟩ := stepCapacityPC h hn
  have hs₁ := countSP e
  have hs₂ : (sByteCount e).reg 2#5 = frame e := by
    change (prepWide (sCountCheck e) 13#5 _).reg _ = _
    rw [reg_writeRegCpu_other _ (show 2#5 ≠ 13#5 by decide), cpuAdvance_reg, hs₁]
  have hs₃ : (sRequired e).reg 2#5 = frame e := by
    change (prepWide (sByteCount e) 14#5 _).reg _ = _
    rw [reg_writeRegCpu_other _ (show 2#5 ≠ 14#5 by decide), cpuAdvance_reg, hs₂]
  have hs₄ : (sLoadSize e).reg 2#5 = frame e := by
    change (prep (sRequired e) 15#5 _).reg _ = _
    rw [reg_writeRegCpu_other _ (show 2#5 ≠ 15#5 by decide), cpuAdvance_reg, hs₃]
  have hd : accesses (sRequired e) (cload 0 3 7) = [⟨false, addr a.list, 8⟩] := by
    change [DataAccess.mk false ((sRequired e).reg 11#5 + 0#64) 8] = _
    rw [listReg h, BitVec.add_zero]
  rw [capacityEvents, capacityTrace, eventOf e (i := (.Make_instruction_S (.SHIFTIOP (3#6, .Regidx 12#5, .Regidx 13#5, .SLLI)))) (d := []) (q := none) hp₁ hs₁ rfl rfl, eventOf e (i := (wideAdd 24 13 14)) (d := []) (q := none) hp₂ hs₂ rfl rfl,
    eventOf e (i := (cload 0 3 7)) (q := none) hp₃ hs₃ hd rfl, eventOf e (i := (compare 32 15 14)) (d := []) (q := none) hp₄ hs₄ rfl rfl]

theorem callTrace_eq {e m a c hi lo} (h : Ctx e m a c hi lo) (hn : count m a ≤ validatorLimit)
    (hc : sufficient m a) : callEvents e hi lo = callTrace e a c := by
  have hp₀ : (sCapacityCheck e).pc = pcAt e 28 := by rw [capacityPC h hn, ite_eq_right (Nat.not_lt.mpr hc)]
  have hp₁ : (sOffset e).pc = pcAt e 30 := by
    change (prep (sCapacityCheck e) 14#5 24#64).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, hp₀, pcAdd]
  have hp₂ : (sOffsetSaved e).pc = pcAt e 32 := by
    change (cpuAdvance (sOffset e) 2).pc = _
    rw [cpuAdvance_pc, hp₁, pcAdd]
  have hp₃ : (sCountSaved e).pc = pcAt e 34 := by
    change (cpuAdvance (sOffsetSaved e) 2).pc = _
    rw [cpuAdvance_pc, hp₂, pcAdd]
  have hp₄ : (sLengthSaved e).pc = pcAt e 36 := by
    change (cpuAdvance (sCountSaved e) 2).pc = _
    rw [cpuAdvance_pc, hp₃, pcAdd]
  have hp₅ : (sArg0 e).pc = pcAt e 38 := by
    change (prep (sLengthSaved e) 10#5 _).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, hp₄, pcAdd]
  have hp₆ : (sArg1 e).pc = pcAt e 40 := by
    change (prep (sArg0 e) 11#5 _).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, hp₅, pcAdd]
  have hp₇ : (sAuipc e hi).pc = pcAt e 44 := by
    change (prepWide (sArg1 e) 1#5 _).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, hp₆, pcAdd]
  have hs₁ := (sOffsetReg e 2#5 (by decide)).trans (capSP e)
  have hs₂ := (sOffsetSavedReg e 2#5).trans hs₁
  have hs₃ := stagedSP e
  have hs₄ := (sLengthSavedReg e 2#5).trans hs₃
  have hs₅ := (sArg0Reg e 2#5 (by decide)).trans hs₄
  have hs₆ := (sArg1Reg e 2#5 (by decide)).trans hs₅
  have hd₁ : accesses (sOffset e) (cstore 1 3 6) = [⟨true, addr (a.list + 8), 8⟩] := by
    change [DataAccess.mk true ((sOffset e).reg 11#5 + 8#64) 8] = _
    rw [(afterOffsetReg h).1, show addr a.list + 8#64 = addr (a.list + 8) from addr_add a.list 8]
  have hd₂ : accesses (sOffsetSaved e) (cstore 2 3 4) = [⟨true, addr (a.list + 16), 8⟩] := by
    change [DataAccess.mk true ((sOffsetSaved e).reg 11#5 + 16#64) 8] = _
    rw [sOffsetSavedReg, (afterOffsetReg h).1,
      show addr a.list + 16#64 = addr (a.list + 16) from addr_add a.list 16]
  have hd₃ : accesses (sCountSaved e) (csave 0 13) = [⟨true, frame e, 8⟩] := by
    change [DataAccess.mk true ((sCountSaved e).reg 2#5 + 0#64) 8] = _
    rw [stagedSP, BitVec.add_zero]
  have ht : (if instCall (jalrInst lo) then some (cpuStep (sAuipc e hi) (jalrInst lo)).pc else none) = some c := by
    change some (sCallee e hi lo).pc = some c
    rw [calleePC h hp₆]
  rw [callEvents, callTrace, eventOf e (i := (cimm 24 14)) (d := []) (q := none) hp₀ (capSP e) rfl rfl, eventOf e (i := (cstore 1 3 6)) (q := none) hp₁ hs₁ hd₁ rfl,
    eventOf e (i := (cstore 2 3 4)) (q := none) hp₂ hs₂ hd₂ rfl, eventOf e (i := (csave 0 13)) (q := none) hp₃ hs₃ hd₃ rfl, eventOf e (i := (cmove 10 2)) (d := []) (q := none) hp₄ hs₄ rfl rfl,
    eventOf e (i := (caddi 24 11)) (d := []) (q := none) hp₅ hs₅ rfl rfl, eventOf e (i := (auipcInst hi)) (d := []) (q := none) hp₆ hs₆ rfl rfl, eventOf e (i := (jalrInst lo)) (d := []) hp₇ (callSP e hi) rfl ht]

theorem returnTrace_eq (e : Env) (s : CPU) (hp : s.pc = pcAt e 58) (hsp : s.reg 2#5 = frame e) :
    returnEvents s = returnTrace e := by
  have hp₁ : (sRestore s).pc = pcAt e 60 := by
    change (prep s 1#5 _).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, hp, pcAdd]
  have hp₂ : (sPop s).pc = pcAt e 62 := by
    change (prep (sRestore s) 2#5 _).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, hp₁, pcAdd]
  have hs₁ : (sRestore s).reg 2#5 = frame e := by
    change (prep s 1#5 _).reg _ = _
    rw [reg_writeRegCpu_other _ (show 2#5 ≠ 1#5 by decide), cpuAdvance_reg, hsp]
  have hs₂ : (sPop s).reg 2#5 = e.cpu.reg 2#5 := finalSP e s hsp
  have hd : accesses s (crestore 1 1) = [⟨false, saveRA e, 8⟩] := by
    change [DataAccess.mk false (s.reg 2#5 + 8#64) 8] = _
    rw [hsp]
  have hlast : stepEvent false (sPop s) ret = ⟨pcAt e 62, e.cpu.reg 2#5, [], none⟩ := by
    change (⟨(sPop s).pc, (sPop s).reg 2#5, [], none⟩ : Event) = _
    rw [hp₂, hs₂]
  rw [returnEvents, returnTrace, eventOf e (i := (crestore 1 1)) (q := none) hp hsp hd rfl, eventOf e (i := (caddi 16 2)) (d := []) (q := none) hp₁ hs₁ rfl rfl, hlast]

theorem invalidTrace_eq {e m a c hi lo} (h : Ctx e m a c hi lo) (hn : validatorLimit < count m a) :
    invalidEvents e = canonicalTrace e m a c := by
  have hp₁ : (sCountCheck e).pc = pcAt e 50 := by rw [countPC h, ite_eq_left hn]
  have hp₂ : (sBad e).pc = pcAt e 54 := by
    change (prepWide (sCountCheck e) 10#5 _).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, hp₁, pcAdd]
  have hp₃ : (sBadJoin e).pc = pcAt e 58 := by
    change (sBad e).pc + addr 4 = _
    rw [hp₂, pcAdd]
  have hsp : (sBadJoin e).reg 2#5 = frame e := (invalidReg e 2#5 (by decide)).trans (countSP e)
  have hs₂ : (sBad e).reg 2#5 = frame e := (sBadJoinReg e 2#5).symm.trans hsp
  rw [invalidEvents, canonicalTrace, ite_eq_left hn, countTrace_eq h, eventOf e (i := (wideAdd 70 0 10)) (d := []) (q := none) hp₁ (countSP e) rfl rfl,
    eventOf e (i := (cjump 2)) (d := []) (q := none) hp₂ hs₂ rfl rfl, returnTrace_eq e (sBadJoin e) hp₃ hsp]

theorem shortTrace_eq {e m a c hi lo} (h : Ctx e m a c hi lo) (hn : count m a ≤ validatorLimit)
    (hc : a.extent < required m a) : shortEvents e = canonicalTrace e m a c := by
  have hp₁ : (sCapacityCheck e).pc = pcAt e 56 := by rw [capacityPC h hn, ite_eq_left hc]
  have hp₂ : (sShort e).pc = pcAt e 58 := by
    change (prep (sCapacityCheck e) 10#5 _).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, hp₁, pcAdd]
  have hsp : (sShort e).reg 2#5 = frame e := (shortReg e 2#5 (by decide)).trans (capSP e)
  rw [shortEvents, priorEvents, canonicalTrace, ite_eq_right (Nat.not_lt.mpr hn), ite_eq_left hc,
    countTrace_eq h, capacityTrace_eq h hn, eventOf e (i := (cimm 1 10)) (d := []) (q := none) hp₁ (capSP e) rfl rfl, returnTrace_eq e _ hp₂ hsp]
  simp only [List.append_assoc]

theorem successTrace_eq {e m a c hi lo} (h : Ctx e m a c hi lo) (hn : count m a ≤ validatorLimit)
    (hc : sufficient m a) {s : CPU} (hs : SuccessState e m a c hi lo s) :
    successEvents e m a c hi lo s = canonicalTrace e m a c := by
  have hpJ : (successReturn s).pc = pcAt e 58 := by
    change s.pc + addr 10 = _
    rw [hs.pc, pcAdd]
  rw [successEvents, priorEvents, canonicalTrace, ite_eq_right (Nat.not_lt.mpr hn), ite_eq_right (Nat.not_lt.mpr hc),
    countTrace_eq h, capacityTrace_eq h hn, callTrace_eq h hn hc, eventOf e (i := (cjump 5)) (d := []) (q := none) hs.pc hs.sp rfl rfl,
    returnTrace_eq e _ hpJ hs.sp]
  simp only [List.append_assoc]

end

end Lantern.Proofs.RISCV64.lantern_zero_deltas
