import LanternProofs.RISCV64.lantern_zero_deltas.Return

namespace Lantern.Proofs.RISCV64.lantern_zero_deltas

open LeanRV64D LeanRV64D.Functions
open Lantern.Reference Lantern.Reference.ZeroDeltas Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail

noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
attribute [local irreducible] count

theorem capReg (e : Env) (r : Reg) (h₁ : r ≠ 13#5) (h₂ : r ≠ 14#5) (h₃ : r ≠ 15#5) :
    (sCapacityCheck e).reg r = (sCountCheck e).reg r := by
  rw [cmpRegs]
  change (prep (prepWide (prepWide (sCountCheck e) 13#5 _) 14#5 _) 15#5 _).reg r = _
  simp only [reg_writeRegCpu_other _ h₃, reg_writeRegCpu_other _ h₂, reg_writeRegCpu_other _ h₁,
    cpuAdvance_reg]

theorem capList {e m a c hi lo} (h : Ctx e m a c hi lo) :
    (sCapacityCheck e).reg 11#5 = addr a.list := by
  rw [cmpRegs]
  change (prep (sRequired e) 15#5 _).reg 11#5 = _
  rw [reg_writeRegCpu_other _ (show (11#5) ≠ 15#5 by decide), cpuAdvance_reg, listReg h]

theorem capCount {e m a c hi lo} (h : Ctx e m a c hi lo) :
    (sCapacityCheck e).reg 12#5 = addr (count m a) := by
  rw [capReg e 12#5 (by decide) (by decide) (by decide), countReg h]

theorem capBytes {e m a c hi lo} (h : Ctx e m a c hi lo) :
    (sCapacityCheck e).reg 13#5 = addr (8 * count m a) := by
  rw [cmpRegs]
  change (prep (prepWide (sByteCount e) 14#5 _) 15#5 _).reg 13#5 = _
  rw [reg_writeRegCpu_other _ (show (13#5) ≠ 15#5 by decide), cpuAdvance_reg,
    reg_writeRegCpu_other _ (show (13#5) ≠ 14#5 by decide), cpuAdvance_reg, byteCountRegister h]

theorem capSP (e : Env) : (sCapacityCheck e).reg 2#5 = frame e := by
  rw [capReg e 2#5 (by decide) (by decide) (by decide), countPreserves e 2#5 (by decide) (by decide), (frameRegs e).1]

theorem capMem (e : Env) : (sCapacityCheck e).mem = (sSave e).mem := by
  rw [cmpMem]
  change (prep (prepWide (prepWide (sCountCheck e) 13#5 _) 14#5 _) 15#5 _).mem = _
  simp only [cpuPut_mem, cpuAdvance_mem, countMem]

def sOffset (e : Env) := cpuStep (sCapacityCheck e) (cimm 24 14)
def sOffsetSaved (e : Env) := cpuStep (sOffset e) (cstore 1 3 6)
def sCountSaved (e : Env) := cpuStep (sOffsetSaved e) (cstore 2 3 4)
def sLengthSaved (e : Env) := cpuStep (sCountSaved e) (csave 0 13)
def sArg0 (e : Env) := cpuStep (sLengthSaved e) (cmove 10 2)
def sArg1 (e : Env) := cpuStep (sArg0 e) (caddi 24 11)
def sAuipc (e : Env) (hi : BitVec 20) := cpuStep (sArg1 e) (auipcInst hi)
def sCallee (e : Env) (hi : BitVec 20) (lo : BitVec 12) := cpuStep (sAuipc e hi) (jalrInst lo)


theorem addr_add (p k : Nat) : addr p + addr k = addr (p + k) :=
  (BitVec.ofNat_add _ _).symm

theorem sOffsetSavedReg (e : Env) (r : Reg) : (sOffsetSaved e).reg r = (sOffset e).reg r := by
  simp only [sOffsetSaved, cpuStep, CPU.reg]

theorem sCountSavedReg (e : Env) (r : Reg) :
    (sCountSaved e).reg r = (sOffsetSaved e).reg r := by
  simp only [sCountSaved, cpuStep, CPU.reg]

theorem sLengthSavedReg (e : Env) (r : Reg) :
    (sLengthSaved e).reg r = (sCountSaved e).reg r := by
  simp only [sLengthSaved, cpuStep, CPU.reg]

theorem sOffsetMem (e : Env) : (sOffset e).mem = (sCapacityCheck e).mem := by
  change (prep (sCapacityCheck e) 14#5 24#64).mem = _
  rw [cpuPut_mem, cpuAdvance_mem]

theorem sOffsetSavedMem (e : Env) :
    (sOffsetSaved e).mem =
      store64Mem (sOffset e).mem ((sOffset e).reg 11#5 + 8#64) ((sOffset e).reg 14#5) := by
  simp only [sOffsetSaved, cpuStep]
  rfl

theorem sCountSavedMem (e : Env) :
    (sCountSaved e).mem =
      store64Mem (sOffsetSaved e).mem ((sOffsetSaved e).reg 11#5 + 16#64) ((sOffsetSaved e).reg 12#5) := by
  simp only [sCountSaved, cpuStep]
  rfl

theorem sLengthSavedMem (e : Env) :
    (sLengthSaved e).mem = store64Mem (sCountSaved e).mem ((sCountSaved e).reg 2#5)
      ((sCountSaved e).reg 13#5) := by
  simp only [sLengthSaved, csave, cpuStep, show (BitVec.append (0 : BitVec 6) 0#3).zeroExtend 64 = 0#64 from rfl,
    BitVec.add_zero]
  exact congrArg (fun r => store64Mem (sCountSaved e).mem ((sCountSaved e).reg 2#5) ((sCountSaved e).reg r))
    (show (13 : BitVec 5) = 13#5 from rfl)

theorem sArg0Reg (e : Env) (r : Reg) (hr : r ≠ 10#5) :
    (sArg0 e).reg r = (sLengthSaved e).reg r := by
  change (prep (sLengthSaved e) 10#5 ((sLengthSaved e).reg 2#5)).reg r = _
  rw [reg_writeRegCpu_other _ hr, cpuAdvance_reg]

theorem sArg1Reg (e : Env) (r : Reg) (hr : r ≠ 11#5) :
    (sArg1 e).reg r = (sArg0 e).reg r := by
  change (prep (sArg0 e) 11#5 ((sArg0 e).reg 11#5 + 24#64)).reg r = _
  rw [reg_writeRegCpu_other _ hr, cpuAdvance_reg]

theorem sAuipcReg (e : Env) (hi : BitVec 20) (r : Reg) (hr : r ≠ 1#5) :
    (sAuipc e hi).reg r = (sArg1 e).reg r := by
  change (prepWide (sArg1 e) 1#5 ((sArg1 e).pc + (hi.append 0#12).signExtend 64)).reg r = _
  rw [reg_writeRegCpu_other _ hr, cpuAdvance_reg]

abbrev publishOffset (e : Env) (a : Args) :=
  store64Mem (sSave e).mem (addr (a.list + 8)) 24#64
abbrev publishCount (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  store64Mem (publishOffset e a) (addr (a.list + 16)) (addr (count m a))
abbrev stagedMem (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  store64Mem (publishCount e m a) (frame e) (addr (8 * count m a))

theorem fitsWord {m a} (he : Entry m a) (hc : sufficient m a) {off : Nat} (hoff : off + 8 ≤ 24) :
    Fits (a.list + off) 8 := by
  have hlist := he.listFits
  unfold Fits at hlist ⊢
  unfold sufficient required at hc
  omega

theorem wordInList {m a} (hc : sufficient m a) {off : Nat} (hoff : off + 8 ≤ 24)
    {p : Address} (hp : Within (a.list + off) 8 p) : writable m a p := by
  unfold writable
  unfold Within at hp ⊢
  unfold sufficient required at hc
  omega

theorem outputWordReady {e m a c hi lo} (h : Ctx e m a c hi lo) (hc : sufficient m a)
    (off : Nat) (ho : off + 8 ≤ 24) (ha : off % 8 = 0) :
    RAMWindow (addr (a.list + off)) 8 ∧ (addr (a.list + off)).toNat % 8 = 0 ∧
      canReadSpan e.canRead (addr (a.list + off)) 8 = true := by
  have hla := h.entry.listAligned
  exact wordReady h (fitsWord h.entry hc ho) (by omega)
    (fun p hp => (h.admissible.writePerm _ (wordInList hc ho hp)).1)

theorem wroteOnlyList {m a} (he : Entry m a) (hc : sufficient m a) (before : Lantern.Reference.Memory)
    (off : Nat) (ho : off + 8 ≤ 24) (v : Addr) (p : Address) (hp : ¬writable m a p) :
    store64Mem before (addr (a.list + off)) v p = before p :=
  store64Mem_outside before _ v (fitsWord he hc ho) p (fun q => hp (wordInList hc ho q))

theorem afterOffsetReg {e m a c hi lo} (h : Ctx e m a c hi lo) :
    (sOffset e).reg 11#5 = addr a.list ∧ (sOffset e).reg 14#5 = 24#64 := by
  change (prep (sCapacityCheck e) 14#5 24#64).reg 11#5 = _ ∧
    (prep (sCapacityCheck e) 14#5 24#64).reg 14#5 = _
  simp only [reg_writeRegCpu_other _ (show (11#5) ≠ 14#5 by decide), cpuAdvance_reg,
    regSame _ 14#5 _ (by decide), capList h, and_self]

theorem publishOffsetMem {e m a c hi lo} (h : Ctx e m a c hi lo) :
    (sOffsetSaved e).mem = publishOffset e a := by
  rw [sOffsetSavedMem, sOffsetMem, capMem, (afterOffsetReg h).1, (afterOffsetReg h).2]
  exact congrArg (fun p => store64Mem (sSave e).mem p 24#64) (addr_add a.list 8)

theorem sOffsetReg (e : Env) (r : Reg) (hr : r ≠ 14#5) :
    (sOffset e).reg r = (sCapacityCheck e).reg r := by
  change (prep (sCapacityCheck e) 14#5 24#64).reg r = _
  rw [reg_writeRegCpu_other _ hr, cpuAdvance_reg]

theorem publishCountMem {e m a c hi lo} (h : Ctx e m a c hi lo) :
    (sCountSaved e).mem = publishCount e m a := by
  rw [sCountSavedMem, publishOffsetMem h, sOffsetSavedReg, sOffsetSavedReg,
    (afterOffsetReg h).1, sOffsetReg e 12#5 (by decide), capCount h]
  exact congrArg (fun p => store64Mem (publishOffset e a) p (addr (count m a))) (addr_add a.list 16)

theorem stagedSP (e : Env) : (sCountSaved e).reg 2#5 = frame e := by
  rw [sCountSavedReg, sOffsetSavedReg, sOffsetReg e 2#5 (by decide), capSP]

theorem stagedBytes {e m a c hi lo} (h : Ctx e m a c hi lo) :
    (sCountSaved e).reg 13#5 = addr (8 * count m a) := by
  rw [sCountSavedReg, sOffsetSavedReg, sOffsetReg e 13#5 (by decide), capBytes h]

theorem stagedList {e m a c hi lo} (h : Ctx e m a c hi lo) :
    (sLengthSaved e).reg 11#5 = addr a.list := by
  rw [sLengthSavedReg, sCountSavedReg, sOffsetSavedReg, (afterOffsetReg h).1]

theorem stagedMemory {e m a c hi lo} (h : Ctx e m a c hi lo) :
    (sLengthSaved e).mem = stagedMem e m a := by
  rw [sLengthSavedMem, publishCountMem h, stagedSP, stagedBytes h]

theorem callSP (e : Env) (hi : BitVec 20) : (sAuipc e hi).reg 2#5 = frame e := by
  rw [sAuipcReg e hi 2#5 (by decide), sArg1Reg e 2#5 (by decide), sArg0Reg e 2#5 (by decide),
    sLengthSavedReg, stagedSP]

theorem callLen {e m a c hi lo} (_h : Ctx e m a c hi lo) :
    (sAuipc e hi).reg 10#5 = frame e := by
  rw [sAuipcReg e hi 10#5 (by decide), sArg1Reg e 10#5 (by decide)]
  change (prep (sLengthSaved e) 10#5 ((sLengthSaved e).reg 2#5)).reg 10#5 = _
  rw [regSame _ 10#5 _ (by decide), sLengthSavedReg, stagedSP]

theorem callDst {e m a c hi lo} (h : Ctx e m a c hi lo) :
    (sAuipc e hi).reg 11#5 = addr (a.list + 24) := by
  rw [sAuipcReg e hi 11#5 (by decide)]
  change (prep (sArg0 e) 11#5 ((sArg0 e).reg 11#5 + 24#64)).reg 11#5 = _
  rw [regSame _ 11#5 _ (by decide), sArg0Reg e 11#5 (by decide), stagedList h]
  exact addr_add a.list 24

theorem callMem {e m a c hi lo} (h : Ctx e m a c hi lo) :
    (sAuipc e hi).mem = stagedMem e m a := by
  change (prepWide (sArg1 e) 1#5 ((sArg1 e).pc + (hi.append 0#12).signExtend 64)).mem = _
  rw [cpuPut_mem, cpuAdvance_mem]
  change (prep (sArg0 e) 11#5 ((sArg0 e).reg 11#5 + 24#64)).mem = _
  rw [cpuPut_mem, cpuAdvance_mem]
  change (prep (sLengthSaved e) 10#5 ((sLengthSaved e).reg 2#5)).mem = _
  rw [cpuPut_mem, cpuAdvance_mem, stagedMemory h]

def callEvents (e : Env) (hi : BitVec 20) (lo : BitVec 12) : List Event :=
  [stepEvent false (sCapacityCheck e) (cimm 24 14),
   stepEvent false (sOffset e) (cstore 1 3 6), stepEvent false (sOffsetSaved e) (cstore 2 3 4),
   stepEvent false (sCountSaved e) (csave 0 13), stepEvent false (sLengthSaved e) (cmove 10 2),
   stepEvent false (sArg0 e) (caddi 24 11), stepEvent false (sArg1 e) (auipcInst hi),
   stepEvent false (sAuipc e hi) (jalrInst lo)]

def priorEvents (e : Env) := countEvents e ++ capacityEvents e

end

end Lantern.Proofs.RISCV64.lantern_zero_deltas
