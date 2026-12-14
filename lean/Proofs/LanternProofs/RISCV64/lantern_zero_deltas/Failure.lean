import LanternProofs.RISCV64.lantern_zero_deltas.Publish

namespace Lantern.Proofs.RISCV64.lantern_zero_deltas

open LeanRV64D LeanRV64D.Functions
open Lantern.Reference Lantern.Reference.ZeroDeltas Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

noncomputable section

set_option maxHeartbeats 350000
set_option maxRecDepth 100000
attribute [local irreducible] count

def sBad (e : Env) := cpuStep (sCountCheck e) (wideAdd 70 0 10)
def sBadJoin (e : Env) := cpuStep (sBad e) (cjump 2)
def sShort (e : Env) := cpuStep (sCapacityCheck e) (cimm 1 10)

def invalidEvents (e : Env) :=
  countEvents e ++ [stepEvent false (sCountCheck e) (wideAdd 70 0 10), stepEvent false (sBad e) (cjump 2)] ++
    returnEvents (sBadJoin e)

def shortEvents (e : Env) :=
  priorEvents e ++ [stepEvent false (sCapacityCheck e) (cimm 1 10)] ++ returnEvents (sShort e)

theorem preservedExcluded (r : Nat) (hr : r ∈ lp64dPreservedRegs) :
    BitVec.ofNat 5 r ≠ 1#5 ∧ BitVec.ofNat 5 r ≠ 10#5 ∧ BitVec.ofNat 5 r ≠ 11#5 ∧
    BitVec.ofNat 5 r ≠ 12#5 ∧ BitVec.ofNat 5 r ≠ 13#5 ∧ BitVec.ofNat 5 r ≠ 14#5 ∧
    BitVec.ofNat 5 r ≠ 15#5 := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr <;>
    subst r <;> decide

theorem countSP (e : Env) : (sCountCheck e).reg 2#5 = frame e := by
  rw [countPreserves e 2#5 (by decide) (by decide), (frameRegs e).1]

theorem countOther (e : Env) (r : Nat) (hr : r ∈ lp64dPreservedRegs)
    (h₂ : BitVec.ofNat 5 r ≠ 2#5) : (sCountCheck e).reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
  obtain ⟨_, _, _, h₁₂, h₁₃, _, _⟩ := preservedExcluded r hr
  rw [countPreserves e _ h₁₂ h₁₃]
  change (prep e.cpu 2#5 _).reg (BitVec.ofNat 5 r) = _
  rw [reg_writeRegCpu_other _ h₂, cpuAdvance_reg]

theorem capacityOther (e : Env) (r : Nat) (hr : r ∈ lp64dPreservedRegs)
    (h₂ : BitVec.ofNat 5 r ≠ 2#5) : (sCapacityCheck e).reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
  obtain ⟨_, _, _, _, h₁₃, h₁₄, h₁₅⟩ := preservedExcluded r hr
  rw [capReg e _ h₁₃ h₁₄ h₁₅, countOther e r hr h₂]

theorem returnedFrom {e m a c hi lo} (h : Ctx e m a c hi lo) (s : CPU) (fS : SailMachine)
    (hsp : s.reg 2#5 = frame e)
    (hkeep : ∀ p, Within (saveRA e).toNat 8 p → s.mem p = (sSave e).mem p)
    (hpres : ∀ r ∈ lp64dPreservedRegs, BitVec.ofNat 5 r ≠ 2#5 →
      s.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    Returned e ⟨fS, sFinal s⟩ := by
  refine ⟨finalPC h s hsp hkeep, ?_⟩
  intro r hr
  by_cases hh : BitVec.ofNat 5 r = 2#5
  · rw [hh]
    exact finalSP e s hsp
  · rw [finalReg s _ (preservedExcluded r hr).1 hh]
    exact hpres r hr hh

theorem sBadJoinMem (e : Env) : (sBadJoin e).mem = (sBad e).mem := by
  simp only [sBadJoin, cpuStep]

theorem sBadJoinReg (e : Env) (r : Reg) : (sBadJoin e).reg r = (sBad e).reg r := by
  simp only [sBadJoin, cpuStep, CPU.reg]

theorem invalidMem (e : Env) : (sBadJoin e).mem = (sSave e).mem := by
  rw [sBadJoinMem]
  change (prepWide (sCountCheck e) 10#5 ((sCountCheck e).reg 0#5 + 70#64)).mem = _
  rw [cpuPut_mem, cpuAdvance_mem, countMem]

theorem shortMem (e : Env) : (sShort e).mem = (sSave e).mem := by
  change (prep (sCapacityCheck e) 10#5 _).mem = _
  rw [cpuPut_mem, cpuAdvance_mem, capMem]

theorem invalidReg (e : Env) (r : Reg) (hr : r ≠ 10#5) :
    (sBadJoin e).reg r = (sCountCheck e).reg r := by
  rw [sBadJoinReg]
  change (prepWide (sCountCheck e) 10#5 ((sCountCheck e).reg 0#5 + 70#64)).reg r = _
  rw [reg_writeRegCpu_other _ hr, cpuAdvance_reg]

theorem shortReg (e : Env) (r : Reg) (hr : r ≠ 10#5) :
    (sShort e).reg r = (sCapacityCheck e).reg r := by
  change (prep (sCapacityCheck e) 10#5 _).reg r = _
  rw [reg_writeRegCpu_other _ hr, cpuAdvance_reg]

theorem savedOutside {e m a c hi lo} (h : Ctx e m a c hi lo) (p : Address) (hp : ¬stack e p) :
    (sSave e).mem p = m p := by
  rw [savedMem]
  exact (stackWriteSafe h e.cpu 8 (by decide) (e.cpu.reg 1#5) p hp).trans (h.admissible.memory p)

theorem invalidRun {e m a c hi lo} (h : Ctx e m a c hi lo) (hn : validatorLimit < count m a) :
    ∃ fS, Walk e.canRead false e.sail e.cpu fS (sFinal (sBadJoin e)) (invalidEvents e) ∧
      SystemRegistersAgree e.sail fS ∧ Returned e ⟨fS, sFinal (sBadJoin e)⟩ := by
  obtain ⟨mC, hC⟩ := countPrefix h
  have hp₁ : (sCountCheck e).pc = pcAt e 50 := by rw [countPC h, ite_eq_left hn]
  obtain ⟨m₁, h₁⟩ := hC.wide h (50, 0x04600513, wideAdd 70 0 10) (by simp [wideInstructions]) hp₁
    rfl rfl (fun p _ _ => by
      change (prepWide (sCountCheck e) 10#5 _).mem p = _
      rw [cpuPut_mem, cpuAdvance_mem])
  change Reached e c hi lo m₁ (sBad e) _ at h₁
  have hp₂ : (sBad e).pc = pcAt e 54 := by
    change (prepWide (sCountCheck e) 10#5 _).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, hp₁, pcAdd]
  obtain ⟨m₂, h₂⟩ := h₁.short h (54, 0xa011, cjump 2) (by simp [shortInstructions]) hp₂
    (quietData rfl) rfl rfl (fun _ _ _ => rfl)
  change Reached e c hi lo m₂ (sBadJoin e) _ at h₂
  have hp₃ : (sBadJoin e).pc = pcAt e 58 := by
    change (sBad e).pc + addr 4 = _
    rw [hp₂, pcAdd]
  have hsp : (sBadJoin e).reg 2#5 = frame e := (invalidReg e 2#5 (by decide)).trans (countSP e)
  have hkeep : ∀ p, Within (saveRA e).toNat 8 p → (sBadJoin e).mem p = (sSave e).mem p :=
    fun p _ => congrFun (invalidMem e) p
  obtain ⟨fS, hw, hs⟩ := returnSuffix h h₂.ready hp₃ hsp hkeep
  refine ⟨fS, ?_, h₂.system.trans hs, returnedFrom h _ _ hsp hkeep ?_⟩
  · simpa only [invalidEvents, List.append_assoc, List.cons_append, List.nil_append] using h₂.compose hw
  · intro r hr hne
    rw [invalidReg e _ (preservedExcluded r hr).2.1, countOther e r hr hne]

theorem shortRun {e m a c hi lo} (h : Ctx e m a c hi lo) (hn : count m a ≤ validatorLimit)
    (hc : a.extent < required m a) :
    ∃ fS, Walk e.canRead false e.sail e.cpu fS (sFinal (sShort e)) (shortEvents e) ∧
      SystemRegistersAgree e.sail fS ∧ Returned e ⟨fS, sFinal (sShort e)⟩ := by
  obtain ⟨mC, hC⟩ := countPrefix h
  obtain ⟨mCap, hCap⟩ := capacityPrefix h hn hC
  have hp₁ : (sCapacityCheck e).pc = pcAt e 56 := by rw [capacityPC h hn, ite_eq_left hc]
  obtain ⟨m₁,h₁⟩ := hCap.short h (56, 0x4505, cimm 1 10) (by simp [shortInstructions]) hp₁
    (quietData rfl) rfl rfl (fun p _ _ => by
      change (prep (sCapacityCheck e) 10#5 _).mem p = _
      rw [cpuPut_mem, cpuAdvance_mem])
  change Reached e c hi lo m₁ (sShort e) _ at h₁
  have hp₂ : (sShort e).pc = pcAt e 58 := by
    change (prep (sCapacityCheck e) 10#5 _).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, hp₁, pcAdd]
  have hsp : (sShort e).reg 2#5 = frame e := (shortReg e 2#5 (by decide)).trans (capSP e)
  have hkeep : ∀ p, Within (saveRA e).toNat 8 p → (sShort e).mem p = (sSave e).mem p :=
    fun p _ => congrFun (shortMem e) p
  obtain ⟨fS, hw, hs⟩ := returnSuffix h h₁.ready hp₂ hsp hkeep
  refine ⟨fS, h₁.compose hw, h₁.system.trans hs, returnedFrom h _ _ hsp hkeep ?_⟩
  intro r hr hne
  rw [shortReg e _ (preservedExcluded r hr).2.1, capacityOther e r hr hne]

end

end Lantern.Proofs.RISCV64.lantern_zero_deltas
