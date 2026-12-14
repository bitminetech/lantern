import LanternProofs.RISCV64.lantern_zero_deltas.Publish

namespace Lantern.Proofs.RISCV64.lantern_zero_deltas

open LeanRV64D LeanRV64D.Functions
open Lantern.Reference Lantern.Reference.ZeroDeltas Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail

noncomputable section

set_option maxHeartbeats 500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
attribute [local irreducible] count

theorem publishSteps {e m a c hi lo} (h : Ctx e m a c hi lo) (hc : sufficient m a)
    {mS : SailMachine} {evs : List Event}
    (hr : Reached e c hi lo mS (sCapacityCheck e) evs) (hp₀ : (sCapacityCheck e).pc = pcAt e 28) :
    ∃ m', Reached e c hi lo m' (sCountSaved e) (evs ++ (callEvents e hi lo).take 3) ∧
      (sOffsetSaved e).pc = pcAt e 32 := by
  obtain ⟨m₁,h₁⟩ := hr.short h (28, 0x4761, cimm 24 14) (by simp [shortInstructions]) hp₀
    (quietData rfl) rfl rfl (fun p _ _ => by
      change (prep (sCapacityCheck e) 14#5 24#64).mem p = _
      rw [cpuPut_mem, cpuAdvance_mem])
  change Reached e c hi lo m₁ (sOffset e) _ at h₁
  have hp₁ : (sOffset e).pc = pcAt e 30 := by
    change (prep (sCapacityCheck e) 14#5 24#64).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, hp₀, pcAdd]
  have hd₁ : DataReady e.canRead (sOffset e) (cstore 1 3 6) := by
    apply singleData (d := ⟨true, addr (a.list + 8), 8⟩)
    · change [DataAccess.mk true ((sOffset e).reg 11#5 + 8#64) 8] = _
      rw [(afterOffsetReg h).1, show addr a.list + 8#64 = addr (a.list + 8) from addr_add a.list 8]
    · exact outputWordReady h hc 8 (by decide) (by decide)
  obtain ⟨m₂,h₂⟩ := h₁.short h (30, 0xe598, cstore 1 3 6) (by simp [shortInstructions]) hp₁ hd₁ rfl rfl
    (by
      intro p _ hp
      change (sOffsetSaved e).mem p = (prep (sCapacityCheck e) 14#5 24#64).mem p
      rw [publishOffsetMem h, cpuPut_mem, cpuAdvance_mem, capMem]
      exact wroteOnlyList h.entry hc _ 8 (by decide) _ _ hp)
  change Reached e c hi lo m₂ (sOffsetSaved e) _ at h₂
  have hp₂ : (sOffsetSaved e).pc = pcAt e 32 := by
    change (cpuAdvance (sOffset e) 2).pc = _
    rw [cpuAdvance_pc, hp₁, pcAdd]
  have hd₂ : DataReady e.canRead (sOffsetSaved e) (cstore 2 3 4) := by
    apply singleData (d := ⟨true, addr (a.list + 16), 8⟩)
    · change [DataAccess.mk true ((sOffsetSaved e).reg 11#5 + 16#64) 8] = _
      rw [sOffsetSavedReg, (afterOffsetReg h).1,
        show addr a.list + 16#64 = addr (a.list + 16) from addr_add a.list 16]
    · exact outputWordReady h hc 16 (by decide) (by decide)
  obtain ⟨m₃,h₃⟩ := h₂.short h (32, 0xe990, cstore 2 3 4) (by simp [shortInstructions]) hp₂ hd₂ rfl rfl
    (by
      intro p _ hp
      change (sCountSaved e).mem p = (sOffsetSaved e).mem p
      rw [publishCountMem h, publishOffsetMem h]
      exact wroteOnlyList h.entry hc _ 16 (by decide) _ _ hp)
  change Reached e c hi lo m₃ (sCountSaved e) _ at h₃
  refine ⟨m₃, ?_, hp₂⟩
  simpa only [callEvents, List.take_succ_cons, List.take_zero, List.append_assoc,
    List.nil_append, List.cons_append] using h₃

theorem stageLength {e m a c hi lo} (h : Ctx e m a c hi lo)
    {m₂ : SailMachine} {evs : List Event}
    (h₂ : Reached e c hi lo m₂ (sCountSaved e) evs) (hp₂ : (sOffsetSaved e).pc = pcAt e 32) :
    ∃ m', Reached e c hi lo m' (sLengthSaved e)
      (evs ++ [stepEvent false (sCountSaved e) (csave 0 13)]) ∧
      (sLengthSaved e).pc = pcAt e 36 := by
  have hp₃ : (sCountSaved e).pc = pcAt e 34 := by
    change (cpuAdvance (sOffsetSaved e) 2).pc = _
    rw [cpuAdvance_pc, hp₂, pcAdd]
  have hd₃ : DataReady e.canRead (sCountSaved e) (csave 0 13) := by
    apply singleData (d := ⟨true, frame e, 8⟩)
    · change [DataAccess.mk true ((sCountSaved e).reg 2#5 + 0#64) 8] = _
      rw [stagedSP, BitVec.add_zero]
    · simpa only [show addr 0 = 0#64 from rfl, BitVec.add_zero] using stackWordReady h 0 (by decide) (by decide)
  obtain ⟨m₄,h₄⟩ := h₂.short h (34, 0xe036, csave 0 13) (by simp [shortInstructions]) hp₃ hd₃ rfl rfl
    (by
      intro p hp _
      change (sLengthSaved e).mem p = (sCountSaved e).mem p
      rw [stagedMemory h, publishCountMem h]
      have hw := stackWriteSafe h (sCountSaved e) 0 (by decide) (addr (8 * count m a)) p hp
      rw [publishCountMem h] at hw
      simpa only [show addr 0 = 0#64 from rfl, BitVec.add_zero] using hw)
  change Reached e c hi lo m₄ (sLengthSaved e) _ at h₄
  have hp₄ : (sLengthSaved e).pc = pcAt e 36 := by
    change (cpuAdvance (sCountSaved e) 2).pc = _
    rw [cpuAdvance_pc, hp₃, pcAdd]
  exact ⟨m₄,h₄,hp₄⟩

theorem prepareArguments {e m a c hi lo} (h : Ctx e m a c hi lo)
    {m₂ : SailMachine} {evs : List Event}
    (h₂ : Reached e c hi lo m₂ (sCountSaved e) evs) (hp₂ : (sOffsetSaved e).pc = pcAt e 32) :
    ∃ m', Reached e c hi lo m' (sArg1 e) (evs ++ ((callEvents e hi lo).drop 3).take 3) ∧
      (sArg0 e).pc = pcAt e 38 := by
  obtain ⟨m₄,h₄,hp₄⟩ := stageLength h h₂ hp₂
  obtain ⟨m₅,h₅⟩ := h₄.short h (36, 0x850a, cmove 10 2) (by simp [shortInstructions]) hp₄ (quietData rfl) rfl rfl
    (fun p _ _ => by change (prep (sLengthSaved e) 10#5 _).mem p = _; rw [cpuPut_mem, cpuAdvance_mem])
  change Reached e c hi lo m₅ (sArg0 e) _ at h₅
  have hp₅ : (sArg0 e).pc = pcAt e 38 := by
    change (prep (sLengthSaved e) 10#5 _).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, hp₄, pcAdd]
  obtain ⟨m₆,h₆⟩ := h₅.short h (38, 0x05e1, caddi 24 11) (by simp [shortInstructions]) hp₅ (quietData rfl) rfl rfl
    (fun p _ _ => by change (prep (sArg0 e) 11#5 _).mem p = _; rw [cpuPut_mem, cpuAdvance_mem])
  change Reached e c hi lo m₆ (sArg1 e) _ at h₆
  refine ⟨m₆, ?_, hp₅⟩
  simpa only [callEvents, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
    List.append_assoc, List.nil_append, List.cons_append] using h₆

theorem prepareTarget {e m a c hi lo} (h : Ctx e m a c hi lo)
    {m₆ : SailMachine} {evs : List Event}
    (h₆ : Reached e c hi lo m₆ (sArg1 e) evs) (hp₅ : (sArg0 e).pc = pcAt e 38) :
    ∃ m', Reached e c hi lo m' (sAuipc e hi) (evs ++ [stepEvent false (sArg1 e) (auipcInst hi)]) ∧
      (sAuipc e hi).pc = pcAt e 44 ∧ (sArg1 e).pc = pcAt e 40 := by
  have hp₆ : (sArg1 e).pc = pcAt e 40 := by
    change (prep (sArg0 e) 11#5 _).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, hp₅, pcAdd]
  obtain ⟨m₇,h₇⟩ := h₆.step h (i := auipcInst hi) rfl rfl (executeAuipc h.linked h₆.ready hp₆)
    (fun p _ _ => by change (prepWide (sArg1 e) 1#5 _).mem p = _; rw [cpuPut_mem, cpuAdvance_mem])
  change Reached e c hi lo m₇ (sAuipc e hi) _ at h₇
  have hp₇ : (sAuipc e hi).pc = pcAt e 44 := by
    change (prepWide (sArg1 e) 1#5 _).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, hp₆, pcAdd]
  exact ⟨m₇,h₇,hp₇,hp₆⟩

theorem callPreparation {e m a c hi lo} (h : Ctx e m a c hi lo) (hn : count m a ≤ validatorLimit)
    (hc : sufficient m a) {mS : SailMachine}
    (hr : Reached e c hi lo mS (sCapacityCheck e) (priorEvents e)) :
    ∃ m', Reached e c hi lo m' (sAuipc e hi) (priorEvents e ++ (callEvents e hi lo).take 7) ∧
      (sAuipc e hi).pc = pcAt e 44 ∧ (sArg1 e).pc = pcAt e 40 := by
  have hp₀ : (sCapacityCheck e).pc = pcAt e 28 := by
    rw [capacityPC h hn, ite_eq_right (Nat.not_lt.mpr hc)]
  obtain ⟨m₁,h₁,hp₁⟩ := publishSteps h hc hr hp₀
  obtain ⟨_,h₂,hp₂⟩ := prepareArguments h h₁ hp₁
  obtain ⟨m₃,h₃,hp₃,hp₄⟩ := prepareTarget h h₂ hp₂
  refine ⟨m₃,?_,hp₃,hp₄⟩
  simpa only [callEvents, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
    List.append_assoc, List.nil_append, List.cons_append] using h₃

end

end Lantern.Proofs.RISCV64.lantern_zero_deltas
