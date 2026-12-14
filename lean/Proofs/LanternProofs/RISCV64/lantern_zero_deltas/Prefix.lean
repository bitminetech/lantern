import LanternProofs.RISCV64.lantern_zero_deltas.Context

namespace Lantern.Proofs.RISCV64.lantern_zero_deltas

open LeanRV64D LeanRV64D.Functions
open Lantern.Reference Lantern.Reference.ZeroDeltas Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail

noncomputable section

set_option maxHeartbeats 2300000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
attribute [local irreducible] count

theorem Reached.short {e m a c hi lo} (h : Ctx e m a c hi lo) {mS : SailMachine} {s : CPU} {evs : List Event}
    (hp : Reached e c hi lo mS s evs) (entry : Nat × BitVec 16 × instruction) (ht : entry ∈ shortInstructions)
    (hpc : s.pc = pcAt e entry.1) (hd : DataReady e.canRead s entry.2.2)
    (hn : instRet entry.2.2 = false) (hnc : instCall entry.2.2 = false)
    (hkeep : ∀ p, ¬stack e p → ¬writable m a p → (cpuStep s entry.2.2).mem p = s.mem p) :
    ∃ m', Reached e c hi lo m' (cpuStep s entry.2.2) (evs ++ [stepEvent false s entry.2.2]) :=
  hp.step h hn hnc (executeShort h.linked hp.ready ht hpc hd (by rw [hn]; simp)) hkeep

theorem Reached.wide {e m a c hi lo} (h : Ctx e m a c hi lo) {mS : SailMachine} {s : CPU} {evs : List Event}
    (hp : Reached e c hi lo mS s evs) (entry : Nat × BitVec 32 × instruction) (ht : entry ∈ wideInstructions)
    (hpc : s.pc = pcAt e entry.1) (hn : instRet entry.2.2 = false) (hnc : instCall entry.2.2 = false)
    (hkeep : ∀ p, ¬stack e p → ¬writable m a p → (cpuStep s entry.2.2).mem p = s.mem p) :
    ∃ m', Reached e c hi lo m' (cpuStep s entry.2.2) (evs ++ [stepEvent false s entry.2.2]) :=
  hp.step h hn hnc (executeWide h.linked hp.ready ht hpc) hkeep

abbrev sFrame (e : Env) := cpuStep e.cpu (caddi 0x30 2)
abbrev sSave (e : Env) := cpuStep (sFrame e) (csave 1 1)
abbrev sLoadCount (e : Env) := cpuStep (sSave e) (cload 0 2 4)
abbrev sOne (e : Env) := cpuStep (sLoadCount e) (cimm 1 13)
abbrev sLimit (e : Env) := cpuStep (sOne e) (cshift 40 13)
abbrev sCountCheck (e : Env) := cpuStep (sLimit e) (compare 40 13 12)

def countEvents (e : Env) : List Event :=
  [stepEvent false e.cpu (caddi 0x30 2), stepEvent false (sFrame e) (csave 1 1),
   stepEvent false (sSave e) (cload 0 2 4), stepEvent false (sLoadCount e) (cimm 1 13),
   stepEvent false (sOne e) (cshift 40 13), stepEvent false (sLimit e) (compare 40 13 12)]

theorem frameRegs (e : Env) :
    (sFrame e).reg 2#5 = frame e ∧ (sFrame e).reg 1#5 = e.cpu.reg 1#5 ∧
    (sFrame e).reg 10#5 = e.cpu.reg 10#5 ∧ (sFrame e).mem = e.cpu.mem := by
  change (cpuPut (cpuAdvance e.cpu 2) 2#5 (e.cpu.reg 2#5 + (-16#64))).reg 2#5 = frame e ∧
    (cpuPut (cpuAdvance e.cpu 2) 2#5 (e.cpu.reg 2#5 + (-16#64))).reg 1#5 = e.cpu.reg 1#5 ∧
    (cpuPut (cpuAdvance e.cpu 2) 2#5 (e.cpu.reg 2#5 + (-16#64))).reg 10#5 = e.cpu.reg 10#5 ∧
    (cpuPut (cpuAdvance e.cpu 2) 2#5 (e.cpu.reg 2#5 + (-16#64))).mem = e.cpu.mem
  simp only [regSame _ 2#5 _ (by decide), regOther _ 2#5 1#5 _ (by decide) (by decide),
    regOther _ 2#5 10#5 _ (by decide) (by decide), cpuAdvance_reg, cpuPut_mem, cpuAdvance_mem,
    frame, BitVec.sub_eq_add_neg, and_self]

theorem savedMem (e : Env) :
    (sSave e).mem = store64Mem e.cpu.mem (saveRA e) (e.cpu.reg 1#5) := by
  change store64Mem (sFrame e).mem ((sFrame e).reg 2#5 + 8#64) ((sFrame e).reg 1#5) = _
  rw [(frameRegs e).1, (frameRegs e).2.1, (frameRegs e).2.2.2]

theorem countWord {e m a c hi lo} (h : Ctx e m a c hi lo) :
    read64Mem (sSave e).mem (addr a.countPtr) = addr (count m a) := by
  have heq : u64At (sSave e).mem a.countPtr = u64At m a.countPtr := by
    apply AllZero.readLE_agree
    intro i hi
    have hcount : readable m a (addr (a.countPtr + i)) := Or.inl (by
      simpa only [Nat.add_zero, ← BitVec.ofNat_add] using addr_within_sub (off := 0) h.entry.countFits (by decide) hi)
    have hns : ¬stack e (addr (a.countPtr + i)) :=
      fun hs => (h.admissible.stackApart _ hs).2.1 hcount
    rw [savedMem]
    exact (stackWriteSafe h e.cpu 8 (by decide) _ _ hns).trans (h.admissible.memory _)
  rw [read64Mem_eq_ofNat_u64At _ _ h.entry.countFits, heq, count]

theorem regLoadedCount {e m a c hi lo} (h : Ctx e m a c hi lo) :
    (sLoadCount e).reg 12#5 = addr (count m a) := by
  change (cpuPut (cpuAdvance (sSave e) 2) 12#5
    (read64Mem (sSave e).mem ((sSave e).reg 10#5 + 0#64))).reg 12#5 = _
  rw [regSame _ 12#5 _ (by decide), BitVec.add_zero]
  have hx : (sSave e).reg 10#5 = (sFrame e).reg 10#5 := rfl
  rw [hx, (frameRegs e).2.2.1, h.argCount, countWord h]

theorem countPrefix {e m a c hi lo} (h : Ctx e m a c hi lo) :
    ∃ m', Reached e c hi lo m' (sCountCheck e) (countEvents e) := by
  have h₀ := h.start
  obtain ⟨m₁, h₁⟩ := (initial h).short h (0, 0x1141, caddi 0x30 2) (by simp [shortInstructions])
    h₀ (quietData rfl) rfl rfl (fun p _ _ => congrFun (frameRegs e).2.2.2 p)
  have hp₁ : (sFrame e).pc = pcAt e 2 := by
    change (cpuPut (cpuAdvance e.cpu 2) 2#5 _).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, h₀, pcAdd]
  have hd₁ : DataReady e.canRead (sFrame e) (csave 1 1) := by
    apply singleData (d := ⟨true, saveRA e, 8⟩)
    · change [DataAccess.mk true ((sFrame e).reg 2#5 + 8#64) 8] = _
      rw [(frameRegs e).1]
    · exact stackWordReady h 8 (by decide) (by decide)
  obtain ⟨m₂, h₂⟩ := h₁.short h (2, 0xe406, csave 1 1) (by simp [shortInstructions]) hp₁ hd₁ rfl rfl
    (by
      intro p hs _
      change (sSave e).mem p = (sFrame e).mem p
      rw [savedMem, (frameRegs e).2.2.2]
      exact stackWriteSafe h e.cpu 8 (by decide) _ _ hs)
  have hp₂ : (sSave e).pc = pcAt e 4 := by change (cpuAdvance (sFrame e) 2).pc = _; rw [cpuAdvance_pc, hp₁, pcAdd]
  have hd₂ : DataReady e.canRead (sSave e) (cload 0 2 4) := by
    apply singleData (d := ⟨false, addr a.countPtr, 8⟩)
    · change [DataAccess.mk false ((sFrame e).reg 10#5 + 0#64) 8] = _
      rw [(frameRegs e).2.2.1, h.argCount, BitVec.add_zero]
    · exact countReady h
  obtain ⟨m₃, h₃⟩ := h₂.short h (4, 0x6110, cload 0 2 4) (by simp [shortInstructions]) hp₂ hd₂ rfl rfl
    (fun p _ _ => by change (cpuPut (cpuAdvance (sSave e) 2) 12#5 _).mem p = _; rw [cpuPut_mem, cpuAdvance_mem])
  have hp₃ : (sLoadCount e).pc = pcAt e 6 := by
    change (cpuPut (cpuAdvance (sSave e) 2) 12#5 _).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, hp₂, pcAdd]
  obtain ⟨m₄, h₄⟩ := h₃.short h (6, 0x4685, cimm 1 13) (by simp [shortInstructions]) hp₃ (quietData rfl) rfl rfl
    (fun p _ _ => by change (cpuPut (cpuAdvance (sLoadCount e) 2) 13#5 _).mem p = _; rw [cpuPut_mem, cpuAdvance_mem])
  have hp₄ : (sOne e).pc = pcAt e 8 := by
    change (cpuPut (cpuAdvance (sLoadCount e) 2) 13#5 _).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, hp₃, pcAdd]
  obtain ⟨m₅, h₅⟩ := h₄.short h (8, 0x16a2, cshift 40 13) (by simp [shortInstructions]) hp₄ (quietData rfl) rfl rfl
    (fun p _ _ => by change (cpuPut (cpuAdvance (sOne e) 2) 13#5 _).mem p = _; rw [cpuPut_mem, cpuAdvance_mem])
  have hp₅ : (sLimit e).pc = pcAt e 10 := by
    change (cpuPut (cpuAdvance (sOne e) 2) 13#5 _).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, hp₄, pcAdd]
  obtain ⟨m₆, h₆⟩ := h₅.wide h (10, 0x02c6e463, compare 40 13 12) (by simp [wideInstructions]) hp₅ rfl rfl
    (fun p _ _ => by simp [cpuStep, Lantern.RISCV64.lantern_committee_cache_size.cpuStep]; split <;> rfl)
  exact ⟨m₆, h₆⟩

end

end Lantern.Proofs.RISCV64.lantern_zero_deltas
