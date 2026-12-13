import LanternProofs.RISCV64.lantern_can_builder_cover_bid.Blocks

/-! Saving the four pointer arguments and passing the local pending-balance
word to the linked callee. -/

namespace Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Reference (addr)

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

private theorem mem_pc_reg (s : CPU) (m : Lantern.Reference.Memory) (pc : Addr) (r : Reg) :
    ({ s with pc := pc, mem := m } : CPU).reg r = s.reg r := rfl

def saveArgsSites : List Site := [.saveState, .saveIndex, .saveBid, .saveOut, .clearOut]
def callArgsSites : List Site := [.argState, .argIndex, .argTemp]

local macro "reduceArgs" : tactic =>
  `(tactic| simp (config := {decide := true}) only [saveArgsSites, callArgsSites, blockReady, afterBlock, blockTrace,
    Site.encoding, Site.offset, lookupStart, Encoding.ins, CalleeTrace.cpuStep, Ins.mv, Ins.store, dataReady,
    cpuPut_pc, cpuAdvance_pc, cpuPut_mem, cpuAdvance_mem, cpuPut_reg, cpuAdvance_reg, CalleeTrace.mkEvent,
    CalleeTrace.dataAccessesAt, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
    BitVec.add_assoc, ← BitVec.ofNat_add, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl,
    show (0#5 : Reg) = 0 from rfl, BitVec.add_zero, ↓reduceIte])

theorem saveArgsReady {l : Placement} (p : Preset) (s : CPU)
    (hpc : s.pc = l.caller + 24#64) (hcode : CallerCodePlaced l p s.mem) (hwrite : alignRAM (s.reg 13#5)) :
    blockReady l p s saveArgsSites := by
  cases p <;> reduceArgs <;>
    simp (config := {decide := true}) only [hpc, BitVec.add_assoc, ← BitVec.ofNat_add, hcode, hwrite, and_self]

theorem saveArgsEffect {l : Placement} (p : Preset) (s : CPU) (hpc : s.pc = l.caller + 24#64) :
    let f := afterBlock p s saveArgsSites
    f.pc = l.caller + BitVec.ofNat 64 (lookupStart p false) ∧
    f.mem = store64Mem s.mem (s.reg 13#5) 0#64 ∧
    f.reg 9#5 = s.reg 10#5 ∧ f.reg 18#5 = s.reg 11#5 ∧
    f.reg 19#5 = s.reg 12#5 ∧ f.reg 20#5 = s.reg 13#5 ∧
    (∀ r, r ≠ 9#5 → r ≠ 18#5 → r ≠ 19#5 → r ≠ 20#5 → f.reg r = s.reg r) ∧
    (blockTrace p s saveArgsSites).flatMap Event.accesses = [⟨true, s.reg 13#5, 8⟩] ∧
    (blockTrace p s saveArgsSites).map Event.sp = List.replicate 5 (s.reg 2#5) := by
  dsimp only
  cases p <;> reduceArgs
  all_goals
    repeat' apply And.intro
    all_goals first
      | rfl
      | (simp (config := {decide := true}) only [hpc, lookupStart, BitVec.add_assoc, ← BitVec.ofNat_add]; done)
      | intro r h1 h2 h3 h4
        by_cases hz : r = (0 : Reg)
        · subst r; rfl
        · simp only [mem_pc_reg, cpuAdvance_reg, cpuPut_reg, hz, h1, h2, h3, h4, ↓reduceIte]


theorem callArgsReady {l : Placement} (p : Preset) (s : CPU)
    (hpc : s.pc = l.caller + BitVec.ofNat 64 (Site.offset p .argState))
    (hcode : CallerCodePlaced l p s.mem) :
    blockReady l p s callArgsSites := by
  cases p <;> reduceArgs <;>
    simp (config := {decide := true}) only [Site.offset, hpc, BitVec.add_assoc, ← BitVec.ofNat_add, hcode, and_self]

theorem callArgsEffect {l : Placement} (p : Preset) (s : CPU)
    (hpc : s.pc = l.caller + BitVec.ofNat 64 (Site.offset p .argState)) :
    let f := afterBlock p s callArgsSites
    f.pc = l.caller + BitVec.ofNat 64 (callOffset p) ∧ f.mem = s.mem ∧
    f.reg 10#5 = s.reg 9#5 ∧ f.reg 11#5 = s.reg 18#5 ∧ f.reg 12#5 = s.reg 2#5 ∧
    (∀ r, r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → f.reg r = s.reg r) ∧
    (blockTrace p s callArgsSites).flatMap Event.accesses = [] ∧
    (blockTrace p s callArgsSites).map Event.sp = List.replicate 3 (s.reg 2#5) := by
  dsimp only
  cases p <;> reduceArgs
  all_goals
    repeat' apply And.intro
    all_goals first
      | rfl
      | (simp (config := {decide := true}) only [hpc, callOffset, Site.offset, BitVec.add_assoc, ← BitVec.ofNat_add]; done)
      | intro r h1 h2 h3
        by_cases hz : r = (0 : Reg)
        · subst r; rfl
        · simp only [hz, h1, h2, h3, ↓reduceIte]


end Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid
