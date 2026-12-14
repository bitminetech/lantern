import LanternProofs.RISCV64.lantern_can_builder_cover_bid.Blocks

/-! The emitted postcall branch, checked deposit addition, balance and bid
comparisons, and the three return status instructions. -/

namespace Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Reference (addr Memory)
open Lantern.Reference.CanBuilderCoverBid (minDepositAmount builderBalanceOffset)

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

def statusSite : Epilogue → Site
  | .returned => .statusOk
  | .overflow => .statusOverflow
  | .invalidIndex => .statusInvalidIndex

def exitCode : Epilogue → Addr
  | .returned => 0#64
  | .overflow => 4#64
  | .invalidIndex => 31#64

def depositSites : List Site :=
  [.builderBalance, .pendingBalance, .minimumUpper, .minimumLower, .addPending, .sumOverflow]

def coverSites : List Site :=
  [.remaining, .bidLoad, .compareBid, .coverBool, .writeOut]

private theorem pc_reg (s : CPU) (pc : Addr) (r : Reg) :
    ({s with pc := pc} : CPU).reg r = s.reg r := rfl

private theorem mem_pc_reg (s : CPU) (pc : Addr) (m : Memory) (r : Reg) :
    ({ s with pc := pc, mem := m } : CPU).reg r = s.reg r := rfl

private theorem addrAddZero (a : Addr) : a + (0 : BitVec 64) = a := BitVec.add_zero a
private theorem addrAddZeroNat (a : Addr) : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a
private theorem addrAddZeroSlot (a : Addr) :
    a + (((0#6 : BitVec 6) +++ 0#3).zeroExtend 64) = a := BitVec.add_zero a
private theorem addrAddZeroImm (a : Addr) :
    a + (0#12 : BitVec 12).signExtend 64 = a := BitVec.add_zero a

local macro "reduceDecision" : tactic =>
  `(tactic| (
    simp (config := {decide := true}) only [statusSite, exitCode, depositSites, coverSites, blockReady, afterBlock,
      blockTrace, Site.encoding, Site.offset, epilogueOffset, lookupStart, Encoding.ins, CalleeTrace.cpuStep,
      Ins.cbnez, Ins.branch, Ins.load, Ins.lui, Ins.aluI, Ins.cadd, Ins.aluR, Ins.store, Ins.li, loadSlot, dataReady,
      cpuPut_pc, cpuAdvance_pc, cpuPut_mem, cpuAdvance_mem, cpuPut_reg, cpuAdvance_reg, pc_reg,
      CalleeTrace.mkEvent, CalleeTrace.dataAccessesAt, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.nil_append, List.map_cons, List.map_nil, List.replicate_succ, List.replicate_zero, BitVec.add_assoc,
      addrAddZeroSlot, addrAddZeroImm, addrAddZeroNat, addrAddZero, ← BitVec.ofNat_add, ↓reduceIte, true_and, and_true]))

theorem statusReady {l : Placement} (p : Preset) (s : CPU) (exit : Epilogue)
    (hpc : s.pc = l.caller + BitVec.ofNat 64 ((statusSite exit).offset p))
    (hcode : CallerCodePlaced l p s.mem) : blockReady l p s [statusSite exit] := by
  cases p <;> cases exit <;> exact ⟨hpc, hcode, trivial, trivial⟩

theorem statusEffect {l : Placement} (p : Preset) (s : CPU) (exit : Epilogue)
    (hpc : s.pc = l.caller + BitVec.ofNat 64 ((statusSite exit).offset p)) :
    let f := afterBlock p s [statusSite exit]
    f.pc = l.caller + BitVec.ofNat 64 (epilogueOffset p exit) ∧
    f.mem = s.mem ∧ f.reg 10#5 = exitCode exit ∧
    (∀ r, r ≠ 10#5 → f.reg r = s.reg r) ∧
    (blockTrace p s [statusSite exit]).flatMap Event.accesses = [] ∧
    (blockTrace p s [statusSite exit]).map Event.sp = [s.reg 2#5] := by
  dsimp only
  cases p <;> cases exit
  all_goals
    refine ⟨?_, rfl, rfl, ?_, rfl, rfl⟩
    · reduceDecision
      simp only [hpc, statusSite, Site.offset, BitVec.add_assoc, ← BitVec.ofNat_add]
    · intro r hn
      by_cases hz : r = (0 : Reg)
      · subst r; rfl
      · reduceDecision
        simp only [hn, hz, ↓reduceIte]

theorem postcallReady {l : Placement} (p : Preset) (s : CPU)
    (hpc : s.pc = l.caller + BitVec.ofNat 64 (Site.offset p .callStatus))
    (hcode : CallerCodePlaced l p s.mem) : blockReady l p s [.callStatus] := by
  cases p <;> exact ⟨hpc, hcode, trivial, trivial⟩

theorem postcallEffect {l : Placement} (p : Preset) (s : CPU)
    (hpc : s.pc = l.caller + BitVec.ofNat 64 (Site.offset p .callStatus)) :
    let f := afterBlock p s [.callStatus]
    f.pc = l.caller + BitVec.ofNat 64 (if s.reg 10#5 = 0#64 then lookupStart p true
      else epilogueOffset p .returned) ∧ f.mem = s.mem ∧ (∀ r, f.reg r = s.reg r) ∧
    (blockTrace p s [.callStatus]).flatMap Event.accesses = [] ∧
    (blockTrace p s [.callStatus]).map Event.sp = [s.reg 2#5] := by
  dsimp only
  cases p
  all_goals
    refine ⟨?_, rfl, fun _ => rfl, rfl, rfl⟩
    reduceDecision
    have hd : 8#5 + (2#3).zeroExtend 5 = 10#5 := by decide
    by_cases h : s.reg 10#5 = 0#64 <;>
      simp only [hpc, hd, h, not_true_eq_false, not_false_eq_true, ite_false, ite_true,
        Site.offset, BitVec.add_assoc, ← BitVec.ofNat_add,
        show ((0#64 : Addr) ≠ 0#64) = False from by decide] <;> try rw [ite_eq_left h] <;> rfl

private theorem addedDeposit (pending : Addr) :
    ((0x3b9ad#20 +++ 0#12).signExtend 64 + (0xa00#12).signExtend 64) + pending =
      addr (minDepositAmount + pending.toNat) := by
  calc
    _ = addr minDepositAmount + pending := by
      rw [show ((0x3b9ad#20 +++ 0#12).signExtend 64 + (0xa00#12).signExtend 64) =
        addr minDepositAmount from by decide]
    _ = addr minDepositAmount + addr pending.toNat := by
      change _ = addr minDepositAmount + BitVec.ofNat 64 pending.toNat
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    _ = _ := (BitVec.ofNat_add _ _).symm

theorem sumWrap (pending : Nat) (hb : pending < 2 ^ 64) :
    (minDepositAmount + pending) % 2 ^ 64 < pending ↔ 2 ^ 64 ≤ minDepositAmount + pending := by
  have hmin : minDepositAmount < 2 ^ 64 := by decide
  have hpos : 0 < minDepositAmount := by decide
  by_cases hn : 2 ^ 64 ≤ minDepositAmount + pending
  · have hs : minDepositAmount + pending - 2 ^ 64 < 2 ^ 64 := by omega
    have heq : (minDepositAmount + pending) % 2 ^ 64 = minDepositAmount + pending - 2 ^ 64 := by
      rw [Nat.mod_eq_sub_mod hn, Nat.mod_eq_of_lt hs]
    rw [heq]
    omega
  · rw [Nat.mod_eq_of_lt (Nat.lt_of_not_ge hn)]
    omega

theorem depositReady {l : Placement} (p : Preset) (s : CPU)
    (hpc : s.pc = l.caller + BitVec.ofNat 64 (Site.offset p .builderBalance))
    (hcode : CallerCodePlaced l p s.mem)
    (hbal : alignRAM (s.reg 5#5 + BitVec.ofNat 64 builderBalanceOffset))
    (htemp : alignRAM (s.reg 2#5)) :
    blockReady l p s depositSites := by
  cases p <;> reduceDecision
  all_goals
    simp (config := {decide := true}) only [hpc, Site.offset, hcode, hbal, htemp,
      show (0x48#12).signExtend 64 = BitVec.ofNat 64 builderBalanceOffset from rfl,
      show (((0#6 : BitVec 6) +++ 0#3).zeroExtend 64) = (0 : Addr) from rfl,
      BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add, and_self, true_and, and_true]

def depositExit (p : Preset) (pending : Nat) : Nat :=
  if 2 ^ 64 ≤ minDepositAmount + pending then Site.offset p .statusOverflow else Site.offset p .tooLow

theorem depositEffect {l : Placement} (p : Preset) (s : CPU) (pending : Nat)
    (ht : pending < 2 ^ 64)
    (hpc : s.pc = l.caller + BitVec.ofNat 64 (Site.offset p .builderBalance))
    (hvalue : read64Mem s.mem (s.reg 2#5) = addr pending) :
    let f := afterBlock p s depositSites
    f.pc = l.caller + BitVec.ofNat 64 (depositExit p pending) ∧ f.mem = s.mem ∧
    f.reg 6#5 = read64Mem s.mem (s.reg 5#5 + BitVec.ofNat 64 builderBalanceOffset) ∧
    f.reg 28#5 = addr (minDepositAmount + pending) ∧
    (∀ r, r ≠ 6#5 → r ≠ 7#5 → r ≠ 28#5 → f.reg r = s.reg r) ∧
    (blockTrace p s depositSites).flatMap Event.accesses =
      [⟨false, s.reg 5#5 + BitVec.ofNat 64 builderBalanceOffset, 8⟩, ⟨false, s.reg 2#5, 8⟩] ∧
    (blockTrace p s depositSites).map Event.sp = List.replicate 6 (s.reg 2#5) := by
  dsimp only
  cases p <;> reduceDecision
  all_goals
    simp only [hpc, Site.offset, depositExit, show (((0#6 : BitVec 6) +++ 0#3).zeroExtend 64) =
      (0 : Addr) from rfl, BitVec.add_zero, hvalue, ← BitVec.add_assoc, addedDeposit, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ht, sumWrap pending ht, addrAddZero, addrAddZeroNat, addrAddZeroSlot, addrAddZeroImm,
      pc_reg, cpuPut_reg, cpuAdvance_reg, ite_false, ite_true]
    repeat' apply And.intro
    all_goals first
      | rfl
      | (by_cases h : 2 ^ 64 ≤ minDepositAmount + pending <;> simp only [h, ite_true, ite_false, BitVec.add_assoc, ← BitVec.ofNat_add] <;> rfl)
      | intro r h6 h7 h28
        by_cases hz : r = (0 : Reg)
        · subst r; rfl
        · simp only [hz, h6, h7, h28, mem_pc_reg, pc_reg, cpuPut_reg, cpuAdvance_reg, ↓reduceIte]

theorem thresholdReady {l : Placement} (p : Preset) (s : CPU)
    (hpc : s.pc = l.caller + BitVec.ofNat 64 (Site.offset p .tooLow))
    (hcode : CallerCodePlaced l p s.mem) : blockReady l p s [.tooLow] := by
  cases p <;> exact ⟨hpc, hcode, trivial, trivial⟩

theorem thresholdEffect {l : Placement} (p : Preset) (s : CPU)
    (hpc : s.pc = l.caller + BitVec.ofNat 64 (Site.offset p .tooLow)) :
    let f := afterBlock p s [.tooLow]
    f.pc = l.caller + BitVec.ofNat 64 (if (s.reg 6#5).toNat < (s.reg 28#5).toNat
      then Site.offset p .statusOk else Site.offset p .remaining) ∧
    f.mem = s.mem ∧ (∀ r, f.reg r = s.reg r) ∧
    (blockTrace p s [.tooLow]).flatMap Event.accesses = [] ∧
    (blockTrace p s [.tooLow]).map Event.sp = [s.reg 2#5] := by
  dsimp only
  cases p
  all_goals
    refine ⟨?_, rfl, fun _ => rfl, rfl, rfl⟩
    by_cases h : (s.reg 6#5).toNat < (s.reg 28#5).toNat <;>
      reduceDecision <;> simp only [hpc, h, Site.offset, ite_true, ite_false, BitVec.add_assoc, ← BitVec.ofNat_add] <;> rfl

theorem coverReady {l : Placement} (p : Preset) (s : CPU)
    (hpc : s.pc = l.caller + BitVec.ofNat 64 (Site.offset p .remaining))
    (hcode : CallerCodePlaced l p s.mem) (hbid : alignRAM (s.reg 19#5)) (hout : alignRAM (s.reg 20#5)) :
    blockReady l p s coverSites := by
  cases p <;> reduceDecision
  all_goals
    simp (config := {decide := true}) only [hpc, Site.offset, hcode, hbid, hout,
      show (0#12 : BitVec 12).signExtend 64 = (0 : Addr) from rfl,
      BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add, and_self, true_and, and_true]

def coversWord (s : CPU) : Addr :=
  if (read64Mem s.mem (s.reg 19#5)).toNat ≤ (s.reg 6#5 - s.reg 28#5).toNat then 1 else 0

private theorem compareWord (a b : Addr) :
    (if a.toNat < b.toNat then 1#64 else 0#64) ^^^ (1#12).signExtend 64 =
      if b.toNat ≤ a.toNat then 1 else 0 := by
  by_cases h : a.toNat < b.toNat
  · rw [ite_eq_left h, ite_eq_right (by omega)]
    rfl
  · rw [ite_eq_right h, ite_eq_left (by omega)]
    rfl

private theorem memory_regs (s : CPU) (pc : Addr) (m : Memory) (r : Reg) :
    ({s with pc := pc, mem := m} : CPU).reg r = s.reg r := rfl

theorem coverEffect {l : Placement} (p : Preset) (s : CPU)
    (hpc : s.pc = l.caller + BitVec.ofNat 64 (Site.offset p .remaining)) :
    let f := afterBlock p s coverSites
    f.pc = l.caller + BitVec.ofNat 64 (Site.offset p .statusOk) ∧
    f.mem = store64Mem s.mem (s.reg 20#5) (coversWord s) ∧
    (∀ r, r ≠ 6#5 → r ≠ 29#5 → f.reg r = s.reg r) ∧
    (blockTrace p s coverSites).flatMap Event.accesses =
      [⟨false, s.reg 19#5, 8⟩, ⟨true, s.reg 20#5, 8⟩] ∧
    (blockTrace p s coverSites).map Event.sp = List.replicate 5 (s.reg 2#5) := by
  dsimp only
  cases p <;> reduceDecision
  all_goals
    simp only [hpc, Site.offset, show (0#12 : BitVec 12).signExtend 64 = (0 : Addr) from rfl,
      BitVec.add_zero, compareWord, coversWord]
    repeat' apply And.intro
    all_goals first
      | rfl
      | trivial
      | (rw [BitVec.add_assoc]; rfl)
      | intro r h6 h29
        by_cases hz : r = (0 : Reg)
        · subst r; rfl
        · simp only [memory_regs, cpuPut_reg, cpuAdvance_reg, hz, h6, h29, ↓reduceIte]

end Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid
