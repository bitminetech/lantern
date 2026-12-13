import LanternProofs.RISCV64.lantern_can_builder_cover_bid.Blocks

/-! The two identical checks of the builder index and bounds-checked address
calculation, with the corresponding three data reads. -/

namespace Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Reference (Within Memory Fits addr)
open Lantern.Reference.CanBuilderCoverBid (Args buildersOffset buildersCountOffset builderMemBytes buildersCount
  buildersPartOffset builderIndexVal builderAddr)

def lookupSites (afterCall : Bool) : List Site :=
  [.lookupState afterCall, .lookupIndex afterCall, .countUpper afterCall, .countLower afterCall,
    .countAddr afterCall, .countLoad afterCall, .partUpper afterCall, .partLower afterCall,
    .partAddr afterCall, .partLoad afterCall, .tableAddr afterCall, .indexRange afterCall]

def selectSites (afterCall : Bool) : List Site :=
  [.stride afterCall, .indexOffset afterCall, .builderAddr afterCall]

def lookupExit (p : Preset) (afterCall : Bool) (invalid : Bool) : Nat :=
  if invalid then Site.offset p .statusInvalidIndex else Site.offset p (.stride afterCall)

def selectedExit (p : Preset) (afterCall : Bool) : Nat :=
  if afterCall then Site.offset p .builderBalance else Site.offset p .argState

private theorem countAddressMainnet (state : Nat) :
    (0x29c000#64 + 0x500#64) + addr state = addr (state + buildersCountOffset .mainnet) := by
  rw [BitVec.add_comm, show (0x29c000#64 + 0x500#64 : Addr) =
      BitVec.ofNat 64 (buildersCountOffset .mainnet) from by decide, ← BitVec.ofNat_add]

private theorem partAddressMainnet (state : Nat) :
    (0x29c000#64 + 0x4f8#64) + addr state = addr (state + buildersOffset .mainnet) := by
  rw [BitVec.add_comm, show (0x29c000#64 + 0x4f8#64 : Addr) =
      BitVec.ofNat 64 (buildersOffset .mainnet) from by decide, ← BitVec.ofNat_add]

private theorem countAddressMinimal (state : Nat) :
    (0x3000#64 + 0xfffffffffffff980#64) + addr state = addr (state + buildersCountOffset .minimal) := by
  rw [BitVec.add_comm, show (0x3000#64 + 0xfffffffffffff980#64 : Addr) =
      BitVec.ofNat 64 (buildersCountOffset .minimal) from by decide, ← BitVec.ofNat_add]

private theorem partAddressMinimal (state : Nat) :
    (0x3000#64 + 0xfffffffffffff978#64) + addr state = addr (state + buildersOffset .minimal) := by
  rw [BitVec.add_comm, show (0x3000#64 + 0xfffffffffffff978#64 : Addr) =
      BitVec.ofNat 64 (buildersOffset .minimal) from by decide, ← BitVec.ofNat_add]

private theorem countAddressMainnetNorm (state : Nat) :
    BitVec.ofNat 64 (2736128 + (1280 + state)) = addr (state + buildersCountOffset .mainnet) := by
  simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc] using countAddressMainnet state

private theorem partAddressMainnetNorm (state : Nat) :
    BitVec.ofNat 64 (2736128 + (1272 + state)) = addr (state + buildersOffset .mainnet) := by
  simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc] using partAddressMainnet state

private theorem countAddressMinimalNorm (state : Nat) :
    BitVec.ofNat 64 (12288 + (18446744073709549952 + state)) = addr (state + buildersCountOffset .minimal) := by
  simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc] using countAddressMinimal state

private theorem partAddressMinimalNorm (state : Nat) :
    BitVec.ofNat 64 (12288 + (18446744073709549944 + state)) = addr (state + buildersOffset .minimal) := by
  simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc] using partAddressMinimal state

private theorem countAddressMainnetRaw (state : Nat) :
    (0x29c#20 +++ 0#12).signExtend 64 + ((0x500#12).signExtend 64 + addr state) =
      addr (state + buildersCountOffset .mainnet) :=
  by
    change 0x29c000#64 + (0x500#64 + addr state) = _
    rw [← BitVec.add_assoc]
    exact countAddressMainnet state

private theorem partAddressMainnetRaw (state : Nat) :
    (0x29c#20 +++ 0#12).signExtend 64 + ((0x4f8#12).signExtend 64 + addr state) =
      addr (state + buildersOffset .mainnet) :=
  by
    change 0x29c000#64 + (0x4f8#64 + addr state) = _
    rw [← BitVec.add_assoc]
    exact partAddressMainnet state

private theorem countAddressMinimalRaw (state : Nat) :
    0x3000#64 + ((0x980#12).signExtend 64 + addr state) =
      addr (state + buildersCountOffset .minimal) :=
  by
    change 0x3000#64 + (0xfffffffffffff980#64 + addr state) = _
    rw [← BitVec.add_assoc]
    exact countAddressMinimal state

private theorem partAddressMinimalRaw (state : Nat) :
    0x3000#64 + ((0x978#12).signExtend 64 + addr state) =
      addr (state + buildersOffset .minimal) :=
  by
    change 0x3000#64 + (0xfffffffffffff978#64 + addr state) = _
    rw [← BitVec.add_assoc]
    exact partAddressMinimal state

private theorem pc_reg (s : CPU) (pc : Addr) (r : Reg) :
    ({ s with pc := pc } : CPU).reg r = s.reg r := rfl

private theorem mem_pc_reg (s : CPU) (m : Memory) (pc : Addr) (r : Reg) :
    ({ s with pc := pc, mem := m } : CPU).reg r = s.reg r := rfl

private theorem tableBase (state off : Nat) : addr off + addr state = addr (state + off) := by
  rw [BitVec.add_comm]
  exact (BitVec.ofNat_add _ _).symm

private theorem ofNat64_toNat_of_read (mem : Memory) (base : Nat) (hfit : Fits base 8) :
    (read64Mem mem (addr base)).toNat = Lantern.Reference.u64At mem base :=
  read64Mem_eq_u64At mem base hfit

local macro "reduceLookup" : tactic =>
  `(tactic| simp (config := {decide := true}) only [lookupSites, selectSites, blockReady, afterBlock, blockTrace,
    Site.encoding, Site.offset, lookupStart, Encoding.ins, CalleeTrace.cpuStep, Ins.mv, Ins.load,
    Ins.cadd, Ins.clui, Ins.lui, Ins.aluI, Ins.mul, Ins.branch, dataReady, cpuPut_pc, cpuAdvance_pc,
    cpuPut_mem, cpuAdvance_mem, cpuPut_reg, cpuAdvance_reg, CalleeTrace.mkEvent, CalleeTrace.dataAccessesAt,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append, BitVec.add_assoc, ← BitVec.ofNat_add,
    show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, ↓reduceIte, true_and])

theorem lookupReady {l : Placement} (p : Preset) (afterCall : Bool) (s : CPU) (state index : Nat)
    (hpc : s.pc = l.caller + BitVec.ofNat 64 (lookupStart p afterCall))
    (hcode : CallerCodePlaced l p s.mem) (hs : s.reg 9#5 = addr state) (hi : s.reg 18#5 = addr index)
    (hrIndex : alignRAM (addr index)) (hrCount : alignRAM (addr (state + buildersCountOffset p)))
    (hrPart : alignRAM (addr (state + buildersOffset p))) :
    blockReady l p s (lookupSites afterCall) := by
  cases p <;> cases afterCall
  all_goals
    reduceLookup
    simp (config := {decide := true}) only [hpc, hcode, hs, hi, hrIndex, hrCount, hrPart, lookupStart,
      BitVec.add_assoc, ← BitVec.ofNat_add, countAddressMainnetNorm, partAddressMainnetNorm,
      countAddressMinimalNorm, partAddressMinimalNorm, countAddressMainnetRaw, partAddressMainnetRaw, countAddressMinimalRaw, partAddressMinimalRaw,
      and_self, true_and, and_true]

theorem lookupMem (p : Preset) (afterCall : Bool) (s : CPU) :
    (afterBlock p s (lookupSites afterCall)).mem = s.mem := by
  cases p <;> cases afterCall <;> reduceLookup

theorem lookupRegs (p : Preset) (afterCall : Bool) (s : CPU) (r : Reg)
    (h5 : r ≠ 5#5) (h6 : r ≠ 6#5) (h10 : r ≠ 10#5) (h11 : r ≠ 11#5) (h17 : r ≠ 17#5) :
    (afterBlock p s (lookupSites afterCall)).reg r = s.reg r := by
  by_cases hr : r = (0 : Reg)
  · subst r; rfl
  · cases p <;> cases afterCall
    all_goals
      reduceLookup
      try simp only [pc_reg, mem_pc_reg, cpuAdvance_reg, cpuPut_reg, hr, h5, h6, h10, h11, h17, ↓reduceIte]


theorem lookupReg17 (p : Preset) (afterCall : Bool) (s : CPU) (state : Nat)
    (hs : s.reg 9#5 = addr state) :
    (afterBlock p s (lookupSites afterCall)).reg 17#5 = addr (state + buildersOffset p) := by
  cases p <;> cases afterCall
  all_goals
    reduceLookup
    simp (config := {decide := true}) only [hs, cpuAdvance_reg, cpuPut_reg, pc_reg, mem_pc_reg,
      partAddressMainnetNorm, partAddressMinimalNorm, partAddressMainnetRaw, partAddressMinimalRaw, ↓reduceIte]

theorem lookupEffect {l : Placement} (p : Preset) (afterCall : Bool) (s : CPU)
    (state index idx count part : Nat) (hidx : idx < 2 ^ 64) (hcnt : count < 2 ^ 64)
    (hpc : s.pc = l.caller + BitVec.ofNat 64 (lookupStart p afterCall))
    (hs : s.reg 9#5 = addr state) (hi : s.reg 18#5 = addr index)
    (rdIdx : read64Mem s.mem (addr index) = addr idx)
    (rdCnt : read64Mem s.mem (addr (state + buildersCountOffset p)) = addr count)
    (rdPart : read64Mem s.mem (addr (state + buildersOffset p)) = addr part) :
    let f := afterBlock p s (lookupSites afterCall)
    f.pc = l.caller + BitVec.ofNat 64 (lookupExit p afterCall (decide (count ≤ idx))) ∧
    f.reg 5#5 = addr (state + part) ∧ f.reg 6#5 = addr count ∧ f.reg 11#5 = addr idx ∧
    (blockTrace p s (lookupSites afterCall)).flatMap Event.accesses =
      [⟨false, addr index, 8⟩, ⟨false, addr (state + buildersCountOffset p), 8⟩,
        ⟨false, addr (state + buildersOffset p), 8⟩] ∧
    (blockTrace p s (lookupSites afterCall)).map Event.sp = List.replicate 12 (s.reg 2#5) := by
  dsimp only
  cases p <;> cases afterCall
  all_goals
    reduceLookup
    simp (config := {decide := true}) only [hpc, hs, hi, rdIdx, rdCnt, rdPart, lookupExit, Site.offset,
      lookupStart, countAddressMainnetNorm, partAddressMainnetNorm, countAddressMinimalNorm, partAddressMinimalNorm,
      countAddressMainnetRaw, partAddressMainnetRaw, countAddressMinimalRaw, partAddressMinimalRaw,
      pc_reg, mem_pc_reg, cpuAdvance_reg, cpuPut_reg, tableBase, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hidx, Nat.mod_eq_of_lt hcnt,
      decide_eq_true_eq, BitVec.add_assoc, ← BitVec.ofNat_add]
    repeat' apply And.intro
    all_goals first
      | rfl
      | (change addr (part + state) = addr (state + part)
         rw [Nat.add_comm part state])
      | by_cases h : count ≤ idx <;>
          simp only [h, ite_eq_left, ite_eq_right] <;> rfl

theorem selectReady {l : Placement} (p : Preset) (afterCall : Bool) (s : CPU)
    (hpc : s.pc = l.caller + BitVec.ofNat 64 (Site.offset p (.stride afterCall)))
    (hcode : CallerCodePlaced l p s.mem) : blockReady l p s (selectSites afterCall) := by
  cases p <;> cases afterCall <;> reduceLookup <;>
    simp (config := {decide := true}) only [Site.offset, lookupStart, hpc, BitVec.add_assoc,
      ← BitVec.ofNat_add, hcode, and_self]

private theorem builderProduct (state part idx : Nat) :
    addr (state + part) + addr ((idx * 96) % 2 ^ 64) =
      addr (state + part + builderMemBytes * idx) := by
  rw [← BitVec.ofNat_add, builderMemBytes, Nat.mul_comm 96]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat, Nat.add_mod_mod]

theorem selectEffect {l : Placement} (p : Preset) (afterCall : Bool) (s : CPU)
    (state part idx : Nat) (hi : idx < 2 ^ 64)
    (hpc : s.pc = l.caller + BitVec.ofNat 64 (Site.offset p (.stride afterCall)))
    (ht : s.reg 5#5 = addr (state + part)) (hx : s.reg 11#5 = addr idx) :
    let f := afterBlock p s (selectSites afterCall)
    f.pc = l.caller + BitVec.ofNat 64 (selectedExit p afterCall) ∧
    f.mem = s.mem ∧ f.reg 5#5 = addr (state + part + builderMemBytes * idx) ∧
    (∀ r, r ≠ 5#5 → r ≠ 6#5 → f.reg r = s.reg r) ∧
    (blockTrace p s (selectSites afterCall)).flatMap Event.accesses = [] ∧
    (blockTrace p s (selectSites afterCall)).map Event.sp = List.replicate 3 (s.reg 2#5) := by
  dsimp only
  cases p <;> cases afterCall <;> reduceLookup
  all_goals
    repeat' apply And.intro
    all_goals first
      | rfl
      | solve
        | simp (config := {decide := true}) only [hpc, selectedExit, Site.offset, lookupStart,
            BitVec.add_assoc, ← BitVec.ofNat_add, ↓reduceIte]
      | solve
        | rw [ht, hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]
          exact builderProduct state part idx
      | intro r h5 h6
        by_cases h : r = (0 : Reg)
        · subst r; rfl
        · simp only [h, h5, h6, ↓reduceIte]

end Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid
