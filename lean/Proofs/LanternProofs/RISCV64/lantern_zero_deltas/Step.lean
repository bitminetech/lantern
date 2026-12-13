import LanternProofs.RISCV64.lantern_zero_deltas.Retire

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

structure Ready (e : Env) (hi : BitVec 20) (lo : BitVec 12) (m : SailMachine) (s : CPU) : Prop where
  board : ScalarBoard m
  agrees : StateAgrees e.canRead m s
  loaded : BytesLoaded e hi lo s
  executable : ∀ p, Within e.base.toNat 64 p → e.canRead p 1 = true

def StepAt (e : Env) (m : SailMachine) (s : CPU) (i : instruction) : Prop :=
  ∃ m', stepScalar.run m = .ok (some i) m' ∧
    ScalarBoard m' ∧ StateAgrees e.canRead m' (cpuStep s i) ∧ SystemRegistersAgree m m'

def DataReady (canRead : Addr → Nat → Bool) (s : CPU) (i : instruction) : Prop :=
  ∀ a ∈ accesses s i, RAMWindow a.address a.bytes ∧ a.address.toNat % a.bytes = 0 ∧
    canReadSpan canRead a.address a.bytes = true

private theorem shortTable {entry : Nat × BitVec 16 × instruction}
    (h : entry ∈ shortInstructions) : entry.1 + 2 ≤ 64 ∧ entry.1 % 2 = 0 ∧ isRVC entry.2.1 = true := by
  simp only [shortInstructions, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst entry <;> decide

private theorem wideTable (hi : BitVec 20) (lo : BitVec 12) {entry : Nat × BitVec 32 × instruction}
    (h : entry ∈ wideInstructions) :
    entry.1 + 4 ≤ 64 ∧ entry.1 % 2 = 0 ∧ isRVC (half hi lo entry.1) = false := by
  simp only [wideInstructions, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h <;> subst entry
  all_goals
    constructor
    · decide
    constructor
    · decide
    simp (config := {decide := true}) [half, linkedByte] <;> rfl

theorem executeShort {e : Env} {c : Addr} {hi lo} {s : CPU} {m : SailMachine}
    (hm : Match e c hi lo) (hb : Ready e hi lo m s)
    {entry : Nat × BitVec 16 × instruction} (ht : entry ∈ shortInstructions)
    (hpc : s.pc = pcAt e entry.1) (hdata : DataReady e.canRead s entry.2.2)
    (hret : instRet entry.2.2 = true → (s.reg 1).toNat % 2 = 0) :
    StepAt e m s entry.2.2 := by
  obtain ⟨hf, he, hw⟩ := shortTable ht
  have hr : Retired e.canRead m s 2 entry.2.2 := by
    simp only [shortInstructions, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst entry
    · exact retireCAddi m s hb.agrees hb.board _ _
    · have hh := hdata _ List.mem_cons_self
      exact retireCSave m s hb.agrees hb.board 1 1 hh.1 hh.2.1
    · have hh := hdata _ List.mem_cons_self
      exact retireCLoad m s hb.agrees hb.board 0 2 4 hh.1 hh.2.1 hh.2.2
    · exact retireCLi m s hb.agrees hb.board _ _
    · exact retireCShift m s hb.agrees hb.board _ _
    · have hh := hdata _ List.mem_cons_self
      exact retireCLoad m s hb.agrees hb.board 0 3 7 hh.1 hh.2.1 hh.2.2
    · exact retireCLi m s hb.agrees hb.board _ _
    · have hh := hdata _ List.mem_cons_self
      exact retireCStore m s hb.agrees hb.board 1 3 6 hh.1 hh.2.1
    · have hh := hdata _ List.mem_cons_self
      exact retireCStore m s hb.agrees hb.board 2 3 4 hh.1 hh.2.1
    · have hh := hdata _ List.mem_cons_self
      exact retireCSave m s hb.agrees hb.board 0 13 hh.1 hh.2.1
    · exact retireCMove m s hb.agrees hb.board _ _
    · exact retireCAddi m s hb.agrees hb.board _ _
    · exact retireCJump m s hb.agrees hb.board _ (by rw [hpc]; exact pcEven hm (i := 0x30) (by decide) (by decide))
    · exact retireCJump m s hb.agrees hb.board _ (by rw [hpc]; exact pcEven hm (i := 0x36) (by decide) (by decide))
    · exact retireCLi m s hb.agrees hb.board _ _
    · have hh := hdata _ List.mem_cons_self
      exact retireCRestore m s hb.agrees hb.board 1 1 hh.1 hh.2.1 hh.2.2
    · exact retireCAddi m s hb.agrees hb.board _ _
    · exact retireRet m s hb.agrees hb.board (hret rfl)
  obtain ⟨m', hr, hb', ha, hs⟩ := hr
  exact ⟨m', compressedStep hm hb.executable hb.board hb.agrees hpc hf he hb.loaded
    (shortEncoding hi lo entry ht) hw (compressedDecoded m hb.board.bare entry ht) hr,
    hb', ha, hs⟩

theorem executeWide {e : Env} {c : Addr} {hi lo} {s : CPU} {m : SailMachine}
    (hm : Match e c hi lo) (hb : Ready e hi lo m s)
    {entry : Nat × BitVec 32 × instruction} (ht : entry ∈ wideInstructions) (hpc : s.pc = pcAt e entry.1) :
    StepAt e m s entry.2.2 := by
  obtain ⟨hf, he, hw⟩ := wideTable hi lo ht
  have hr : Retired e.canRead m s 4 entry.2.2 := by
    simp only [wideInstructions, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with h | h | h | h | h <;> subst entry
    · apply retireCompare m s hb.agrees hb.board
      change (s.pc + 40#64).toNat % 2 = 0
      rw [hpc, show pcAt e 10 + 40#64 = pcAt e 50 by simp only [pcAt, BitVec.add_assoc]; rfl]
      exact pcEven hm (by decide) (by decide)
    · exact retireShift m s hb.agrees hb.board _ _ _
    · exact retireAdd m s hb.agrees hb.board _ _ _
    · apply retireCompare m s hb.agrees hb.board
      change (s.pc + 32#64).toNat % 2 = 0
      rw [hpc, show pcAt e 24 + 32#64 = pcAt e 56 by simp only [pcAt, BitVec.add_assoc]; rfl]
      exact pcEven hm (by decide) (by decide)
    · exact retireAdd m s hb.agrees hb.board _ _ _
  obtain ⟨m', hr, hb', ha, hs⟩ := hr
  exact ⟨m', baseStep hm hb.executable hb.board hb.agrees hpc hf he hb.loaded
    (wideEncoding hi lo entry ht) hw (wideDecoded m hb.board.bare entry ht) hr,
    hb', ha, hs⟩

private theorem isRVC_of_low3 (b1 b0 : BitVec 8) (h : b0.toNat % 4 = 3) :
    isRVC (b1.append b0) = false := by
  have hextr : Sail.BitVec.extractLsb (b1.append b0) 1 0 = 3#2 := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.extractLsb' 0 2 (b1 ++ b0)).toNat = 3
    rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
    simpa [BitVec.extractLsb'] using h
  unfold isRVC
  rw [hextr]
  rfl

private theorem auipcIsWide (hi : BitVec 20) (lo : BitVec 12) : isRVC (half hi lo 40) = false := by
  apply isRVC_of_low3
  have hz : ((auipc hi).extractLsb' 0 8) = 0x97#8 :=
    BitVec.extractLsb'_append_eq_of_add_le (by decide)
  change ((auipc hi).extractLsb' 0 8).toNat % 4 = 3
  rw [hz]
  decide

private theorem jalrIsWide (hi : BitVec 20) (lo : BitVec 12) : isRVC (half hi lo 44) = false := by
  apply isRVC_of_low3
  have hz : ((jalr lo).extractLsb' 0 8) = 0xe7#8 :=
    BitVec.extractLsb'_append_eq_of_add_le (by decide)
  change ((jalr lo).extractLsb' 0 8).toNat % 4 = 3
  rw [hz]
  decide

theorem executeAuipc {e : Env} {c : Addr} {hi lo} {s : CPU} {m : SailMachine}
    (hm : Match e c hi lo) (hb : Ready e hi lo m s) (hpc : s.pc = pcAt e 40) :
    StepAt e m s (auipcInst hi) := by
  obtain ⟨m', hr, hb', ha, hs⟩ := retireAuipc m s hb.agrees hb.board hi
  exact ⟨m', baseStep hm hb.executable hb.board hb.agrees hpc (by decide) (by decide) hb.loaded
    (auipcEncoding hi lo) (auipcIsWide hi lo) (auipcDecoded m hb.board.bare hi) hr, hb', ha, hs⟩

theorem executeCall {e : Env} {c : Addr} {hi lo} {s : CPU} {m : SailMachine}
    (hm : Match e c hi lo) (hb : Ready e hi lo m s) (hpc : s.pc = pcAt e 44)
    (hTarget : s.reg 1 + lo.signExtend 64 = c) :
    StepAt e m s (jalrInst lo) := by
  have hc : (s.reg 1 + lo.signExtend 64).toNat % 2 = 0 := by
    rw [hTarget]
    have h := hm.placement.2.2.1
    omega
  obtain ⟨m', hr, hb', ha, hs⟩ := retireCall m s hb.agrees hb.board lo hc
  exact ⟨m', baseStep hm hb.executable hb.board hb.agrees hpc (by decide) (by decide) hb.loaded
    (jalrEncoding hi lo) (jalrIsWide hi lo) (jalrDecoded m hb.board.bare lo) hr, hb', ha, hs⟩

end

end Lantern.Proofs.RISCV64.lantern_zero_deltas
