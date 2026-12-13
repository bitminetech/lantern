import LanternProofs.RISCV64.lantern_pubkey_cache_init.Flow

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_pubkey_cache_init

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.PubkeyCacheInit
open Lantern.Reference.PubkeyCacheSize (fixedBytes exactSize)
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open lantern_pubkey_cache_size (advanceAt putSelf putOther)

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

abbrev nextEntry := addi 7 7 152
abbrev clearEntry := write64 0 7 0
abbrev nextCount := addi 5 5 (-1)
abbrev loopBack := branch 5 0 (-12) .BNE

def cursor (a : Args) (i : Nat) : Nat :=
  a.cache + (fixedBytes a.preset - 152) + 152 * i

theorem cursorOffset (a : Args) (i : Nat) :
    cursor a i + 152 = a.cache + entryStatus a.preset i := by
  have hf : 152 ≤ fixedBytes a.preset := by cases a.preset <;> decide
  unfold cursor entryStatus
  change a.cache + (fixedBytes a.preset - 152) + 152 * i + 152 = a.cache + (fixedBytes a.preset + 152 * i)
  omega

theorem cursorNext (a : Args) (i : Nat) : cursor a (i + 1) = cursor a i + 152 := by unfold cursor; omega

def loopBlock (e : Env) (a : Args) (i : Nat) : List Event :=
  [plain e 128, plain e 132 [⟨true, addr (a.cache + entryStatus a.preset i), 8⟩],
    plain e 136, plain e 140]

def loopTrace (e : Env) (a : Args) (i : Nat) : Nat → List Event
  | 0 => []
  | n + 1 => loopBlock e a i ++ loopTrace e a (i + 1) n

def loopPC (remaining : Nat) : Nat := if remaining = 0 then 144 else 128

structure LoopState (e : Env) (a : Args) (m : Reference.Memory) (index remaining : Nat) where
  cur : Cursor e.canRead a.preset e.base (loopPC remaining)
  cursorValue : cur.s.reg 7 = addr (cursor a index)
  count : cur.s.reg 5 = addr remaining
  saved : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 28 → r ≠ 29 → cur.s.reg r = e.cpu.reg r
  mem : cur.s.mem = applyWrites m a.cache
    (fixedWrites a.preset (u64At m a.validators) ++ entryWrites a.preset index)

theorem stepLoop {e : Env} {a : Args} {m : Reference.Memory} {i remaining : Nat}
    (ha : admitted e m a) (he : Entry m a)
    (hsize : exactSize a.preset (u64At m a.validators) ≤ a.extent)
    (hlen : i + remaining + 1 ≤ u64At m a.validators) (h : LoopState e a m i (remaining + 1)) :
    ∃ t : LoopState e a m (i + 1) remaining, Segment h.cur t.cur (loopBlock e a i) := by
  let n := u64At m a.validators
  let slot := a.cache + entryStatus a.preset i
  have hp0 : loopPC (remaining + 1) = 128 := by simp [loopPC]
  let c : Cursor e.canRead a.preset e.base 128 := hp0 ▸ h.cur
  have eqs : c.s = h.cur.s := by unfold c; cases hp0; rfl
  have hmem : c.s.mem = h.cur.s.mem := congrArg CPU.mem eqs
  have hcur : c.s.reg 7 = addr (cursor a i) := (congrArg (fun s : CPU => s.reg 7) eqs).trans h.cursorValue
  have hc : c.s.reg 5 = addr (remaining + 1) := (congrArg (fun s : CPU => s.reg 5) eqs).trans h.count
  have hslot : (entryStatus a.preset i, 0) ∈ fixedWrites a.preset n ++ entryWrites a.preset n := by
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩
  obtain ⟨hf, win, hal, hallowed⟩ := writeWord ha he n hsize hslot
  obtain ⟨t1⟩ := noJump c ⟨32, by decide⟩ rfl (ins := nextEntry) (by cases a.preset <;> rfl)
    (retireAddi _ _ c.agree c.board 7 7 152) rfl rfl
  have eq1 : t1.next.s = cpuPut (cpuAdvance c.s 4) 7 (addr slot) := by
    rw [t1.cpu]
    change cpuPut (cpuAdvance c.s 4) 7 (c.s.reg 7 + addr 152) = _
    rw [hcur, ← BitVec.ofNat_add, cursorOffset]
  have slot1 : t1.next.s.reg 7 = addr slot := by rw [eq1]; exact putSelf _ _ _ _ (by decide)
  have addr1 : t1.next.s.reg 7 + (0 : BitVec 12).signExtend 64 = addr slot := by
    rw [show (0 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero, slot1]
  have hstepMem : (cpuStep t1.next.s clearEntry).mem = store64Mem t1.next.s.mem (addr slot) (addr 0) := by
    change store64Mem t1.next.s.mem (t1.next.s.reg 7 + (0 : BitVec 12).signExtend 64) (t1.next.s.reg 0) = _
    rw [addr1]
    rfl
  obtain ⟨t2⟩ := takeStep t1.next ⟨33, by decide⟩ rfl (ins := clearEntry) (by cases a.preset <;> rfl)
    (retireStore _ _ t1.next.agree t1.next.board 0 7 0 (by rwa [addr1]) (by rwa [addr1]))
    (advanceAt t1.next.pc 4)
    (hstepMem.symm ▸ keepImage t1.next.placed hf 0 (fun q hq hcode =>
      ha.2.dataApart q (hallowed q hq) (by simpa only [image, ha.1.size] using hcode)))
  have eq2 : t2.next.s = { cpuAdvance t1.next.s 4 with mem := store64Mem t1.next.s.mem (addr slot) 0 } := by
    rw [t2.cpu]
    change { cpuAdvance t1.next.s 4 with mem := (cpuStep t1.next.s clearEntry).mem } = _
    rw [hstepMem]
    rfl
  have reg2 (r : Reg) : t2.next.s.reg r = t1.next.s.reg r := by rw [eq2]; rfl
  have cnt2 : t2.next.s.reg 5 = addr (remaining + 1) := by
    rw [reg2, eq1, putOther _ _ _ _ _ (by decide : (5 : Reg) ≠ 7)]
    exact hc
  obtain ⟨t3⟩ := noJump t2.next ⟨34, by decide⟩ rfl (ins := nextCount) (by cases a.preset <;> rfl)
    (retireAddi _ _ t2.next.agree t2.next.board 5 5 (-1)) rfl rfl
  have eq3 : t3.next.s = cpuPut (cpuAdvance t2.next.s 4) 5 (addr remaining) := by
    have rv : cpuStep t2.next.s nextCount =
        cpuPut (cpuAdvance t2.next.s 4) 5 (t2.next.s.reg 5 + (-1 : BitVec 12).signExtend 64) := rfl
    have sub (k : Nat) : addr (k + 1) + (-1 : BitVec 12).signExtend 64 = addr k := by
      unfold addr
      rw [BitVec.ofNat_add]
      rw [BitVec.add_assoc]
      rw [show BitVec.ofNat 64 1 + (-1 : BitVec 12).signExtend 64 = 0#64 by decide, BitVec.add_zero]
    rw [t3.cpu, rv, cnt2, sub]
  have r3 : t3.next.s.reg 5 = addr remaining := by rw [eq3]; exact putSelf _ _ _ _ (by decide)
  have hfit : remaining < 2 ^ 64 := by have := PubkeyCacheSize.u64At_lt m a.validators; omega
  have zero : addr remaining = 0#64 ↔ remaining = 0 := by
    constructor
    · intro h
      have hnat := congrArg BitVec.toNat h
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit] at hnat
    · rintro rfl
      rfl
  have nextpc : (cpuStep t3.next.s loopBack).pc = e.base + addr (loopPC remaining) := by
    change (branchState t3.next.s (t3.next.s.reg 5 ≠ 0#64) (-12)).pc = _
    rw [branchState, r3]
    by_cases h : remaining = 0
    · rw [ite_eq_right (fun hne => hne (zero.2 h)), loopPC, ite_eq_left h]
      exact advanceAt t3.next.pc 4
    · rw [ite_eq_left (fun h0 => h (zero.1 h0)), loopPC, ite_eq_right h]
      change t3.next.s.pc + (BitVec.ofInt 64 (-12)) = _
      rw [t3.next.pc]
      rw [BitVec.add_assoc]
      have hsign : addr (128 + 4 + 4 + 4) + BitVec.ofInt 64 (-12) = addr 128 := by decide
      rw [hsign]
  have mem4 : (cpuStep t3.next.s loopBack).mem = t3.next.s.mem := by
    change (branchState t3.next.s (t3.next.s.reg 5 ≠ 0#64) (-12)).mem = _
    exact branchState_mem _ _ _
  obtain ⟨t4⟩ := takeStep t3.next ⟨35, by decide⟩ rfl (ins := loopBack) (by cases a.preset <;> rfl)
    (retireEquality _ _ t3.next.agree t3.next.board 5 0 (-12) true
      (branchAlign t3.next (by decide) (by decide) (-12) (by decide)))
    nextpc (mem4.symm ▸ t3.next.placed)
  have reg4 (r : Reg) : t4.next.s.reg r = t3.next.s.reg r := by
    rw [t4.cpu]
    change (branchState t3.next.s (t3.next.s.reg 5 ≠ 0#64) (-12)).reg r = _
    exact branchState_reg _ _ _ _
  have regSafe (r : Reg) (h5 : r ≠ 5) (h7 : r ≠ 7) : t4.next.s.reg r = c.s.reg r := by
    rw [reg4, eq3, putOther _ _ _ _ _ h5, reg2, eq1, putOther _ _ _ _ _ h7]
  have sp0 : c.s.reg 2 = e.cpu.reg 2 := by
    rw [eqs]
    exact h.saved 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have sp1 : t1.next.s.reg 2 = e.cpu.reg 2 := by
    rw [eq1, putOther _ _ _ _ _ (by decide : (2 : Reg) ≠ 7)]
    exact sp0
  have sp2 : t2.next.s.reg 2 = e.cpu.reg 2 := by rw [reg2, sp1]
  have sp3 : t3.next.s.reg 2 = e.cpu.reg 2 := by
    rw [eq3, putOther _ _ _ _ _ (by decide : (2 : Reg) ≠ 5)]
    exact sp2
  have evt1 : event c.s nextEntry = plain e 128 := eventAt c _ sp0 rfl
  have evt2 : event t1.next.s clearEntry = plain e 132 [⟨true, addr slot, 8⟩] := by
    apply eventAt t1.next _ sp1
    change ([⟨true, t1.next.s.reg 7 + (0 : BitVec 12).signExtend 64, 8⟩] : List DataAccess) = _
    rw [addr1]
  have evt3 : event t2.next.s nextCount = plain e 136 := eventAt t2.next _ sp2 rfl
  have evt4 : event t3.next.s loopBack = plain e 140 := eventAt t3.next _ sp3 rfl
  have hnext : t4.next.s.reg 7 = addr (cursor a (i + 1)) := by
    rw [reg4, eq3, putOther _ _ _ _ _ (by decide : (7 : Reg) ≠ 5), reg2, slot1, cursorNext, cursorOffset]
  have hmem' : t4.next.s.mem = applyWrites m a.cache (fixedWrites a.preset n ++ entryWrites a.preset (i + 1)) := by
    have hm3 : t3.next.s.mem = t2.next.s.mem := by rw [eq3, cpuPut_mem, cpuAdvance_mem]
    have hm2 : t2.next.s.mem = store64Mem t1.next.s.mem (addr slot) 0 := by rw [eq2]
    have hm1 : t1.next.s.mem = c.s.mem := by rw [eq1, cpuPut_mem, cpuAdvance_mem]
    have exact : store64Mem h.cur.s.mem (addr slot) 0 =
        storeWord h.cur.s.mem slot 0 := exactStore _ slot 0 hf (by decide)
    rw [t4.cpu, mem4, hm3, hm2, hm1, hmem, exact, h.mem]
    rw [entryWrites_succ, ← List.append_assoc]
    conv_rhs => rw [applyWrites, List.foldl_append]
    rfl
  let next : LoopState e a m (i + 1) remaining := ⟨t4.next, hnext, (reg4 5).trans r3,
    fun r h5 h6 h7 h10 h28 h29 => (regSafe r h5 h7).trans
      ((congrArg (fun s : CPU => s.reg r) eqs).trans (h.saved r h5 h6 h7 h10 h28 h29)), hmem'⟩
  refine ⟨next, ?_⟩
  have walk := (t1.segment rfl evt1).append ((t2.segment rfl evt2).append
    ((t3.segment rfl evt3).append (t4.segment rfl evt4)))
  change Segment h.cur t4.next _
  unfold c at walk
  cases hp0
  exact walk

theorem evalLoop {e : Env} {a : Args} {m : Reference.Memory} {i remaining : Nat}
    (ha : admitted e m a) (he : Entry m a)
    (hsize : exactSize a.preset (u64At m a.validators) ≤ a.extent)
    (hlen : i + remaining ≤ u64At m a.validators) (s : LoopState e a m i remaining) :
    ∃ t : LoopState e a m (i + remaining) 0, Segment s.cur t.cur (loopTrace e a i remaining) := by
  induction remaining generalizing i with
  | zero => exact ⟨s, ⟨SystemRegistersAgree.refl _, fun h => h⟩⟩
  | succ n ih =>
    obtain ⟨step, t1⟩ := stepLoop ha he hsize (by omega) s
    obtain ⟨last, t2⟩ := ih (by omega : i + 1 + n ≤ u64At m a.validators) step
    have eq : i + (n + 1) = i + 1 + n := by omega
    let reindex {j k : Nat} (eq : j = k) (l : LoopState e a m j 0) : LoopState e a m k 0 := eq ▸ l
    have cursorSame {j k : Nat} (eq : j = k) (l : LoopState e a m j 0) :
        (reindex eq l).cur = l.cur := by cases eq; rfl
    refine ⟨reindex eq.symm last, ?_⟩
    rw [cursorSame]
    exact t1.append t2

end Lantern.Proofs.RISCV64.lantern_pubkey_cache_init
