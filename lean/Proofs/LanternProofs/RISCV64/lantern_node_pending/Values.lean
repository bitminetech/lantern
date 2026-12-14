import LanternProofs.RISCV64.lantern_node_pending.Dispatch

namespace Lantern.Proofs.RISCV64.lantern_node_pending

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodePending
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

def templateEvents (e : Env) (a : Args) (k : Kind) : List Event :=
  [row e (caseOffset a.preset a.fork k), row e (lowOffset a.preset a.fork k)] ++
    (if k = .builderPayments then [row e (setupOffset a.preset a.fork k)] else []) ++
    [row e (strideOffset a.preset a.fork k)] ++
    if hasJump a.fork k then [row e (jumpOffset a.preset a.fork k)] else []

def descAccess (a : Args) (k : Kind) (j : Nat) : List DataAccess :=
  [⟨false, addr (a.state + field a.preset a.fork k + j), 8⟩]

def descEvents (e : Env) (a : Args) (k : Kind) : List Event :=
  let i := descOffset a.preset a.fork
  [row e i, row e (i + 4) (descAccess a k 0), row e (i + 8) (descAccess a k 8)]

structure Template (e : Env) (m : Lantern.Reference.Memory) (a : Args) (k : Kind) (tr : List Event)
    extends Dispatch e m a (jumpTarget a.preset a.fork k) tr where
  fieldReg : pt.atPC.cpu.reg 6 = addr (field a.preset a.fork k)
  countReg : k = .builderPayments → pt.atPC.cpu.reg 7 = addr (paymentCount a.preset)
  strideReg : pt.atPC.cpu.reg 28 = addr (stride k)

structure Values (e : Env) (m : Lantern.Reference.Memory) (a : Args) (k : Kind) (tr : List Event) where
  pt : Point e a (storeOffset a.preset a.fork) tr
  mem : pt.atPC.cpu.mem = e.cpu.mem
  offset : pt.atPC.cpu.reg 6 = addr (viewOffset m a k)
  count : pt.atPC.cpu.reg 7 = addr (viewCount m a k)
  strideReg : pt.atPC.cpu.reg 28 = addr (stride k)

theorem otherPreset (p : Preset) (h : p ≠ .mainnet) : p = .minimal := by
  cases p <;> (first | contradiction | rfl)

theorem loadUpper (ha : admitted e m a) (h : available a.fork k = true)
    (p : Point e a (caseOffset a.preset a.fork k) tr) :
    ∃ q : Point e a (lowOffset a.preset a.fork k) (tr ++ [row e (caseOffset a.preset a.fork k)]),
      q.atPC.cpu = cpuPut (cpuAdvance p.atPC.cpu (upperBytes a.preset)) 6
        (addr (upperImm a.preset a.fork k * 4096)) := by
  let u := upperImm a.preset a.fork k
  by_cases hp : a.preset = .mainnet
  ·
    have atPC := upperAt a.preset a.fork k h
    have atPC : WordAt a.preset a.fork (caseOffset a.preset a.fork k) (lui (BitVec.ofNat 20 u)) := by
      simpa only [u, hp, beq_self_eq_true, ite_true] using atPC
    have hw (f : Fork) (k : Kind) :
        ((BitVec.ofNat 20 (upperImm .mainnet f k) +++ 0#12).signExtend 64) =
          addr (upperImm .mainnet f k * 4096) := by cases f <;> cases k <;> decide
    have eq : (BitVec.ofNat 20 u +++ 0#12).signExtend 64 = addr (u * 4096) := by
      dsimp only [u]; rw [hp]; exact hw a.fork k
    have ret := step_lui a.preset a.fork p.atPC.sail p.atPC.cpu e.base _ atPC.size atPC.aligned
      _ rfl atPC.full (BitVec.ofNat 20 u) (atPC.decode _ p.atPC.board)
      p.atPC.board p.atPC.agrees p.atPC.code (readImage ha) p.atPC.pc
    obtain ⟨q, hq⟩ := p.put (lui (BitVec.ofNat 20 u)) rfl ret
      (by change cpuPut (cpuAdvance p.atPC.cpu 4) 6 ((BitVec.ofNat 20 u +++ 0#12).signExtend 64) = _; rw [eq])
      (by decide : clobbered 6) (rfl : accesses p.atPC.cpu _ = [])
    have idx : caseOffset a.preset a.fork k + 4 = lowOffset a.preset a.fork k := by
      simp only [lowOffset, upperBytes, hp, beq_self_eq_true, ite_true]
    refine ⟨q.reindex idx rfl, ?_⟩
    rw [Point.reindexCPU, hq]
    simp only [u, upperBytes, hp, beq_self_eq_true, ite_true]
  · have hp : a.preset = .minimal := otherPreset a.preset hp
    have atPC := upperAt a.preset a.fork k h
    have atPC : HalfAt a.preset a.fork (caseOffset a.preset a.fork k) (clui (BitVec.ofNat 6 u)) := by
      simpa only [u, hp, show (Preset.minimal == .mainnet) = false by decide, Bool.false_eq_true, ite_false] using atPC
    have hw (f : Fork) (k : Kind) :
        (((BitVec.ofNat 6 (upperImm .minimal f k)).signExtend 20 +++ 0#12).signExtend 64) =
          addr (upperImm .minimal f k * 4096) := by cases f <;> cases k <;> decide
    have eq : ((BitVec.ofNat 6 u).signExtend 20 +++ 0#12).signExtend 64 = addr (u * 4096) := by
      dsimp only [u]; rw [hp]; exact hw a.fork k
    have ret := step_clui a.preset a.fork p.atPC.sail p.atPC.cpu e.base _ atPC.size atPC.aligned
      _ rfl atPC.short (BitVec.ofNat 6 u) (atPC.decode _ p.atPC.board)
      p.atPC.board p.atPC.agrees p.atPC.code (readImage ha) p.atPC.pc
    obtain ⟨q, hq⟩ := p.put (clui (BitVec.ofNat 6 u)) rfl ret
      (by change cpuPut (cpuAdvance p.atPC.cpu 2) 6 (((BitVec.ofNat 6 u).signExtend 20 +++ 0#12).signExtend 64) = _; rw [eq])
      (by decide : clobbered 6) (rfl : accesses p.atPC.cpu _ = [])
    have idx : caseOffset a.preset a.fork k + 2 = lowOffset a.preset a.fork k := by
      simp only [lowOffset, upperBytes, hp, show (Preset.minimal == .mainnet) = false by decide,
        Bool.false_eq_true, ite_false]
    refine ⟨q.reindex idx rfl, ?_⟩
    rw [Point.reindexCPU, hq]
    simp only [u, upperBytes, hp, show (Preset.minimal == .mainnet) = false by decide, Bool.false_eq_true, ite_false]

theorem loadCount (ha : admitted e m a) (h : available a.fork k = true)
    (p : Point e a (setupOffset a.preset a.fork k) tr) :
    ∃ q : Point e a (strideOffset a.preset a.fork k)
      (tr ++ if k = .builderPayments then [row e (setupOffset a.preset a.fork k)] else []),
      q.atPC.cpu.mem = p.atPC.cpu.mem ∧ q.atPC.cpu.reg 10 = p.atPC.cpu.reg 10 ∧
      q.atPC.cpu.reg 6 = p.atPC.cpu.reg 6 ∧
      (k = .builderPayments → q.atPC.cpu.reg 7 = addr (paymentCount a.preset)) := by
  by_cases hk : k = .builderPayments
  · subst k
    have code := payAt a.preset a.fork h
    by_cases hp : a.preset = .mainnet
    ·
      have code : WordAt a.preset a.fork (setupOffset a.preset a.fork .builderPayments)
          (addi 7 0 (BitVec.ofNat 12 (paymentCount a.preset))) := by
        simpa only [hp, beq_self_eq_true, ite_true] using code
      obtain ⟨q, hq⟩ := addiAt ha p code (by decide)
      have idx : setupOffset a.preset a.fork .builderPayments + 4 = strideOffset a.preset a.fork .builderPayments := by
        simp only [strideOffset, countBytes, hp, beq_self_eq_true, ite_true, ↓reduceIte]
      refine ⟨q.reindex idx (by simp only [↓reduceIte]), ?_, ?_, ?_, ?_⟩
      · rw [Point.reindexCPU, hq, cpuPut_mem, cpuAdvance_mem]
      · rw [Point.reindexCPU, hq, putOther _ _ _ _ _ (by decide)]
      · rw [Point.reindexCPU, hq, putOther _ _ _ _ _ (by decide)]
      · intro _
        rw [Point.reindexCPU, hq, putSelf _ _ _ _ (by decide)]
        change 0#64 + (BitVec.ofNat 12 (paymentCount a.preset)).signExtend 64 = _
        rw [hp]
        decide
    · have hp : a.preset = .minimal := otherPreset a.preset hp
      have code : HalfAt a.preset a.fork (setupOffset a.preset a.fork .builderPayments)
          (cli 7 (BitVec.ofNat 6 (paymentCount a.preset))) := by
        simpa only [hp, show (Preset.minimal == .mainnet) = false by decide, Bool.false_eq_true, ite_false] using code
      obtain ⟨q, hq⟩ := liAt ha p code (by decide)
      have idx : setupOffset a.preset a.fork .builderPayments + 2 = strideOffset a.preset a.fork .builderPayments := by
        simp only [strideOffset, countBytes, hp, show (Preset.minimal == .mainnet) = false by decide,
          Bool.false_eq_true, ite_false, ↓reduceIte]
      refine ⟨q.reindex idx (by simp only [↓reduceIte]), ?_, ?_, ?_, ?_⟩
      · rw [Point.reindexCPU, hq, cpuPut_mem, cpuAdvance_mem]
      · rw [Point.reindexCPU, hq, putOther _ _ _ _ _ (by decide)]
      · rw [Point.reindexCPU, hq, putOther _ _ _ _ _ (by decide)]
      · intro _
        rw [Point.reindexCPU, hq, putSelf _ _ _ _ (by decide), hp]
        decide
  · have idx : setupOffset a.preset a.fork k = strideOffset a.preset a.fork k := by
      simp only [strideOffset, countBytes, hk, ite_false, Nat.add_zero]
    refine ⟨p.reindex idx (by simp only [hk, ite_false, List.append_nil]), ?_, ?_, ?_, fun h => (hk h).elim⟩ <;>
      rw [Point.reindexCPU]

theorem loadStride (ha : admitted e m a) (h : available a.fork k = true)
    (p : Point e a (strideOffset a.preset a.fork k) tr) :
    ∃ q : Point e a (jumpOffset a.preset a.fork k) (tr ++ [row e (strideOffset a.preset a.fork k)]),
      q.atPC.cpu.mem = p.atPC.cpu.mem ∧ q.atPC.cpu.reg 10 = p.atPC.cpu.reg 10 ∧
      q.atPC.cpu.reg 6 = p.atPC.cpu.reg 6 ∧ q.atPC.cpu.reg 7 = p.atPC.cpu.reg 7 ∧ q.atPC.cpu.reg 28 = addr (stride k) := by
  have code := strideAt a.preset a.fork k h
  by_cases hb : strideBytes k = 2
  · have c : HalfAt a.preset a.fork (strideOffset a.preset a.fork k) (cli 28 (BitVec.ofNat 6 (stride k))) := by
      simpa only [hb, ite_true] using code
    obtain ⟨q, hq⟩ := liAt ha p c (by decide)
    refine ⟨q.reindex (by simp only [jumpOffset, hb]) rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Point.reindexCPU, hq, cpuPut_mem, cpuAdvance_mem]
    · rw [Point.reindexCPU, hq, putOther _ _ _ _ _ (by decide)]
    · rw [Point.reindexCPU, hq, putOther _ _ _ _ _ (by decide)]
    · rw [Point.reindexCPU, hq, putOther _ _ _ _ _ (by decide)]
    · rw [Point.reindexCPU, hq, putSelf _ _ _ _ (by decide)]
      cases k <;> (first | contradiction | decide)
  · have c : WordAt a.preset a.fork (strideOffset a.preset a.fork k) (addi 28 0 (BitVec.ofNat 12 (stride k))) := by
      simpa only [hb, ite_false] using code
    obtain ⟨q, hq⟩ := addiAt ha p c (by decide)
    have sz : 4 = strideBytes k := by cases k <;> (first | contradiction | decide)
    refine ⟨q.reindex (by rw [jumpOffset, ← sz]) rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Point.reindexCPU, hq, cpuPut_mem, cpuAdvance_mem]
    · rw [Point.reindexCPU, hq, putOther _ _ _ _ _ (by decide)]
    · rw [Point.reindexCPU, hq, putOther _ _ _ _ _ (by decide)]
    · rw [Point.reindexCPU, hq, putOther _ _ _ _ _ (by decide)]
    · rw [Point.reindexCPU, hq, putSelf _ _ _ _ (by decide)]
      change 0#64 + (BitVec.ofNat 12 (stride k)).signExtend 64 = addr (stride k)
      cases k <;> decide

theorem jumpIf (ha : admitted e m a) (h : available a.fork k = true)
    (p : Point e a (jumpOffset a.preset a.fork k) tr) :
    ∃ q : Point e a (jumpTarget a.preset a.fork k)
      (tr ++ if hasJump a.fork k then [row e (jumpOffset a.preset a.fork k)] else []),
      q.atPC.cpu.mem = p.atPC.cpu.mem ∧ q.atPC.cpu.regs = p.atPC.cpu.regs := by
  let i := jumpOffset a.preset a.fork k
  let j := jumpTarget a.preset a.fork k
  cases hj : hasJump a.fork k
  · have hk (f : Fork) (k : Kind) (hj : hasJump f k = false) : k ≠ .builderPayments := by
      cases f <;> cases k <;> (first | contradiction | decide)
    have idx : i = j := by
      simp only [j, jumpTarget, hk a.fork k hj, ite_false]
      exact straightDescriptor a.preset a.fork k h hj
    exact ⟨p.reindex idx (by simp only [hj, Bool.false_eq_true, ite_false, List.append_nil]),
      by rw [Point.reindexCPU], by rw [Point.reindexCPU]⟩
  · let d := BitVec.ofNat 11 ((j - i) / 2)
    obtain ⟨code, le, disp, even⟩ := branchAt a.preset a.fork k h hj
    have dd (p : Preset) (f : Fork) (k : Kind) (h : available f k = true) (hj : hasJump f k = true) :
        (BitVec.ofNat 11 ((jumpTarget p f k - jumpOffset p f k) / 2) +++ 0#1).signExtend 64 =
          addr (jumpTarget p f k - jumpOffset p f k) := by
      cases p <;> cases f <;> cases k <;> (first | contradiction | decide)
    have ret := step_jump a.preset a.fork p.atPC.sail p.atPC.cpu e.base i code.size code.aligned _
      rfl code.short d (code.decode _ p.atPC.board) (by rw [disp]; exact even)
      p.atPC.board p.atPC.agrees p.atPC.code (readImage ha) p.atPC.pc
    obtain ⟨q, hq⟩ := p.jumpTo (jump d) rfl ret (j := j) (by
      change {p.atPC.cpu with pc := p.atPC.cpu.pc + (d +++ 0#1).signExtend 64} = _
      rw [show (d +++ 0#1).signExtend 64 = addr (j - i) from dd a.preset a.fork k h hj, pcForward p le])
      (rfl : accesses p.atPC.cpu _ = [])
    exact ⟨q.reindex rfl (by simp only [hj, ite_true]), by rw [Point.reindexCPU, hq],
      by rw [Point.reindexCPU, hq]⟩

theorem runTemplate (ha : admitted e m a) (h : available a.fork k = true)
    (p : Dispatch e m a (caseOffset a.preset a.fork k) tr) :
    Nonempty (Template e m a k (tr ++ templateEvents e a k)) := by
  obtain ⟨u, hu⟩ := loadUpper ha h p.pt
  obtain ⟨l, hl⟩ := addiAt ha u (lowerAt a.preset a.fork k h) (by decide)
  obtain ⟨c, cm, cs, cf, cc⟩ := loadCount ha h l
  obtain ⟨s, sm, ss, sf, sc, st⟩ := loadStride ha h c
  obtain ⟨j, jm, jr⟩ := jumpIf ha h s
  let q : Point e a (jumpTarget a.preset a.fork k) (tr ++ templateEvents e a k) :=
    j.reindex rfl (by simp only [templateEvents, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append])
  have regs (x : Reg) : q.atPC.cpu.reg x = s.atPC.cpu.reg x := by
    rw [Point.reindexCPU]
    exact congrArg (fun regs => (CPU.mk j.atPC.cpu.pc regs j.atPC.cpu.mem).reg x) jr
  have mem : q.atPC.cpu.mem = e.cpu.mem := by
    rw [Point.reindexCPU, jm, sm, cm, hl, cpuPut_mem, cpuAdvance_mem, hu, cpuPut_mem, cpuAdvance_mem, p.mem]
  have input : q.atPC.cpu.reg 10 = addr a.state := by
    rw [regs, ss, cs, hl, putOther _ _ _ _ _ (by decide), hu, putOther _ _ _ _ _ (by decide), p.stateArg]
  have field : q.atPC.cpu.reg 6 = addr (field a.preset a.fork k) := by
    rw [regs, sf, cf, hl, putSelf _ _ _ _ (by decide), hu, putSelf _ _ _ _ (by decide)]
    exact lowerValue a.preset a.fork k h
  exact ⟨⟨⟨q, mem, input⟩, field, fun hk => (regs 7).trans (sc.trans (cc hk)), (regs 28).trans st⟩⟩

end Lantern.Proofs.RISCV64.lantern_node_pending
