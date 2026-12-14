import LanternProofs.X86_64.lantern_node_size.Variable

namespace Lantern.Proofs.X86_64.lantern_node_size

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.NodeSize Lantern.Proofs.DbSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def testState (s : Cpu) (src : GPR) : Cpu :=
  next { s with
    flags := Flags.logic .q (s.regs.get .rax &&& s.regs.get src)
      (s.oracle.bits s.oracle.cursor) s.flags
    oracle := { s.oracle with cursor := s.oracle.cursor + 1 } } 3

def testAt {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {off : Nat} {tr acs} (p : Point e off tr acs) (src : GPR)
    (hcode : instrAt off = some (binary .test .rax src)) (hbound : off + 3 ≤ 508) :
    Point e (off + 3) (tr ++ [(e.base + addr off, binary .test .rax src)]) acs := by
  refine p.linear ha hcode hbound (out := testState p.state src)
    (testStep p.state src p.frame.live) rfl rfl ?_
  obtain ⟨mem, sp, live, dir, input, output, fp, reg⟩ := p.frame
  exact ⟨mem, sp, live, dir, input, output, fp, reg⟩

theorem testZero (s : Cpu) (src : GPR) :
    Cc.eval .e (testState s src).flags = decide (s.regs.get .rax &&& s.regs.get src = 0#64) := by
  by_cases h : s.regs.get .rax &&& s.regs.get src = 0#64 <;>
    simp [testState, next, Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, h]

theorem testNotZero (s : Cpu) (src : GPR) :
    Cc.eval .ne (testState s src).flags =
      decide (s.regs.get .rax &&& s.regs.get src ≠ 0#64) := by
  by_cases h : s.regs.get .rax &&& s.regs.get src = 0#64 <;>
    simp [testState, next, Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, h]

def decrementAt {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {off : Nat} {tr acs} (p : Point e off tr acs)
    (hcode : instrAt off = some decrement) (hbound : off + 4 ≤ 508) :
    Point e (off + 4) (tr ++ [(e.base + addr off, decrement)]) acs := by
  have hd : step decrement p.state = next (put p.state .rcx (p.state.regs.get .rax - 1#64)) 4 := by
    rw [decrementStep p.state p.frame.live, decrementAddress]
    simp only [Value.writeView]
    rfl
  refine p.linear ha hcode hbound (out := next (put p.state .rcx (p.state.regs.get .rax - 1#64)) 4)
    hd rfl rfl ?_
  obtain ⟨mem, sp, live, dir, input, output, fp, reg⟩ :=
    framePut p.frame .rcx (p.state.regs.get .rax - 1#64) (by decide)
  exact ⟨mem, sp, live, dir, input, output, fp, reg⟩

def rootShiftAt {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {off : Nat} {tr acs} (p : Point e off tr acs)
    (hcode : instrAt off = some (shift .shl .rax 3)) (hbound : off + 4 ≤ 508) :
    Point e (off + 4) (tr ++ [(e.base + addr off, shift .shl .rax 3)]) acs := by
  let s := p.state
  let x := s.regs.get .rax
  let v := x <<< (3 : Nat)
  let flags := Flags.shiftFlags .shl .q x v 3 (s.oracle.bits s.oracle.cursor)
    (s.oracle.bits (s.oracle.cursor + 1)) (s.oracle.bits (s.oracle.cursor + 2)) s.flags
  let out := next { put s .rax v with
    flags := flags
    oracle := { s.oracle with cursor := s.oracle.cursor + 3 } } 4
  refine p.linear ha hcode hbound (out := out) (shlStep s .rax 3 3 p.frame.live rfl (by decide))
    rfl rfl ?_
  obtain ⟨mem, sp, live, dir, input, output, fp, reg⟩ := framePut p.frame .rax v (by decide)
  exact ⟨mem, sp, live, dir, input, output, fp, reg⟩

def rootsRead (e : Env) : List (Val × Instr) :=
  [(e.base + addr 423, load .rax Field.dbRoots.offset 4),
   (e.base + addr (423 + 4), binary .test .rax .rax),
   (e.base + addr (423 + 4 + 3), ⟨.jcc .e (addr 70), 2⟩)]

def rootsPower (e : Env) : List (Val × Instr) :=
  [(e.base + addr 432, decrement),
   (e.base + addr (432 + 4), binary .test .rax .rcx),
   (e.base + addr (432 + 4 + 3), ⟨.jcc .ne (addr 61), 2⟩)]

def rootsWidth (e : Env) : List (Val × Instr) :=
  [(e.base + addr 441, copy .rcx .rax),
   (e.base + addr (441 + 3), shift .shr .rcx 61),
   (e.base + addr (441 + 3 + 4), ⟨.jcc .ne (addr 52), 2⟩)]

def rootsTail (e : Env) : List (Val × Instr) :=
  [(e.base + addr 450, shift .shl .rax 3)] ++ accumulationTrace e 454 2

theorem rootsNonzero {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (he : entry m a)
    {tr acs} (p : Point e 423 tr acs) :
    let count := n (decodeRoom m a.room) .dbRoots
    let path := tr ++ rootsRead e
    let read := acs ++ [readField a .dbRoots]
    CheckOutcome (count ≠ 0)
      (∃ q : Point e 432 path read,
        q.state.regs.get .rax = addr count ∧ q.state.regs.get .r8 = p.state.regs.get .r8)
      (Nonempty (Point e failureOffset path read)) := by
  constructor
  let count := n (decodeRoom m a.room) .dbRoots
  have hc : count < 2^64 := (decodeRoom m a.room .dbRoots).toNat_lt
  let p1 := loadRoom ha he p .rax .dbRoots 4 (by decide) rfl (by decide)
  let p2 := testAt ha p1 .rax rfl (by decide)
  have hcount : p1.state.regs.get .rax = addr count := rfl
  have ht : Cc.eval .e p2.state.flags = decide (count = 0) := by
    change Cc.eval .e (testState p1.state .rax).flags = _
    rw [testZero, BitVec.and_self, hcount]
    exact decide_eq_decide.mpr (addr_zero_iff hc)
  split
  · rename_i nz
    have no := ht.trans (decide_eq_false nz)
    let q := jumpToFailure ha p2 .e 70 2 false rfl (by decide) (by decide) no
    have hreg : q.state.regs = p1.state.regs := rfl
    refine ⟨⟨q.state, ?_, q.pc, q.frame⟩, (congrArg (Regs.get · .rax) hreg).trans hcount,
      (congrArg (Regs.get · .r8) hreg).trans (sizedLoadKeeps ha he p .rax .dbRoots 4 (by decide)
        rfl (by decide) .r8 (by decide))⟩
    simpa only [rootsRead, readField, List.append_assoc, List.singleton_append,
      List.cons_append, List.nil_append] using q.walked
  · rename_i z
    have yes := ht.trans (decide_eq_true (Classical.byContradiction z))
    let q := jumpToFailure ha p2 .e 70 2 true rfl (by decide) (by decide) yes
    refine ⟨⟨q.state, ?_, q.pc, q.frame⟩⟩
    simpa only [rootsRead, readField, List.append_assoc, List.singleton_append,
      List.cons_append, List.nil_append] using q.walked

theorem rootsIsPower {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {tr acs} (p : Point e 432 tr acs) (count : Nat) (hc : count < 2^64) (hn : count ≠ 0)
    (hreg : p.state.regs.get .rax = addr count) :
    CheckOutcome (count.isPowerOfTwo)
      (∃ q : Point e 441 (tr ++ rootsPower e) acs,
        q.state.regs.get .rax = addr count ∧ q.state.regs.get .r8 = p.state.regs.get .r8)
      (Nonempty (Point e failureOffset (tr ++ rootsPower e) acs)) := by
  constructor
  let p1 := decrementAt ha p rfl (by decide)
  let p2 := testAt ha p1 .rcx rfl (by decide)
  have hr : p1.state.regs.get .rax = addr count :=
    (Regs.get_set_ne _ _ _ _ (by decide)).trans hreg
  have hm : p1.state.regs.get .rcx = addr count - 1#64 := by
    change (p.state.regs.set .rcx (p.state.regs.get .rax - 1#64)).get .rcx = _
    rw [Regs.get_set_same, hreg]
  have htotal : p1.state.regs.get .r8 = p.state.regs.get .r8 := by
    change (p.state.regs.set .rcx (p.state.regs.get .rax - 1#64)).get .r8 = _
    exact Regs.get_set_ne _ _ _ _ (by decide)
  have ht : Cc.eval .ne p2.state.flags = decide (¬count.isPowerOfTwo) := by
    change Cc.eval .ne (testState p1.state .rcx).flags = _
    rw [testNotZero, hr, hm]
    exact decide_eq_decide.mpr (not_congr (rootsTest hc hn))
  split
  · rename_i power
    have no := ht.trans (decide_eq_false (not_not_intro power))
    let q := jumpToFailure ha p2 .ne 61 2 false rfl (by decide) (by decide) no
    have hreg : q.state.regs = p1.state.regs := rfl
    refine ⟨⟨q.state, ?_, q.pc, q.frame⟩, (congrArg (Regs.get · .rax) hreg).trans hr,
      (congrArg (Regs.get · .r8) hreg).trans htotal⟩
    simpa only [rootsPower, List.append_assoc, List.singleton_append,
      List.cons_append, List.nil_append] using q.walked
  · rename_i notPower
    have yes := ht.trans (decide_eq_true notPower)
    let q := jumpToFailure ha p2 .ne 61 2 true rfl (by decide) (by decide) yes
    refine ⟨⟨q.state, ?_, q.pc, q.frame⟩⟩
    simpa only [rootsPower, List.append_assoc, List.singleton_append,
      List.cons_append, List.nil_append] using q.walked

theorem rootsProductFits {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {tr acs} (p : Point e 441 tr acs) (count : Nat) (hc : count < 2^64)
    (hreg : p.state.regs.get .rax = addr count) :
    CheckOutcome (count * 8 < 2^64)
      (∃ q : Point e 450 (tr ++ rootsWidth e) acs,
        q.state.regs.get .rax = addr count ∧ q.state.regs.get .r8 = p.state.regs.get .r8)
      (Nonempty (Point e failureOffset (tr ++ rootsWidth e) acs)) := by
  constructor
  let p1 := copyRegister ha p .rcx .rax (by decide) rfl (by decide)
  let p2 := shiftRightRegister ha p1 .rcx 61 61 (by decide) rfl (by decide) rfl (by decide)
  have hcopy := copyWrites ha p .rcx .rax (by decide) rfl (by decide)
  have ht : Cc.eval .ne p2.state.flags = decide (2^64 ≤ count * 8) := by
    rw [shiftRightCheck ha p1 .rcx 61 61 (by decide) rfl (by decide) rfl (by decide), hcopy, hreg]
    exact decide_eq_decide.mpr ((not_congr (rootBytesHigh hc)).trans Nat.not_lt)
  split
  · rename_i fit
    have no := ht.trans (decide_eq_false (Nat.not_le_of_gt fit))
    let q := jumpToFailure ha p2 .ne 52 2 false rfl (by decide) (by decide) no
    have keep (r : GPR) (hne : .rcx ≠ r) : q.state.regs.get r = p.state.regs.get r :=
      (shiftRightKeep ha p1 .rcx 61 61 (by decide) rfl (by decide) rfl (by decide) r hne).trans
        (copyKeeps ha p .rcx .rax (by decide) rfl (by decide) r hne)
    refine ⟨⟨q.state, ?_, q.pc, q.frame⟩, (keep .rax (by decide)).trans hreg, keep .r8 (by decide)⟩
    simpa only [rootsWidth, List.append_assoc, List.singleton_append,
      List.cons_append, List.nil_append] using q.walked
  · rename_i large
    let q := jumpToFailure ha p2 .ne 52 2 true rfl (by decide) (by decide)
      (ht.trans (decide_eq_true (Nat.le_of_not_gt large)))
    refine ⟨⟨q.state, ?_, q.pc, q.frame⟩⟩
    simpa only [rootsWidth, List.append_assoc, List.singleton_append,
      List.cons_append, List.nil_append] using q.walked

end Lantern.Proofs.X86_64.lantern_node_size
