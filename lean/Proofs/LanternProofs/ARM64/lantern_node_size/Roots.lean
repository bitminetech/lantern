import LanternProofs.ARM64.lantern_node_size.Lists

namespace Lantern.Proofs.ARM64.lantern_node_size

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Models.ARM64.lantern_node_size
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.DbSize Lantern.Proofs.NodeSize
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

abbrev rootPrior : Instr := .addSubImm .W64 .SUB (r 11) (r 10) 1 false

theorem decrementStep (p : Program) (s : State) :
    p.evalInst rootPrior s = (put s 11 (value s 10 - 1#64)).advancePC := by
  have h (v : BitVec 64) : (AddWithCarry64 v 18446744073709551614#64 true).1 = v - 1#64 := by
    simp only [AddWithCarry64, BitVec.truncate, BitVec.zeroExtend, ite_true]
    bv_omega
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.readReg, State.writeReg, h] <;> rfl

def tested (s : State) : PState :=
  ((evalLogical .W64 .ANDS (value s 10) (value s 11) s.pstate).2.getD s.pstate)

theorem testStep (p : Program) (s : State) :
    p.evalInst testRoots s = (s.setPState (tested s)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, shiftVal, shift64, evalLogical, State.readReg,
    State.writeReg, State.writeReg64, tested] <;> rfl

private theorem flagOnly (s : State) (flags : PState) :
    Frame s (s.setPState flags).advancePC := by
  have values (i : Nat) : value (s.setPState flags).advancePC i = value s i := by
    rw [value_advancePC, value_setPState]
  exact ⟨rfl, rfl, rfl, fun i _ _ => values i, rfl, fun i _ => values i⟩

private def flagAt {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    {i : Fin 136} {path : List Nat} (p : Point e a (4 * i.val) path) (flag : PState)
    {d : Instr} (hd : instrs[i.val]! = d) (hc : isReturn d = false) (hn : isCall d = false)
    (hev : dataAccesses d p.state = accessesAt a d)
    (hs : e.prog.evalInst d p.state = (p.state.setPState flag).advancePC) :
    Point e a (4 * i.val + 4) (path ++ [4 * i.val]) := by
  refine p.next ha (out := (p.state.setPState flag).advancePC) (flagOnly p.state flag) p.pcAfter
    (hd.symm ▸ hc) (hd.symm ▸ hn) (hd.symm ▸ hs) (hd.symm ▸ eventMatches p d hd hev hn)

def testAt {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    {path : List Nat} (p : Point e a 448 path) : Point e a 452 (path ++ [448]) :=
  flagAt ha (i := ⟨112, by decide⟩) p (tested p.state) (d := testRoots) rfl rfl rfl rfl
    (testStep e.prog p.state)

def checkNE {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    {path : List Nat} (p : Point e a 452 path) (take : Bool) (h : (!p.state.pstate.z) = take) :
    Point e a (if take then failureOffset else 456) (path ++ [452]) :=
  check ha (i := ⟨113, by decide⟩) p failureOffset (by decide) take
    (d := .bCond .NE 84) rfl rfl rfl rfl (notEqualStep e.prog p.state 84 take h)

theorem checkedRootZero {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : entry m a) {path : List Nat} (p : Point e a 436 path) :
    let root := n (decodeRoom m a.room) .dbRoots
    if root ≠ 0 then
      ∃ q : Point e a 444 (path ++ [436, 440]), value q.state 10 = addr root ∧
        value q.state 12 = value p.state 12
    else Nonempty (Point e a failureOffset (path ++ [436, 440])) := by
  let root := n (decodeRoom m a.room) .dbRoots
  have hr : root < 2^64 := (decodeRoom m a.room .dbRoots).toNat_lt
  let q := loadAt he ha (i := ⟨109, by decide⟩) p 10 .dbRoots (by decide) rfl
  have hcount : value q.state 10 = addr root := by
    change value (put p.state 10 (addr root)).advancePC 10 = _
    rw [value_advancePC, value_put_same _ _ (by decide : 10 < 31)]
  have hprior : value q.state 12 = value p.state 12 := by
    change value (put p.state 10 (addr root)).advancePC 12 = _
    rw [value_advancePC, value_put_ne _ _ _ (by decide : 10 < 32) (by decide : 12 < 32)
      (by decide : 12 ≠ 10)]
  dsimp only
  split
  · rename_i nz
    have h : ((value q.state 10 == 0#64) != false) = false := by
      have hzero : value q.state 10 ≠ 0#64 := fun h => nz ((addr_zero_iff hr).1 (hcount.symm.trans h))
      simp [hzero]
    let u := checkZero ha (i := ⟨110, by decide⟩) q 10 false false (by decide) h rfl
    refine ⟨⟨u.state, ?_, u.frame, u.atPC⟩, (value_setPC _ _ _).trans hcount,
      (value_setPC _ _ _).trans hprior⟩
    simpa only [List.append_assoc, List.singleton_append] using u.seg
  · rename_i z
    have heq : root = 0 := Classical.byContradiction z
    have h : ((value q.state 10 == 0#64) != false) = true := by rw [hcount, heq]; rfl
    let u := checkZero ha (i := ⟨110, by decide⟩) q 10 false true (by decide) h rfl
    refine ⟨⟨u.state, ?_, u.frame, u.atPC⟩⟩
    simpa only [List.append_assoc, List.singleton_append] using u.seg

theorem checkedRootPower {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {path : List Nat} (p : Point e a 444 path)
    (root : Nat) (hr : root < 2^64) (hn : root ≠ 0) (hroot : value p.state 10 = addr root) :
    if root.isPowerOfTwo then
      ∃ q : Point e a 456 (path ++ [444, 448, 452]), value q.state 10 = addr root ∧
        value q.state 12 = value p.state 12
    else Nonempty (Point e a failureOffset (path ++ [444, 448, 452])) := by
  let q := assign ha (i := ⟨111, by decide⟩) p 11 (value p.state 10 - 1#64) (by decide)
    rfl rfl rfl rfl (decrementStep _ _)
  let t := testAt ha q
  have hrq : value q.state 10 = addr root := by
    change value (put p.state 11 (value p.state 10 - 1#64)).advancePC 10 = _
    simp only [value_advancePC, value_put_ne _ _ _ (by decide : 11 < 32) (by decide : 10 < 32)
      (by decide : 10 ≠ 11), hroot]
  have hd : value q.state 11 = addr root - 1#64 := by
    change value (put p.state 11 (value p.state 10 - 1#64)).advancePC 11 = _
    rw [value_advancePC, value_put_same _ _ (by decide : 11 < 31), hroot]
  have hz : t.state.pstate.z = decide root.isPowerOfTwo := by
    change (tested q.state).z = _
    rw [show (tested q.state).z = decide (value q.state 10 &&& value q.state 11 = 0#64) by
      by_cases h : value q.state 10 &&& value q.state 11 = 0#64 <;> simp [tested, evalLogical, h], hrq, hd]
    exact decide_eq_decide.mpr (rootsTest hr hn)
  split
  · rename_i power
    have ok : (!t.state.pstate.z) = false := by rw [hz, decide_eq_true power]; rfl
    let u := checkNE ha t false ok
    refine ⟨⟨u.state, ?_, u.frame, u.atPC⟩, ?_, ?_⟩
    · simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using u.seg
    · change value (((q.state.setPState (tested q.state)).advancePC).setPC _) 10 = _
      simp only [value_setPC, value_setPState, value_advancePC, hrq]
    · change value (((q.state.setPState (tested q.state)).advancePC).setPC _) 12 = _
      simp only [value_setPC, value_setPState, value_advancePC]
      change value (put p.state 11 (value p.state 10 - 1#64)).advancePC 12 = _
      simp only [value_advancePC, value_put_ne _ _ _ (by decide : 11 < 32) (by decide : 12 < 32)
        (by decide : 12 ≠ 11)]
  · rename_i bad
    have h : (!t.state.pstate.z) = true := by rw [hz, decide_eq_false bad]; rfl
    let u := checkNE ha t true h
    refine ⟨⟨u.state, ?_, u.frame, u.atPC⟩⟩
    simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using u.seg

theorem checkedRootWidth {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {path : List Nat} (p : Point e a 456 path)
    (root : Nat) (hr : root < 2^64) (hroot : value p.state 10 = addr root) :
    if root * 8 < 2^64 then
      ∃ q : Point e a 468 (path ++ [456, 460, 464]), value q.state 10 = addr (root * 8) ∧
        value q.state 12 = value p.state 12
    else Nonempty (Point e a failureOffset (path ++ [456, 460])) := by
  let u := assign ha (i := ⟨114, by decide⟩) p 11 (value p.state 10 >>> (61 : Nat)) (by decide)
    rfl rfl rfl rfl (lsrStep _ _ 11 10 61 (by decide))
  have hs : value u.state 11 = addr root >>> (61 : Nat) := by
    change value (put p.state 11 (value p.state 10 >>> (61 : Nat))).advancePC 11 = _
    rw [value_advancePC, value_put_same _ _ (by decide : 11 < 31), hroot]
  have hz : value u.state 11 = 0#64 ↔ root * 8 < 2^64 := hs ▸ rootBytesHigh hr
  split
  · rename_i good
    have pass : ((value u.state 11 == 0#64) != true) = false := by rw [hz.mpr good]; rfl
    let v := checkZero ha (i := ⟨115, by decide⟩) u 11 true false (by decide) pass rfl
    let z := assign ha (i := ⟨116, by decide⟩) v 10 (value v.state 10 <<< (3 : Nat)) (by decide)
      rfl rfl rfl rfl (lslStep _ _ 10 10 3 (by decide) (by decide))
    refine ⟨⟨z.state, ?_, z.frame, z.atPC⟩, ?_, ?_⟩
    · simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using z.seg
    · change value (put v.state 10 (value v.state 10 <<< (3 : Nat))).advancePC 10 = _
      rw [value_advancePC, value_put_same _ _ (by decide : 10 < 31)]
      change value (u.state.setPC _) 10 <<< (3 : Nat) = _
      rw [value_setPC]
      change value (put p.state 11 (value p.state 10 >>> (61 : Nat))).advancePC 10 <<< (3 : Nat) = _
      rw [value_advancePC, value_put_ne _ _ _ (by decide : 11 < 32) (by decide : 10 < 32)
        (by decide : 10 ≠ 11), hroot, rootBytesLow]
    · change value (put v.state 10 (value v.state 10 <<< (3 : Nat))).advancePC 12 = _
      rw [value_advancePC, value_put_ne _ _ _ (by decide : 10 < 32) (by decide : 12 < 32)
        (by decide : 12 ≠ 10)]
      change value ((put p.state 11 (value p.state 10 >>> (61 : Nat))).advancePC.setPC _) 12 = _
      simp only [value_setPC, value_advancePC, value_put_ne _ _ _ (by decide : 11 < 32) (by decide : 12 < 32)
        (by decide : 12 ≠ 11)]
  · rename_i bad
    have fail : ((value u.state 11 == 0#64) != true) = true := by
      have nz : value u.state 11 ≠ 0#64 := fun h => bad (hz.mp h)
      simp [nz]
    let v := checkZero ha (i := ⟨115, by decide⟩) u 11 true true (by decide) fail rfl
    refine ⟨⟨v.state, ?_, v.frame, v.atPC⟩⟩
    simpa only [List.append_assoc, List.singleton_append] using v.seg

end Lantern.Proofs.ARM64.lantern_node_size
