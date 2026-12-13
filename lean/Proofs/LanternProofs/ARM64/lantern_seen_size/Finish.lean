import LanternProofs.ARM64.lantern_seen_size.Checks

namespace Lantern.Proofs.ARM64.lantern_seen_size

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Models.ARM64.lantern_seen_size
open Lantern.Reference Lantern.Reference.SeenSize Lantern.Proofs.SeenSize
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

structure AddDone (e : Env) (a : Args) (i : Nat) (path : List Nat) (s : State) (sum : Nat) where
  p : Point e a (4 * (i + 2)) (path ++ [4 * i] ++ [4 * (i + 1)])
  total : value p.state 6 = addr sum
  fixed : ∀ j, j < 32 → j ≠ 6 → value p.state j = value s j

theorem addition (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a)
    {path : List Nat} {i : Nat} (p : Point e a (4 * i) path) (hi : i + 1 < 40)
    (r shift d : Nat) (lhs rhs : Nat) (hlhs : lhs < 2 ^ 64) (hrhs : rhs < 2 ^ 64)
    (acc : value p.state 6 = addr lhs) (term : value p.state r <<< shift = addr rhs)
    (hs : shift < 64) (hadd : instrs[i]! = adds 6 6 r shift)
    (hbranch : instrs[i + 1]! = .bCond .CS (addr d)) (hfail : 4 * (i + 1) + d = 152)
    (hplain : 4 * i ≠ 0 ∧ 4 * i ≠ 4 ∧ 4 * i ≠ 120 ∧ 4 * i ≠ 140)
    (hplain' : 4 * (i + 1) ≠ 0 ∧ 4 * (i + 1) ≠ 4 ∧ 4 * (i + 1) ≠ 120 ∧ 4 * (i + 1) ≠ 140) :
    if lhs + rhs < 2 ^ 64 then Nonempty (AddDone e a i path p.state (lhs + rhs))
    else Nonempty (Point e a 152 (path ++ [4 * i] ++ [4 * (i + 1)])) := by
  let q := checkedAdd ha (i := ⟨i, by omega⟩) p r shift hs hadd hplain
  have qs : q.state = addState p.state r shift := rfl
  have carry : q.state.pstate.c = decide (2 ^ 64 ≤ lhs + rhs) := by
    rw [qs]
    change (AddWithCarry64 (value p.state 6) (value p.state r <<< shift) false).2.c = _
    rw [acc, term]
    exact sumCarryOfNat hlhs hrhs
  by_cases hsum : lhs + rhs < 2 ^ 64
  · rw [ite_eq_left hsum]
    have pass := carry.trans (decide_eq_false (Nat.not_le_of_gt hsum))
    let z := checkCarry ha (i := ⟨i + 1, hi⟩) q d false pass hbranch hplain'
    have zs : z.state = q.state.setPC (q.state.pc + 4) := rfl
    refine ⟨⟨z, ?_, ?_⟩⟩
    · simp only [zs, qs, addState, value_setPC, value_advancePC, value_setPState,
        value_put_same _ 6 (by decide), acc, term, wordAdd]
    · intro j hj h6
      simp only [zs, qs, addState, value_setPC, value_advancePC, value_setPState,
        value_put_ne _ _ _ (by decide : 6 < 32) hj h6]
  · rw [ite_eq_right hsum]
    have fail := carry.trans (decide_eq_true (Nat.le_of_not_gt hsum))
    exact ⟨hfail ▸ checkCarry ha (i := ⟨i + 1, hi⟩) q d true fail hbranch hplain'⟩

structure RootsDone (e : Env) (a : Args) (path : List Nat) (initial : State) (roots : Nat) where
  p : Point e a 132 (path ++ [120] ++ [124] ++ [128])
  roots : value p.state 4 = addr roots
  fixed : ∀ j, j < 32 → j ≠ 4 → j ≠ 8 → value p.state j = value initial j

theorem roots (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a) (he : entry m a)
    {path : List Nat} (p : Point e a 120 path) (hinput : value p.state 0 = addr a.room) :
    if roomRoots m a * 128 < 2 ^ 64 then Nonempty (RootsDone e a path p.state (roomRoots m a))
    else Nonempty (Point e a 152 (path ++ [120] ++ [124] ++ [128])) := by
  have ptr : value p.state 0 + 32 = addr (a.room + 32) := by
    rw [hinput]
    exact addrAdd _ _
  have read : p.state.mem.canRead (value p.state 0 + 32) 8 = true := by
    rw [ptr, p.frame.mem]
    exact roomPermissions e m a he ha (by decide)
  let s124 := (put p.state 4 (addr (roomRoots m a))).advancePC
  have h124 : e.prog.evalInst instrs[30]! p.state = s124 := by
    rw [show instrs[30]! = loadRoots by rfl, loadRootsStep _ _ read, ptr, p.frame.mem,
      regRead e m a ha 32]
    rfl
  have ev120 : event instrs[30]! p.state = atOffset e a 120 := by
    change Event.mk p.state.pc p.state.sp [⟨false, value p.state 0 + 32, 8⟩] none = _
    rw [p.atPC, p.frame.sp, ptr]
    rfl
  let q124 := p.next ha (i := ⟨30, by decide⟩) (writtenFrame _ _ _ (by decide))
     (nextOff := 124) p.pcAfter rfl rfl h124 ev120
  let s128 := (put s124 8 (value s124 4 >>> (57 : Nat))).advancePC
  let q128 := assign ha (i := ⟨31, by decide⟩) q124 8 (value s124 4 >>> (57 : Nat))
    (by decide) rfl rfl rfl (by decide) (lsrStep _ s124 8 4 57 (by decide))
  have eq8 : value q128.state 8 = addr (roomRoots m a) >>> (57 : Nat) := by
    change value s128 8 = _
    simp only [s128, s124, value_advancePC, value_put_same _ _ (by decide : 8 < 31),
      value_put_same _ _ (by decide : 4 < 31)]
  have rootTest := highRootTest (r := roomRoots m a) (SeenSize.u64At_lt _ _)
  by_cases fit : roomRoots m a * 128 < 2 ^ 64
  · rw [ite_eq_left fit]
    have pass : (value q128.state 8 != 0) = false := by rw [eq8, rootTest.mpr fit]; rfl
    let q132 := checkZero ha (i := ⟨32, by decide⟩) q128 8 24 false pass rfl (by decide)
    let s132 := s128.setPC (s128.pc + 4)
    refine ⟨⟨q132, ?_, ?_⟩⟩
    · change value s132 4 = _
      simp (disch := decide) only [s132, s128, s124, value_setPC, value_advancePC,
        value_put_same, value_put_ne]
    · intro j hj h4 h8
      change value s132 j = _
      simp only [s132, s128, s124, value_setPC, value_advancePC,
        value_put_ne _ _ _ (by decide : 4 < 32) hj h4,
        value_put_ne _ _ _ (by decide : 8 < 32) hj h8]
  · rw [ite_eq_right fit]
    have fail : (value q128.state 8 != 0) = true := bne_iff_ne.mpr
      (fun h => fit (rootTest.mp (eq8 ▸ h)))
    exact ⟨checkZero ha (i := ⟨32, by decide⟩) q128 8 24 true fail rfl (by decide)⟩

theorem successAt (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a)
    (he : entry m a) {path : List Nat} (p : Point e a 140 path)
    (hout : value p.state 1 = addr a.size) (htotal : value p.state 6 = addr (exact m a))
    (hsuccess : outcome true m a = .success) (hpath : offsets m a = path ++ [140, 144, 148]) :
    Nonempty (Replay e m a) := by
  have permit : p.state.mem.canWrite (value p.state 1) 8 = true := by
    rw [hout, p.frame.mem]
    exact sizePermissions e m a he ha
  let u := (p.state.setMem (p.state.mem.write64 (addr a.size) (addr (exact m a)))).advancePC
  have step140 : e.prog.evalInst instrs[35]! p.state = u := by
    rw [show instrs[35]! = storeSize from rfl, storeStep _ _ permit, hout, htotal]
  have ev140 : event instrs[35]! p.state = atOffset e a 140 := by
    change Event.mk p.state.pc p.state.sp [⟨true, value p.state 1 + 0#64, 8⟩] none = _
    rw [p.atPC, p.frame.sp, BitVec.add_zero, hout]
    rfl
  have hcode : e.prog.CodeLoaded p.state.mem := p.frame.mem.symm ▸ ha.2.loaded
  have hlive := p.frame.status.trans ha.2.running
  have ss := single ha.1 (i := ⟨35, by decide⟩) hcode p.atPC hlive rfl rfl step140 ev140
  have hu : u.pc = e.base + addr 144 := p.pcAfter
  have umem : u.mem = e.state.mem.write64 (addr a.size) (addr (exact m a)) := by
    change p.state.mem.write64 (addr a.size) (addr (exact m a)) = _
    rw [p.frame.mem]
  have hcode' : e.prog.CodeLoaded u.mem := by
    rw [umem]
    exact imagePreserved e m a he ha _
  let v := (put u 0 0).advancePC
  have ev144 : event instrs[36]! u = atOffset e a 144 := by
    change Event.mk u.pc p.state.sp [] none = _
    rw [hu, p.frame.sp]
    rfl
  have sm := single ha.1 (s := u) (i := ⟨36, by decide⟩) hcode' hu hlive rfl rfl
    (moveStep e.prog u 0 0) ev144
  have hv : v.pc = e.base + addr 148 := by
    change u.pc + 4#64 = _
    rw [hu, BitVec.add_assoc]
    rfl
  let out := v.setPC (value v 30)
  have ev148 : event retInst v = atOffset e a 148 := by
    change Event.mk v.pc p.state.sp [] none = _
    rw [hv, p.frame.sp]
    rfl
  have sr := last ha.1 (s := v) (i := ⟨37, by decide⟩) hcode' hv hlive rfl (retStep e.prog v) ev148
  have full := p.seg.prepend (ss.prepend (sm.prepend sr))
  refine ⟨⟨out, ?_, ?_, ?_, ?_⟩⟩
  · rw [hpath]
    simpa only [events, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.singleton_append] using full
  · rw [ite_eq_left hsuccess]
    exact umem
  · rw [ite_eq_left hsuccess]
    exact value_put_same u 0 (by decide) 0
  · refine ⟨⟨?_, p.frame.sp, ?_, ?_⟩, p.frame.fp⟩
    · change value v 30 = _
      simp only [v, value_advancePC, value_put_ne _ _ _ (by decide : 0 < 32)
        (by decide : 30 < 32) (by decide : 30 ≠ 0)]
      exact p.frame.saved 30 (by decide) (by decide)
    · intro j hj hk
      simp only [out, v, value_setPC, value_advancePC, value_put_ne _ _ _
        (by decide : 0 < 32) (by omega : j < 32) (by omega : j ≠ 0)]
      exact p.frame.saved j (by omega) (by omega)
    · simp only [out, v, value_setPC, value_advancePC, value_put_ne _ _ _
        (by decide : 0 < 32) (by decide : 18 < 32) (by decide : 18 ≠ 0)]
      exact p.frame.saved 18 (by decide) (by decide)

end Lantern.Proofs.ARM64.lantern_seen_size
