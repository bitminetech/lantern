import LanternProofs.ARM64.lantern_seen_size.Replay
import LanternProofs.ARM64.lantern_seen_size.TailOps

namespace Lantern.Proofs.ARM64.lantern_seen_size

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Models.ARM64.lantern_seen_size
open Lantern.Reference Lantern.Reference.SeenSize Lantern.Proofs.SeenSize
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

/-- Retire a register-only instruction that advances to the next word. -/
def assign {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    {path : List Nat} {i : Fin 40} (p : Point e a (4 * i.val) path)
    (j : Nat) (v : BitVec 64) (hj : j < 18)
    (hc : isReturn instrs[i.val]! = false) (hn : isCall instrs[i.val]! = false)
    (hdata : dataAccesses instrs[i.val]! p.state = [])
    (hp : 4 * i.val ≠ 0 ∧ 4 * i.val ≠ 4 ∧ 4 * i.val ≠ 120 ∧ 4 * i.val ≠ 140)
    (hstep : e.prog.evalInst instrs[i.val]! p.state = (put p.state j v).advancePC) :
    Point e a (4 * i.val + 4) (path ++ [4 * i.val]) :=
  p.next ha (writtenFrame p.state j v hj) (show p.state.pc + 4#64 = _ from p.pcAfter)
    hc hn hstep (eventPure p instrs[i.val]! hdata hn hp)

theorem state_assign {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {path : List Nat} {i : Fin 40} (p : Point e a (4 * i.val) path)
    (j : Nat) (v : BitVec 64) (hj : j < 18)
    (hc : isReturn instrs[i.val]! = false) (hn : isCall instrs[i.val]! = false)
    (hdata : dataAccesses instrs[i.val]! p.state = [])
    (hp : 4 * i.val ≠ 0 ∧ 4 * i.val ≠ 4 ∧ 4 * i.val ≠ 120 ∧ 4 * i.val ≠ 140)
    (hstep : e.prog.evalInst instrs[i.val]! p.state = (put p.state j v).advancePC) :
    (assign ha p j v hj hc hn hdata hp hstep).state = (put p.state j v).advancePC := rfl

def afterLoop (m : Lantern.Reference.Memory) (a : Args) :=
  [0, 4, 8, 12, 16, 20, 24] ++ loopPath (loopCount (roomKeys m a))

structure Base (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  p : Point e a 64 (((((afterLoop m a ++ [44]) ++ [48]) ++ [52]) ++ [56]) ++ [60])
  bits : value p.state 3 = addr (roomBits m a)
  blocks : value p.state 4 = addr (roomBlocks m a)
  headers : value p.state 5 = addr (roomHeaders m a)
  total : value p.state 6 = addr (initialSize (roomKeys m a))
  input : value p.state 0 = addr a.room
  output : value p.state 1 = addr a.size

def baseStage (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (hk : roomKeys m a < 2 ^ 31) (b : Begin e m a) : Base e m a := by
  let p48 := assign ha (i := ⟨11, by decide⟩) b.p 7 (value b.p.state 7 <<< (2 : Nat))
    (by decide) rfl rfl rfl (by decide) (lslStep _ _ 7 7 2 (by decide) (by decide))
  let p52 := assign ha (i := ⟨12, by decide⟩) p48 7 (value p48.state 7 + 7)
    (by decide) rfl rfl rfl (by decide) (plus7Step _ _)
  let p56 := assign ha (i := ⟨13, by decide⟩) p52 7 (value p52.state 7 &&& -8#64)
    (by decide) rfl rfl rfl (by decide) (maskStep _ _)
  let p60 := assign ha (i := ⟨14, by decide⟩) p56 6
    (value p56.state 6 + (value p56.state 7 <<< (0 : Nat)))
    (by decide) rfl rfl rfl (by decide) (addStep _ _ 6 6 7 0 (by decide))
  let p64 := assign ha (i := ⟨15, by decide⟩) p60 6
    (value p60.state 6 + (value p60.state 2 <<< (5 : Nat)))
    (by decide) rfl rfl rfl (by decide) (addStep _ _ 6 6 2 5 (by decide))
  let s48 := (put b.p.state 7 (value b.p.state 7 <<< (2 : Nat))).advancePC
  let s52 := (put s48 7 (value s48 7 + 7)).advancePC
  let s56 := (put s52 7 (value s52 7 &&& -8#64)).advancePC
  let s60 := (put s56 6 (value s56 6 + (value s56 7 <<< (0 : Nat)))).advancePC
  let s64 := (put s60 6 (value s60 6 + (value s60 2 <<< (5 : Nat)))).advancePC
  refine ⟨p64, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    change value s64 _ = _
    simp (disch := decide) only [s64, s60, s56, s52, s48, value_advancePC, value_put_same, value_put_ne,
      BitVec.shiftLeft_zero, b.keys, b.bits, b.blocks, b.headers, b.fixed,
      b.slots, b.input, b.output]
  exact indexSum (roomKeys m a) hk

end Lantern.Proofs.ARM64.lantern_seen_size
