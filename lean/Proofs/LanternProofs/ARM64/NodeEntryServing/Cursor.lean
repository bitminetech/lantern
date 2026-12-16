import LanternProofs.ARM64.NodeEntryServing.Enter

namespace Lantern.Proofs.ARM64.NodeEntryServing

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeEntryServing Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}



structure Slots (e : Env) (a : Args) (s : State) : Prop where
  table : s.mem.read64 (addr (frameBase e a + 16)) = addr a.table
  layout : s.mem.read64 (addr (frameBase e a + 24)) = addr a.layout
  entry : s.mem.read64 (addr (frameBase e a + 32)) = addr a.block
  out : s.mem.read64 (addr (frameBase e a + 40)) = addr a.out

structure Cursor (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State) (i : Nat) : Prop where
  run : s.status = .Running
  pc : s.pc = wrapperPC e (4*i)
  sp : s.sp = addr (frameBase e a)
  preserved : ∀ j, 18 ≤ j → j ≤ 28 → s.readReg64 (argReg j) = e.state.readReg64 (argReg j)
  kept : SavedWords e a s 2
  frame : FrameMemory e s.mem.read8 s.mem
  outside : ∀ q, ¬stack e q → ¬Within a.out 8 q → s.mem.read8 q = m q

variable {i : Nat}

def atStep (e : Env) (a : Args) (i : Nat) (ac : List DataAccess := []) :=
  row e a (4*i) ac

def Decoded (i : Nat) (x : Instr) : Prop :=
  ∃ h : i < 18, ∀ b c,
    decode ((linkedArr b c)[i]'(by rw [callerLinkedArr_size];exact h)) = some x

theorem Cursor.al (C : Cursor e m a s i) (v : Admit e m a) : s.spAligned = true := by
  apply stateSpAligned
  have := room v
  have := e.state.sp.isLt
  rw [C.sp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : frameBase e a < 2^64)]
  exact frameAlign v

theorem one (v : Admit e m a) (C : Cursor e m a s i) {x : Instr} {ac : List DataAccess}
    (hd : Decoded i x) (nr : isReturn x = false) (nc : isCall x = false)
    (ev : mkEvent x s = ⟨s.pc,s.sp,ac,none⟩) :
    Prefix e s (e.prog.evalInst x s) [atStep e a i ac] := by
  obtain ⟨sz,h⟩ := hd
  have step := flatOne (i:=x) v.matching C.frame.loaded C.run C.pc (by omega)
    (by simpa only [Nat.mul_div_cancel_left _ (by decide : 0 < 4)] using sz)
    (by simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 4)];exact h) nr nc rfl
  rw [v.matching.mkEvent,ev,C.pc,C.sp] at step
  exact step

theorem tick (C : Cursor e m a s i) {d : BitVec 5}
    (small : d.toNat < 18)
    (pc : t.pc = s.pc + 4#64) (mem : t.mem = s.mem) (run : t.status = s.status) (sp : t.sp = s.sp)
    (rest : ∀ k : BitVec 5, k ≠ d → t.readReg64 (.gpr k) = s.readReg64 (.gpr k)) :
    Cursor e m a t (i+1) := by
  refine ⟨run.trans C.run,?_,sp.trans C.sp,?_,?_,by rw [mem];exact C.frame,by rw [mem];exact C.outside⟩
  · rw [pc,C.pc,advancePc,Nat.mul_succ]
  · intro j lo hi
    apply Eq.trans _ (C.preserved j lo hi)
    apply rest
    intro he
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at this
    omega
  · unfold SavedWords; rw [mem];exact C.kept

end Lantern.Proofs.ARM64.NodeEntryServing
