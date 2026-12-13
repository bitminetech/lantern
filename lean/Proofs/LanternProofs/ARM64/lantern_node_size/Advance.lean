import LanternProofs.ARM64.lantern_node_size.Points

namespace Lantern.Proofs.ARM64.lantern_node_size

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Models.ARM64.lantern_node_size
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.DbSize Lantern.Proofs.NodeSize
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

abbrev failureOffset : Nat := 536

def loadAt {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : entry m a)
    (ha : admitted e m a) {i : Fin 136} {path : List Nat} (p : Point e a (4 * i.val) path)
    (dst : Nat) (f : Field) (hreg : 2 ≤ dst ∧ dst < 18)
    (hd : instrs[i.val]! = load dst (addr f.offset)) :
    Point e a (4 * i.val + 4) (path ++ [4 * i.val]) := by
  have input : value p.state 0 = addr a.room := (p.frame.args 0 (by decide)).trans (ha.2.argRegs 0 (by simp [argsList]))
  have ptr : value p.state 0 + addr f.offset = addr (a.room + f.offset) := by
    rw [input, addrAdd]
  have hr : p.state.mem.canRead (value p.state 0 + addr f.offset) 8 = true := by
    rw [ptr, p.frame.mem]
    exact roomPermissions e m a he ha (fieldFits f)
  refine assign ha p dst (addr (n (decodeRoom m a.room) f)) hreg hd rfl rfl ?_ ?_
  · change [DataAccess.mk false (value p.state 0 + addr f.offset) 8] =
      [DataAccess.mk false (addr a.room + addr f.offset) 8]
    rw [input]
  · rw [loadStep _ _ _ _ hr, ptr, p.frame.mem, regRead e m a ha]
    simp only [n, decodeField]

def flagAssign {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    {i : Fin 136} {path : List Nat} (p : Point e a (4 * i.val) path)
    (reg : Nat) (v : BitVec 64) (flag : PState) (hr : 2 ≤ reg ∧ reg < 18)
    {d : Instr} (hd : instrs[i.val]! = d) (hc : isReturn d = false) (hn : isCall d = false)
    (hev : dataAccesses d p.state = accessesAt a d)
    (hs : e.prog.evalInst d p.state = ((put p.state reg v).setPState flag).advancePC) :
    Point e a (4 * i.val + 4) (path ++ [4 * i.val]) := by
  let after := ((put p.state reg v).setPState flag).advancePC
  have hframe : Frame p.state after := by
    obtain ⟨hm, hp, hst, hreg, hf, harg⟩ := frame_put p.state reg hr v
    exact ⟨hm, hp, hst, fun j hj hk => (value_advancePC _ _).trans
      ((value_setPState _ _ _).trans (hreg j hj hk)), hf, fun j hj =>
        (value_advancePC _ _).trans ((value_setPState _ _ _).trans (harg j hj))⟩
  exact p.next ha hframe p.pcAfter (hd.symm ▸ hc) (hd.symm ▸ hn)
    (hd.symm ▸ hs) (hd.symm ▸ eventMatches p d hd hev hn)

def check {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    {i : Fin 136} {path : List Nat} (p : Point e a (4 * i.val) path)
    (dest : Nat) (htarget : 4 * i.val ≤ dest) (take : Bool)
    {d : Instr} (hd : instrs[i.val]! = d) (hc : isReturn d = false) (hn : isCall d = false)
    (hev : dataAccesses d p.state = accessesAt a d)
    (hs : e.prog.evalInst d p.state = p.state.setPC
      (if take then p.state.pc + addr (dest - 4 * i.val) else p.state.pc + 4)) :
    Point e a (if take then dest else 4 * i.val + 4) (path ++ [4 * i.val]) := by
  have hpc : (p.state.setPC
      (if take then p.state.pc + addr (dest - 4 * i.val) else p.state.pc + 4)).pc =
      e.base + addr (if take then dest else 4 * i.val + 4) := by
    cases take
    · exact p.pcAfter
    · change p.state.pc + addr (dest - 4 * i.val) = e.base + addr dest
      rw [p.atPC, BitVec.add_assoc, addrAdd, Nat.add_sub_of_le htarget]
  exact p.next ha (out := p.state.setPC
      (if take then p.state.pc + addr (dest - 4 * i.val) else p.state.pc + 4))
    (neutralFrame rfl rfl rfl (value_setPC _ _) rfl) hpc
    (hd.symm ▸ hc) (hd.symm ▸ hn) (hd.symm ▸ hs)
    (hd.symm ▸ eventMatches p d hd hev hn)

def checkZero {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    {i : Fin 136} {path : List Nat} (p : Point e a (4 * i.val) path)
    (x : Nat) (test take : Bool) (hb : 4 * i.val ≤ failureOffset)
    (ht : ((value p.state x == 0#64) != test) = take)
    (hd : instrs[i.val]! = zeroBranch test x (addr (failureOffset - 4 * i.val))) :
    Point e a (if take then failureOffset else 4 * i.val + 4) (path ++ [4 * i.val]) :=
  check ha p failureOffset hb take hd rfl rfl rfl (zeroStep _ _ _ _ _ _ ht)

def checkCarry {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    {i : Fin 136} {path : List Nat} (p : Point e a (4 * i.val) path)
    (take : Bool) (hb : 4 * i.val ≤ failureOffset) (ht : p.state.pstate.c = take)
    (hd : instrs[i.val]! = .bCond .CS (addr (failureOffset - 4 * i.val))) :
    Point e a (if take then failureOffset else 4 * i.val + 4) (path ++ [4 * i.val]) :=
  check ha p failureOffset hb take hd rfl rfl rfl (carryStep _ _ _ _ ht)

def addState (s : State) (src : Nat) : State :=
  ((put s 12 (value s 12 + value s src)).setPState
    (AddWithCarry64 (value s 12) (value s src) false).2).advancePC

def addAt {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    {i : Fin 136} {path : List Nat} (p : Point e a (4 * i.val) path) (src : Nat)
    (hd : instrs[i.val]! = adds 12 12 src 0) :
    Point e a (4 * i.val + 4) (path ++ [4 * i.val]) :=
  flagAssign ha p 12 (value p.state 12 + value p.state src)
    (AddWithCarry64 (value p.state 12) (value p.state src) false).2
    (by decide) hd rfl rfl rfl (by
      simpa only [BitVec.shiftLeft_zero] using (addsStep e.prog p.state 12 12 src 0 (by decide)))

end Lantern.Proofs.ARM64.lantern_node_size
