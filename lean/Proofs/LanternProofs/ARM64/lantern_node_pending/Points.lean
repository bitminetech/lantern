import LanternProofs.ARM64.lantern_node_pending.Facts

namespace Lantern.Proofs.ARM64.lantern_node_pending

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodePending
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

abbrev Memory := Lantern.Reference.Memory

def Prefix (e : Env) (s : State) (path : List Event) : Prop :=
  ∀ final rest, DWalk e.prog e.mkEvent 0 s final rest →
    DWalk e.prog e.mkEvent 0 e.state final (path ++ rest)

structure Point (e : Env) (i : Nat) (trace : List Event) where
  state : State
  pc : state.pc = e.base + addr (4 * i)
  sp : state.sp = e.state.sp
  live : state.status = .Running
  loaded : e.prog.CodeLoaded state.mem
  saved : ∀ k, 18 ≤ k → k ≤ 30 → value state k = value e.state k
  fp : floatingState state = floatingState e.state
  stateArg : value state 0 = value e.state 0
  outArg : value state 2 = value e.state 2
  walked : Prefix e state trace

def enter (ha : admitted e m a) : Point e 0 [] :=
  ⟨e.state, pcEntry ha, rfl, ha.2.running, ha.2.loaded, fun _ _ _ => rfl, rfl, rfl, rfl,
    fun _ _ h => h⟩

def Point.reindex (p : Point e i tr) (idx : i = j) (trace : tr = tr') : Point e j tr' :=
  ⟨p.state, idx ▸ p.pc, p.sp, p.live, p.loaded, p.saved, p.fp, p.stateArg, p.outArg, trace ▸ p.walked⟩

def Point.obs (p : Point e i tr) (acc : List DataAccess) : Observed e i acc :=
  ⟨p.state, p.pc, p.sp, p.live, p.loaded, p.saved, p.fp⟩

theorem Point.next (p : Point e i tr) (ha : Match e a)
    {ins : Instr} {acc : List DataAccess} {t : State}
    (fits : i < (words a.preset a.fork).size)
    (atPc : (instructions a.preset a.fork)[i]! = ins)
    (nr : isReturn ins = false) (nc : isCall ins = false)
    (access : dataAccesses ins p.state = acc) (target : (event ins p.state).target = none)
    (step : e.prog.evalInst ins p.state = t) :
    Prefix e t (tr ++ [atIndex e i acc]) := by
  intro f rest h
  have tail := stepAt ha (p.obs acc) fits ins atPc nr nc (eventAt (p.obs acc) access target) step h
  simpa only [List.append_assoc, List.singleton_append] using p.walked f _ tail

def Point.putReg (p : Point e i tr) (ha : Match e a)
    {ins : Instr} {acc : List DataAccess} {d : Nat} {v : BitVec 64}
    (fits : i < (words a.preset a.fork).size)
    (atPc : (instructions a.preset a.fork)[i]! = ins)
    (nr : isReturn ins = false) (nc : isCall ins = false)
    (access : dataAccesses ins p.state = acc) (target : (event ins p.state).target = none)
    (step : e.prog.evalInst ins p.state = put p.state d v)
    (hd : d < 18) (notState : d ≠ 0) (notOut : d ≠ 2) :
    Point e (i + 1) (tr ++ [atIndex e i acc]) :=
  ⟨put p.state d v, (putPC _ _ _).trans (pcNext p.pc), p.sp, p.live, p.loaded,
    fun k lo hi => (putOther _ _ _ _ (by omega) (by omega) (by omega)).trans (p.saved k lo hi),
    p.fp, (putOther _ _ _ _ (by omega) (by decide) (Ne.symm notState)).trans p.stateArg,
    (putOther _ _ _ _ (by omega) (by decide) (Ne.symm notOut)).trans p.outArg,
    p.next ha fits atPc nr nc access target step⟩

def Point.writeMem (p : Point e i tr) (ha : Match e a)
    {ins : Instr} {acc : List DataAccess} {mem : Arm64.Memory}
    (fits : i < (words a.preset a.fork).size)
    (atPc : (instructions a.preset a.fork)[i]! = ins)
    (nr : isReturn ins = false) (nc : isCall ins = false)
    (access : dataAccesses ins p.state = acc) (target : (event ins p.state).target = none)
    (step : e.prog.evalInst ins p.state = putMem p.state mem) (loaded : e.prog.CodeLoaded mem) :
    Point e (i + 1) (tr ++ [atIndex e i acc]) :=
  ⟨putMem p.state mem, (putMemPC _ _).trans (pcNext p.pc), p.sp, p.live, loaded,
    p.saved, p.fp, p.stateArg, p.outArg, p.next ha fits atPc nr nc access target step⟩

def Point.jump (p : Point e i tr) (ha : Match e a)
    {ins : Instr} {dst : Nat}
    (fits : i < (words a.preset a.fork).size)
    (atPc : (instructions a.preset a.fork)[i]! = ins)
    (nr : isReturn ins = false) (nc : isCall ins = false)
    (access : dataAccesses ins p.state = []) (target : (event ins p.state).target = none)
    (step : e.prog.evalInst ins p.state = p.state.setPC (e.base + addr (4 * dst))) :
    Point e dst (tr ++ [atIndex e i []]) :=
  ⟨p.state.setPC _, rfl, p.sp, p.live, p.loaded, p.saved, p.fp, p.stateArg, p.outArg,
    p.next ha fits atPc nr nc access target step⟩

theorem forwardPC (p : Point e i tr) (h : i ≤ j) :
    p.state.pc + branchDisp i j = e.base + addr (4 * j) := by
  rw [p.pc, branchDisp, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
  rw [Nat.add_sub_of_le h]

end Lantern.Proofs.ARM64.lantern_node_pending
