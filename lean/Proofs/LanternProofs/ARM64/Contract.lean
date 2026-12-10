import LanternModels.ARM64
import LanternReference.Common
import LanternProofs.Baseline

/-!
Shared ARM64 (`Armv8.0-A`, AAPCS64 2026Q3) contract machine for `lantern`.

Enforces:
- `X0..X7` pointer arguments, return status in `X0`.
- `X19..X29` and `SP` restored at return, `X18` untouched (`ARCHITECTURE.md` section 7).
- Call-depth-indexed execution (`DWalk`, `Walk`, `DSeg`, `Seg`, `RetSeg`) supporting
  local calls and recursion.
-/
namespace Lantern.Proofs.ARM64.Contract

open Arm64
open Lantern.Models.ARM64

/-- One executed A64 instruction event observed by the contract trace. -/
structure Event where
  pc : BitVec 64
  low : BitVec 64
  accesses : List DataAccess
  target : Option (BitVec 64)
  deriving DecidableEq

/-- Machine entry state for an ARM64 call over a linked program image. -/
structure Env where
  state : Arm64.State
  prog : Arm64.Program
  base : BitVec 64
  textBytes : Nat
  calleeName : BitVec 64 → String
  mkEvent : Arm64.Instr → Arm64.State → Event
  stackBytes : Nat
  entryOffset : Nat

def image (e : Env) (p : Lantern.Reference.Address) : Prop :=
  Lantern.Reference.Within e.base.toNat e.textBytes p

def stack (e : Env) (p : Lantern.Reference.Address) : Prop :=
  e.state.sp.toNat - e.stackBytes ≤ p.toNat ∧ p.toNat < e.state.sp.toNat

instance (e : Env) (p : Lantern.Reference.Address) : Decidable (image e p) := by
  unfold image; infer_instance

instance (e : Env) (p : Lantern.Reference.Address) : Decidable (stack e p) := by
  unfold stack; infer_instance

def ret (e : Env) : BitVec 64 :=
  e.state.readReg64 (argReg 30)

/-- AAPCS64 entry assumptions (`ARCHITECTURE.md` sections 6, 7, 8). -/
structure Admissible (args : List Nat) (bound : Nat)
    (readable writable : Lantern.Reference.Address → Prop) (e : Env) (m : Lantern.Reference.Memory) : Prop where
  loaded : e.prog.CodeLoaded e.state.mem
  placed : e.base.toNat + e.textBytes ≤ 2 ^ 64
  running : e.state.status = .Running
  pc : e.state.pc = e.base + BitVec.ofNat 64 e.entryOffset
  memory : ∀ p, e.state.mem.read8 p = m p
  argCount : args.length ≤ 8
  argRegs : ∀ i (h : i < args.length), e.state.readReg64 (argReg i) = BitVec.ofNat 64 args[i]
  argFit : ∀ a ∈ args, a < 2 ^ 64
  spAligned : e.state.sp.toNat % 16 = 0
  stackBytes : e.stackBytes = bound
  stackRoom : bound ≤ e.state.sp.toNat
  stackApart : ∀ p, stack e p → ¬image e p ∧ ¬readable p ∧ ¬writable p
  dataApart : ∀ p, writable p → ¬image e p
  stackPerm : ∀ p, stack e p → e.state.mem.canRead p 1 = true ∧ e.state.mem.canWrite p 1 = true
  readPerm : ∀ p, readable p → e.state.mem.canRead p 1 = true
  writePerm : ∀ p, writable p → e.state.mem.canRead p 1 = true ∧ e.state.mem.canWrite p 1 = true

/-! ## Depth-indexed call execution (`DWalk` / `DSeg` / `Seg`) -/

def depthAfter (i : Arm64.Instr) (d : Nat) : Nat :=
  if isCall i = true then d + 1 else if isReturn i = true then d - 1 else d

theorem depthAfter_flat {i : Arm64.Instr} (d : Nat)
    (nr : isReturn i = false) (nc : isCall i = false) :
    depthAfter i d = d := by
  simp [depthAfter, nr, nc]

theorem depthAfter_call {i : Arm64.Instr} (d : Nat) (c : isCall i = true) :
    depthAfter i d = d + 1 := by
  simp [depthAfter, c]

theorem depthAfter_ret {i : Arm64.Instr} (d : Nat) (r : isReturn i = true) :
    depthAfter i d = d - 1 := by
  have : isCall i = false := by cases i <;> simp_all [isReturn, isCall]
  simp [depthAfter, r, this]

theorem depthAfter_shift (i : Arm64.Instr) (d k : Nat) (inner : ¬(isReturn i = true ∧ d = 0)) :
    depthAfter i (d + k) = depthAfter i d + k := by
  unfold depthAfter
  by_cases c : isCall i = true
  · simp only [c, ite_true]; omega
  · by_cases r : isReturn i = true
    · simp only [c, r, ite_true]
      have : d ≠ 0 := fun h => inner ⟨r, h⟩
      simp only [Bool.false_eq_true, ite_false]; omega
    · simp only [c, r, Bool.false_eq_true, ite_false]

/-- Execution from `s` at call depth `d` up to the `RET` at depth `0`. -/
inductive DWalk (prog : Arm64.Program) (mkEv : Arm64.Instr → Arm64.State → Event) :
    Nat → Arm64.State → Arm64.State → List Event → Prop
  | last {s : Arm64.State} {i : Arm64.Instr} (running : s.status = .Running)
      (fetched : prog.fetchMem s.mem s.pc = some i) (isret : isReturn i = true)
      (alive : (prog.evalInst i s).status = .Running) :
      DWalk prog mkEv 0 s (prog.evalInst i s) [mkEv i s]
  | step {d : Nat} {s t : Arm64.State} {i : Arm64.Instr} {evs : List Event}
      (running : s.status = .Running)
      (fetched : prog.fetchMem s.mem s.pc = some i)
      (inner : ¬(isReturn i = true ∧ d = 0))
      (rest : DWalk prog mkEv (depthAfter i d) (prog.evalInst i s) t evs) :
      DWalk prog mkEv d s t (mkEv i s :: evs)

theorem DWalk.unique {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {d : Nat} {s t t' : Arm64.State} {evs evs' : List Event}
    (a : DWalk prog mkEv d s t evs) (b : DWalk prog mkEv d s t' evs') : t = t' ∧ evs = evs' := by
  induction a generalizing t' evs' with
  | last running fetched isret alive =>
    cases b with
    | last _ fetched' _ _ =>
      rw [fetched] at fetched'; cases fetched'; exact ⟨rfl, rfl⟩
    | step _ fetched' inner _ =>
      rw [fetched] at fetched'; cases fetched'; exact absurd ⟨isret, rfl⟩ inner
  | step running fetched inner rest ih =>
    cases b with
    | last _ fetched' isret _ =>
      rw [fetched] at fetched'; cases fetched'; exact absurd ⟨isret, rfl⟩ inner
    | step _ fetched' _ rest' =>
      rw [fetched] at fetched'; cases fetched'
      obtain ⟨h1, h2⟩ := ih rest'
      exact ⟨h1, by rw [h2]⟩

theorem DWalk.alive {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {d : Nat} {s t : Arm64.State} {evs : List Event}
    (w : DWalk prog mkEv d s t evs) : t.status = .Running := by
  induction w with
  | last _ _ _ alive => exact alive
  | step _ _ _ _ ih => exact ih

theorem DWalk.steps {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {d : Nat} {s t : Arm64.State} {evs : List Event}
    (w : DWalk prog mkEv d s t evs) : Arm64.Steps prog s t := by
  induction w with
  | last running fetched _ _ => exact .step (.exec running fetched) (.refl _)
  | step running fetched _ _ ih => exact .step (.exec running fetched) ih

def dataBytes (e : Env) (write : Bool) (evs : List Event) : List Lantern.Reference.Address :=
  (((evs.flatMap Event.accesses).filter fun a => a.write == write).flatMap
    DataAccess.addresses).filter fun p => !decide (stack e p) && !decide (image e p)

def calls (e : Env) (evs : List Event) : List String :=
  evs.filterMap fun ev => ev.target.map e.calleeName

def stackUse (e : Env) (evs : List Event) : Nat :=
  (evs.map fun ev => (e.state.sp - ev.low).toNat).foldl max 0

def project (e : Env) (f : Arm64.State) (evs : List Event) : Lantern.Contract.Run where
  status := (f.readReg64 (argReg 0)).toNat
  after := fun p => f.mem.read8 p
  reads := dataBytes e false evs
  writes := dataBytes e true evs
  calls := calls e evs
  effects := []
  stack := stackUse e evs
  steps := evs.length

def Exec (e : Env) (f : Arm64.State) (run : Lantern.Contract.Run) : Prop :=
  ∃ evs, DWalk e.prog e.mkEvent 0 e.state f evs ∧ run = project e f evs

/-- AAPCS64 return condition: PC at entry `X30`, `SP` restored, `X19..X29` kept, `X18` untouched. -/
def Returned (e : Env) (f : Arm64.State) : Prop :=
  f.pc = ret e ∧ f.sp = e.state.sp ∧
  (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
  f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18)

def SamePublic (e e' : Env) : Prop :=
  e.base = e'.base ∧ e.textBytes = e'.textBytes ∧ e.entryOffset = e'.entryOffset ∧
  e.stackBytes = e'.stackBytes ∧ e.state.pc = e'.state.pc ∧
  e.state.sp = e'.state.sp ∧
  ∀ k, (k < 8 ∨ k = 30) → e.state.readReg64 (argReg k) = e'.state.readReg64 (argReg k)

/-- Build the `Lantern.Contract.Machine` for a core ARM64 function. -/
def machine {Args : Type} (spec : Lantern.Contract.Spec Args)
    (args : Args → List Nat) (fixEnv : Env → Prop) : Lantern.Contract.Machine Args where
  Env := Env
  Final := Arm64.State
  admissible e m a :=
    fixEnv e ∧ Admissible (args a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m
  stack := stack
  exec := Exec
  returned := Returned
  samePublic := SamePublic

end Lantern.Proofs.ARM64.Contract
