import LanternModels.X86_64
import LanternReference.Common
import LanternProofs.Baseline

/-!
Shared x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) contract machine for `lantern`.

Supports:
- Standard core ABI (`argRegs = [rdi, rsi, rdx, rcx, r8, r9]`, status in `rax`,
  nonvolatile `rbx, rbp, r12..r15`, `rsp`, `DF = 0`).
- Local calls and recursion via call-depth-indexed `closes`.
- Parameterized linked image & symbol lookup so single-function workers instantiate
  `machine` cleanly for `common.o` or any `<fork>.o` / preset.
-/
namespace Lantern.Proofs.X86_64.Contract

open X86
open Lantern.Models.X86_64

/-- Machine entry state for an x86-64 call over a linked program image. -/
structure Env where
  base : Val
  textSize : Nat
  fetch : Cpu → Option Instr
  loaded : Mem → Prop
  valid : Prop
  calleeName : Val → String
  cpu : Cpu
  authority : Lantern.Reference.Authority
  bound : Nat
  entryOffset : Nat

def code (e : Env) (p : Lantern.Reference.Address) : Prop :=
  (p - e.base).toNat < e.textSize

instance (e : Env) (p : Lantern.Reference.Address) : Decidable (code e p) := by
  unfold code; infer_instance

def stackLow (e : Env) : Val :=
  e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 e.bound

/-- The stack region `[rsp + 8 - e.bound, rsp + 8)` ending with the return slot. -/
def stack (e : Env) (p : Lantern.Reference.Address) : Prop :=
  (p - stackLow e).toNat < e.bound

instance (e : Env) (p : Lantern.Reference.Address) : Decidable (stack e p) := by
  unfold stack; infer_instance

/-- System V AMD64 core entry assumptions (`ARCHITECTURE.md` sections 6, 7, 8). -/
structure Admissible (args : List Nat) (readable writable : Lantern.Reference.Address → Prop)
    (e : Env) (m : Lantern.Reference.Memory) : Prop where
  valid : e.valid
  loaded : e.loaded e.cpu.mem
  live : e.cpu.ms = none
  pc : e.cpu.rip = e.base + BitVec.ofNat 64 e.entryOffset
  memory : ∀ p, e.cpu.mem.read p = m p
  argCount : args.length ≤ 6
  argFit : ∀ x ∈ args, x < 2 ^ 64
  argValues : ∀ i (h : i < args.length), e.cpu.regs.get (sysvArgRegs[i]!) = BitVec.ofNat 64 args[i]
  direction : e.cpu.flags.df = false
  aligned : (e.cpu.regs.get .rsp).toNat % 16 = 8
  stackFits : e.bound ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64
  returnCanonical : canonical (e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)) = true
  stackApart : ∀ p, stack e p → ¬code e p ∧ ¬readable p ∧ ¬writable p
  dataApart : ∀ p, writable p → ¬code e p
  codePerm : ∀ p, code e p → e.authority.readable p ∧ e.authority.executable p
  stackPerm : ∀ p, stack e p → e.authority.readable p ∧ e.authority.writable p
  readPerm : ∀ p, readable p → e.authority.readable p
  writePerm : ∀ p, writable p → e.authority.readable p ∧ e.authority.writable p

def observe : Cpu → List Instr → List (Cpu × Instr)
  | _, [] => []
  | s, i :: rest => (s, i) :: observe (X86.step i s) rest

def accessOf (i : Instr) (s : Cpu) : List DataAccess :=
  (dataAccesses i s).getD []

def accessList (obs : List (Cpu × Instr)) : List DataAccess :=
  obs.flatMap fun x => accessOf x.2 x.1

def dataBytes (e : Env) (write : Bool) (obs : List (Cpu × Instr)) : List Lantern.Reference.Address :=
  (((accessList obs).filter (·.write == write)).flatMap DataAccess.addresses).filter
    fun p => !(decide (stack e p)) && !(decide (code e p))

def callName (e : Env) (s : Cpu) (i : Instr) : Option String :=
  match i.op with
  | .call (.rel d) => some (e.calleeName (s.rip + BitVec.ofNat 64 i.len + d))
  | .call _ => some "?"
  | _ => none

def calls (e : Env) (obs : List (Cpu × Instr)) : List String :=
  obs.filterMap fun x => callName e x.1 x.2

def stackUse (e : Env) (obs : List (Cpu × Instr)) : Nat :=
  obs.foldl (fun acc x => max acc (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat) 0

def project (e : Env) (f : Cpu) (trace : List (Val × Instr)) : Lantern.Contract.Run :=
  let obs := observe e.cpu (trace.map Prod.snd)
  { status := (f.regs.get .rax).toNat
    after := f.mem.read
    reads := dataBytes e false obs
    writes := dataBytes e true obs
    calls := calls e obs
    effects := []
    stack := stackUse e obs
    steps := trace.length }

/-- A trace ends at its first `ret` at call depth `d = 0`. -/
def closes : Nat → List (Val × Instr) → Bool
  | _, [] => false
  | d, (_, i) :: rest =>
    if isReturn i then
      match d with
      | 0 => rest.isEmpty
      | d + 1 => closes d rest
    else if isCall i then closes (d + 1) rest
    else closes d rest

/-- One finished call from `e` to `f`, and its `Run` abstraction. -/
def Exec (e : Env) (f : Cpu) (run : Lantern.Contract.Run) : Prop :=
  ∃ trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧ run = project e f trace

/-- System V AMD64 ABI return condition (`ARCHITECTURE.md` sections 6, 7, 8). -/
def Returned (e : Env) (f : Cpu) : Prop :=
  f.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) ∧
  f.regs.get .rsp = e.cpu.regs.get .rsp + 8 ∧
  (∀ g ∈ sysvCalleeSaved, f.regs.get g = e.cpu.regs.get g) ∧
  f.flags.df = false

/-- Public parts of two x86-64 entries for `PublicTrace` confidentiality checks. -/
def SamePublic (e e' : Env) : Prop :=
  e.base = e'.base ∧ e.textSize = e'.textSize ∧ e.entryOffset = e'.entryOffset ∧
  e.bound = e'.bound ∧ e.cpu.rip = e'.cpu.rip ∧
  e.cpu.regs.get .rsp = e'.cpu.regs.get .rsp ∧
  e.cpu.flags.df = e'.cpu.flags.df ∧
  ∀ g ∈ sysvArgRegs, e.cpu.regs.get g = e'.cpu.regs.get g

/-- Build the `Lantern.Contract.Machine` for a core x86-64 function. -/
def machine {Args : Type} (spec : Lantern.Contract.Spec Args)
    (args : Args → List Nat) (fixEnv : Env → Prop) : Lantern.Contract.Machine Args where
  Env := Env
  Final := Cpu
  admissible e m a :=
    fixEnv e ∧ Admissible (args a) (spec.readable m a) (spec.writable m a) e m ∧
      e.bound = spec.stackBound .x86_64 m a
  stack := stack
  exec := Exec
  returned := Returned
  samePublic := SamePublic

end Lantern.Proofs.X86_64.Contract
