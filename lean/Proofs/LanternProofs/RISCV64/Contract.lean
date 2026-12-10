import LanternModels.RISCV64
import LanternReference.Common
import LanternProofs.Baseline

/-!
Shared RISC-V (`RV64GC`, RISC-V ELF psABI 1.0 LP64D) contract machine for `lantern`.

Enforces:
- `a0..a7` (`x10..x17`) pointer arguments, return status in `a0` (`x10`).
- `ra`, `sp`, `gp`, `tp`, `s0..s11` preserved at return (`ARCHITECTURE.md` sections 6, 7, 8).
- Parameterized over symbolic CPU view and pinned Sail machine execution so leaf and
  multi-call proofs instantiate `machine` cleanly.
-/
namespace Lantern.Proofs.RISCV64.Contract

open Lantern.Models.RISCV64

/-- Symbolic register/memory state view for an RV64 execution. -/
structure CPU where
  pc : Addr
  regs : Reg → Addr
  mem : Lantern.Reference.Memory

def CPU.reg (s : CPU) (r : Reg) : Addr :=
  if r = 0 then 0 else s.regs r

/-- One executed RV64 instruction event observed by the contract trace. -/
structure Event where
  pc : Addr
  sp : Addr
  accesses : List DataAccess
  target : Option Addr
  deriving DecidableEq

/-- Machine entry state for an RV64 call over a linked Sail/symbolic image. -/
structure Env where
  sail : SailMachine
  cpu : CPU
  base : Addr
  textBytes : Nat
  entryOffset : Nat
  bound : Nat
  calleeName : Addr → String
  view : Prop
  board : Prop
  placed : Prop
  imageRead : Prop
  canRead : Addr → Nat → Bool
  canWrite : Addr → Nat → Bool
  execRun : SailMachine → CPU → SailMachine → CPU → List Event → Prop

def image (e : Env) (p : Lantern.Reference.Address) : Prop :=
  Lantern.Reference.Within e.base.toNat e.textBytes p

def stack (e : Env) (p : Lantern.Reference.Address) : Prop :=
  (e.cpu.reg 2).toNat - e.bound ≤ p.toNat ∧ p.toNat < (e.cpu.reg 2).toNat

instance (e : Env) (p : Lantern.Reference.Address) : Decidable (image e p) := by
  unfold image; infer_instance

instance (e : Env) (p : Lantern.Reference.Address) : Decidable (stack e p) := by
  unfold stack; infer_instance

/-- LP64D entry assumptions (`ARCHITECTURE.md` sections 6, 7, 8). -/
structure Admissible (args : List Nat) (bound : Nat)
    (readable writable : Lantern.Reference.Address → Prop) (e : Env) (m : Lantern.Reference.Memory) : Prop where
  board : e.board
  view : e.view
  placed : e.placed
  imageRead : e.imageRead
  memory : ∀ p, e.cpu.mem p = m p
  pc : e.cpu.pc = e.base + BitVec.ofNat 64 e.entryOffset
  argCount : args.length ≤ 8
  argRegs : ∀ i (h : i < args.length),
    e.cpu.reg (BitVec.ofNat 5 (10 + i)) = BitVec.ofNat 64 args[i]
  argFit : ∀ x ∈ args, x < 2 ^ 64
  spAligned : (e.cpu.reg 2).toNat % 16 = 0
  stackBound : e.bound = bound
  stackRAM : 0x80000000 + bound ≤ (e.cpu.reg 2).toNat ∧ (e.cpu.reg 2).toNat ≤ 0x100000000
  raEven : (e.cpu.reg 1).toNat % 2 = 0
  stackApart : ∀ p, stack e p → ¬image e p ∧ ¬readable p ∧ ¬writable p
  dataApart : ∀ p, writable p → ¬image e p
  stackPerm : ∀ p, stack e p → e.canRead p 1 = true ∧ e.canWrite p 1 = true
  readPerm : ∀ p, readable p → e.canRead p 1 = true
  writePerm : ∀ p, writable p → e.canRead p 1 = true ∧ e.canWrite p 1 = true

structure Final where
  sail : SailMachine
  cpu : CPU

def dataBytes (e : Env) (write : Bool) (evs : List Event) : List Lantern.Reference.Address :=
  (((evs.flatMap Event.accesses).filter fun a => a.write == write).flatMap
    DataAccess.addresses).filter fun p => !decide (stack e p) && !decide (image e p)

def calls (e : Env) (evs : List Event) : List String :=
  evs.filterMap fun ev => ev.target.map e.calleeName

def stackUse (e : Env) (evs : List Event) : Nat :=
  (evs.map fun ev => (e.cpu.reg 2 - ev.sp).toNat).foldl max 0

def project (e : Env) (f : CPU) (evs : List Event) : Lantern.Contract.Run where
  status := (f.reg 10).toNat
  after := f.mem
  reads := dataBytes e false evs
  writes := dataBytes e true evs
  calls := calls e evs
  effects := []
  stack := stackUse e evs
  steps := evs.length

def Exec (e : Env) (f : Final) (run : Lantern.Contract.Run) : Prop :=
  ∃ evs, e.execRun e.sail e.cpu f.sail f.cpu evs ∧ run = project e f.cpu evs

/-- LP64D ABI return condition: PC at entry `ra`, `sp`, `gp`, `tp`, `s0..s11` preserved. -/
def Returned (e : Env) (f : Final) : Prop :=
  f.cpu.pc = e.cpu.reg 1 ∧
  ∀ r ∈ lp64dPreservedRegs, f.cpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)

def SamePublic (e e' : Env) : Prop :=
  e.base = e'.base ∧ e.textBytes = e'.textBytes ∧ e.entryOffset = e'.entryOffset ∧
  e.bound = e'.bound ∧ e.cpu.pc = e'.cpu.pc ∧
  e.cpu.reg 1 = e'.cpu.reg 1 ∧ e.cpu.reg 2 = e'.cpu.reg 2 ∧
  ∀ r ∈ lp64dArgRegs, e.cpu.reg (BitVec.ofNat 5 r) = e'.cpu.reg (BitVec.ofNat 5 r)

/-- Build the `Lantern.Contract.Machine` for a core RISC-V function. -/
def machine {Args : Type} (spec : Lantern.Contract.Spec Args)
    (args : Args → List Nat) (fixEnv : Env → Prop) : Lantern.Contract.Machine Args where
  Env := Env
  Final := Final
  admissible e m a :=
    fixEnv e ∧ Admissible (args a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m
  stack := stack
  exec := Exec
  returned := Returned
  samePublic := SamePublic

end Lantern.Proofs.RISCV64.Contract
