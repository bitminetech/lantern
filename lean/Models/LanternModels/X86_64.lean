import X86.Semantics
import LanternModels.Image

/-!
x86-64 (`x86-64-v1`) machine and data-access model built directly on the
pinned `x86lean` semantics (`X86.step`).
-/
namespace Lantern.Models.X86_64

open X86

abbrev Address := Val

/-- A single architectural data memory access performed by an instruction. -/
structure DataAccess where
  write : Bool
  address : Val
  bytes : Nat
  deriving DecidableEq

/-- Evaluate the memory access of one operand, if it is a memory operand. -/
def operandAccess (s : Cpu) (nr : Val) (write : Bool) (sz : Size) : Operand → List DataAccess
  | .mem ea => [⟨write, ea.addr s nr, sz.bytes⟩]
  | _ => []

/-- Data accesses of an x86-64 instruction `i` at pre-instruction state `s`.
Returns `none` only for instructions whose memory access pattern is not modeled. -/
def dataAccesses (i : Instr) (s : Cpu) : Option (List DataAccess) :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  let src := operandAccess s nr false
  let dst := operandAccess s nr true
  let sp := s.regs.get .rsp
  match i.op with
  | .mov sz d v => some (src sz v ++ dst sz d)
  | .movx _ _ sz _ v => some (src sz v)
  | .bin k sz d v =>
    let writes := match k with | .cmp | .test => [] | _ => dst sz d
    some (src sz d ++ src sz v ++ writes)
  | .rot _ sz d _ | .shift _ sz d _ | .un _ sz d => some (src sz d ++ dst sz d)
  | .push .q (.reg ..) => some [⟨true, sp - 8, 8⟩]
  | .pop .q (.reg ..) | .ret => some [⟨false, sp, 8⟩]
  | .lea .. | .bswap .. | .jmp (.rel _) | .jcc .. => some []
  | .call _ => some [⟨true, sp - 8, 8⟩]
  | .cmov _ sz _ v => some (src sz v)
  | .setcc _ d => some (dst .b d)
  | .bit k sz (.mem ea) (.reg r h8) =>
    let a := bitStringByte s sz ea r h8 nr
    match k with
    | .bt => some [⟨false, a, 1⟩]
    | _ => some [⟨false, a, 1⟩, ⟨true, a, 1⟩]
  | .bit k sz d _ =>
    match k with
    | .bt => some (src sz d)
    | _ => some (src sz d ++ dst sz d)
  | .dshift _ sz d _ _ => some (src sz d ++ dst sz d)
  | .imulr sz _ v _ => some (src sz v)
  | .muldiv _ sz v => some (src sz v)
  | .bitcnt _ sz _ v => some (src sz v)
  | .repstrop _ .movs sz =>
    if s.regs.get .rcx = 0 then some []
    else some [⟨false, s.regs.get .rsi, sz.bytes⟩, ⟨true, s.regs.get .rdi, sz.bytes⟩]
  | .repstrop _ .stos sz =>
    if s.regs.get .rcx = 0 then some []
    else some [⟨true, s.regs.get .rdi, sz.bytes⟩]
  | _ => none

/-- System V AMD64 core ABI integer argument registers, in signature order. -/
def sysvArgRegs : List GPR := [.rdi, .rsi, .rdx, .rcx, .r8, .r9]

/-- System V AMD64 core ABI callee-saved registers besides RSP. -/
def sysvCalleeSaved : List GPR := [.rbx, .rbp, .r12, .r13, .r14, .r15]

/-- Windows x64 native shell ABI integer argument registers, in order. -/
def win64ArgRegs : List GPR := [.rcx, .rdx, .r8, .r9]

/-- Windows x64 native shell ABI callee-saved integer registers besides RSP. -/
def win64CalleeSaved : List GPR := [.rbx, .rbp, .rdi, .rsi, .r12, .r13, .r14, .r15]

def isReturn (i : Instr) : Bool :=
  match i.op with
  | .ret => true
  | _ => false

def isCall (i : Instr) : Bool :=
  match i.op with
  | .call _ => true
  | _ => false

/-- An encoded routine inside a linked x86-64 image. -/
structure Routine where
  name : String
  offset : Nat
  bytes : ByteArray

/-- A linked x86-64 program loaded at `base` with an instruction-fetch function. -/
structure Program where
  base : Val
  textSize : Nat
  routines : List Routine
  fetch : Cpu → Option Instr

/-- Reflexive-transitive run of fetched x86-64 instructions. -/
inductive Run (fetch : Cpu → Option Instr) : Cpu → List (Val × Instr) → Cpu → Prop where
  | nil (s : Cpu) : Run fetch s [] s
  | step {s : Cpu} {i : Instr} {trace : List (Val × Instr)} {out : Cpu}
      (live : s.ms = none) (fetched : fetch s = some i)
      (rest : Run fetch (X86.step i s) trace out) : Run fetch s ((s.rip, i) :: trace) out

theorem Run.append {fetch : Cpu → Option Instr} {a b c : Cpu} {x y : List (Val × Instr)}
    (left : Run fetch a x b) (right : Run fetch b y c) : Run fetch a (x ++ y) c := by
  induction left with
  | nil => exact right
  | step live fetched _ ih => exact .step live fetched (ih right)

/-- Each byte of a `DataAccess` in address order. -/
def DataAccess.addresses (a : DataAccess) : List Address :=
  (List.range a.bytes).map fun j => a.address + BitVec.ofNat 64 j

end Lantern.Models.X86_64
