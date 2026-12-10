import LanternModels.Image

/-!
Shared OS boundary modeling primitives (`ARCHITECTURE.md` sections 3, 7, 8).

Shell functions interact with OS services through declared environment boundaries:
- Linux: direct system calls (`syscall` / `svc #0` / `ecall`).
- Windows: named system-library APIs (`KERNEL32.dll`, `WS2_32.dll`, `BCRYPT.dll`, etc.).
- macOS: named system-library APIs (`libSystem.B.dylib`).

Each modeled environment operation counts as one abstract step in the modeled
instruction bound, excluding internal OS/library execution and waiting time.
-/
namespace Lantern.Models.OS

abbrev Address := BitVec 64

/-- Memory access authority grants provided by the OS/caller at entry. -/
structure Grants where
  readable : Address → Prop
  writable : Address → Prop
  executable : Address → Prop

/-- A declared OS boundary operation (native syscall number or named system API). -/
inductive BoundaryKind where
  | linuxSyscall (number : Nat) (name : String)
  | windowsApi (dll : String) (symbol : String)
  | macosApi (dylib : String) (symbol : String)
  deriving DecidableEq, Repr

/-- An observed OS call event produced along a shell execution trace. -/
structure BoundaryCall where
  kind : BoundaryKind
  arg0 : Address := 0
  arg1 : Address := 0
  arg2 : Address := 0
  arg3 : Address := 0
  deriving DecidableEq, Repr

/-- Modeled outcome of an abstract environment operation (success, failure,
partial completion, cancellation, or pending/async work). -/
inductive Outcome (Result : Type) where
  | ok (value : Result)
  | error (code : Nat)
  | partialOk (doneBytes : Nat) (value : Result)
  | pending (opId : Nat)
  | cancelled
  deriving DecidableEq, Repr

/-- Abstract causal step cost: one abstract boundary operation counts as 1 modeled step,
excluding internal OS/system-library instructions. -/
def modeledStepCount (internalSteps boundaryCalls : Nat) : Nat :=
  internalSteps + boundaryCalls

end Lantern.Models.OS
