import X86.Theorems
import LanternReference.AppFork
import LanternModels.X86_64.lantern_app_forkImage
import LanternProofs.X86_64.Helpers

namespace Lantern.Proofs.X86_64.lantern_app_fork

open X86 Lantern.Models Lantern.Models.X86_64 Lantern.Models.X86_64.lantern_app_fork
open Lantern.Reference Lantern.Reference.AppFork Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

abbrev Args := AppFork.Args
abbrev spec := AppFork.spec
abbrev argsList := AppFork.argsList

def stepBound (_ : Memory) (_ : Args) : Nat := 51

abbrev shift (reg : GPR) (count : Nat) : Instr :=
  ⟨.shift .shr .q (.reg reg) (.imm8 (BitVec.ofNat 8 count)), 4⟩

def program (p : Preset) : List (Nat × Instr × List UInt8) :=
  [(0, ⟨.mov .q (.reg .rax) (.mem {base := some .rdi}), 3⟩, [0x48, 0x8b, 0x07]),
   (3, shift .rax (epochShift p), [0x48, 0xc1, 0xe8, UInt8.ofNat (epochShift p)]),
   (7, ⟨.mov .d (.reg .rcx) (.imm 112), 5⟩, [0xb9, 0x70, 0, 0, 0]),
   (12, ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩, [0x48, 0x85, 0xc9]),
   (15, ⟨.jcc .e 12, 2⟩, [0x74, 0x0c]),
   (17, ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsi, index := some .rcx}), 4⟩,
      [0x48, 0x3b, 0x04, 0x0e]),
   (21, ⟨.jcc .ae 6, 2⟩, [0x73, 0x06]),
   (23, ⟨.bin .sub .q (.reg .rcx) (.imm 16), 4⟩, [0x48, 0x83, 0xe9, 0x10]),
   (27, ⟨.jmp (.rel (-17)), 2⟩, [0xeb, 0xef]),
   (29, shift .rcx 4, [0x48, 0xc1, 0xe9, 0x04]),
   (33, ⟨.mov .q (.mem {base := some .rdx}) (.reg .rcx), 3⟩, [0x48, 0x89, 0x0a]),
   (36, ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩, [0x31, 0xc0]),
   (38, ⟨.ret, 1⟩, [0xc3])]

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

theorem encodingMatches (p : Preset) :
    (program p).flatMap (fun row => row.2.2) = (presetBytes p).data.toList := by cases p <;> decide

theorem presetBytes_size (p : Preset) : (presetBytes p).size = 39 := by cases p <;> decide

def instrAt (p : Preset) (off : Nat) : Option Instr :=
  ((program p).find? fun row => row.1 == off).map fun row => row.2.1

structure Match (e : Env) (p : Preset) : Prop where
  offset : e.entryOffset = 0
  text : e.textSize = 39
  bound : e.bound = 8
  loaded : e.loaded = bytesLoaded (presetBytes p) e.base
  fetch : e.fetch = fetchAt (presetBytes p) (instrAt p) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Match e a.preset ∧ Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Cpu
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.cpu
  samePublic := SamePublic

end Lantern.Proofs.X86_64.lantern_app_fork
