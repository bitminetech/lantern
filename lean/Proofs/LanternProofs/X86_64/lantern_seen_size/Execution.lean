import LanternProofs.SeenSize.Arithmetic
import LanternModels.X86_64.lantern_seen_sizeImage
import LanternProofs.X86_64.Helpers
import X86.Theorems
import X86.Effects

namespace Lantern.Proofs.X86_64.lantern_seen_size

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_seen_size
open Lantern.Reference Lantern.Reference.SeenSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false


abbrev gmov (dst src : GPR) : Instr := ⟨.mov .q (.reg dst) (.reg src), 3⟩
abbrev load (dst : GPR) (off len : Nat) : Instr :=
  ⟨.mov .q (.reg dst) (.mem { base := some .rdi, disp := addr off }), len⟩
abbrev imm32 (dst : GPR) (n : Nat) : Instr := ⟨.mov .d (.reg dst) (.imm (addr n)), 5⟩
abbrev add (dst src : GPR) : Instr := ⟨.bin .add .q (.reg dst) (.reg src), 3⟩
abbrev cmp (dst src : GPR) : Instr := ⟨.bin .cmp .q (.reg dst) (.reg src), 3⟩
abbrev shl (dst : GPR) (n : BitVec 8) (len : Nat) : Instr := ⟨.shift .shl .q (.reg dst) (.imm8 n), len⟩
abbrev shRoots : Instr := ⟨.shift .shr .q (.reg .rcx) (.imm8 57), 4⟩
abbrev mulStride : Instr := ⟨.muldiv .mul .q (.reg .rcx), 3⟩
abbrev keyLimit : Instr := ⟨.mov .q (.reg .rax) (.imm 2147483648), 10⟩
abbrev fixedSize : Instr := ⟨.mov .q (.reg .r8) (.imm 112), 7⟩
abbrev roundPre : Instr := ⟨.lea .q .rax { index := some .rax, scale := .s4, disp := 7 }, 8⟩
abbrev indexMask : Instr := ⟨.bin .and .q (.reg .rax) (.imm (-8)), 4⟩
abbrev addHeader : Instr := ⟨.bin .add .q (.reg .r8) (.mem { base := some .rdi, disp := 24 }), 4⟩
abbrev storeSize : Instr := ⟨.mov .q (.mem { base := some .r9 }) (.reg .r8), 3⟩
abbrev success : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
abbrev returnInst : Instr := ⟨.ret, 1⟩

def program : List (Nat × Instr × List UInt8) :=
  [(0, gmov .r9 .rsi, [0x49, 0x89, 0xf1]),
   (3, fixedSize, [0x49, 0xc7, 0xc0, 112, 0, 0, 0]),
   (10, load .rcx 0 3, [0x48, 0x8b, 0x0f]),
   (13, keyLimit, [0x48, 0xb8, 0, 0, 0, 128, 0, 0, 0, 0]),
   (23, cmp .rcx .rax, [0x48, 0x39, 0xc1]),
   (26, ⟨.jcc .ae 115, 2⟩, [0x73, 115]),
   (28, add .rcx .rcx, [0x48, 0x01, 0xc9]),
   (31, imm32 .rax 1, [0xb8, 1, 0, 0, 0]),
   (36, cmp .rax .rcx, [0x48, 0x39, 0xc8]),
   (39, ⟨.jcc .ae 5, 2⟩, [0x73, 5]),
   (41, shl .rax 1 3, [0x48, 0xd1, 0xe0]),
   (44, ⟨.jmp (.rel (-10)), 2⟩, [0xeb, 246]),
   (46, roundPre, [0x48, 0x8d, 0x04, 0x85, 7, 0, 0, 0]),
   (54, indexMask, [0x48, 0x83, 0xe0, 248]),
   (58, add .r8 .rax, [0x49, 0x01, 0xc0]),
   (61, load .rax 0 3, [0x48, 0x8b, 0x07]),
   (64, shl .rax 5 4, [0x48, 0xc1, 0xe0, 5]),
   (68, add .r8 .rax, [0x49, 0x01, 0xc0]),
   (71, load .rax 8 4, [0x48, 0x8b, 0x47, 8]),
   (75, imm32 .rcx 320, [0xb9, 64, 1, 0, 0]),
   (80, mulStride, [0x48, 0xf7, 0xe1]),
   (83, ⟨.jcc .b 58, 2⟩, [0x72, 58]),
   (85, add .r8 .rax, [0x49, 0x01, 0xc0]),
   (88, ⟨.jcc .b 53, 2⟩, [0x72, 53]),
   (90, load .rax 16 4, [0x48, 0x8b, 0x47, 16]),
   (94, imm32 .rcx 48, [0xb9, 48, 0, 0, 0]),
   (99, mulStride, [0x48, 0xf7, 0xe1]),
   (102, ⟨.jcc .b 39, 2⟩, [0x72, 39]),
   (104, add .r8 .rax, [0x49, 0x01, 0xc0]),
   (107, ⟨.jcc .b 34, 2⟩, [0x72, 34]),
   (109, load .rax 32 4, [0x48, 0x8b, 0x47, 32]),
   (113, gmov .rcx .rax, [0x48, 0x89, 0xc1]),
   (116, shRoots, [0x48, 0xc1, 0xe9, 57]),
   (120, ⟨.jcc .ne 21, 2⟩, [0x75, 21]),
   (122, shl .rax 7 4, [0x48, 0xc1, 0xe0, 7]),
   (126, add .r8 .rax, [0x49, 0x01, 0xc0]),
   (129, ⟨.jcc .b 12, 2⟩, [0x72, 12]),
   (131, addHeader, [0x4c, 0x03, 0x47, 24]),
   (135, ⟨.jcc .b 6, 2⟩, [0x72, 6]),
   (137, storeSize, [0x4d, 0x89, 0x01]),
   (140, success, [0x31, 0xc0]),
   (142, returnInst, [0xc3]),
   (143, imm32 .rax 4, [0xb8, 4, 0, 0, 0]),
   (148, returnInst, [0xc3])]
def instrAt (off : Nat) : Option Instr :=
  (program.find? fun row => row.1 == off).map fun row => row.2.1

theorem programEncoding :
    (program.flatMap fun row => row.2.2) = bytes0.data.toList ∧
    (program.map fun row => (row.1, row.2.1.len)) =
      (program.map fun row => (row.1, row.2.2.length)) := by decide

theorem imageSize : bytes0.size = 149 := by decide

structure Match (e : Env) (p : Preset) : Prop where
  variant : ∃ v ∈ variants, v.preset = p ∧ v.fork = none ∧ v.imageIdx = 0
  offset : e.entryOffset = 0
  size : e.textSize = bytes0.size
  bound : e.bound = 8
  loaded : e.loaded = bytesLoaded bytes0 e.base
  fetch : e.fetch = fetchAt bytes0 instrAt e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Match e a.preset ∧ Admissible (argsList a) (readable m a) (writable m a) e m

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Cpu
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.cpu
  samePublic := SamePublic

def stepBound (_ : Memory) (_ : Args) : Nat := 170

theorem fetch {e : Env} {p : Preset} (hm : Match e p) {s : Cpu}
    (hload : bytesLoaded bytes0 e.base s.mem) {off : Nat} {i : Instr}
    (hpc : s.rip = e.base + addr off) (hin : instrAt off = some i)
    (hsize : off + i.len ≤ 149) : e.fetch s = some i := by
  rw [hm.fetch]
  exact fetchAt_of_loaded _ _ _ _ _ _ hload hpc hin (by rwa [imageSize])

abbrev put (s : Cpu) (r : GPR) (v : Val) : Cpu := { s with regs := s.regs.set r v }
abbrev next (s : Cpu) (k : Val) : Cpu := { s with rip := s.rip + k }


end Lantern.Proofs.X86_64.lantern_seen_size
