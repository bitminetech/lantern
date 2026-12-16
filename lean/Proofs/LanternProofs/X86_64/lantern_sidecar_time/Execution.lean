import LanternReference.SidecarTime
import LanternModels.X86_64.lantern_sidecar_timeImage
import LanternProofs.X86_64.Helpers
import X86.Theorems
import X86.Effects

namespace Lantern.Proofs.X86_64.lantern_sidecar_time

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_sidecar_time
open Lantern.Reference Lantern.Reference.SidecarTime
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false


abbrev rawImage := bytes0
abbrev i0 : Instr := ⟨.mov .q (.reg .r8) (.imm (-1)), 7⟩
abbrev i7 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi }), 3⟩
abbrev i10 : Instr := ⟨.muldiv .mul .q (.mem { base := some .rdi, disp := 8 }), 4⟩
abbrev i14 : Instr := ⟨.cmov .b .q .rax (.reg .r8), 4⟩
abbrev i18 : Instr := ⟨.bin .add .q (.reg .rax) (.mem { base := some .rdi, disp := 16 }), 4⟩
abbrev i22 : Instr := ⟨.cmov .b .q .rax (.reg .r8), 4⟩
abbrev i26 : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rdi, disp := 24 }), 4⟩
abbrev i30 : Instr := ⟨.bin .add .q (.reg .rcx) (.mem { base := some .rdi, disp := 32 }), 4⟩
abbrev i34 : Instr := ⟨.cmov .b .q .rcx (.reg .r8), 4⟩
abbrev i38 : Instr := ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩
abbrev i41 : Instr := ⟨.mov .d (.reg .r10) (.imm 1), 6⟩
abbrev i47 : Instr := ⟨.bin .cmp .q (.reg .rcx) (.reg .rax), 3⟩
abbrev i50 : Instr := ⟨.cmov .b .q .r9 (.reg .r10), 4⟩
abbrev i54 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := 40 }), 4⟩
abbrev i58 : Instr := ⟨.muldiv .mul .q (.mem { base := some .rdi, disp := 48 }), 4⟩
abbrev i62 : Instr := ⟨.cmov .b .q .rax (.reg .r8), 4⟩
abbrev i66 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem { base := some .rdi }), 3⟩
abbrev i69 : Instr := ⟨.cmov .b .q .rax (.reg .r8), 4⟩
abbrev i73 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r8), 3⟩
abbrev i76 : Instr := ⟨.cmov .ne .q .r9 (.reg .r10), 4⟩
abbrev i80 : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .r9), 3⟩
abbrev i83 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
abbrev i85 : Instr := ⟨.ret, 1⟩

def program : List (Nat × Instr × List UInt8) :=
  [(0, i0, [0x49, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff]),
   (7, i7, [0x48, 0x8b, 0x07]),
   (10, i10, [0x48, 0xf7, 0x67, 0x08]),
   (14, i14, [0x49, 0x0f, 0x42, 0xc0]),
   (18, i18, [0x48, 0x03, 0x47, 0x10]),
   (22, i22, [0x49, 0x0f, 0x42, 0xc0]),
   (26, i26, [0x48, 0x8b, 0x4f, 0x18]),
   (30, i30, [0x48, 0x03, 0x4f, 0x20]),
   (34, i34, [0x49, 0x0f, 0x42, 0xc8]),
   (38, i38, [0x45, 0x31, 0xc9]),
   (41, i41, [0x41, 0xba, 0x01, 0x00, 0x00, 0x00]),
   (47, i47, [0x48, 0x39, 0xc1]),
   (50, i50, [0x4d, 0x0f, 0x42, 0xca]),
   (54, i54, [0x48, 0x8b, 0x47, 0x28]),
   (58, i58, [0x48, 0xf7, 0x67, 0x30]),
   (62, i62, [0x49, 0x0f, 0x42, 0xc0]),
   (66, i66, [0x48, 0x3b, 0x07]),
   (69, i69, [0x49, 0x0f, 0x42, 0xc0]),
   (73, i73, [0x4c, 0x39, 0xc0]),
   (76, i76, [0x4d, 0x0f, 0x45, 0xca]),
   (80, i80, [0x4c, 0x89, 0x0e]),
   (83, i83, [0x31, 0xc0]),
   (85, i85, [0xc3])]

def instrAt (off : Nat) : Option Instr :=
  (program.find? fun row => row.1 == off).map fun row => row.2.1

theorem programEncoding :
    (program.flatMap fun row => row.2.2) = rawImage.data.toList ∧
    (program.map fun row => (row.1, row.2.1.len)) =
      (program.map fun row => (row.1, row.2.2.length)) := by decide

theorem imageSize : rawImage.size = 86 := by decide

structure Match (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = rawImage.size
  bound : e.bound = 8
  loaded : e.loaded = bytesLoaded rawImage e.base
  fetch : e.fetch = fetchAt rawImage instrAt e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Match e ∧ Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Cpu
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.cpu
  samePublic := SamePublic

def stepBound (_ : Memory) (_ : Args) : Nat := 23

theorem fetch {e : Env} (hm : Match e) {s : Cpu}
    (hload : bytesLoaded rawImage e.base s.mem) {off : Nat} {i : Instr}
    (hpc : s.rip = e.base + addr off) (hin : instrAt off = some i)
    (hsize : off + i.len ≤ 86) : e.fetch s = some i := by
  rw [hm.fetch]
  exact fetchAt_of_loaded _ _ _ _ _ _ hload hpc hin (by rwa [imageSize])

abbrev put (s : Cpu) (r : GPR) (v : Val) : Cpu := { s with regs := s.regs.set r v }
abbrev next (s : Cpu) (k : Val) : Cpu := { s with rip := s.rip + k }


end Lantern.Proofs.X86_64.lantern_sidecar_time
