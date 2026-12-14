import LanternProofs.GenesisSize.Arithmetic
import LanternModels.X86_64.lantern_initialize_beacon_state_from_eth1_sizeImage
import LanternProofs.X86_64.Helpers
import X86.Theorems
import X86.Effects

namespace Lantern.Proofs.X86_64.lantern_initialize_beacon_state_from_eth1_size

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_initialize_beacon_state_from_eth1_size
open Lantern.Reference Lantern.Reference.GenesisSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def linkedBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

def fixedEncoding : Preset → List UInt8
  | .mainnet => [0xe8, 0x01, 0x29, 0]
  | .minimal => [0xe8, 0x1b, 0, 0]

/-- All reachable instructions, including the exact shared platform frame. -/
def program (p : Preset) : List (Nat × Instr × List UInt8) :=
  [
   (0, ⟨.push .q (.reg .rbx), 1⟩, [0x53]),
   (1, ⟨.push .q (.reg .rbp), 1⟩, [0x55]),
   (2, ⟨.push .q (.reg .r12), 2⟩, [0x41, 0x54]),
   (4, ⟨.push .q (.reg .r13), 2⟩, [0x41, 0x55]),
   (6, ⟨.push .q (.reg .r14), 2⟩, [0x41, 0x56]),
   (8, ⟨.push .q (.reg .r15), 2⟩, [0x41, 0x57]),
   (10, ⟨.bin .sub .q (.reg .rsp) (.imm (addr 56)), 4⟩, [0x48, 0x83, 0xec, 0x38]),
   (14, ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩, [0x48, 0x89, 0xf5]),
   (17, ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩, [0x49, 0x89, 0xd4]),
   (20, ⟨.mov .q (.reg .r15) (.imm (addr (fixedBytes p))), 7⟩, [0x49, 0xc7, 0xc7] ++ fixedEncoding p),
   (27, ⟨.mov .q (.reg .rax) (.mem { base := some .rdi }), 3⟩, [0x48, 0x8b, 0x07]),
   (30, ⟨.bin .add .q (.reg .rax) (.mem { base := some .rbp }), 4⟩, [0x48, 0x03, 0x45, 0x00]),
   (34, ⟨.jcc .b 80, 2⟩, [0x72, 0x50]),
   (36, ⟨.mov .d (.reg .rcx) (.imm (addr 136)), 5⟩, [0xb9, 0x88, 0x00, 0x00, 0x00]),
   (41, ⟨.muldiv .mul .q (.reg .rcx), 3⟩, [0x48, 0xf7, 0xe1]),
   (44, ⟨.jcc .b 70, 2⟩, [0x72, 0x46]),
   (46, ⟨.bin .add .q (.reg .r15) (.reg .rax), 3⟩, [0x49, 0x01, 0xc7]),
   (49, ⟨.jcc .b 65, 2⟩, [0x72, 0x41]),
   (51, ⟨.mov .q (.reg .rax) (.mem { base := some .rbp, disp := 0x8 }), 4⟩, [0x48, 0x8b, 0x45, 0x08]),
   (55, ⟨.mov .d (.reg .rcx) (.imm (addr 72)), 5⟩, [0xb9, 0x48, 0x00, 0x00, 0x00]),
   (60, ⟨.muldiv .mul .q (.reg .rcx), 3⟩, [0x48, 0xf7, 0xe1]),
   (63, ⟨.jcc .b 51, 2⟩, [0x72, 0x33]),
   (65, ⟨.bin .add .q (.reg .r15) (.reg .rax), 3⟩, [0x49, 0x01, 0xc7]),
   (68, ⟨.jcc .b 46, 2⟩, [0x72, 0x2e]),
   (70, ⟨.mov .q (.reg .rax) (.mem { base := some .rbp, disp := 0x30 }), 4⟩, [0x48, 0x8b, 0x45, 0x30]),
   (74, ⟨.mov .d (.reg .rcx) (.imm (addr 32)), 5⟩, [0xb9, 0x20, 0x00, 0x00, 0x00]),
   (79, ⟨.muldiv .mul .q (.reg .rcx), 3⟩, [0x48, 0xf7, 0xe1]),
   (82, ⟨.jcc .b 32, 2⟩, [0x72, 0x20]),
   (84, ⟨.bin .add .q (.reg .r15) (.reg .rax), 3⟩, [0x49, 0x01, 0xc7]),
   (87, ⟨.jcc .b 27, 2⟩, [0x72, 0x1b]),
   (89, ⟨.mov .q (.reg .rax) (.mem { base := some .rbp, disp := 0x38 }), 4⟩, [0x48, 0x8b, 0x45, 0x38]),
   (93, ⟨.mov .d (.reg .rcx) (.imm (addr 848)), 5⟩, [0xb9, 0x50, 0x03, 0x00, 0x00]),
   (98, ⟨.muldiv .mul .q (.reg .rcx), 3⟩, [0x48, 0xf7, 0xe1]),
   (101, ⟨.jcc .b 13, 2⟩, [0x72, 0x0d]),
   (103, ⟨.bin .add .q (.reg .r15) (.reg .rax), 3⟩, [0x49, 0x01, 0xc7]),
   (106, ⟨.jcc .b 8, 2⟩, [0x72, 0x08]),
   (108, ⟨.mov .q (.mem { base := some .r12 }) (.reg .r15), 4⟩, [0x4d, 0x89, 0x3c, 0x24]),
   (112, ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩, [0x31, 0xc0]),
   (114, ⟨.jmp (.rel 5), 2⟩, [0xeb, 0x05]),
   (116, ⟨.mov .d (.reg .rax) (.imm (addr 4)), 5⟩, [0xb8, 0x04, 0x00, 0x00, 0x00]),
   (121, ⟨.bin .add .q (.reg .rsp) (.imm (addr 56)), 4⟩, [0x48, 0x83, 0xc4, 0x38]),
   (125, ⟨.pop .q (.reg .r15), 2⟩, [0x41, 0x5f]),
   (127, ⟨.pop .q (.reg .r14), 2⟩, [0x41, 0x5e]),
   (129, ⟨.pop .q (.reg .r13), 2⟩, [0x41, 0x5d]),
   (131, ⟨.pop .q (.reg .r12), 2⟩, [0x41, 0x5c]),
   (133, ⟨.pop .q (.reg .rbp), 1⟩, [0x5d]),
   (134, ⟨.pop .q (.reg .rbx), 1⟩, [0x5b]),
   (135, ⟨.ret, 1⟩, [0xc3])
]

def instrAt (preset : Preset) (off : Nat) : Option Instr :=
  ((program preset).find? fun row => row.1 == off).map fun row => row.2.1

theorem programEncoding (p : Preset) :
    ((program p).flatMap fun row => row.2.2) = (linkedBytes p).data.toList ∧
    ((program p).map fun row => (row.1, row.2.1.len)) =
    ((program p).map fun row => (row.1, row.2.2.length)) := by
  cases p <;> decide

theorem imageSize (p : Preset) : (linkedBytes p).size = 136 := by cases p <;> decide

structure Match (e : Env) (p : Preset) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = 136
  bound : e.bound = 112
  loaded : e.loaded = bytesLoaded (linkedBytes p) e.base
  fetch : e.fetch = fetchAt (linkedBytes p) (instrAt p) e.base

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

def stepBound (_ : Memory) (_ : Args) : Nat := 48

theorem fetch {e : Env} {p : Preset} (hm : Match e p) {s : Cpu}
    (hload : bytesLoaded (linkedBytes p) e.base s.mem) {off : Nat} {i : Instr}
    (hpc : s.rip = e.base + addr off) (hin : instrAt p off = some i)
    (hsize : off + i.len ≤ 136) : e.fetch s = some i := by
  rw [hm.fetch]
  exact fetchAt_of_loaded _ _ _ _ _ _ hload hpc hin (by rwa [imageSize])

end Lantern.Proofs.X86_64.lantern_initialize_beacon_state_from_eth1_size
