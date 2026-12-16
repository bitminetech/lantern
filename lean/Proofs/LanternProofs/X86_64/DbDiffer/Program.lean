import LanternProofs.X86_64.AppNameIs
import LanternProofs.X86_64.lantern_node_size.Steps
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.DbDiffer
import LanternModels.X86_64.lantern_db_differImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.DbDiffer

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.DbDiffer Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.X86_64.lantern_node_size (shift shlStep shrStep)

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 750000
set_option maxRecDepth 8192

abbrev contract := spec

abbrev imageBytes := lantern_db_differ.bytes0

abbrev stepBound (_ : Memory) (_ : Args) : Nat := 128

def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

abbrev i0 : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rdx }), 3⟩
abbrev i3 : Instr := ⟨.mov .q (.reg .r9) (.mem { base := some .rdx, disp := 8 }), 4⟩
abbrev i7 : Instr := ⟨.mov .q (.reg .rdx) (.mem { base := some .rdx, disp := 16 }), 4⟩
abbrev i11 : Instr := shift .shl .rdx 3
abbrev i15 : Instr := ⟨.lea .q .r10 { base := some .rdx, disp := 8 }, 4⟩
abbrev i19 : Instr := ⟨.bin .cmp .q (.reg .r8) (.reg .r10), 3⟩
abbrev i22 : Instr := ⟨.jcc .b 10, 2⟩
abbrev i24 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rsi, index := some .rdx }), 4⟩
abbrev i28 : Instr := ⟨.bin .xor .q (.reg .rax) (.mem { base := some .rdi, index := some .rdx }), 4⟩
abbrev i32 : Instr := ⟨.jmp (.rel 33), 2⟩
abbrev i34 : Instr := zeroStatus
abbrev i36 : Instr := ⟨.movx .zero .d .b .r11 (.mem { base := some .rsi, index := some .rdx }), 5⟩
abbrev i41 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .r8), 3⟩
abbrev i44 : Instr := ⟨.jcc .ae 4, 2⟩
abbrev i46 : Instr := ⟨.bin .xor .b (.reg .r11) (.mem { base := some .rdi, index := some .rdx }), 4⟩
abbrev i50 : Instr := ⟨.bin .or .q (.reg .rax) (.reg .r11), 3⟩
abbrev i53 : Instr := ⟨.bin .add .q (.reg .rdx) (.imm 1), 4⟩
abbrev i57 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .r9), 3⟩
abbrev i60 : Instr := ⟨.jcc .ae 5, 2⟩
abbrev i62 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .r10), 3⟩
abbrev i65 : Instr := ⟨.jcc .b (-31), 2⟩
abbrev i67 : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
abbrev i70 : Instr := ⟨.setcc .ne (.reg .rax), 3⟩
abbrev i73 : Instr := ⟨.movx .zero .d .b .rax (.reg .rax), 3⟩
abbrev i76 : Instr := ⟨.mov .q (.mem { base := some .rcx }) (.reg .rax), 3⟩
abbrev i79 : Instr := zeroStatus
abbrev i81 : Instr := returnInstr

def program : List (Nat × Instr × List UInt8) :=
  [(0, i0, [0x4c, 0x8b, 0x02]),
   (3, i3, [0x4c, 0x8b, 0x4a, 0x08]),
   (7, i7, [0x48, 0x8b, 0x52, 0x10]),
   (11, i11, [0x48, 0xc1, 0xe2, 0x03]),
   (15, i15, [0x4c, 0x8d, 0x52, 0x08]),
   (19, i19, [0x4d, 0x39, 0xd0]),
   (22, i22, [0x72, 0x0a]),
   (24, i24, [0x48, 0x8b, 0x04, 0x16]),
   (28, i28, [0x48, 0x33, 0x04, 0x17]),
   (32, i32, [0xeb, 0x21]),
   (34, i34, [0x31, 0xc0]),
   (36, i36, [0x44, 0x0f, 0xb6, 0x1c, 0x16]),
   (41, i41, [0x4c, 0x39, 0xc2]),
   (44, i44, [0x73, 0x04]),
   (46, i46, [0x44, 0x32, 0x1c, 0x17]),
   (50, i50, [0x4c, 0x09, 0xd8]),
   (53, i53, [0x48, 0x83, 0xc2, 0x01]),
   (57, i57, [0x4c, 0x39, 0xca]),
   (60, i60, [0x73, 0x05]),
   (62, i62, [0x4c, 0x39, 0xd2]),
   (65, i65, [0x72, 0xe1]),
   (67, i67, [0x48, 0x85, 0xc0]),
   (70, i70, [0x0f, 0x95, 0xc0]),
   (73, i73, [0x0f, 0xb6, 0xc0]),
   (76, i76, [0x48, 0x89, 0x01]),
   (79, i79, [0x31, 0xc0]),
   (81, i81, [0xc3])]

theorem encodingMatches : (program).flatMap (·.2.2) = (imageBytes).data.toList := by decide

def instrAt (offset : Nat) : Option Instr :=
  ((program).find? (·.1 == offset)).map (·.2.1)

theorem bodySize : (imageBytes).size = 82 := by decide

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = (imageBytes).size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt (imageBytes) (instrAt) e.base
  loaded : e.loaded = bytesLoaded (imageBytes) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image e ∧ Admissible (argsList a) (contract.readable m a) (contract.writable m a) e m

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Cpu
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.cpu
  samePublic := SamePublic

structure At (e : Env) (s : Cpu) (off : Nat) (mem : Mem) : Prop where
  live : s.ms = none
  pc : s.rip = e.base + addr off
  memory : s.mem = mem
  regs : ∀ g, g ∉ [.rax,.rdx,.r8,.r9,.r10,.r11] → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ∉ [.rax,.rdx,.r8,.r9,.r10,.r11] → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg => (regs g hg).trans (h.regs g hg),
    direction.trans h.direction, fp.trans h.fp⟩

theorem zeroFP {s : Cpu} (h : s.ms = none) :
    floatingState (X86.step zeroStatus s) = floatingState s := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, zeroStatus, Lantern.Proofs.X86_64.lantern_app_fork.i34,
    hlive, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand]
  rfl

theorem returnFP {s : Cpu} (h : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    floatingState (X86.step returnInstr s) = floatingState s := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, returnInstr, Lantern.Proofs.X86_64.lantern_app_fork.i36,
    Op.lockIllegal, Cpu.readMem, hlive, hcan, floatingState]
  constructor <;> rfl

theorem encodedFetch {e : Env} {s : Cpu} {off : Nat} {i : Instr}
    (h : Image e) (hl : bytesLoaded (imageBytes) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : (instrAt) off = some i)
    (fits : off + i.len ≤ (imageBytes).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded (imageBytes) (instrAt) e.base s off i hl pc hi fits (by have := bodySize; omega)

end Lantern.X86_64.DbDiffer
