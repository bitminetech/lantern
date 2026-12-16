import LanternProofs.X86_64.AppNameIs
import LanternProofs.X86_64.lantern_node_size.Steps
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.NodeDbEnvelope
import LanternModels.X86_64.lantern_node_db_envelopeImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.NodeDbEnvelope

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeDbEnvelope Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.X86_64.lantern_node_size (shift shlStep shrStep)

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 750000
set_option maxRecDepth 8192

abbrev contract := spec

abbrev imageBytes := lantern_node_db_envelope.bytes0

abbrev stepBound (_ : Memory) (_ : Args) : Nat := 27

def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

abbrev i0 : Instr := ⟨.mov .d (.reg .rax) (.imm 0), 5⟩
abbrev i5 : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rsi }), 3⟩
abbrev i8 : Instr := ⟨.mov .q (.reg .r9) (.mem { base := some .rdi, disp := 8 }), 4⟩
abbrev i12 : Instr := ⟨.bin .cmp .q (.reg .r8) (.reg .r9), 3⟩
abbrev i15 : Instr := ⟨.jcc .b 66, 2⟩
abbrev i17 : Instr := ⟨.mov .q (.reg .r10) (.mem { base := some .rdi, disp := 16 }), 4⟩
abbrev i21 : Instr := ⟨.bin .cmp .q (.reg .r8) (.reg .r10), 3⟩
abbrev i24 : Instr := ⟨.jcc .ae 57, 2⟩
abbrev i26 : Instr := ⟨.mov .q (.reg .r10) (.reg .r8), 3⟩
abbrev i29 : Instr := ⟨.bin .sub .q (.reg .r10) (.reg .r9), 3⟩
abbrev i32 : Instr := ⟨.imulr .q .r10 (.reg .r10) (some 104), 4⟩
abbrev i36 : Instr := ⟨.mov .q (.reg .r9) (.mem { base := some .rdi, disp := 24 }), 4⟩
abbrev i40 : Instr := ⟨.bin .add .q (.reg .r9) (.reg .rdi), 3⟩
abbrev i43 : Instr := ⟨.bin .add .q (.reg .r9) (.reg .r10), 3⟩
abbrev i46 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .r9, disp := 96 }), 4⟩
abbrev i50 : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
abbrev i53 : Instr := ⟨.jcc .e 28, 2⟩
abbrev i55 : Instr := ⟨.bin .sub .q (.reg .rax) (.imm 1), 4⟩
abbrev i59 : Instr := shift .shr .r8 13
abbrev i63 : Instr := shift .shl .r8 44
abbrev i67 : Instr := ⟨.bin .or .q (.reg .rax) (.reg .r8), 3⟩
abbrev i70 : Instr := ⟨.mov .d (.reg .r9) (.imm 1), 6⟩
abbrev i76 : Instr := shift .shl .r9 63
abbrev i80 : Instr := ⟨.bin .or .q (.reg .rax) (.reg .r9), 3⟩
abbrev i83 : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.reg .rax), 3⟩
abbrev i86 : Instr := zeroStatus
abbrev i88 : Instr := returnInstr

def program : List (Nat × Instr × List UInt8) :=
  [(0, i0, [0xb8, 0x00, 0x00, 0x00, 0x00]),
   (5, i5, [0x4c, 0x8b, 0x06]),
   (8, i8, [0x4c, 0x8b, 0x4f, 0x08]),
   (12, i12, [0x4d, 0x39, 0xc8]),
   (15, i15, [0x72, 0x42]),
   (17, i17, [0x4c, 0x8b, 0x57, 0x10]),
   (21, i21, [0x4d, 0x39, 0xd0]),
   (24, i24, [0x73, 0x39]),
   (26, i26, [0x4d, 0x89, 0xc2]),
   (29, i29, [0x4d, 0x29, 0xca]),
   (32, i32, [0x4d, 0x6b, 0xd2, 0x68]),
   (36, i36, [0x4c, 0x8b, 0x4f, 0x18]),
   (40, i40, [0x49, 0x01, 0xf9]),
   (43, i43, [0x4d, 0x01, 0xd1]),
   (46, i46, [0x49, 0x8b, 0x41, 0x60]),
   (50, i50, [0x48, 0x85, 0xc0]),
   (53, i53, [0x74, 0x1c]),
   (55, i55, [0x48, 0x83, 0xe8, 0x01]),
   (59, i59, [0x49, 0xc1, 0xe8, 0x0d]),
   (63, i63, [0x49, 0xc1, 0xe0, 0x2c]),
   (67, i67, [0x4c, 0x09, 0xc0]),
   (70, i70, [0x41, 0xb9, 0x01, 0x00, 0x00, 0x00]),
   (76, i76, [0x49, 0xc1, 0xe1, 0x3f]),
   (80, i80, [0x4c, 0x09, 0xc8]),
   (83, i83, [0x48, 0x89, 0x02]),
   (86, i86, [0x31, 0xc0]),
   (88, i88, [0xc3])]

theorem encodingMatches : (program).flatMap (·.2.2) = (imageBytes).data.toList := by decide

def instrAt (offset : Nat) : Option Instr :=
  ((program).find? (·.1 == offset)).map (·.2.1)

theorem bodySize : (imageBytes).size = 89 := by decide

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
  regs : ∀ g, g ∉ [.rax,.rcx,.r8,.r9,.r10,.r11] → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ∉ [.rax,.rcx,.r8,.r9,.r10,.r11] → t.regs.get g = s.regs.get g)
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

end Lantern.X86_64.NodeDbEnvelope
