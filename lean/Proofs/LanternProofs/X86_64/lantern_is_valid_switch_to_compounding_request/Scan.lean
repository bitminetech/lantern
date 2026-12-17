import LanternProofs.X86_64.lantern_db_size.Execution
import LanternProofs.IsValidSwitchToCompoundingRequest
import LanternModels.X86_64.lantern_is_valid_switch_to_compounding_requestImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.Proofs.X86_64.lantern_is_valid_switch_to_compounding_request

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.IsValidSwitchToCompoundingRequest Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 4800000

def imageBytes (p : Shape) := match p with
  | .mainnet => lantern_is_valid_switch_to_compounding_request.bytes0
  | .minimal => lantern_is_valid_switch_to_compounding_request.bytes1

def lengthOf (_ : Shape) := 264
abbrev stepBound (_ : Memory) (a : Args) : Nat := 44+23*a.count

def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

abbrev contract := spec

def i0 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := addr 20}), 4⟩
def i4 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsi, disp := addr 68}), 4⟩
def i8 : Instr := ⟨.jcc .ne 240, 6⟩
def i14 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := addr 28}), 4⟩
def i18 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsi, disp := addr 76}), 4⟩
def i22 : Instr := ⟨.jcc .ne 226, 6⟩
def i28 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := addr 36}), 4⟩
def i32 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsi, disp := addr 84}), 4⟩
def i36 : Instr := ⟨.jcc .ne 212, 6⟩
def i42 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := addr 44}), 4⟩
def i46 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsi, disp := addr 92}), 4⟩
def i50 : Instr := ⟨.jcc .ne 198, 6⟩
def i56 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := addr 52}), 4⟩
def i60 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsi, disp := addr 100}), 4⟩
def i64 : Instr := ⟨.jcc .ne 184, 6⟩
def i70 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := addr 60}), 4⟩
def i74 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsi, disp := addr 108}), 4⟩
def i78 : Instr := ⟨.jcc .ne 170, 6⟩
def i84 (p : Shape) : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := addr (valRef p)}), 7⟩
def i91 : Instr := ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩
def i94 (p : Shape) : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := addr (valRef p+8)}), 7⟩
def i101 : Instr := ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩
def i104 : Instr := ⟨.bin .cmp .q (.reg .r9) (.reg .rcx), 3⟩
def i107 : Instr := ⟨.jcc .ae 141, 6⟩
def i113 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := addr 20}), 4⟩
def i117 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .r8}), 3⟩
def i120 : Instr := ⟨.jcc .ne 116, 2⟩
def i122 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := addr 28}), 4⟩
def i126 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .r8, disp := addr 8}), 4⟩
def i130 : Instr := ⟨.jcc .ne 106, 2⟩
def i132 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := addr 36}), 4⟩
def i136 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .r8, disp := addr 16}), 4⟩
def i140 : Instr := ⟨.jcc .ne 96, 2⟩
def i142 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := addr 44}), 4⟩
def i146 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .r8, disp := addr 24}), 4⟩
def i150 : Instr := ⟨.jcc .ne 86, 2⟩
def i152 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := addr 52}), 4⟩
def i156 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .r8, disp := addr 32}), 4⟩
def i160 : Instr := ⟨.jcc .ne 76, 2⟩
def i162 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := addr 60}), 4⟩
def i166 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .r8, disp := addr 40}), 4⟩
def i170 : Instr := ⟨.jcc .ne 66, 2⟩
def i172 : Instr := ⟨.bin .cmp .b (.mem {base := some .r8, disp := addr 48}) (.imm 1), 5⟩
def i177 : Instr := ⟨.jcc .ne 75, 2⟩
def i179 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩
def i182 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .r8, disp := addr 60}), 4⟩
def i186 : Instr := ⟨.jcc .ne 66, 2⟩
def i188 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := addr 8}), 4⟩
def i192 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .r8, disp := addr 68}), 4⟩
def i196 : Instr := ⟨.jcc .ne 56, 2⟩
def i198 : Instr := ⟨.mov .d (.reg .rax) (.mem {base := some .rsi, disp := addr 16}), 3⟩
def i201 : Instr := ⟨.bin .cmp .d (.reg .rax) (.mem {base := some .r8, disp := addr 76}), 4⟩
def i205 : Instr := ⟨.jcc .ne 47, 2⟩
def i207 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := addr 48}), 4⟩
def i211 (p : Shape) : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 (BitVec.ofNat 8 (log2SlotsPerEpoch p))), 4⟩
def i215 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .r8, disp := addr 104}), 4⟩
def i219 : Instr := ⟨.jcc .b 33, 2⟩
def i221 : Instr := ⟨.bin .cmp .q (.mem {base := some .r8, disp := addr 112}) (.imm (addr (2^64-1))), 5⟩
def i226 : Instr := ⟨.jcc .ne 26, 2⟩
def i228 : Instr := ⟨.mov .q (.mem {base := some .rdx}) (.imm 1), 7⟩
def i238 : Instr := ⟨.bin .add .q (.reg .r8) (.imm 128), 7⟩
def i245 : Instr := ⟨.bin .add .q (.reg .r9) (.imm 1), 4⟩
def i249 : Instr := ⟨.jmp (.rel (-150)), 5⟩
def i254 : Instr := ⟨.mov .q (.mem {base := some .rdx}) (.imm 0), 7⟩
def program (p : Shape) : List (Nat × Instr × List UInt8) := match p with
  | .mainnet =>
    [(0, i0, [0x48, 0x8b, 0x46, 0x14]),
     (4, i4, [0x48, 0x3b, 0x46, 0x44]),
     (8, i8, [0x0f, 0x85, 0xf0, 0x00, 0x00, 0x00]),
     (14, i14, [0x48, 0x8b, 0x46, 0x1c]),
     (18, i18, [0x48, 0x3b, 0x46, 0x4c]),
     (22, i22, [0x0f, 0x85, 0xe2, 0x00, 0x00, 0x00]),
     (28, i28, [0x48, 0x8b, 0x46, 0x24]),
     (32, i32, [0x48, 0x3b, 0x46, 0x54]),
     (36, i36, [0x0f, 0x85, 0xd4, 0x00, 0x00, 0x00]),
     (42, i42, [0x48, 0x8b, 0x46, 0x2c]),
     (46, i46, [0x48, 0x3b, 0x46, 0x5c]),
     (50, i50, [0x0f, 0x85, 0xc6, 0x00, 0x00, 0x00]),
     (56, i56, [0x48, 0x8b, 0x46, 0x34]),
     (60, i60, [0x48, 0x3b, 0x46, 0x64]),
     (64, i64, [0x0f, 0x85, 0xb8, 0x00, 0x00, 0x00]),
     (70, i70, [0x48, 0x8b, 0x46, 0x3c]),
     (74, i74, [0x48, 0x3b, 0x46, 0x6c]),
     (78, i78, [0x0f, 0x85, 0xaa, 0x00, 0x00, 0x00]),
     (84, (i84 p), [0x4c, 0x8b, 0x87, 0x28, 0x01, 0x08, 0x00]),
     (91, i91, [0x49, 0x01, 0xf8]),
     (94, (i94 p), [0x48, 0x8b, 0x8f, 0x30, 0x01, 0x08, 0x00]),
     (101, i101, [0x45, 0x31, 0xc9]),
     (104, i104, [0x49, 0x39, 0xc9]),
     (107, i107, [0x0f, 0x83, 0x8d, 0x00, 0x00, 0x00]),
     (113, i113, [0x48, 0x8b, 0x46, 0x14]),
     (117, i117, [0x49, 0x3b, 0x00]),
     (120, i120, [0x75, 0x74]),
     (122, i122, [0x48, 0x8b, 0x46, 0x1c]),
     (126, i126, [0x49, 0x3b, 0x40, 0x08]),
     (130, i130, [0x75, 0x6a]),
     (132, i132, [0x48, 0x8b, 0x46, 0x24]),
     (136, i136, [0x49, 0x3b, 0x40, 0x10]),
     (140, i140, [0x75, 0x60]),
     (142, i142, [0x48, 0x8b, 0x46, 0x2c]),
     (146, i146, [0x49, 0x3b, 0x40, 0x18]),
     (150, i150, [0x75, 0x56]),
     (152, i152, [0x48, 0x8b, 0x46, 0x34]),
     (156, i156, [0x49, 0x3b, 0x40, 0x20]),
     (160, i160, [0x75, 0x4c]),
     (162, i162, [0x48, 0x8b, 0x46, 0x3c]),
     (166, i166, [0x49, 0x3b, 0x40, 0x28]),
     (170, i170, [0x75, 0x42]),
     (172, i172, [0x41, 0x80, 0x78, 0x30, 0x01]),
     (177, i177, [0x75, 0x4b]),
     (179, i179, [0x48, 0x8b, 0x06]),
     (182, i182, [0x49, 0x3b, 0x40, 0x3c]),
     (186, i186, [0x75, 0x42]),
     (188, i188, [0x48, 0x8b, 0x46, 0x08]),
     (192, i192, [0x49, 0x3b, 0x40, 0x44]),
     (196, i196, [0x75, 0x38]),
     (198, i198, [0x8b, 0x46, 0x10]),
     (201, i201, [0x41, 0x3b, 0x40, 0x4c]),
     (205, i205, [0x75, 0x2f]),
     (207, i207, [0x48, 0x8b, 0x47, 0x30]),
     (211, (i211 p), [0x48, 0xc1, 0xe8, 0x05]),
     (215, i215, [0x49, 0x3b, 0x40, 0x68]),
     (219, i219, [0x72, 0x21]),
     (221, i221, [0x49, 0x83, 0x78, 0x70, 0xff]),
     (226, i226, [0x75, 0x1a]),
     (228, i228, [0x48, 0xc7, 0x02, 0x01, 0x00, 0x00, 0x00]),
     (235, zeroStatus, [0x31, 0xc0]),
     (237, returnInstr, [0xc3]),
     (238, i238, [0x49, 0x81, 0xc0, 0x80, 0x00, 0x00, 0x00]),
     (245, i245, [0x49, 0x83, 0xc1, 0x01]),
     (249, i249, [0xe9, 0x6a, 0xff, 0xff, 0xff]),
     (254, i254, [0x48, 0xc7, 0x02, 0x00, 0x00, 0x00, 0x00]),
     (261, zeroStatus, [0x31, 0xc0]),
     (263, returnInstr, [0xc3])]
  | .minimal =>
    [(0, i0, [0x48, 0x8b, 0x46, 0x14]),
     (4, i4, [0x48, 0x3b, 0x46, 0x44]),
     (8, i8, [0x0f, 0x85, 0xf0, 0x00, 0x00, 0x00]),
     (14, i14, [0x48, 0x8b, 0x46, 0x1c]),
     (18, i18, [0x48, 0x3b, 0x46, 0x4c]),
     (22, i22, [0x0f, 0x85, 0xe2, 0x00, 0x00, 0x00]),
     (28, i28, [0x48, 0x8b, 0x46, 0x24]),
     (32, i32, [0x48, 0x3b, 0x46, 0x54]),
     (36, i36, [0x0f, 0x85, 0xd4, 0x00, 0x00, 0x00]),
     (42, i42, [0x48, 0x8b, 0x46, 0x2c]),
     (46, i46, [0x48, 0x3b, 0x46, 0x5c]),
     (50, i50, [0x0f, 0x85, 0xc6, 0x00, 0x00, 0x00]),
     (56, i56, [0x48, 0x8b, 0x46, 0x34]),
     (60, i60, [0x48, 0x3b, 0x46, 0x64]),
     (64, i64, [0x0f, 0x85, 0xb8, 0x00, 0x00, 0x00]),
     (70, i70, [0x48, 0x8b, 0x46, 0x3c]),
     (74, i74, [0x48, 0x3b, 0x46, 0x6c]),
     (78, i78, [0x0f, 0x85, 0xaa, 0x00, 0x00, 0x00]),
     (84, (i84 p), [0x4c, 0x8b, 0x87, 0x28, 0x11, 0x00, 0x00]),
     (91, i91, [0x49, 0x01, 0xf8]),
     (94, (i94 p), [0x48, 0x8b, 0x8f, 0x30, 0x11, 0x00, 0x00]),
     (101, i101, [0x45, 0x31, 0xc9]),
     (104, i104, [0x49, 0x39, 0xc9]),
     (107, i107, [0x0f, 0x83, 0x8d, 0x00, 0x00, 0x00]),
     (113, i113, [0x48, 0x8b, 0x46, 0x14]),
     (117, i117, [0x49, 0x3b, 0x00]),
     (120, i120, [0x75, 0x74]),
     (122, i122, [0x48, 0x8b, 0x46, 0x1c]),
     (126, i126, [0x49, 0x3b, 0x40, 0x08]),
     (130, i130, [0x75, 0x6a]),
     (132, i132, [0x48, 0x8b, 0x46, 0x24]),
     (136, i136, [0x49, 0x3b, 0x40, 0x10]),
     (140, i140, [0x75, 0x60]),
     (142, i142, [0x48, 0x8b, 0x46, 0x2c]),
     (146, i146, [0x49, 0x3b, 0x40, 0x18]),
     (150, i150, [0x75, 0x56]),
     (152, i152, [0x48, 0x8b, 0x46, 0x34]),
     (156, i156, [0x49, 0x3b, 0x40, 0x20]),
     (160, i160, [0x75, 0x4c]),
     (162, i162, [0x48, 0x8b, 0x46, 0x3c]),
     (166, i166, [0x49, 0x3b, 0x40, 0x28]),
     (170, i170, [0x75, 0x42]),
     (172, i172, [0x41, 0x80, 0x78, 0x30, 0x01]),
     (177, i177, [0x75, 0x4b]),
     (179, i179, [0x48, 0x8b, 0x06]),
     (182, i182, [0x49, 0x3b, 0x40, 0x3c]),
     (186, i186, [0x75, 0x42]),
     (188, i188, [0x48, 0x8b, 0x46, 0x08]),
     (192, i192, [0x49, 0x3b, 0x40, 0x44]),
     (196, i196, [0x75, 0x38]),
     (198, i198, [0x8b, 0x46, 0x10]),
     (201, i201, [0x41, 0x3b, 0x40, 0x4c]),
     (205, i205, [0x75, 0x2f]),
     (207, i207, [0x48, 0x8b, 0x47, 0x30]),
     (211, (i211 p), [0x48, 0xc1, 0xe8, 0x03]),
     (215, i215, [0x49, 0x3b, 0x40, 0x68]),
     (219, i219, [0x72, 0x21]),
     (221, i221, [0x49, 0x83, 0x78, 0x70, 0xff]),
     (226, i226, [0x75, 0x1a]),
     (228, i228, [0x48, 0xc7, 0x02, 0x01, 0x00, 0x00, 0x00]),
     (235, zeroStatus, [0x31, 0xc0]),
     (237, returnInstr, [0xc3]),
     (238, i238, [0x49, 0x81, 0xc0, 0x80, 0x00, 0x00, 0x00]),
     (245, i245, [0x49, 0x83, 0xc1, 0x01]),
     (249, i249, [0xe9, 0x6a, 0xff, 0xff, 0xff]),
     (254, i254, [0x48, 0xc7, 0x02, 0x00, 0x00, 0x00, 0x00]),
     (261, zeroStatus, [0x31, 0xc0]),
     (263, returnInstr, [0xc3])]
theorem encodingMatches (p : Shape) : (program p).flatMap (·.2.2) = (imageBytes p).data.toList := by cases p <;> decide

def instrAt (p : Shape) (offset : Nat) : Option Instr :=
  ((program p).find? (·.1 == offset)).map (·.2.1)

theorem bodySize (p : Shape) : (imageBytes p).size = lengthOf p := by cases p <;> decide

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (e : Env) (p : Shape) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = (imageBytes p).size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt (imageBytes p) (instrAt p) e.base
  loaded : e.loaded = bytesLoaded (imageBytes p) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image e (shape a) ∧ Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m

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
  regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdi → g ≠ .r8 → g ≠ .r10 → g ≠ .rsi → g ≠ .rcx → g ≠ .rdx → g ≠ .r11 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdi → g ≠ .r8 → g ≠ .r10 → g ≠ .rsi → g ≠ .rcx → g ≠ .rdx → g ≠ .r11 → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd he8 h10 hs hj hk h11 => (regs g hg hc hd he8 h10 hs hj hk h11).trans (h.regs g hg hc hd he8 h10 hs hj hk h11),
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
    {p : Shape} (h : Image e p) (hl : bytesLoaded (imageBytes p) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : (instrAt p) off = some i)
    (fits : off + i.len ≤ (imageBytes p).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded (imageBytes p) (instrAt p) e.base s off i hl pc hi fits (by have := bodySize p;unfold lengthOf at *;omega)

theorem codeRetAddr (e : Env) {p : Shape} (h : Image e p) (j : Nat) (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp + addr j) := by
  unfold stack stackLow
  rw [h.bound]
  change ((e.cpu.regs.get .rsp + addr j) - (e.cpu.regs.get .rsp + 8#64 - 8#64)).toNat < 8
  rw [BitVec.add_sub_cancel, BitVec.add_comm (e.cpu.regs.get .rsp), BitVec.add_sub_cancel]
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] using hj

abbrev Log := List (Val × Instr)

def Runs (e : Env) (m : Memory) (a : Args) (s : Cpu) (tr : Log) (acc : List DataAccess) : Prop :=
  ∃ f, Run e.fetch s tr f ∧ closes 0 tr = true ∧
    Post m a (f.regs.get .rax).toNat f.mem.read ∧
    (machine.returned e f ∧ f.ms = none) ∧ accessList (observe s (tr.map Prod.snd)) = acc ∧
    calls e (observe s (tr.map Prod.snd)) = [] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp)

theorem loaded {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) :
    bytesLoaded (imageBytes (shape a)) e.base s.mem := by
  rw [h.memory, ← ha.1.loaded]
  exact ha.2.loaded

theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem write {a : Args} {e : Env} {m : Memory} (ha : admitted e m a)
    {old : Mem} (codeOK : bytesLoaded (imageBytes (shape a)) e.base old) (p v : Nat) (hf : Fits p 8) (hv : v < 2^64)
    (allow : ∀ q, Within p 8 q → Writable a q) :
    let post := old.writeSize .q (addr p) (addr v)
    bytesLoaded (imageBytes (shape a)) e.base post ∧ Write old.read p v post.read := by
  intro post
  have outside : ∀ q, ¬Within p 8 q → post.read q = old.read q :=
    writeSize_q_unchanged _ _ _ hf
  refine ⟨⟨codeOK.1,fun j => ⟨(codeOK.2 j).1,?_⟩⟩,
    ⟨⟨hv,(readLE_write8 old p (addr v) hf).trans (Nat.mod_eq_of_lt hv)⟩,outside⟩⟩
  have inCode : Lantern.Proofs.X86_64.Contract.code e (e.base + addr j.val) := by
    unfold Lantern.Proofs.X86_64.Contract.code
    rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have : j.val < (imageBytes (shape a)).size := j.isLt; have := bodySize (shape a);unfold lengthOf at *;omega)]
    exact j.isLt
  rw [outside _ (fun hw => ha.2.dataApart _ (allow _ hw) inCode)]
  exact (codeOK.2 j).2

theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) (bytes : bytesLoaded (imageBytes (shape a)) e.base s.mem)
    {op : Instr} (found : instrAt (shape a) i = some op)
    (fits : i + op.len ≤ lengthOf (shape a)) (ht : t = step op s)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    {items : List DataAccess} (acc : accessOf op s = items)
    {rest : Log} {remaining : List DataAccess}
    (tail : Runs e m a t rest remaining) :
    Runs e m a s ((e.base+addr i,op)::rest) (items ++ remaining) := by
  obtain ⟨f,walk,closed,status,abi,data,callsTail,sp⟩ := tail
  have obs : observe s (((e.base+addr i,op)::rest).map Prod.snd) =
      (s,op)::observe t (rest.map Prod.snd) := by
    rw [ht]; rfl
  refine ⟨f,?_,?_,status,abi,?_,?_,?_⟩
  · rw [← h.pc]
    refine .step h.live (encodedFetch ha.1 bytes h.pc found (by rw [bodySize]; exact fits)) ?_
    rw [← ht]; exact walk
  · simp only [closes, nr,nc, Bool.false_eq_true,ite_false,closed]
  · rw [obs]
    change accessOf op s ++ accessList _ = _
    rw [acc,data]
  · rw [obs]
    simp only [calls,List.filterMap_cons,nm]
    exact callsTail
  · intro x hx; rw [obs,List.mem_cons] at hx
    rcases hx with rfl|hx
    · exact h.sp
    · exact sp _ hx

theorem done {e : Env} {m : Memory} {a : Args} (_he : Entry m a) (ha : admitted e m a)
    (i : Nat) (op : instrAt (shape a) i = some returnInstr) (bound : i+1 ≤ lengthOf (shape a))
    (s : Cpu) {mem : Mem} (p : At e s i mem) (bytes : bytesLoaded (imageBytes (shape a)) e.base mem)
    (ok : Post m a (s.regs.get .rax).toNat mem.read) :
    Runs e m a s [(e.base + addr i,returnInstr)] [⟨false,e.cpu.regs.get .rsp,8⟩] := by
  have mem : s.mem.readSize .q (s.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [p.memory,p.sp]
    unfold Mem.readSize
    apply Mem.readN_congr
    intro j hj
    rw [ok.2 _ (ha.2.stackApart _ (codeRetAddr e ha.1 j hj)).2.2,ha.2.memory]
  have can : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true := mem.symm ▸ ha.2.returnCanonical
  let f := step returnInstr s
  obtain ⟨live,mf,pcf,dff,spf,gf⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 s p.live can
  have preserved : Returned e f := by
    refine ⟨pcf.trans mem,spf.trans (congrArg (· + 8) p.sp),?_,dff.trans p.direction⟩
    intro g hg
    simp [sysvCalleeSaved] at hg
    have nr : g ≠ .rsp := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine (gf g nr).trans ?_
    apply p.regs <;> rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have post : Post m a (f.regs.get .rax).toNat f.mem.read := by
    rw [show f.regs.get .rax = _ from gf .rax (by decide),show f.mem = _ from mf.trans p.memory]
    exact ok
  refine ⟨f,?_,rfl,post,⟨⟨preserved,(returnFP p.live can).trans p.fp⟩,live⟩,?_,rfl,?_⟩
  · rw [← p.pc]
    exact .step p.live (encodedFetch ha.1 (p.memory.symm ▸ bytes) p.pc op
      (by rw [bodySize]; exact bound)) (.nil _)
  · rw [← p.sp]; rfl
  · intro x hx
    change x ∈ [(s,returnInstr)] at hx
    rw [List.mem_singleton.mp hx]
    exact p.sp
theorem cc_eq (a b : Val) (f : Flags) :
    Cc.eval .e (Flags.sub .q a b f) = decide (a = b) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega
theorem natEq (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) :
    addr x = addr y ↔ x = y := by
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]
theorem neFlag (x y : Val) (f : Flags) :
    Cc.eval .ne (Flags.sub .q x y f) = !decide (x = y) := by rw [← cc_eq];rfl
def returnData (e : Env) : List DataAccess := [⟨false,e.cpu.regs.get .rsp,8⟩]

def okAccess (e : Env) (a : Args) (x : DataAccess) : Prop :=
  x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨
  (∃ p n, Fits p n ∧ (∀ q, Within p n q → Readable a q) ∧ x = ⟨false,addr p,n⟩) ∨
  (∃ p n, Fits p n ∧ (∀ q, Within p n q → Writable a q) ∧ x = ⟨true,addr p,n⟩)

def Allowed (e : Env) (a : Args) (xs : List DataAccess) := ∀ x ∈ xs, okAccess e a x
theorem Allowed.add {e : Env} {a : Args} {xs : List DataAccess} {z : DataAccess}
    (h : Allowed e a xs) (ok : okAccess e a z) : Allowed e a (z :: xs) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact ok
  · exact h y hy






theorem i0Step {s : Cpu} (h : s.ms = none) :
    X86.step i0 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi + addr 20))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i0Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i0 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi + addr 20)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i0Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i14Step {s : Cpu} (h : s.ms = none) :
    X86.step i14 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi + addr 28))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i14,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i14Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i14 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi + addr 28)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i14Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i28Step {s : Cpu} (h : s.ms = none) :
    X86.step i28 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi + addr 36))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i28,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i28Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i28 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi + addr 36)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i28Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i42Step {s : Cpu} (h : s.ms = none) :
    X86.step i42 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi + addr 44))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i42,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i42Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i42 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi + addr 44)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i42Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i56Step {s : Cpu} (h : s.ms = none) :
    X86.step i56 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi + addr 52))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i56,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i56Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i56 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi + addr 52)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i56Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i70Step {s : Cpu} (h : s.ms = none) :
    X86.step i70 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi + addr 60))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i70,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i70Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i70 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi + addr 60)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i70Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i113Step {s : Cpu} (h : s.ms = none) :
    X86.step i113 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi + addr 20))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i113,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i113Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i113 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi + addr 20)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i113Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i122Step {s : Cpu} (h : s.ms = none) :
    X86.step i122 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi + addr 28))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i122,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i122Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i122 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi + addr 28)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i122Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i132Step {s : Cpu} (h : s.ms = none) :
    X86.step i132 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi + addr 36))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i132,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i132Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i132 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi + addr 36)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i132Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i142Step {s : Cpu} (h : s.ms = none) :
    X86.step i142 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi + addr 44))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i142,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i142Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i142 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi + addr 44)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i142Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i152Step {s : Cpu} (h : s.ms = none) :
    X86.step i152 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi + addr 52))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i152,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i152Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i152 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi + addr 52)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i152Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i162Step {s : Cpu} (h : s.ms = none) :
    X86.step i162 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi + addr 60))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i162,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i162Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i162 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi + addr 60)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i162Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i179Step {s : Cpu} (h : s.ms = none) :
    X86.step i179 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i179,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i179Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i179 s) :
    At e b (i+3) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i179Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i188Step {s : Cpu} (h : s.ms = none) :
    X86.step i188 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi + addr 8))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i188,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i188Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i188 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi + addr 8)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i188Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i198Step {s : Cpu} (h : s.ms = none) :
    X86.step i198 s = (s.setReg .d .rax (s.mem.readSize .d (s.regs.get .rsi + addr 16))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i198,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i198Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i198 s) :
    At e b (i+3) mem ∧ b.regs.get .rax = Value.trunc .d (s.mem.readSize .d (s.regs.get .rsi + addr 16)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i198Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i84Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i84 p) s = (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rdi + addr (valRef p)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i84,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i84Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i84 p) s) :
    At e b (i+7) mem ∧ b.regs.get .r8 = (s.mem.readSize .q (s.regs.get .rdi + addr (valRef p))) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i84Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i94Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i94 p) s = (s.setReg .q .rcx (s.mem.readSize .q (s.regs.get .rdi + addr (valRef p+8)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i94,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i94Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i94 p) s) :
    At e b (i+7) mem ∧ b.regs.get .rcx = (s.mem.readSize .q (s.regs.get .rdi + addr (valRef p+8))) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i94Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hj rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i207Step {s : Cpu} (h : s.ms = none) :
    X86.step i207 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi + addr 48))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i207,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i207Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i207 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rdi + addr 48)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i207Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i91Step {s : Cpu} (h : s.ms = none) :
    X86.step i91 s = ((s.setFlags (Flags.add .q (s.regs.get .r8) (s.regs.get .rdi) s.flags)).setReg .q .r8 (s.regs.get .r8 + (s.regs.get .rdi))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i91,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i91Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i91 s) :
    At e b (i+3) mem ∧ b.regs.get .r8 = (s.regs.get .r8 + (s.regs.get .rdi)) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i91Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i238Step {s : Cpu} (h : s.ms = none) :
    X86.step i238 s = ((s.setFlags (Flags.add .q (s.regs.get .r8) (128) s.flags)).setReg .q .r8 (s.regs.get .r8 + (128))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i238,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i238Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i238 s) :
    At e b (i+7) mem ∧ b.regs.get .r8 = (s.regs.get .r8 + (128)) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i238Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i245Step {s : Cpu} (h : s.ms = none) :
    X86.step i245 s = ((s.setFlags (Flags.add .q (s.regs.get .r9) (1) s.flags)).setReg .q .r9 (s.regs.get .r9 + (1))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i245,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i245Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i245 s) :
    At e b (i+4) mem ∧ b.regs.get .r9 = (s.regs.get .r9 + (1)) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i245Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i228Step {s : Cpu} (h : s.ms = none) :
    X86.step i228 s = (s.writeMem .q (s.regs.get .rdx) 1).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i228,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i254Step {s : Cpu} (h : s.ms = none) :
    X86.step i254 s = (s.writeMem .q (s.regs.get .rdx) 0).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i254,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i104Step {s : Cpu} (h : s.ms = none) :
    X86.step i104 s = (s.setFlags (Flags.sub .q (s.regs.get .r9) (s.regs.get .rcx) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i104,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i104Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i104 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .r9) (s.regs.get .rcx) s.flags)).flags := by
  rw [hb,i104Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem i172Step {s : Cpu} (h : s.ms = none) :
    X86.step i172 s = (s.setFlags (Flags.sub .b (s.mem.readSize .b (s.regs.get .r8 + addr 48)) (1) s.flags)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i172,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i172Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i172 s) :
    At e b (i+5) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .b (s.mem.readSize .b (s.regs.get .r8 + addr 48)) (1) s.flags)).flags := by
  rw [hb,i172Step h.live]
  exact ⟨h.same (len := 5) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem i215Step {s : Cpu} (h : s.ms = none) :
    X86.step i215 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .r8 + addr 104)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i215,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i215Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i215 s) :
    At e b (i+4) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .r8 + addr 104)) s.flags)).flags := by
  rw [hb,i215Step h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem i221Step {s : Cpu} (h : s.ms = none) :
    X86.step i221 s = (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.get .r8 + addr 112)) (addr (2^64-1)) s.flags)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i221,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i221Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i221 s) :
    At e b (i+5) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.get .r8 + addr 112)) (addr (2^64-1)) s.flags)).flags := by
  rw [hb,i221Step h.live]
  exact ⟨h.same (len := 5) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem i4Step {s : Cpu} (h : s.ms = none) :
    X86.step i4 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rsi + addr 68)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i4,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i4Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i4 s) :
    At e b (i+4) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rsi + addr 68)) s.flags)).flags := by
  rw [hb,i4Step h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem i18Step {s : Cpu} (h : s.ms = none) :
    X86.step i18 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rsi + addr 76)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i18,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i18Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i18 s) :
    At e b (i+4) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rsi + addr 76)) s.flags)).flags := by
  rw [hb,i18Step h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem i32Step {s : Cpu} (h : s.ms = none) :
    X86.step i32 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rsi + addr 84)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i32,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i32Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i32 s) :
    At e b (i+4) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rsi + addr 84)) s.flags)).flags := by
  rw [hb,i32Step h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem i46Step {s : Cpu} (h : s.ms = none) :
    X86.step i46 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rsi + addr 92)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i46,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i46Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i46 s) :
    At e b (i+4) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rsi + addr 92)) s.flags)).flags := by
  rw [hb,i46Step h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem i60Step {s : Cpu} (h : s.ms = none) :
    X86.step i60 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rsi + addr 100)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i60,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i60Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i60 s) :
    At e b (i+4) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rsi + addr 100)) s.flags)).flags := by
  rw [hb,i60Step h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem i74Step {s : Cpu} (h : s.ms = none) :
    X86.step i74 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rsi + addr 108)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i74,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i74Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i74 s) :
    At e b (i+4) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rsi + addr 108)) s.flags)).flags := by
  rw [hb,i74Step h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem i117Step {s : Cpu} (h : s.ms = none) :
    X86.step i117 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .r8)) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i117,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i117Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i117 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .r8)) s.flags)).flags := by
  rw [hb,i117Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem i126Step {s : Cpu} (h : s.ms = none) :
    X86.step i126 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .r8 + addr 8)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i126,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i126Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i126 s) :
    At e b (i+4) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .r8 + addr 8)) s.flags)).flags := by
  rw [hb,i126Step h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem i136Step {s : Cpu} (h : s.ms = none) :
    X86.step i136 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .r8 + addr 16)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i136,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i136Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i136 s) :
    At e b (i+4) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .r8 + addr 16)) s.flags)).flags := by
  rw [hb,i136Step h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem i146Step {s : Cpu} (h : s.ms = none) :
    X86.step i146 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .r8 + addr 24)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i146,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i146Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i146 s) :
    At e b (i+4) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .r8 + addr 24)) s.flags)).flags := by
  rw [hb,i146Step h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem i156Step {s : Cpu} (h : s.ms = none) :
    X86.step i156 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .r8 + addr 32)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i156,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i156Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i156 s) :
    At e b (i+4) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .r8 + addr 32)) s.flags)).flags := by
  rw [hb,i156Step h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem i166Step {s : Cpu} (h : s.ms = none) :
    X86.step i166 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .r8 + addr 40)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i166,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i166Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i166 s) :
    At e b (i+4) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .r8 + addr 40)) s.flags)).flags := by
  rw [hb,i166Step h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem i182Step {s : Cpu} (h : s.ms = none) :
    X86.step i182 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .r8 + addr 60)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i182,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i182Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i182 s) :
    At e b (i+4) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .r8 + addr 60)) s.flags)).flags := by
  rw [hb,i182Step h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem i192Step {s : Cpu} (h : s.ms = none) :
    X86.step i192 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .r8 + addr 68)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i192,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i192Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i192 s) :
    At e b (i+4) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .r8 + addr 68)) s.flags)).flags := by
  rw [hb,i192Step h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem i201Step {s : Cpu} (h : s.ms = none) :
    X86.step i201 s = (s.setFlags (Flags.sub .d (s.getReg .d .rax) (s.mem.readSize .d (s.regs.get .r8 + addr 76)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i201,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i201Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i201 s) :
    At e b (i+4) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .d (s.getReg .d .rax) (s.mem.readSize .d (s.regs.get .r8 + addr 76)) s.flags)).flags := by
  rw [hb,i201Step h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem jump8 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 8 mem) (ht : t = step i8 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 254 else 14) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 6 = e.base + addr 14 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (240) = e.base + addr 254 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (240)) = true := by
    rw [jump]
    exact (img.2 ⟨254,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 254 else e.base+addr 14} := by
    rw [ht,i8,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump22 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 22 mem) (ht : t = step i22 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 254 else 28) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 6 = e.base + addr 28 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (226) = e.base + addr 254 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (226)) = true := by
    rw [jump]
    exact (img.2 ⟨254,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 254 else e.base+addr 28} := by
    rw [ht,i22,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump36 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 36 mem) (ht : t = step i36 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 254 else 42) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 6 = e.base + addr 42 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (212) = e.base + addr 254 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (212)) = true := by
    rw [jump]
    exact (img.2 ⟨254,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 254 else e.base+addr 42} := by
    rw [ht,i36,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump50 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 50 mem) (ht : t = step i50 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 254 else 56) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 6 = e.base + addr 56 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (198) = e.base + addr 254 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (198)) = true := by
    rw [jump]
    exact (img.2 ⟨254,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 254 else e.base+addr 56} := by
    rw [ht,i50,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump64 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 64 mem) (ht : t = step i64 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 254 else 70) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 6 = e.base + addr 70 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (184) = e.base + addr 254 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (184)) = true := by
    rw [jump]
    exact (img.2 ⟨254,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 254 else e.base+addr 70} := by
    rw [ht,i64,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump78 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 78 mem) (ht : t = step i78 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 254 else 84) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 6 = e.base + addr 84 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (170) = e.base + addr 254 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (170)) = true := by
    rw [jump]
    exact (img.2 ⟨254,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 254 else e.base+addr 84} := by
    rw [ht,i78,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump107 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 107 mem) (ht : t = step i107 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ae s.flags = decide P) :
    At e t (if P then 254 else 113) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 6 = e.base + addr 113 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (141) = e.base + addr 254 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (141)) = true := by
    rw [jump]
    exact (img.2 ⟨254,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 254 else e.base+addr 113} := by
    rw [ht,i107,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump120 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 120 mem) (ht : t = step i120 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 238 else 122) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 122 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (116) = e.base + addr 238 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (116)) = true := by
    rw [jump]
    exact (img.2 ⟨238,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 238 else e.base+addr 122} := by
    rw [ht,i120,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump130 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 130 mem) (ht : t = step i130 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 238 else 132) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 132 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (106) = e.base + addr 238 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (106)) = true := by
    rw [jump]
    exact (img.2 ⟨238,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 238 else e.base+addr 132} := by
    rw [ht,i130,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump140 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 140 mem) (ht : t = step i140 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 238 else 142) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 142 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (96) = e.base + addr 238 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (96)) = true := by
    rw [jump]
    exact (img.2 ⟨238,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 238 else e.base+addr 142} := by
    rw [ht,i140,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump150 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 150 mem) (ht : t = step i150 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 238 else 152) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 152 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (86) = e.base + addr 238 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (86)) = true := by
    rw [jump]
    exact (img.2 ⟨238,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 238 else e.base+addr 152} := by
    rw [ht,i150,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump160 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 160 mem) (ht : t = step i160 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 238 else 162) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 162 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (76) = e.base + addr 238 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (76)) = true := by
    rw [jump]
    exact (img.2 ⟨238,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 238 else e.base+addr 162} := by
    rw [ht,i160,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump170 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 170 mem) (ht : t = step i170 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 238 else 172) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 172 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (66) = e.base + addr 238 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (66)) = true := by
    rw [jump]
    exact (img.2 ⟨238,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 238 else e.base+addr 172} := by
    rw [ht,i170,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump177 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 177 mem) (ht : t = step i177 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 254 else 179) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 179 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (75) = e.base + addr 254 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (75)) = true := by
    rw [jump]
    exact (img.2 ⟨254,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 254 else e.base+addr 179} := by
    rw [ht,i177,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump186 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 186 mem) (ht : t = step i186 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 254 else 188) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 188 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (66) = e.base + addr 254 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (66)) = true := by
    rw [jump]
    exact (img.2 ⟨254,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 254 else e.base+addr 188} := by
    rw [ht,i186,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump196 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 196 mem) (ht : t = step i196 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 254 else 198) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 198 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (56) = e.base + addr 254 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (56)) = true := by
    rw [jump]
    exact (img.2 ⟨254,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 254 else e.base+addr 198} := by
    rw [ht,i196,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump205 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 205 mem) (ht : t = step i205 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 254 else 207) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 207 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (47) = e.base + addr 254 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (47)) = true := by
    rw [jump]
    exact (img.2 ⟨254,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 254 else e.base+addr 207} := by
    rw [ht,i205,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump219 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 219 mem) (ht : t = step i219 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .b s.flags = decide P) :
    At e t (if P then 254 else 221) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 221 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (33) = e.base + addr 254 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (33)) = true := by
    rw [jump]
    exact (img.2 ⟨254,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 254 else e.base+addr 221} := by
    rw [ht,i219,step_jcc .b _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump226 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 226 mem) (ht : t = step i226 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 254 else 228) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 228 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (26) = e.base + addr 254 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (26)) = true := by
    rw [jump]
    exact (img.2 ⟨254,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 254 else e.base+addr 228} := by
    rw [ht,i226,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump249 {e : Env} {s t : Cpu} {a : Args} {mem : Mem}
    (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 249 mem)
    (ht : t = step i249 s) : At e t 104 mem ∧ t.regs = s.regs := by
  have loc : s.rip + addr 5 + (-150) = e.base + addr 104 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have canon : canonical (s.rip + addr 5 + (-150)) = true := by
    rw [loc];exact (img.2 ⟨104,by rw [bodySize];unfold lengthOf;decide⟩).1
  rw [ht,i249,step_jmp_rel (-150) h.live canon,loc]
  exact ⟨⟨h.live,rfl,h.memory,h.regs,h.direction,h.fp⟩,rfl⟩



theorem i101Step {s : Cpu} (h : s.ms = none) :
    X86.step i101 s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .r9 (0)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i101,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

theorem i101Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i101 s) :
    At e b (i+3) mem ∧ b.regs.get .r9 = (0) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i101Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | contradiction | rfl
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


theorem i211Step {s : Cpu} (p : Preset) (h : s.ms = none) :
    let b := step (i211 p) s
    b.ms = none ∧ b.rip = s.rip + 4 ∧ b.mem = s.mem ∧
    (∀ g, g ≠ .rax → b.regs.get g = s.regs.get g) ∧ b.flags.df = s.flags.df ∧
    floatingState b = floatingState s ∧ b.regs.get .rax = s.regs.get .rax >>> log2SlotsPerEpoch p := by
  intro b
  unfold b i211
  rw [step_shift_reg_nonzero .shr .q .rax _ (show Live s from h) (by cases p <;> decide)]
  refine ⟨h,rfl,rfl,?_,rfl,rfl,?_⟩
  · intro g hg;cases g <;> first | rfl | exact (hg rfl).elim
  · cases p <;> simp [log2SlotsPerEpoch,Value.writeView,trunc_q,getReg_q,
      Regs.get_set_same,show Flags.shiftCount .q 5#8 = 5 from rfl,show Flags.shiftCount .q 3#8 = 3 from rfl]


theorem i211Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i211 p) s) :
    At e b (i+4) mem ∧ b.regs.get .rax = s.regs.get .rax >>> log2SlotsPerEpoch p ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb]
  obtain ⟨live,pc,mem,keep,df,fp,set⟩ := i211Step p h.live
  exact ⟨h.same (len := 4) live pc mem (fun g hg _ _ _ _ _ _ _ _ => keep g hg) df fp,set,keep⟩




theorem i93Step {s : Cpu} (h : s.ms = none) :
    X86.step zeroStatus s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,zeroStatus,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

theorem i93Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = (0) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i93Step h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | contradiction | rfl
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem shortRead (mem : Mem) (m : Memory) (x : Nat) (hm : ∀ p, mem.read p = m p)
    (fit : Fits x 4) : mem.readSize .d (addr x) = addr (u32At m x) := by
  apply BitVec.eq_of_toNat_eq
  have h := small m x
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : u32At m x < 2^64)]
  exact readN_toNat_eq_readLE mem m x 4 hm fit (by omega)

theorem byteRead (mem : Mem) (m : Memory) (x : Nat) (hm : ∀ p, mem.read p = m p)
    (fit : Fits x 1) : mem.readSize .b (addr x) = addr (u8At m x) := by
  apply BitVec.eq_of_toNat_eq
  have h : u8At m x < 256 := (byteAt m x).toBitVec.isLt
  have v := readN_toNat_eq_readLE mem m x 1 hm fit (by omega)
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : u8At m x < 2^64)]
  simpa [Mem.readSize,Size.bytes,readLE,u8At] using v

theorem truncD (x : Val) : (Value.trunc .d x).toNat = x.toNat % 2^32 := by
  unfold Value.trunc
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 32

theorem flagD (x y : Nat) (f : Flags) (hx : x < 2^32) (hy : y < 2^32) :
    Cc.eval .ne (Flags.sub .d (Value.trunc .d (Value.trunc .d (addr x))) (addr y) f) = decide (x ≠ y) := by
  change (!(Value.isZero .d (Value.trunc .d ((Value.trunc .d (Value.trunc .d (addr x))) - addr y)))) = _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',Value.isZero,beq_eq_false_iff_ne,decide_eq_true_eq,ne_eq,
    ← BitVec.toNat_inj,truncD,BitVec.toNat_sub,BitVec.toNat_ofNat,show (0 : Val).toNat = 0 from rfl]
  omega

theorem truncB (x : Val) : (Value.trunc .b x).toNat = x.toNat % 2^8 := by
  unfold Value.trunc
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 8

theorem flagB (x : Nat) (f : Flags) (hx : x < 2^8)  :
    Cc.eval .ne (Flags.sub .b (addr x) (addr 1) f) = decide (x ≠ 1) := by
  change (!(Value.isZero .b (Value.trunc .b ((addr x) - addr 1)))) = _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',Value.isZero,beq_eq_false_iff_ne,decide_eq_true_eq,ne_eq,
    ← BitVec.toNat_inj,truncB,BitVec.toNat_sub,BitVec.toNat_ofNat,show (0 : Val).toNat = 0 from rfl]
  omega


structure Path where
  log : Log
  data : List DataAccess

abbrev Follows (e : Env) (m : Memory) (a : Args) (s : Cpu) (p : Path) :=
  Runs e m a s p.log p.data

structure Kept (s t : Cpu) : Prop where
  reg : ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g

theorem Kept.trans {s t u : Cpu} (h : Kept s t) (g : Kept t u) : Kept s u :=
  ⟨fun j a => (g.reg j a).trans (h.reg j a)⟩

def noPath (e : Env) (a : Args) : Path :=
  ⟨(e.base+addr 254,i254) :: (e.base+addr 261,zeroStatus) :: (e.base+addr 263,returnInstr) :: [], ⟨true,addr a.out,8⟩ :: returnData e⟩
def yesPath (e : Env) (a : Args) : Path :=
  ⟨(e.base+addr 228,i228) :: (e.base+addr 235,zeroStatus) :: (e.base+addr 237,returnInstr) :: [], ⟨true,addr a.out,8⟩ :: returnData e⟩
def nextPath (e : Env) (tail : Path) : Path := ⟨(e.base+addr 238,i238) :: (e.base+addr 245,i245) :: (e.base+addr 249,i249) :: tail.log,tail.data⟩
def part70 (e : Env) (m : Memory) (a : Args) (_i : Nat) (yes no : Path) : Path :=
  let tail := if u64At m (a.request+60) = u64At m (a.request+108) then yes else no
  ⟨(e.base+addr 70,i70) :: (e.base+addr 74,i74) :: (e.base+addr 78,i78) :: (tail).log, ⟨false,addr (a.request+60),8⟩ :: ⟨false,addr (a.request+108),8⟩ :: (tail).data⟩
def part56 (e : Env) (m : Memory) (a : Args) (_i : Nat) (yes no : Path) : Path :=
  let tail := if u64At m (a.request+52) = u64At m (a.request+100) then part70 e m a _i yes no else no
  ⟨(e.base+addr 56,i56) :: (e.base+addr 60,i60) :: (e.base+addr 64,i64) :: (tail).log, ⟨false,addr (a.request+52),8⟩ :: ⟨false,addr (a.request+100),8⟩ :: (tail).data⟩
def part42 (e : Env) (m : Memory) (a : Args) (_i : Nat) (yes no : Path) : Path :=
  let tail := if u64At m (a.request+44) = u64At m (a.request+92) then part56 e m a _i yes no else no
  ⟨(e.base+addr 42,i42) :: (e.base+addr 46,i46) :: (e.base+addr 50,i50) :: (tail).log, ⟨false,addr (a.request+44),8⟩ :: ⟨false,addr (a.request+92),8⟩ :: (tail).data⟩
def part28 (e : Env) (m : Memory) (a : Args) (_i : Nat) (yes no : Path) : Path :=
  let tail := if u64At m (a.request+36) = u64At m (a.request+84) then part42 e m a _i yes no else no
  ⟨(e.base+addr 28,i28) :: (e.base+addr 32,i32) :: (e.base+addr 36,i36) :: (tail).log, ⟨false,addr (a.request+36),8⟩ :: ⟨false,addr (a.request+84),8⟩ :: (tail).data⟩
def part14 (e : Env) (m : Memory) (a : Args) (_i : Nat) (yes no : Path) : Path :=
  let tail := if u64At m (a.request+28) = u64At m (a.request+76) then part28 e m a _i yes no else no
  ⟨(e.base+addr 14,i14) :: (e.base+addr 18,i18) :: (e.base+addr 22,i22) :: (tail).log, ⟨false,addr (a.request+28),8⟩ :: ⟨false,addr (a.request+76),8⟩ :: (tail).data⟩
def part0 (e : Env) (m : Memory) (a : Args) (_i : Nat) (yes no : Path) : Path :=
  let tail := if u64At m (a.request+20) = u64At m (a.request+68) then part14 e m a _i yes no else no
  ⟨(e.base+addr 0,i0) :: (e.base+addr 4,i4) :: (e.base+addr 8,i8) :: (tail).log, ⟨false,addr (a.request+20),8⟩ :: ⟨false,addr (a.request+68),8⟩ :: (tail).data⟩
def part162 (e : Env) (m : Memory) (a : Args) (i : Nat) (yes no : Path) : Path :=
  let tail := if u64At m (a.request+60) = u64At m (cursor a i+40) then yes else no
  ⟨(e.base+addr 162,i162) :: (e.base+addr 166,i166) :: (e.base+addr 170,i170) :: (tail).log, ⟨false,addr (a.request+60),8⟩ :: ⟨false,addr (cursor a i+40),8⟩ :: (tail).data⟩
def part152 (e : Env) (m : Memory) (a : Args) (i : Nat) (yes no : Path) : Path :=
  let tail := if u64At m (a.request+52) = u64At m (cursor a i+32) then part162 e m a i yes no else no
  ⟨(e.base+addr 152,i152) :: (e.base+addr 156,i156) :: (e.base+addr 160,i160) :: (tail).log, ⟨false,addr (a.request+52),8⟩ :: ⟨false,addr (cursor a i+32),8⟩ :: (tail).data⟩
def part142 (e : Env) (m : Memory) (a : Args) (i : Nat) (yes no : Path) : Path :=
  let tail := if u64At m (a.request+44) = u64At m (cursor a i+24) then part152 e m a i yes no else no
  ⟨(e.base+addr 142,i142) :: (e.base+addr 146,i146) :: (e.base+addr 150,i150) :: (tail).log, ⟨false,addr (a.request+44),8⟩ :: ⟨false,addr (cursor a i+24),8⟩ :: (tail).data⟩
def part132 (e : Env) (m : Memory) (a : Args) (i : Nat) (yes no : Path) : Path :=
  let tail := if u64At m (a.request+36) = u64At m (cursor a i+16) then part142 e m a i yes no else no
  ⟨(e.base+addr 132,i132) :: (e.base+addr 136,i136) :: (e.base+addr 140,i140) :: (tail).log, ⟨false,addr (a.request+36),8⟩ :: ⟨false,addr (cursor a i+16),8⟩ :: (tail).data⟩
def part122 (e : Env) (m : Memory) (a : Args) (i : Nat) (yes no : Path) : Path :=
  let tail := if u64At m (a.request+28) = u64At m (cursor a i+8) then part132 e m a i yes no else no
  ⟨(e.base+addr 122,i122) :: (e.base+addr 126,i126) :: (e.base+addr 130,i130) :: (tail).log, ⟨false,addr (a.request+28),8⟩ :: ⟨false,addr (cursor a i+8),8⟩ :: (tail).data⟩
def part113 (e : Env) (m : Memory) (a : Args) (i : Nat) (yes no : Path) : Path :=
  let tail := if u64At m (a.request+20) = u64At m (cursor a i+0) then part122 e m a i yes no else no
  ⟨(e.base+addr 113,i113) :: (e.base+addr 117,i117) :: (e.base+addr 120,i120) :: (tail).log, ⟨false,addr (a.request+20),8⟩ :: ⟨false,addr (cursor a i+0),8⟩ :: (tail).data⟩
def part198 (e : Env) (m : Memory) (a : Args) (i : Nat) (yes no : Path) : Path :=
  let tail := if u32At m (a.request+16) = u32At m (cursor a i+76) then yes else no
  ⟨(e.base+addr 198,i198) :: (e.base+addr 201,i201) :: (e.base+addr 205,i205) :: (tail).log, ⟨false,addr (a.request+16),4⟩ :: ⟨false,addr (cursor a i+76),4⟩ :: (tail).data⟩
def part188 (e : Env) (m : Memory) (a : Args) (i : Nat) (yes no : Path) : Path :=
  let tail := if u64At m (a.request+8) = u64At m (cursor a i+68) then part198 e m a i yes no else no
  ⟨(e.base+addr 188,i188) :: (e.base+addr 192,i192) :: (e.base+addr 196,i196) :: (tail).log, ⟨false,addr (a.request+8),8⟩ :: ⟨false,addr (cursor a i+68),8⟩ :: (tail).data⟩
def part179 (e : Env) (m : Memory) (a : Args) (i : Nat) (yes no : Path) : Path :=
  let tail := if u64At m (a.request+0) = u64At m (cursor a i+60) then part188 e m a i yes no else no
  ⟨(e.base+addr 179,i179) :: (e.base+addr 182,i182) :: (e.base+addr 186,i186) :: (tail).log, ⟨false,addr (a.request+0),8⟩ :: ⟨false,addr (cursor a i+60),8⟩ :: (tail).data⟩
def exitPath (e : Env) (m : Memory) (a : Args) (i : Nat) : Path :=
  let tail := if u64At m (cursor a i+112) = 2^64-1 then yesPath e a else noPath e a
  ⟨(e.base+addr 221,i221) :: (e.base+addr 226,i226) :: (tail).log, ⟨false,addr (cursor a i+112),8⟩ :: (tail).data⟩

def activePath (e : Env) (m : Memory) (a : Args) (i : Nat) : Path :=
  let tail := if current a < u64At m (cursor a i+104) then noPath e a else exitPath e m a i
  ⟨(e.base+addr 207,i207) :: (e.base+addr 211,(i211 (shape a))) :: (e.base+addr 215,i215) :: (e.base+addr 219,i219) :: (tail).log, ⟨false,addr (a.state+48),8⟩ :: ⟨false,addr (cursor a i+104),8⟩ :: (tail).data⟩

def checkPath (e : Env) (m : Memory) (a : Args) (i : Nat) : Path :=
  let tail := if u8At m (cursor a i+48) = 1 then part179 e m a i (activePath e m a i) (noPath e a) else noPath e a
  ⟨(e.base+addr 172,i172) :: (e.base+addr 177,i177) :: (tail).log, ⟨false,addr (cursor a i+48),1⟩ :: (tail).data⟩

def loopPath (e : Env) (m : Memory) (a : Args) (i : Nat) : Nat → Path
  | 0 => ⟨(e.base+addr 104,i104) :: (e.base+addr 107,i107) :: (noPath e a).log,  (noPath e a).data⟩
  | n+1 =>
    let tail := part113 e m a i (checkPath e m a i) (nextPath e (loopPath e m a (i+1) n))
    ⟨(e.base+addr 104,i104) :: (e.base+addr 107,i107) :: (tail).log,  (tail).data⟩

def startPath (e : Env) (m : Memory) (a : Args) : Path :=
  ⟨(e.base+addr 84,(i84 (shape a))) :: (e.base+addr 91,i91) :: (e.base+addr 94,(i94 (shape a))) :: (e.base+addr 101,i101) :: (loopPath e m a 0 a.count).log, ⟨false,addr (headAt a),8⟩ :: ⟨false,addr (headAt a+8),8⟩ :: (loopPath e m a 0 a.count).data⟩

def pathOf (e : Env) (m : Memory) (a : Args) := part0 e m a 0 (startPath e m a) (noPath e a)
def trace (e : Env) (m : Memory) (a : Args) := (pathOf e m a).log
def accesses (e : Env) (m : Memory) (a : Args) := (pathOf e m a).data

theorem reject {e : Env} {a : Args} {m : Memory} (he : Entry m a)
    (ha : admitted e m a) (s254 : Cpu) (H254 : At e s254 254 e.cpu.mem)
    (out : s254.regs.get .rdx = addr a.out) (ok : Answer m a false) :
    Follows e m a s254 (noPath e a) := by
  obtain ⟨s261,eq254⟩ : ∃ t, t = step i254 s254 := ⟨_,rfl⟩
  have obs254 : accessOf i254 s254 = [⟨true,addr a.out,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i254,Ea.addr,Ea.offset,out]
  have H261 : At e s261 261 s261.mem := by
    rw [eq254,i254Step H254.live]
    exact ⟨H254.live,by rw [Cpu.setRip_rip,H254.pc,BitVec.add_assoc];rfl,rfl,H254.regs,H254.direction,H254.fp⟩
  have mem : s261.mem = s254.mem.writeSize .q (addr a.out) (addr 0) := by
    rw [eq254,i254Step H254.live,out];rfl
  obtain ⟨img,w⟩ := write ha (loaded ha H254) a.out 0 he.outFit (by decide) (fun _ h => h)
  rw [← mem] at img w
  have init : s254.mem.read = m := by rw [H254.memory];exact funext ha.2.memory
  rw [init] at w
  obtain ⟨s263,eq261⟩ : ∃ t, t = step zeroStatus s261 := ⟨_,rfl⟩
  obtain ⟨H263,z,_⟩ := i93Write H261 eq261
  have rest := done he ha 263 (by cases shape a <;> decide) (by unfold lengthOf;decide) s263 H263 img
    (by rw [z];exact finish ok w)
  have tail := prepend ha H261 img (op := zeroStatus) (by cases shape a <;> decide) (by cases shape a <;> decide) eq261 rfl rfl rfl (items := []) rfl rest
  exact prepend ha H254 (loaded ha H254) (op := i254) (by cases shape a <;> decide) (by cases shape a <;> decide) eq254 rfl rfl rfl obs254 tail

theorem accept {e : Env} {a : Args} {m : Memory} (he : Entry m a)
    (ha : admitted e m a) (s228 : Cpu) (H228 : At e s228 228 e.cpu.mem)
    (out : s228.regs.get .rdx = addr a.out) (ok : Answer m a true) :
    Follows e m a s228 (yesPath e a) := by
  obtain ⟨s235,eq228⟩ : ∃ t, t = step i228 s228 := ⟨_,rfl⟩
  have obs228 : accessOf i228 s228 = [⟨true,addr a.out,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i228,Ea.addr,Ea.offset,out]
  have H235 : At e s235 235 s235.mem := by
    rw [eq228,i228Step H228.live]
    exact ⟨H228.live,by rw [Cpu.setRip_rip,H228.pc,BitVec.add_assoc];rfl,rfl,H228.regs,H228.direction,H228.fp⟩
  have mem : s235.mem = s228.mem.writeSize .q (addr a.out) (addr 1) := by
    rw [eq228,i228Step H228.live,out];rfl
  obtain ⟨img,w⟩ := write ha (loaded ha H228) a.out 1 he.outFit (by decide) (fun _ h => h)
  rw [← mem] at img w
  have init : s228.mem.read = m := by rw [H228.memory];exact funext ha.2.memory
  rw [init] at w
  obtain ⟨s237,eq235⟩ : ∃ t, t = step zeroStatus s235 := ⟨_,rfl⟩
  obtain ⟨H237,z,_⟩ := i93Write H235 eq235
  have rest := done he ha 237 (by cases shape a <;> decide) (by unfold lengthOf;decide) s237 H237 img
    (by rw [z];exact finish ok w)
  have tail := prepend ha H235 img (op := zeroStatus) (by cases shape a <;> decide) (by cases shape a <;> decide) eq235 rfl rfl rfl (items := []) rfl rest
  exact prepend ha H228 (loaded ha H228) (op := i228) (by cases shape a <;> decide) (by cases shape a <;> decide) eq228 rfl rfl rfl obs228 tail

theorem cmp70 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
     (s70 : Cpu) (H70 : At e s70 70 e.cpu.mem)
    (src : s70.regs.get .rsi = addr a.request)
    (yes no : Path)
    (ok : ∀ t, At e t 84 e.cpu.mem → Kept s70 t → same m (a.request+60) (a.request+108) 8 → Follows e m a t yes)
    (bad : ∀ t, At e t 254 e.cpu.mem → Kept s70 t → ¬same m (a.request+60) (a.request+108) 8 → Follows e m a t no) :
    Follows e m a s70 (part70 e m a 0 yes no) := by
  have hb := he.bounds

  have img : bytesLoaded (imageBytes (shape a)) e.base e.cpu.mem := by rw [← ha.1.loaded];exact ha.2.loaded
  obtain ⟨s74,eq70⟩ : ∃ t, t = step i70 s70 := ⟨_,rfl⟩
  obtain ⟨H74,set70,keep70⟩ := i70Write H70 eq70
  have loc70 : s70.regs.get .rsi + addr 60 = addr (a.request+60) := by
    rw [src,← BitVec.ofNat_add] <;> rfl
  have obs70 : accessOf i70 s70 = [⟨false,addr (a.request+60),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i70,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc70
  obtain ⟨s78,eq74⟩ : ∃ t, t = step i74 s74 := ⟨_,rfl⟩
  obtain ⟨H78,regs74,flags74⟩ := i74Write H74 eq74
  have loc74 : s74.regs.get .rsi + addr 108 = addr (a.request+108) := by
    rw [keep70 .rsi (by decide),src,← BitVec.ofNat_add] <;> rfl
  have obs74 : accessOf i74 s74 = [⟨false,addr (a.request+108),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i74,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc74
  obtain ⟨s84,eq78⟩ : ∃ t, t = step i78 s78 := ⟨_,rfl⟩
  have test : Cc.eval .ne s78.flags = decide (¬(u64At m (a.request+60) = u64At m (a.request+108))) := by
    rw [flags74,set70,loc70,H70.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),loc74,H74.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega)]
    change Cc.eval .ne (Flags.sub .q (addr (u64At m (a.request+60))) (addr (u64At m (a.request+108))) _) = _
    rw [neFlag]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,natEq _ _ (GetCurrentEpoch.u64At_lt _ _) (GetCurrentEpoch.u64At_lt _ _)]
  obtain ⟨H84,regs78⟩ := jump78 ha img H78 eq78 _ test
  simp only [ite_not] at H84
  have keep : Kept s70 s84 :=
    ⟨fun g hg => by rw [regs78,regs74,keep70 g hg]⟩
  have rest : Follows e m a s84 (if u64At m (a.request+60) = u64At m (a.request+108) then yes else no) := by
    by_cases good : u64At m (a.request+60) = u64At m (a.request+108)
    · rw [ite_eq_left good] at H84 ⊢
      exact ok s84 H84 keep good
    · rw [ite_eq_right good] at H84 ⊢
      exact bad s84 H84 keep good
  have run78 := prepend ha H78 (loaded ha H78) (op := i78) (by cases shape a <;> decide) (by cases shape a <;> decide) eq78 rfl rfl rfl (items := []) rfl rest
  have run74 := prepend ha H74 (loaded ha H74) (op := i74) (by cases shape a <;> decide) (by cases shape a <;> decide) eq74 rfl rfl rfl obs74 run78
  have run70 := prepend ha H70 (loaded ha H70) (op := i70) (by cases shape a <;> decide) (by cases shape a <;> decide) eq70 rfl rfl rfl obs70 run74
  exact run70
theorem cmp56 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
     (s56 : Cpu) (H56 : At e s56 56 e.cpu.mem)
    (src : s56.regs.get .rsi = addr a.request)
    (yes no : Path)
    (ok : ∀ t, At e t 84 e.cpu.mem → Kept s56 t → same m (a.request+52) (a.request+100) 16 → Follows e m a t yes)
    (bad : ∀ t, At e t 254 e.cpu.mem → Kept s56 t → ¬same m (a.request+52) (a.request+100) 16 → Follows e m a t no) :
    Follows e m a s56 (part56 e m a 0 yes no) := by
  have hb := he.bounds

  have img : bytesLoaded (imageBytes (shape a)) e.base e.cpu.mem := by rw [← ha.1.loaded];exact ha.2.loaded
  obtain ⟨s60,eq56⟩ : ∃ t, t = step i56 s56 := ⟨_,rfl⟩
  obtain ⟨H60,set56,keep56⟩ := i56Write H56 eq56
  have loc56 : s56.regs.get .rsi + addr 52 = addr (a.request+52) := by
    rw [src,← BitVec.ofNat_add] <;> rfl
  have obs56 : accessOf i56 s56 = [⟨false,addr (a.request+52),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i56,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc56
  obtain ⟨s64,eq60⟩ : ∃ t, t = step i60 s60 := ⟨_,rfl⟩
  obtain ⟨H64,regs60,flags60⟩ := i60Write H60 eq60
  have loc60 : s60.regs.get .rsi + addr 100 = addr (a.request+100) := by
    rw [keep56 .rsi (by decide),src,← BitVec.ofNat_add] <;> rfl
  have obs60 : accessOf i60 s60 = [⟨false,addr (a.request+100),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i60,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc60
  obtain ⟨s70,eq64⟩ : ∃ t, t = step i64 s64 := ⟨_,rfl⟩
  have test : Cc.eval .ne s64.flags = decide (¬(u64At m (a.request+52) = u64At m (a.request+100))) := by
    rw [flags60,set56,loc56,H56.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),loc60,H60.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega)]
    change Cc.eval .ne (Flags.sub .q (addr (u64At m (a.request+52))) (addr (u64At m (a.request+100))) _) = _
    rw [neFlag]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,natEq _ _ (GetCurrentEpoch.u64At_lt _ _) (GetCurrentEpoch.u64At_lt _ _)]
  obtain ⟨H70,regs64⟩ := jump64 ha img H64 eq64 _ test
  simp only [ite_not] at H70
  have keep : Kept s56 s70 :=
    ⟨fun g hg => by rw [regs64,regs60,keep56 g hg]⟩
  have join : same m (a.request+52) (a.request+100) 16 ↔ u64At m (a.request+52) = u64At m (a.request+100) ∧
      same m (a.request+60) (a.request+108) 8 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,u64At] using splitBytes m (a.request+52) (a.request+100) 8 8
  have rest : Follows e m a s70 (if u64At m (a.request+52) = u64At m (a.request+100) then part70 e m a 0 yes no else no) := by
    by_cases good : u64At m (a.request+52) = u64At m (a.request+100)
    · rw [ite_eq_left good] at H70 ⊢
      exact cmp70 he ha  s70 H70
        ((keep.reg .rsi (by decide)).trans src)  yes no
        (fun t ht g h => ok t ht (keep.trans g) (join.mpr ⟨good,h⟩))
        (fun t ht g h => bad t ht (keep.trans g) (fun f => h (join.mp f).2))
    · rw [ite_eq_right good] at H70 ⊢
      exact bad s70 H70 keep (fun f => good (join.mp f).1)
  have run64 := prepend ha H64 (loaded ha H64) (op := i64) (by cases shape a <;> decide) (by cases shape a <;> decide) eq64 rfl rfl rfl (items := []) rfl rest
  have run60 := prepend ha H60 (loaded ha H60) (op := i60) (by cases shape a <;> decide) (by cases shape a <;> decide) eq60 rfl rfl rfl obs60 run64
  have run56 := prepend ha H56 (loaded ha H56) (op := i56) (by cases shape a <;> decide) (by cases shape a <;> decide) eq56 rfl rfl rfl obs56 run60
  exact run56
theorem cmp42 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
     (s42 : Cpu) (H42 : At e s42 42 e.cpu.mem)
    (src : s42.regs.get .rsi = addr a.request)
    (yes no : Path)
    (ok : ∀ t, At e t 84 e.cpu.mem → Kept s42 t → same m (a.request+44) (a.request+92) 24 → Follows e m a t yes)
    (bad : ∀ t, At e t 254 e.cpu.mem → Kept s42 t → ¬same m (a.request+44) (a.request+92) 24 → Follows e m a t no) :
    Follows e m a s42 (part42 e m a 0 yes no) := by
  have hb := he.bounds

  have img : bytesLoaded (imageBytes (shape a)) e.base e.cpu.mem := by rw [← ha.1.loaded];exact ha.2.loaded
  obtain ⟨s46,eq42⟩ : ∃ t, t = step i42 s42 := ⟨_,rfl⟩
  obtain ⟨H46,set42,keep42⟩ := i42Write H42 eq42
  have loc42 : s42.regs.get .rsi + addr 44 = addr (a.request+44) := by
    rw [src,← BitVec.ofNat_add] <;> rfl
  have obs42 : accessOf i42 s42 = [⟨false,addr (a.request+44),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i42,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc42
  obtain ⟨s50,eq46⟩ : ∃ t, t = step i46 s46 := ⟨_,rfl⟩
  obtain ⟨H50,regs46,flags46⟩ := i46Write H46 eq46
  have loc46 : s46.regs.get .rsi + addr 92 = addr (a.request+92) := by
    rw [keep42 .rsi (by decide),src,← BitVec.ofNat_add] <;> rfl
  have obs46 : accessOf i46 s46 = [⟨false,addr (a.request+92),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i46,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc46
  obtain ⟨s56,eq50⟩ : ∃ t, t = step i50 s50 := ⟨_,rfl⟩
  have test : Cc.eval .ne s50.flags = decide (¬(u64At m (a.request+44) = u64At m (a.request+92))) := by
    rw [flags46,set42,loc42,H42.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),loc46,H46.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega)]
    change Cc.eval .ne (Flags.sub .q (addr (u64At m (a.request+44))) (addr (u64At m (a.request+92))) _) = _
    rw [neFlag]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,natEq _ _ (GetCurrentEpoch.u64At_lt _ _) (GetCurrentEpoch.u64At_lt _ _)]
  obtain ⟨H56,regs50⟩ := jump50 ha img H50 eq50 _ test
  simp only [ite_not] at H56
  have keep : Kept s42 s56 :=
    ⟨fun g hg => by rw [regs50,regs46,keep42 g hg]⟩
  have join : same m (a.request+44) (a.request+92) 24 ↔ u64At m (a.request+44) = u64At m (a.request+92) ∧
      same m (a.request+52) (a.request+100) 16 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,u64At] using splitBytes m (a.request+44) (a.request+92) 8 16
  have rest : Follows e m a s56 (if u64At m (a.request+44) = u64At m (a.request+92) then part56 e m a 0 yes no else no) := by
    by_cases good : u64At m (a.request+44) = u64At m (a.request+92)
    · rw [ite_eq_left good] at H56 ⊢
      exact cmp56 he ha  s56 H56
        ((keep.reg .rsi (by decide)).trans src)  yes no
        (fun t ht g h => ok t ht (keep.trans g) (join.mpr ⟨good,h⟩))
        (fun t ht g h => bad t ht (keep.trans g) (fun f => h (join.mp f).2))
    · rw [ite_eq_right good] at H56 ⊢
      exact bad s56 H56 keep (fun f => good (join.mp f).1)
  have run50 := prepend ha H50 (loaded ha H50) (op := i50) (by cases shape a <;> decide) (by cases shape a <;> decide) eq50 rfl rfl rfl (items := []) rfl rest
  have run46 := prepend ha H46 (loaded ha H46) (op := i46) (by cases shape a <;> decide) (by cases shape a <;> decide) eq46 rfl rfl rfl obs46 run50
  have run42 := prepend ha H42 (loaded ha H42) (op := i42) (by cases shape a <;> decide) (by cases shape a <;> decide) eq42 rfl rfl rfl obs42 run46
  exact run42
theorem cmp28 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
     (s28 : Cpu) (H28 : At e s28 28 e.cpu.mem)
    (src : s28.regs.get .rsi = addr a.request)
    (yes no : Path)
    (ok : ∀ t, At e t 84 e.cpu.mem → Kept s28 t → same m (a.request+36) (a.request+84) 32 → Follows e m a t yes)
    (bad : ∀ t, At e t 254 e.cpu.mem → Kept s28 t → ¬same m (a.request+36) (a.request+84) 32 → Follows e m a t no) :
    Follows e m a s28 (part28 e m a 0 yes no) := by
  have hb := he.bounds

  have img : bytesLoaded (imageBytes (shape a)) e.base e.cpu.mem := by rw [← ha.1.loaded];exact ha.2.loaded
  obtain ⟨s32,eq28⟩ : ∃ t, t = step i28 s28 := ⟨_,rfl⟩
  obtain ⟨H32,set28,keep28⟩ := i28Write H28 eq28
  have loc28 : s28.regs.get .rsi + addr 36 = addr (a.request+36) := by
    rw [src,← BitVec.ofNat_add] <;> rfl
  have obs28 : accessOf i28 s28 = [⟨false,addr (a.request+36),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i28,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc28
  obtain ⟨s36,eq32⟩ : ∃ t, t = step i32 s32 := ⟨_,rfl⟩
  obtain ⟨H36,regs32,flags32⟩ := i32Write H32 eq32
  have loc32 : s32.regs.get .rsi + addr 84 = addr (a.request+84) := by
    rw [keep28 .rsi (by decide),src,← BitVec.ofNat_add] <;> rfl
  have obs32 : accessOf i32 s32 = [⟨false,addr (a.request+84),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i32,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc32
  obtain ⟨s42,eq36⟩ : ∃ t, t = step i36 s36 := ⟨_,rfl⟩
  have test : Cc.eval .ne s36.flags = decide (¬(u64At m (a.request+36) = u64At m (a.request+84))) := by
    rw [flags32,set28,loc28,H28.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),loc32,H32.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega)]
    change Cc.eval .ne (Flags.sub .q (addr (u64At m (a.request+36))) (addr (u64At m (a.request+84))) _) = _
    rw [neFlag]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,natEq _ _ (GetCurrentEpoch.u64At_lt _ _) (GetCurrentEpoch.u64At_lt _ _)]
  obtain ⟨H42,regs36⟩ := jump36 ha img H36 eq36 _ test
  simp only [ite_not] at H42
  have keep : Kept s28 s42 :=
    ⟨fun g hg => by rw [regs36,regs32,keep28 g hg]⟩
  have join : same m (a.request+36) (a.request+84) 32 ↔ u64At m (a.request+36) = u64At m (a.request+84) ∧
      same m (a.request+44) (a.request+92) 24 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,u64At] using splitBytes m (a.request+36) (a.request+84) 8 24
  have rest : Follows e m a s42 (if u64At m (a.request+36) = u64At m (a.request+84) then part42 e m a 0 yes no else no) := by
    by_cases good : u64At m (a.request+36) = u64At m (a.request+84)
    · rw [ite_eq_left good] at H42 ⊢
      exact cmp42 he ha  s42 H42
        ((keep.reg .rsi (by decide)).trans src)  yes no
        (fun t ht g h => ok t ht (keep.trans g) (join.mpr ⟨good,h⟩))
        (fun t ht g h => bad t ht (keep.trans g) (fun f => h (join.mp f).2))
    · rw [ite_eq_right good] at H42 ⊢
      exact bad s42 H42 keep (fun f => good (join.mp f).1)
  have run36 := prepend ha H36 (loaded ha H36) (op := i36) (by cases shape a <;> decide) (by cases shape a <;> decide) eq36 rfl rfl rfl (items := []) rfl rest
  have run32 := prepend ha H32 (loaded ha H32) (op := i32) (by cases shape a <;> decide) (by cases shape a <;> decide) eq32 rfl rfl rfl obs32 run36
  have run28 := prepend ha H28 (loaded ha H28) (op := i28) (by cases shape a <;> decide) (by cases shape a <;> decide) eq28 rfl rfl rfl obs28 run32
  exact run28
theorem cmp14 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
     (s14 : Cpu) (H14 : At e s14 14 e.cpu.mem)
    (src : s14.regs.get .rsi = addr a.request)
    (yes no : Path)
    (ok : ∀ t, At e t 84 e.cpu.mem → Kept s14 t → same m (a.request+28) (a.request+76) 40 → Follows e m a t yes)
    (bad : ∀ t, At e t 254 e.cpu.mem → Kept s14 t → ¬same m (a.request+28) (a.request+76) 40 → Follows e m a t no) :
    Follows e m a s14 (part14 e m a 0 yes no) := by
  have hb := he.bounds

  have img : bytesLoaded (imageBytes (shape a)) e.base e.cpu.mem := by rw [← ha.1.loaded];exact ha.2.loaded
  obtain ⟨s18,eq14⟩ : ∃ t, t = step i14 s14 := ⟨_,rfl⟩
  obtain ⟨H18,set14,keep14⟩ := i14Write H14 eq14
  have loc14 : s14.regs.get .rsi + addr 28 = addr (a.request+28) := by
    rw [src,← BitVec.ofNat_add] <;> rfl
  have obs14 : accessOf i14 s14 = [⟨false,addr (a.request+28),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i14,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc14
  obtain ⟨s22,eq18⟩ : ∃ t, t = step i18 s18 := ⟨_,rfl⟩
  obtain ⟨H22,regs18,flags18⟩ := i18Write H18 eq18
  have loc18 : s18.regs.get .rsi + addr 76 = addr (a.request+76) := by
    rw [keep14 .rsi (by decide),src,← BitVec.ofNat_add] <;> rfl
  have obs18 : accessOf i18 s18 = [⟨false,addr (a.request+76),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i18,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc18
  obtain ⟨s28,eq22⟩ : ∃ t, t = step i22 s22 := ⟨_,rfl⟩
  have test : Cc.eval .ne s22.flags = decide (¬(u64At m (a.request+28) = u64At m (a.request+76))) := by
    rw [flags18,set14,loc14,H14.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),loc18,H18.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega)]
    change Cc.eval .ne (Flags.sub .q (addr (u64At m (a.request+28))) (addr (u64At m (a.request+76))) _) = _
    rw [neFlag]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,natEq _ _ (GetCurrentEpoch.u64At_lt _ _) (GetCurrentEpoch.u64At_lt _ _)]
  obtain ⟨H28,regs22⟩ := jump22 ha img H22 eq22 _ test
  simp only [ite_not] at H28
  have keep : Kept s14 s28 :=
    ⟨fun g hg => by rw [regs22,regs18,keep14 g hg]⟩
  have join : same m (a.request+28) (a.request+76) 40 ↔ u64At m (a.request+28) = u64At m (a.request+76) ∧
      same m (a.request+36) (a.request+84) 32 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,u64At] using splitBytes m (a.request+28) (a.request+76) 8 32
  have rest : Follows e m a s28 (if u64At m (a.request+28) = u64At m (a.request+76) then part28 e m a 0 yes no else no) := by
    by_cases good : u64At m (a.request+28) = u64At m (a.request+76)
    · rw [ite_eq_left good] at H28 ⊢
      exact cmp28 he ha  s28 H28
        ((keep.reg .rsi (by decide)).trans src)  yes no
        (fun t ht g h => ok t ht (keep.trans g) (join.mpr ⟨good,h⟩))
        (fun t ht g h => bad t ht (keep.trans g) (fun f => h (join.mp f).2))
    · rw [ite_eq_right good] at H28 ⊢
      exact bad s28 H28 keep (fun f => good (join.mp f).1)
  have run22 := prepend ha H22 (loaded ha H22) (op := i22) (by cases shape a <;> decide) (by cases shape a <;> decide) eq22 rfl rfl rfl (items := []) rfl rest
  have run18 := prepend ha H18 (loaded ha H18) (op := i18) (by cases shape a <;> decide) (by cases shape a <;> decide) eq18 rfl rfl rfl obs18 run22
  have run14 := prepend ha H14 (loaded ha H14) (op := i14) (by cases shape a <;> decide) (by cases shape a <;> decide) eq14 rfl rfl rfl obs14 run18
  exact run14
theorem cmp0 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
     (s0 : Cpu) (H0 : At e s0 0 e.cpu.mem)
    (src : s0.regs.get .rsi = addr a.request)
    (yes no : Path)
    (ok : ∀ t, At e t 84 e.cpu.mem → Kept s0 t → same m (a.request+20) (a.request+68) 48 → Follows e m a t yes)
    (bad : ∀ t, At e t 254 e.cpu.mem → Kept s0 t → ¬same m (a.request+20) (a.request+68) 48 → Follows e m a t no) :
    Follows e m a s0 (part0 e m a 0 yes no) := by
  have hb := he.bounds

  have img : bytesLoaded (imageBytes (shape a)) e.base e.cpu.mem := by rw [← ha.1.loaded];exact ha.2.loaded
  obtain ⟨s4,eq0⟩ : ∃ t, t = step i0 s0 := ⟨_,rfl⟩
  obtain ⟨H4,set0,keep0⟩ := i0Write H0 eq0
  have loc0 : s0.regs.get .rsi + addr 20 = addr (a.request+20) := by
    rw [src,← BitVec.ofNat_add] <;> rfl
  have obs0 : accessOf i0 s0 = [⟨false,addr (a.request+20),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc0
  obtain ⟨s8,eq4⟩ : ∃ t, t = step i4 s4 := ⟨_,rfl⟩
  obtain ⟨H8,regs4,flags4⟩ := i4Write H4 eq4
  have loc4 : s4.regs.get .rsi + addr 68 = addr (a.request+68) := by
    rw [keep0 .rsi (by decide),src,← BitVec.ofNat_add] <;> rfl
  have obs4 : accessOf i4 s4 = [⟨false,addr (a.request+68),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i4,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc4
  obtain ⟨s14,eq8⟩ : ∃ t, t = step i8 s8 := ⟨_,rfl⟩
  have test : Cc.eval .ne s8.flags = decide (¬(u64At m (a.request+20) = u64At m (a.request+68))) := by
    rw [flags4,set0,loc0,H0.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),loc4,H4.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega)]
    change Cc.eval .ne (Flags.sub .q (addr (u64At m (a.request+20))) (addr (u64At m (a.request+68))) _) = _
    rw [neFlag]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,natEq _ _ (GetCurrentEpoch.u64At_lt _ _) (GetCurrentEpoch.u64At_lt _ _)]
  obtain ⟨H14,regs8⟩ := jump8 ha img H8 eq8 _ test
  simp only [ite_not] at H14
  have keep : Kept s0 s14 :=
    ⟨fun g hg => by rw [regs8,regs4,keep0 g hg]⟩
  have join : same m (a.request+20) (a.request+68) 48 ↔ u64At m (a.request+20) = u64At m (a.request+68) ∧
      same m (a.request+28) (a.request+76) 40 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,u64At] using splitBytes m (a.request+20) (a.request+68) 8 40
  have rest : Follows e m a s14 (if u64At m (a.request+20) = u64At m (a.request+68) then part14 e m a 0 yes no else no) := by
    by_cases good : u64At m (a.request+20) = u64At m (a.request+68)
    · rw [ite_eq_left good] at H14 ⊢
      exact cmp14 he ha  s14 H14
        ((keep.reg .rsi (by decide)).trans src)  yes no
        (fun t ht g h => ok t ht (keep.trans g) (join.mpr ⟨good,h⟩))
        (fun t ht g h => bad t ht (keep.trans g) (fun f => h (join.mp f).2))
    · rw [ite_eq_right good] at H14 ⊢
      exact bad s14 H14 keep (fun f => good (join.mp f).1)
  have run8 := prepend ha H8 (loaded ha H8) (op := i8) (by cases shape a <;> decide) (by cases shape a <;> decide) eq8 rfl rfl rfl (items := []) rfl rest
  have run4 := prepend ha H4 (loaded ha H4) (op := i4) (by cases shape a <;> decide) (by cases shape a <;> decide) eq4 rfl rfl rfl obs4 run8
  have run0 := prepend ha H0 (loaded ha H0) (op := i0) (by cases shape a <;> decide) (by cases shape a <;> decide) eq0 rfl rfl rfl obs0 run4
  exact run0
theorem cmp162 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {i : Nat} (hi : i < a.count) (s162 : Cpu) (H162 : At e s162 162 e.cpu.mem)
    (src : s162.regs.get .rsi = addr a.request) (cur : s162.regs.get .r8 = addr (cursor a i))
    (yes no : Path)
    (ok : ∀ t, At e t 172 e.cpu.mem → Kept s162 t → same m (a.request+60) (cursor a i+40) 8 → Follows e m a t yes)
    (bad : ∀ t, At e t 238 e.cpu.mem → Kept s162 t → ¬same m (a.request+60) (cursor a i+40) 8 → Follows e m a t no) :
    Follows e m a s162 (part162 e m a i yes no) := by
  have hb := he.bounds
  have hc := he.range hi
  have img : bytesLoaded (imageBytes (shape a)) e.base e.cpu.mem := by rw [← ha.1.loaded];exact ha.2.loaded
  obtain ⟨s166,eq162⟩ : ∃ t, t = step i162 s162 := ⟨_,rfl⟩
  obtain ⟨H166,set162,keep162⟩ := i162Write H162 eq162
  have loc162 : s162.regs.get .rsi + addr 60 = addr (a.request+60) := by
    rw [src,← BitVec.ofNat_add] <;> rfl
  have obs162 : accessOf i162 s162 = [⟨false,addr (a.request+60),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i162,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc162
  obtain ⟨s170,eq166⟩ : ∃ t, t = step i166 s166 := ⟨_,rfl⟩
  obtain ⟨H170,regs166,flags166⟩ := i166Write H166 eq166
  have loc166 : s166.regs.get .r8 + addr 40 = addr (cursor a i+40) := by
    rw [keep162 .r8 (by decide),cur,← BitVec.ofNat_add] <;> rfl
  have obs166 : accessOf i166 s166 = [⟨false,addr (cursor a i+40),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i166,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc166
  obtain ⟨s172,eq170⟩ : ∃ t, t = step i170 s170 := ⟨_,rfl⟩
  have test : Cc.eval .ne s170.flags = decide (¬(u64At m (a.request+60) = u64At m (cursor a i+40))) := by
    rw [flags166,set162,loc162,H162.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),loc166,H166.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega)]
    change Cc.eval .ne (Flags.sub .q (addr (u64At m (a.request+60))) (addr (u64At m (cursor a i+40))) _) = _
    rw [neFlag]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,natEq _ _ (GetCurrentEpoch.u64At_lt _ _) (GetCurrentEpoch.u64At_lt _ _)]
  obtain ⟨H172,regs170⟩ := jump170 ha img H170 eq170 _ test
  simp only [ite_not] at H172
  have keep : Kept s162 s172 :=
    ⟨fun g hg => by rw [regs170,regs166,keep162 g hg]⟩
  have rest : Follows e m a s172 (if u64At m (a.request+60) = u64At m (cursor a i+40) then yes else no) := by
    by_cases good : u64At m (a.request+60) = u64At m (cursor a i+40)
    · rw [ite_eq_left good] at H172 ⊢
      exact ok s172 H172 keep good
    · rw [ite_eq_right good] at H172 ⊢
      exact bad s172 H172 keep good
  have run170 := prepend ha H170 (loaded ha H170) (op := i170) (by cases shape a <;> decide) (by cases shape a <;> decide) eq170 rfl rfl rfl (items := []) rfl rest
  have run166 := prepend ha H166 (loaded ha H166) (op := i166) (by cases shape a <;> decide) (by cases shape a <;> decide) eq166 rfl rfl rfl obs166 run170
  have run162 := prepend ha H162 (loaded ha H162) (op := i162) (by cases shape a <;> decide) (by cases shape a <;> decide) eq162 rfl rfl rfl obs162 run166
  exact run162
theorem cmp152 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {i : Nat} (hi : i < a.count) (s152 : Cpu) (H152 : At e s152 152 e.cpu.mem)
    (src : s152.regs.get .rsi = addr a.request) (cur : s152.regs.get .r8 = addr (cursor a i))
    (yes no : Path)
    (ok : ∀ t, At e t 172 e.cpu.mem → Kept s152 t → same m (a.request+52) (cursor a i+32) 16 → Follows e m a t yes)
    (bad : ∀ t, At e t 238 e.cpu.mem → Kept s152 t → ¬same m (a.request+52) (cursor a i+32) 16 → Follows e m a t no) :
    Follows e m a s152 (part152 e m a i yes no) := by
  have hb := he.bounds
  have hc := he.range hi
  have img : bytesLoaded (imageBytes (shape a)) e.base e.cpu.mem := by rw [← ha.1.loaded];exact ha.2.loaded
  obtain ⟨s156,eq152⟩ : ∃ t, t = step i152 s152 := ⟨_,rfl⟩
  obtain ⟨H156,set152,keep152⟩ := i152Write H152 eq152
  have loc152 : s152.regs.get .rsi + addr 52 = addr (a.request+52) := by
    rw [src,← BitVec.ofNat_add] <;> rfl
  have obs152 : accessOf i152 s152 = [⟨false,addr (a.request+52),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i152,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc152
  obtain ⟨s160,eq156⟩ : ∃ t, t = step i156 s156 := ⟨_,rfl⟩
  obtain ⟨H160,regs156,flags156⟩ := i156Write H156 eq156
  have loc156 : s156.regs.get .r8 + addr 32 = addr (cursor a i+32) := by
    rw [keep152 .r8 (by decide),cur,← BitVec.ofNat_add] <;> rfl
  have obs156 : accessOf i156 s156 = [⟨false,addr (cursor a i+32),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i156,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc156
  obtain ⟨s162,eq160⟩ : ∃ t, t = step i160 s160 := ⟨_,rfl⟩
  have test : Cc.eval .ne s160.flags = decide (¬(u64At m (a.request+52) = u64At m (cursor a i+32))) := by
    rw [flags156,set152,loc152,H152.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),loc156,H156.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega)]
    change Cc.eval .ne (Flags.sub .q (addr (u64At m (a.request+52))) (addr (u64At m (cursor a i+32))) _) = _
    rw [neFlag]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,natEq _ _ (GetCurrentEpoch.u64At_lt _ _) (GetCurrentEpoch.u64At_lt _ _)]
  obtain ⟨H162,regs160⟩ := jump160 ha img H160 eq160 _ test
  simp only [ite_not] at H162
  have keep : Kept s152 s162 :=
    ⟨fun g hg => by rw [regs160,regs156,keep152 g hg]⟩
  have join : same m (a.request+52) (cursor a i+32) 16 ↔ u64At m (a.request+52) = u64At m (cursor a i+32) ∧
      same m (a.request+60) (cursor a i+40) 8 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,u64At] using splitBytes m (a.request+52) (cursor a i+32) 8 8
  have rest : Follows e m a s162 (if u64At m (a.request+52) = u64At m (cursor a i+32) then part162 e m a i yes no else no) := by
    by_cases good : u64At m (a.request+52) = u64At m (cursor a i+32)
    · rw [ite_eq_left good] at H162 ⊢
      exact cmp162 he ha hi s162 H162
        ((keep.reg .rsi (by decide)).trans src) ((keep.reg .r8 (by decide)).trans cur) yes no
        (fun t ht g h => ok t ht (keep.trans g) (join.mpr ⟨good,h⟩))
        (fun t ht g h => bad t ht (keep.trans g) (fun f => h (join.mp f).2))
    · rw [ite_eq_right good] at H162 ⊢
      exact bad s162 H162 keep (fun f => good (join.mp f).1)
  have run160 := prepend ha H160 (loaded ha H160) (op := i160) (by cases shape a <;> decide) (by cases shape a <;> decide) eq160 rfl rfl rfl (items := []) rfl rest
  have run156 := prepend ha H156 (loaded ha H156) (op := i156) (by cases shape a <;> decide) (by cases shape a <;> decide) eq156 rfl rfl rfl obs156 run160
  have run152 := prepend ha H152 (loaded ha H152) (op := i152) (by cases shape a <;> decide) (by cases shape a <;> decide) eq152 rfl rfl rfl obs152 run156
  exact run152
theorem cmp142 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {i : Nat} (hi : i < a.count) (s142 : Cpu) (H142 : At e s142 142 e.cpu.mem)
    (src : s142.regs.get .rsi = addr a.request) (cur : s142.regs.get .r8 = addr (cursor a i))
    (yes no : Path)
    (ok : ∀ t, At e t 172 e.cpu.mem → Kept s142 t → same m (a.request+44) (cursor a i+24) 24 → Follows e m a t yes)
    (bad : ∀ t, At e t 238 e.cpu.mem → Kept s142 t → ¬same m (a.request+44) (cursor a i+24) 24 → Follows e m a t no) :
    Follows e m a s142 (part142 e m a i yes no) := by
  have hb := he.bounds
  have hc := he.range hi
  have img : bytesLoaded (imageBytes (shape a)) e.base e.cpu.mem := by rw [← ha.1.loaded];exact ha.2.loaded
  obtain ⟨s146,eq142⟩ : ∃ t, t = step i142 s142 := ⟨_,rfl⟩
  obtain ⟨H146,set142,keep142⟩ := i142Write H142 eq142
  have loc142 : s142.regs.get .rsi + addr 44 = addr (a.request+44) := by
    rw [src,← BitVec.ofNat_add] <;> rfl
  have obs142 : accessOf i142 s142 = [⟨false,addr (a.request+44),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i142,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc142
  obtain ⟨s150,eq146⟩ : ∃ t, t = step i146 s146 := ⟨_,rfl⟩
  obtain ⟨H150,regs146,flags146⟩ := i146Write H146 eq146
  have loc146 : s146.regs.get .r8 + addr 24 = addr (cursor a i+24) := by
    rw [keep142 .r8 (by decide),cur,← BitVec.ofNat_add] <;> rfl
  have obs146 : accessOf i146 s146 = [⟨false,addr (cursor a i+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i146,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc146
  obtain ⟨s152,eq150⟩ : ∃ t, t = step i150 s150 := ⟨_,rfl⟩
  have test : Cc.eval .ne s150.flags = decide (¬(u64At m (a.request+44) = u64At m (cursor a i+24))) := by
    rw [flags146,set142,loc142,H142.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),loc146,H146.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega)]
    change Cc.eval .ne (Flags.sub .q (addr (u64At m (a.request+44))) (addr (u64At m (cursor a i+24))) _) = _
    rw [neFlag]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,natEq _ _ (GetCurrentEpoch.u64At_lt _ _) (GetCurrentEpoch.u64At_lt _ _)]
  obtain ⟨H152,regs150⟩ := jump150 ha img H150 eq150 _ test
  simp only [ite_not] at H152
  have keep : Kept s142 s152 :=
    ⟨fun g hg => by rw [regs150,regs146,keep142 g hg]⟩
  have join : same m (a.request+44) (cursor a i+24) 24 ↔ u64At m (a.request+44) = u64At m (cursor a i+24) ∧
      same m (a.request+52) (cursor a i+32) 16 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,u64At] using splitBytes m (a.request+44) (cursor a i+24) 8 16
  have rest : Follows e m a s152 (if u64At m (a.request+44) = u64At m (cursor a i+24) then part152 e m a i yes no else no) := by
    by_cases good : u64At m (a.request+44) = u64At m (cursor a i+24)
    · rw [ite_eq_left good] at H152 ⊢
      exact cmp152 he ha hi s152 H152
        ((keep.reg .rsi (by decide)).trans src) ((keep.reg .r8 (by decide)).trans cur) yes no
        (fun t ht g h => ok t ht (keep.trans g) (join.mpr ⟨good,h⟩))
        (fun t ht g h => bad t ht (keep.trans g) (fun f => h (join.mp f).2))
    · rw [ite_eq_right good] at H152 ⊢
      exact bad s152 H152 keep (fun f => good (join.mp f).1)
  have run150 := prepend ha H150 (loaded ha H150) (op := i150) (by cases shape a <;> decide) (by cases shape a <;> decide) eq150 rfl rfl rfl (items := []) rfl rest
  have run146 := prepend ha H146 (loaded ha H146) (op := i146) (by cases shape a <;> decide) (by cases shape a <;> decide) eq146 rfl rfl rfl obs146 run150
  have run142 := prepend ha H142 (loaded ha H142) (op := i142) (by cases shape a <;> decide) (by cases shape a <;> decide) eq142 rfl rfl rfl obs142 run146
  exact run142
theorem cmp132 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {i : Nat} (hi : i < a.count) (s132 : Cpu) (H132 : At e s132 132 e.cpu.mem)
    (src : s132.regs.get .rsi = addr a.request) (cur : s132.regs.get .r8 = addr (cursor a i))
    (yes no : Path)
    (ok : ∀ t, At e t 172 e.cpu.mem → Kept s132 t → same m (a.request+36) (cursor a i+16) 32 → Follows e m a t yes)
    (bad : ∀ t, At e t 238 e.cpu.mem → Kept s132 t → ¬same m (a.request+36) (cursor a i+16) 32 → Follows e m a t no) :
    Follows e m a s132 (part132 e m a i yes no) := by
  have hb := he.bounds
  have hc := he.range hi
  have img : bytesLoaded (imageBytes (shape a)) e.base e.cpu.mem := by rw [← ha.1.loaded];exact ha.2.loaded
  obtain ⟨s136,eq132⟩ : ∃ t, t = step i132 s132 := ⟨_,rfl⟩
  obtain ⟨H136,set132,keep132⟩ := i132Write H132 eq132
  have loc132 : s132.regs.get .rsi + addr 36 = addr (a.request+36) := by
    rw [src,← BitVec.ofNat_add] <;> rfl
  have obs132 : accessOf i132 s132 = [⟨false,addr (a.request+36),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i132,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc132
  obtain ⟨s140,eq136⟩ : ∃ t, t = step i136 s136 := ⟨_,rfl⟩
  obtain ⟨H140,regs136,flags136⟩ := i136Write H136 eq136
  have loc136 : s136.regs.get .r8 + addr 16 = addr (cursor a i+16) := by
    rw [keep132 .r8 (by decide),cur,← BitVec.ofNat_add] <;> rfl
  have obs136 : accessOf i136 s136 = [⟨false,addr (cursor a i+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i136,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc136
  obtain ⟨s142,eq140⟩ : ∃ t, t = step i140 s140 := ⟨_,rfl⟩
  have test : Cc.eval .ne s140.flags = decide (¬(u64At m (a.request+36) = u64At m (cursor a i+16))) := by
    rw [flags136,set132,loc132,H132.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),loc136,H136.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega)]
    change Cc.eval .ne (Flags.sub .q (addr (u64At m (a.request+36))) (addr (u64At m (cursor a i+16))) _) = _
    rw [neFlag]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,natEq _ _ (GetCurrentEpoch.u64At_lt _ _) (GetCurrentEpoch.u64At_lt _ _)]
  obtain ⟨H142,regs140⟩ := jump140 ha img H140 eq140 _ test
  simp only [ite_not] at H142
  have keep : Kept s132 s142 :=
    ⟨fun g hg => by rw [regs140,regs136,keep132 g hg]⟩
  have join : same m (a.request+36) (cursor a i+16) 32 ↔ u64At m (a.request+36) = u64At m (cursor a i+16) ∧
      same m (a.request+44) (cursor a i+24) 24 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,u64At] using splitBytes m (a.request+36) (cursor a i+16) 8 24
  have rest : Follows e m a s142 (if u64At m (a.request+36) = u64At m (cursor a i+16) then part142 e m a i yes no else no) := by
    by_cases good : u64At m (a.request+36) = u64At m (cursor a i+16)
    · rw [ite_eq_left good] at H142 ⊢
      exact cmp142 he ha hi s142 H142
        ((keep.reg .rsi (by decide)).trans src) ((keep.reg .r8 (by decide)).trans cur) yes no
        (fun t ht g h => ok t ht (keep.trans g) (join.mpr ⟨good,h⟩))
        (fun t ht g h => bad t ht (keep.trans g) (fun f => h (join.mp f).2))
    · rw [ite_eq_right good] at H142 ⊢
      exact bad s142 H142 keep (fun f => good (join.mp f).1)
  have run140 := prepend ha H140 (loaded ha H140) (op := i140) (by cases shape a <;> decide) (by cases shape a <;> decide) eq140 rfl rfl rfl (items := []) rfl rest
  have run136 := prepend ha H136 (loaded ha H136) (op := i136) (by cases shape a <;> decide) (by cases shape a <;> decide) eq136 rfl rfl rfl obs136 run140
  have run132 := prepend ha H132 (loaded ha H132) (op := i132) (by cases shape a <;> decide) (by cases shape a <;> decide) eq132 rfl rfl rfl obs132 run136
  exact run132
theorem cmp122 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {i : Nat} (hi : i < a.count) (s122 : Cpu) (H122 : At e s122 122 e.cpu.mem)
    (src : s122.regs.get .rsi = addr a.request) (cur : s122.regs.get .r8 = addr (cursor a i))
    (yes no : Path)
    (ok : ∀ t, At e t 172 e.cpu.mem → Kept s122 t → same m (a.request+28) (cursor a i+8) 40 → Follows e m a t yes)
    (bad : ∀ t, At e t 238 e.cpu.mem → Kept s122 t → ¬same m (a.request+28) (cursor a i+8) 40 → Follows e m a t no) :
    Follows e m a s122 (part122 e m a i yes no) := by
  have hb := he.bounds
  have hc := he.range hi
  have img : bytesLoaded (imageBytes (shape a)) e.base e.cpu.mem := by rw [← ha.1.loaded];exact ha.2.loaded
  obtain ⟨s126,eq122⟩ : ∃ t, t = step i122 s122 := ⟨_,rfl⟩
  obtain ⟨H126,set122,keep122⟩ := i122Write H122 eq122
  have loc122 : s122.regs.get .rsi + addr 28 = addr (a.request+28) := by
    rw [src,← BitVec.ofNat_add] <;> rfl
  have obs122 : accessOf i122 s122 = [⟨false,addr (a.request+28),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i122,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc122
  obtain ⟨s130,eq126⟩ : ∃ t, t = step i126 s126 := ⟨_,rfl⟩
  obtain ⟨H130,regs126,flags126⟩ := i126Write H126 eq126
  have loc126 : s126.regs.get .r8 + addr 8 = addr (cursor a i+8) := by
    rw [keep122 .r8 (by decide),cur,← BitVec.ofNat_add] <;> rfl
  have obs126 : accessOf i126 s126 = [⟨false,addr (cursor a i+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i126,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc126
  obtain ⟨s132,eq130⟩ : ∃ t, t = step i130 s130 := ⟨_,rfl⟩
  have test : Cc.eval .ne s130.flags = decide (¬(u64At m (a.request+28) = u64At m (cursor a i+8))) := by
    rw [flags126,set122,loc122,H122.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),loc126,H126.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega)]
    change Cc.eval .ne (Flags.sub .q (addr (u64At m (a.request+28))) (addr (u64At m (cursor a i+8))) _) = _
    rw [neFlag]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,natEq _ _ (GetCurrentEpoch.u64At_lt _ _) (GetCurrentEpoch.u64At_lt _ _)]
  obtain ⟨H132,regs130⟩ := jump130 ha img H130 eq130 _ test
  simp only [ite_not] at H132
  have keep : Kept s122 s132 :=
    ⟨fun g hg => by rw [regs130,regs126,keep122 g hg]⟩
  have join : same m (a.request+28) (cursor a i+8) 40 ↔ u64At m (a.request+28) = u64At m (cursor a i+8) ∧
      same m (a.request+36) (cursor a i+16) 32 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,u64At] using splitBytes m (a.request+28) (cursor a i+8) 8 32
  have rest : Follows e m a s132 (if u64At m (a.request+28) = u64At m (cursor a i+8) then part132 e m a i yes no else no) := by
    by_cases good : u64At m (a.request+28) = u64At m (cursor a i+8)
    · rw [ite_eq_left good] at H132 ⊢
      exact cmp132 he ha hi s132 H132
        ((keep.reg .rsi (by decide)).trans src) ((keep.reg .r8 (by decide)).trans cur) yes no
        (fun t ht g h => ok t ht (keep.trans g) (join.mpr ⟨good,h⟩))
        (fun t ht g h => bad t ht (keep.trans g) (fun f => h (join.mp f).2))
    · rw [ite_eq_right good] at H132 ⊢
      exact bad s132 H132 keep (fun f => good (join.mp f).1)
  have run130 := prepend ha H130 (loaded ha H130) (op := i130) (by cases shape a <;> decide) (by cases shape a <;> decide) eq130 rfl rfl rfl (items := []) rfl rest
  have run126 := prepend ha H126 (loaded ha H126) (op := i126) (by cases shape a <;> decide) (by cases shape a <;> decide) eq126 rfl rfl rfl obs126 run130
  have run122 := prepend ha H122 (loaded ha H122) (op := i122) (by cases shape a <;> decide) (by cases shape a <;> decide) eq122 rfl rfl rfl obs122 run126
  exact run122
theorem cmp113 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {i : Nat} (hi : i < a.count) (s113 : Cpu) (H113 : At e s113 113 e.cpu.mem)
    (src : s113.regs.get .rsi = addr a.request) (cur : s113.regs.get .r8 = addr (cursor a i))
    (yes no : Path)
    (ok : ∀ t, At e t 172 e.cpu.mem → Kept s113 t → same m (a.request+20) (cursor a i+0) 48 → Follows e m a t yes)
    (bad : ∀ t, At e t 238 e.cpu.mem → Kept s113 t → ¬same m (a.request+20) (cursor a i+0) 48 → Follows e m a t no) :
    Follows e m a s113 (part113 e m a i yes no) := by
  have hb := he.bounds
  have hc := he.range hi
  have img : bytesLoaded (imageBytes (shape a)) e.base e.cpu.mem := by rw [← ha.1.loaded];exact ha.2.loaded
  obtain ⟨s117,eq113⟩ : ∃ t, t = step i113 s113 := ⟨_,rfl⟩
  obtain ⟨H117,set113,keep113⟩ := i113Write H113 eq113
  have loc113 : s113.regs.get .rsi + addr 20 = addr (a.request+20) := by
    rw [src,← BitVec.ofNat_add] <;> rfl
  have obs113 : accessOf i113 s113 = [⟨false,addr (a.request+20),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i113,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc113
  obtain ⟨s120,eq117⟩ : ∃ t, t = step i117 s117 := ⟨_,rfl⟩
  obtain ⟨H120,regs117,flags117⟩ := i117Write H117 eq117
  have loc117 : s117.regs.get .r8 = addr (cursor a i+0) := by
    rw [keep113 .r8 (by decide),cur] <;> rfl
  have obs117 : accessOf i117 s117 = [⟨false,addr (cursor a i+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i117,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc117
  obtain ⟨s122,eq120⟩ : ∃ t, t = step i120 s120 := ⟨_,rfl⟩
  have test : Cc.eval .ne s120.flags = decide (¬(u64At m (a.request+20) = u64At m (cursor a i+0))) := by
    rw [flags117,set113,loc113,H113.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),loc117,H117.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega)]
    change Cc.eval .ne (Flags.sub .q (addr (u64At m (a.request+20))) (addr (u64At m (cursor a i+0))) _) = _
    rw [neFlag]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,natEq _ _ (GetCurrentEpoch.u64At_lt _ _) (GetCurrentEpoch.u64At_lt _ _)]
  obtain ⟨H122,regs120⟩ := jump120 ha img H120 eq120 _ test
  simp only [ite_not] at H122
  have keep : Kept s113 s122 :=
    ⟨fun g hg => by rw [regs120,regs117,keep113 g hg]⟩
  have join : same m (a.request+20) (cursor a i+0) 48 ↔ u64At m (a.request+20) = u64At m (cursor a i+0) ∧
      same m (a.request+28) (cursor a i+8) 40 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,u64At] using splitBytes m (a.request+20) (cursor a i+0) 8 40
  have rest : Follows e m a s122 (if u64At m (a.request+20) = u64At m (cursor a i+0) then part122 e m a i yes no else no) := by
    by_cases good : u64At m (a.request+20) = u64At m (cursor a i+0)
    · rw [ite_eq_left good] at H122 ⊢
      exact cmp122 he ha hi s122 H122
        ((keep.reg .rsi (by decide)).trans src) ((keep.reg .r8 (by decide)).trans cur) yes no
        (fun t ht g h => ok t ht (keep.trans g) (join.mpr ⟨good,h⟩))
        (fun t ht g h => bad t ht (keep.trans g) (fun f => h (join.mp f).2))
    · rw [ite_eq_right good] at H122 ⊢
      exact bad s122 H122 keep (fun f => good (join.mp f).1)
  have run120 := prepend ha H120 (loaded ha H120) (op := i120) (by cases shape a <;> decide) (by cases shape a <;> decide) eq120 rfl rfl rfl (items := []) rfl rest
  have run117 := prepend ha H117 (loaded ha H117) (op := i117) (by cases shape a <;> decide) (by cases shape a <;> decide) eq117 rfl rfl rfl obs117 run120
  have run113 := prepend ha H113 (loaded ha H113) (op := i113) (by cases shape a <;> decide) (by cases shape a <;> decide) eq113 rfl rfl rfl obs113 run117
  exact run113
theorem cmp198 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {i : Nat} (hi : i < a.count) (s198 : Cpu) (H198 : At e s198 198 e.cpu.mem)
    (src : s198.regs.get .rsi = addr a.request) (cur : s198.regs.get .r8 = addr (cursor a i))
    (yes no : Path)
    (ok : ∀ t, At e t 207 e.cpu.mem → Kept s198 t → same m (a.request+16) (cursor a i+76) 4 → Follows e m a t yes)
    (bad : ∀ t, At e t 254 e.cpu.mem → Kept s198 t → ¬same m (a.request+16) (cursor a i+76) 4 → Follows e m a t no) :
    Follows e m a s198 (part198 e m a i yes no) := by
  have hb := he.bounds
  have hc := he.range hi
  have img : bytesLoaded (imageBytes (shape a)) e.base e.cpu.mem := by rw [← ha.1.loaded];exact ha.2.loaded
  obtain ⟨s201,eq198⟩ : ∃ t, t = step i198 s198 := ⟨_,rfl⟩
  obtain ⟨H201,set198,keep198⟩ := i198Write H198 eq198
  have loc198 : s198.regs.get .rsi + addr 16 = addr (a.request+16) := by
    rw [src,← BitVec.ofNat_add] <;> rfl
  have obs198 : accessOf i198 s198 = [⟨false,addr (a.request+16),4⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i198,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc198
  obtain ⟨s205,eq201⟩ : ∃ t, t = step i201 s201 := ⟨_,rfl⟩
  obtain ⟨H205,regs201,flags201⟩ := i201Write H201 eq201
  have loc201 : s201.regs.get .r8 + addr 76 = addr (cursor a i+76) := by
    rw [keep198 .r8 (by decide),cur,← BitVec.ofNat_add] <;> rfl
  have obs201 : accessOf i201 s201 = [⟨false,addr (cursor a i+76),4⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i201,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc201
  obtain ⟨s207,eq205⟩ : ∃ t, t = step i205 s205 := ⟨_,rfl⟩
  have test : Cc.eval .ne s205.flags = decide (¬(u32At m (a.request+16) = u32At m (cursor a i+76))) := by
    rw [flags201,show s201.getReg .d .rax = Value.trunc .d (s201.regs.get .rax) from rfl,set198,loc198,H198.memory,shortRead _ m _ ha.2.memory (by unfold Fits;omega),loc201,H201.memory,shortRead _ m _ ha.2.memory (by unfold Fits;omega)]
    exact flagD _ _ _ (small _ _) (small _ _)
  obtain ⟨H207,regs205⟩ := jump205 ha img H205 eq205 _ test
  simp only [ite_not] at H207
  have keep : Kept s198 s207 :=
    ⟨fun g hg => by rw [regs205,regs201,keep198 g hg]⟩
  have rest : Follows e m a s207 (if u32At m (a.request+16) = u32At m (cursor a i+76) then yes else no) := by
    by_cases good : u32At m (a.request+16) = u32At m (cursor a i+76)
    · rw [ite_eq_left good] at H207 ⊢
      exact ok s207 H207 keep good
    · rw [ite_eq_right good] at H207 ⊢
      exact bad s207 H207 keep good
  have run205 := prepend ha H205 (loaded ha H205) (op := i205) (by cases shape a <;> decide) (by cases shape a <;> decide) eq205 rfl rfl rfl (items := []) rfl rest
  have run201 := prepend ha H201 (loaded ha H201) (op := i201) (by cases shape a <;> decide) (by cases shape a <;> decide) eq201 rfl rfl rfl obs201 run205
  have run198 := prepend ha H198 (loaded ha H198) (op := i198) (by cases shape a <;> decide) (by cases shape a <;> decide) eq198 rfl rfl rfl obs198 run201
  exact run198
theorem cmp188 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {i : Nat} (hi : i < a.count) (s188 : Cpu) (H188 : At e s188 188 e.cpu.mem)
    (src : s188.regs.get .rsi = addr a.request) (cur : s188.regs.get .r8 = addr (cursor a i))
    (yes no : Path)
    (ok : ∀ t, At e t 207 e.cpu.mem → Kept s188 t → same m (a.request+8) (cursor a i+68) 12 → Follows e m a t yes)
    (bad : ∀ t, At e t 254 e.cpu.mem → Kept s188 t → ¬same m (a.request+8) (cursor a i+68) 12 → Follows e m a t no) :
    Follows e m a s188 (part188 e m a i yes no) := by
  have hb := he.bounds
  have hc := he.range hi
  have img : bytesLoaded (imageBytes (shape a)) e.base e.cpu.mem := by rw [← ha.1.loaded];exact ha.2.loaded
  obtain ⟨s192,eq188⟩ : ∃ t, t = step i188 s188 := ⟨_,rfl⟩
  obtain ⟨H192,set188,keep188⟩ := i188Write H188 eq188
  have loc188 : s188.regs.get .rsi + addr 8 = addr (a.request+8) := by
    rw [src,← BitVec.ofNat_add] <;> rfl
  have obs188 : accessOf i188 s188 = [⟨false,addr (a.request+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i188,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc188
  obtain ⟨s196,eq192⟩ : ∃ t, t = step i192 s192 := ⟨_,rfl⟩
  obtain ⟨H196,regs192,flags192⟩ := i192Write H192 eq192
  have loc192 : s192.regs.get .r8 + addr 68 = addr (cursor a i+68) := by
    rw [keep188 .r8 (by decide),cur,← BitVec.ofNat_add] <;> rfl
  have obs192 : accessOf i192 s192 = [⟨false,addr (cursor a i+68),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i192,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc192
  obtain ⟨s198,eq196⟩ : ∃ t, t = step i196 s196 := ⟨_,rfl⟩
  have test : Cc.eval .ne s196.flags = decide (¬(u64At m (a.request+8) = u64At m (cursor a i+68))) := by
    rw [flags192,set188,loc188,H188.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),loc192,H192.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega)]
    change Cc.eval .ne (Flags.sub .q (addr (u64At m (a.request+8))) (addr (u64At m (cursor a i+68))) _) = _
    rw [neFlag]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,natEq _ _ (GetCurrentEpoch.u64At_lt _ _) (GetCurrentEpoch.u64At_lt _ _)]
  obtain ⟨H198,regs196⟩ := jump196 ha img H196 eq196 _ test
  simp only [ite_not] at H198
  have keep : Kept s188 s198 :=
    ⟨fun g hg => by rw [regs196,regs192,keep188 g hg]⟩
  have join : same m (a.request+8) (cursor a i+68) 12 ↔ u64At m (a.request+8) = u64At m (cursor a i+68) ∧
      same m (a.request+16) (cursor a i+76) 4 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,u64At] using splitBytes m (a.request+8) (cursor a i+68) 8 4
  have rest : Follows e m a s198 (if u64At m (a.request+8) = u64At m (cursor a i+68) then part198 e m a i yes no else no) := by
    by_cases good : u64At m (a.request+8) = u64At m (cursor a i+68)
    · rw [ite_eq_left good] at H198 ⊢
      exact cmp198 he ha hi s198 H198
        ((keep.reg .rsi (by decide)).trans src) ((keep.reg .r8 (by decide)).trans cur) yes no
        (fun t ht g h => ok t ht (keep.trans g) (join.mpr ⟨good,h⟩))
        (fun t ht g h => bad t ht (keep.trans g) (fun f => h (join.mp f).2))
    · rw [ite_eq_right good] at H198 ⊢
      exact bad s198 H198 keep (fun f => good (join.mp f).1)
  have run196 := prepend ha H196 (loaded ha H196) (op := i196) (by cases shape a <;> decide) (by cases shape a <;> decide) eq196 rfl rfl rfl (items := []) rfl rest
  have run192 := prepend ha H192 (loaded ha H192) (op := i192) (by cases shape a <;> decide) (by cases shape a <;> decide) eq192 rfl rfl rfl obs192 run196
  have run188 := prepend ha H188 (loaded ha H188) (op := i188) (by cases shape a <;> decide) (by cases shape a <;> decide) eq188 rfl rfl rfl obs188 run192
  exact run188
theorem cmp179 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {i : Nat} (hi : i < a.count) (s179 : Cpu) (H179 : At e s179 179 e.cpu.mem)
    (src : s179.regs.get .rsi = addr a.request) (cur : s179.regs.get .r8 = addr (cursor a i))
    (yes no : Path)
    (ok : ∀ t, At e t 207 e.cpu.mem → Kept s179 t → same m (a.request+0) (cursor a i+60) 20 → Follows e m a t yes)
    (bad : ∀ t, At e t 254 e.cpu.mem → Kept s179 t → ¬same m (a.request+0) (cursor a i+60) 20 → Follows e m a t no) :
    Follows e m a s179 (part179 e m a i yes no) := by
  have hb := he.bounds
  have hc := he.range hi
  have img : bytesLoaded (imageBytes (shape a)) e.base e.cpu.mem := by rw [← ha.1.loaded];exact ha.2.loaded
  obtain ⟨s182,eq179⟩ : ∃ t, t = step i179 s179 := ⟨_,rfl⟩
  obtain ⟨H182,set179,keep179⟩ := i179Write H179 eq179
  have loc179 : s179.regs.get .rsi = addr (a.request+0) := by
    rw [src] <;> rfl
  have obs179 : accessOf i179 s179 = [⟨false,addr (a.request+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i179,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc179
  obtain ⟨s186,eq182⟩ : ∃ t, t = step i182 s182 := ⟨_,rfl⟩
  obtain ⟨H186,regs182,flags182⟩ := i182Write H182 eq182
  have loc182 : s182.regs.get .r8 + addr 60 = addr (cursor a i+60) := by
    rw [keep179 .r8 (by decide),cur,← BitVec.ofNat_add] <;> rfl
  have obs182 : accessOf i182 s182 = [⟨false,addr (cursor a i+60),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i182,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc182
  obtain ⟨s188,eq186⟩ : ∃ t, t = step i186 s186 := ⟨_,rfl⟩
  have test : Cc.eval .ne s186.flags = decide (¬(u64At m (a.request+0) = u64At m (cursor a i+60))) := by
    rw [flags182,set179,loc179,H179.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),loc182,H182.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega)]
    change Cc.eval .ne (Flags.sub .q (addr (u64At m (a.request+0))) (addr (u64At m (cursor a i+60))) _) = _
    rw [neFlag]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,natEq _ _ (GetCurrentEpoch.u64At_lt _ _) (GetCurrentEpoch.u64At_lt _ _)]
  obtain ⟨H188,regs186⟩ := jump186 ha img H186 eq186 _ test
  simp only [ite_not] at H188
  have keep : Kept s179 s188 :=
    ⟨fun g hg => by rw [regs186,regs182,keep179 g hg]⟩
  have join : same m (a.request+0) (cursor a i+60) 20 ↔ u64At m (a.request+0) = u64At m (cursor a i+60) ∧
      same m (a.request+8) (cursor a i+68) 12 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,u64At] using splitBytes m (a.request+0) (cursor a i+60) 8 12
  have rest : Follows e m a s188 (if u64At m (a.request+0) = u64At m (cursor a i+60) then part188 e m a i yes no else no) := by
    by_cases good : u64At m (a.request+0) = u64At m (cursor a i+60)
    · rw [ite_eq_left good] at H188 ⊢
      exact cmp188 he ha hi s188 H188
        ((keep.reg .rsi (by decide)).trans src) ((keep.reg .r8 (by decide)).trans cur) yes no
        (fun t ht g h => ok t ht (keep.trans g) (join.mpr ⟨good,h⟩))
        (fun t ht g h => bad t ht (keep.trans g) (fun f => h (join.mp f).2))
    · rw [ite_eq_right good] at H188 ⊢
      exact bad s188 H188 keep (fun f => good (join.mp f).1)
  have run186 := prepend ha H186 (loaded ha H186) (op := i186) (by cases shape a <;> decide) (by cases shape a <;> decide) eq186 rfl rfl rfl (items := []) rfl rest
  have run182 := prepend ha H182 (loaded ha H182) (op := i182) (by cases shape a <;> decide) (by cases shape a <;> decide) eq182 rfl rfl rfl obs182 run186
  have run179 := prepend ha H179 (loaded ha H179) (op := i179) (by cases shape a <;> decide) (by cases shape a <;> decide) eq179 rfl rfl rfl obs179 run182
  exact run179

end Lantern.Proofs.X86_64.lantern_is_valid_switch_to_compounding_request
