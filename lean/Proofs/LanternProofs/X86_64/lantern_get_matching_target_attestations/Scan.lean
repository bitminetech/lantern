import LanternProofs.X86_64.lantern_db_size.Execution
import LanternProofs.MatchingTargetArithmetic
import LanternModels.X86_64.lantern_get_matching_target_attestationsImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.Proofs.X86_64.lantern_get_matching_target_attestations

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.GetMatchingTargetAttestations Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 4800000

def imageBytes (p : Shape) := match p with
  | .mainnet => lantern_get_matching_target_attestations.bytes0
  | .minimal => lantern_get_matching_target_attestations.bytes1

def lengthOf (_ : Shape) := 247
abbrev stepBound (_ : Memory) (a : Args) : Nat := 48+19*a.count

def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

abbrev contract := spec

def i0 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := addr 48}), 4⟩
def i4 (p : Shape) : Instr := ⟨.shift .shr .q (.reg .rcx) (.imm8 (BitVec.ofNat 8 (log2SlotsPerEpoch p))), 4⟩
def i8 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩
def i11 (p : Shape) : Instr := ⟨.lea .q .r8 {base := some .rdi, disp := addr (curRef p)}, 7⟩
def i18 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .rcx), 3⟩
def i21 : Instr := ⟨.jcc .e 23, 2⟩
def i23 : Instr := ⟨.jcc .a 206, 6⟩
def i29 : Instr := ⟨.bin .sub .q (.reg .rcx) (.imm 1), 4⟩
def i33 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .rcx), 3⟩
def i36 : Instr := ⟨.jcc .ne 193, 6⟩
def i42 : Instr := ⟨.bin .sub .q (.reg .r8) (.imm 16), 4⟩
def i46 : Instr := ⟨.mov .q (.reg .rsi) (.mem {base := some .r8, disp := addr 8}), 4⟩
def i50 : Instr := ⟨.lea .q .r11 {index := some .rsi, scale := .s8, disp := addr 24}, 8⟩
def i58 : Instr := ⟨.bin .cmp .q (.mem {base := some .rdx}) (.reg .r11), 3⟩
def i61 : Instr := ⟨.jcc .b 174, 6⟩
def i67 : Instr := ⟨.bin .xor .d (.reg .r10) (.reg .r10), 3⟩
def i70 : Instr := ⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩
def i73 : Instr := ⟨.jcc .e 129, 6⟩
def i79 (p : Shape) : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 (BitVec.ofNat 8 (log2SlotsPerEpoch p))), 4⟩
def i83 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rdi, disp := addr 48}), 4⟩
def i87 : Instr := ⟨.jcc .ae 130, 6⟩
def i93 (p : Shape) : Instr := ⟨.mov .q (.reg .r11) (.imm (addr (2^64-slotsPerHistoricalRoot p))), 7⟩
def i100 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r11), 3⟩
def i103 : Instr := ⟨.jcc .ae 124, 2⟩
def i105 (p : Shape) : Instr := ⟨.mov .d (.reg .r11) (.imm (addr (slotsPerHistoricalRoot p-1))), 6⟩
def i111 : Instr := ⟨.bin .and .q (.reg .rax) (.reg .r11), 3⟩
def i114 : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 5), 4⟩
def i118 : Instr := ⟨.lea .q .rcx {base := some .rdi, index := some .rax, disp := addr 184}, 8⟩
def i126 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .r8}), 3⟩
def i129 : Instr := ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩
def i132 : Instr := ⟨.bin .cmp .q (.reg .r9) (.reg .rsi), 3⟩
def i135 : Instr := ⟨.jcc .ae 71, 2⟩
def i137 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, index := some .r8, disp := addr 120}), 5⟩
def i142 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rcx}), 3⟩
def i145 : Instr := ⟨.jcc .ne 51, 2⟩
def i147 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, index := some .r8, disp := addr 128}), 8⟩
def i155 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rcx, disp := addr 8}), 4⟩
def i159 : Instr := ⟨.jcc .ne 37, 2⟩
def i161 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, index := some .r8, disp := addr 136}), 8⟩
def i169 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rcx, disp := addr 16}), 4⟩
def i173 : Instr := ⟨.jcc .ne 23, 2⟩
def i175 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, index := some .r8, disp := addr 144}), 8⟩
def i183 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rcx, disp := addr 24}), 4⟩
def i187 : Instr := ⟨.jcc .ne 9, 2⟩
def i189 : Instr := ⟨.mov .q (.mem {base := some .rdx, index := some .r10, scale := .s8, disp := addr 24}) (.reg .r8), 5⟩
def i194 : Instr := ⟨.bin .add .q (.reg .r10) (.imm 1), 4⟩
def i198 : Instr := ⟨.bin .add .q (.reg .r8) (.mem {base := some .rdi, index := some .r8}), 4⟩
def i202 : Instr := ⟨.bin .add .q (.reg .r9) (.imm 1), 4⟩
def i206 : Instr := ⟨.jmp (.rel (-76)), 2⟩
def i208 : Instr := ⟨.mov .q (.mem {base := some .rdx, disp := addr 8}) (.imm 24), 8⟩
def i216 : Instr := ⟨.mov .q (.mem {base := some .rdx, disp := addr 16}) (.reg .r10), 4⟩
def i223 : Instr := ⟨.mov .d (.reg .rax) (.imm 2), 5⟩
def i229 : Instr := ⟨.mov .d (.reg .rax) (.imm 4), 5⟩
def i235 : Instr := ⟨.mov .d (.reg .rax) (.imm 3), 5⟩
def i241 : Instr := ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
def program (p : Shape) : List (Nat × Instr × List UInt8) := match p with
  | .mainnet =>
    [(0, i0, [0x48, 0x8b, 0x4f, 0x30]),
     (4, (i4 p), [0x48, 0xc1, 0xe9, 0x05]),
     (8, i8, [0x48, 0x8b, 0x06]),
     (11, (i11 p), [0x4c, 0x8d, 0x87, 0x58, 0x01, 0x29, 0x00]),
     (18, i18, [0x48, 0x39, 0xc8]),
     (21, i21, [0x74, 0x17]),
     (23, i23, [0x0f, 0x87, 0xce, 0x00, 0x00, 0x00]),
     (29, i29, [0x48, 0x83, 0xe9, 0x01]),
     (33, i33, [0x48, 0x39, 0xc8]),
     (36, i36, [0x0f, 0x85, 0xc1, 0x00, 0x00, 0x00]),
     (42, i42, [0x49, 0x83, 0xe8, 0x10]),
     (46, i46, [0x49, 0x8b, 0x70, 0x08]),
     (50, i50, [0x4c, 0x8d, 0x1c, 0xf5, 0x18, 0x00, 0x00, 0x00]),
     (58, i58, [0x4c, 0x39, 0x1a]),
     (61, i61, [0x0f, 0x82, 0xae, 0x00, 0x00, 0x00]),
     (67, i67, [0x45, 0x31, 0xd2]),
     (70, i70, [0x48, 0x85, 0xf6]),
     (73, i73, [0x0f, 0x84, 0x81, 0x00, 0x00, 0x00]),
     (79, (i79 p), [0x48, 0xc1, 0xe0, 0x05]),
     (83, i83, [0x48, 0x3b, 0x47, 0x30]),
     (87, i87, [0x0f, 0x83, 0x82, 0x00, 0x00, 0x00]),
     (93, (i93 p), [0x49, 0xc7, 0xc3, 0x00, 0xe0, 0xff, 0xff]),
     (100, i100, [0x4c, 0x39, 0xd8]),
     (103, i103, [0x73, 0x7c]),
     (105, (i105 p), [0x41, 0xbb, 0xff, 0x1f, 0x00, 0x00]),
     (111, i111, [0x4c, 0x21, 0xd8]),
     (114, i114, [0x48, 0xc1, 0xe0, 0x05]),
     (118, i118, [0x48, 0x8d, 0x8c, 0x07, 0xb8, 0x00, 0x00, 0x00]),
     (126, i126, [0x4d, 0x8b, 0x00]),
     (129, i129, [0x45, 0x31, 0xc9]),
     (132, i132, [0x49, 0x39, 0xf1]),
     (135, i135, [0x73, 0x47]),
     (137, i137, [0x4a, 0x8b, 0x44, 0x07, 0x78]),
     (142, i142, [0x48, 0x3b, 0x01]),
     (145, i145, [0x75, 0x33]),
     (147, i147, [0x4a, 0x8b, 0x84, 0x07, 0x80, 0x00, 0x00, 0x00]),
     (155, i155, [0x48, 0x3b, 0x41, 0x08]),
     (159, i159, [0x75, 0x25]),
     (161, i161, [0x4a, 0x8b, 0x84, 0x07, 0x88, 0x00, 0x00, 0x00]),
     (169, i169, [0x48, 0x3b, 0x41, 0x10]),
     (173, i173, [0x75, 0x17]),
     (175, i175, [0x4a, 0x8b, 0x84, 0x07, 0x90, 0x00, 0x00, 0x00]),
     (183, i183, [0x48, 0x3b, 0x41, 0x18]),
     (187, i187, [0x75, 0x09]),
     (189, i189, [0x4e, 0x89, 0x44, 0xd2, 0x18]),
     (194, i194, [0x49, 0x83, 0xc2, 0x01]),
     (198, i198, [0x4e, 0x03, 0x04, 0x07]),
     (202, i202, [0x49, 0x83, 0xc1, 0x01]),
     (206, i206, [0xeb, 0xb4]),
     (208, i208, [0x48, 0xc7, 0x42, 0x08, 0x18, 0x00, 0x00, 0x00]),
     (216, i216, [0x4c, 0x89, 0x52, 0x10]),
     (220, zeroStatus, [0x31, 0xc0]),
     (222, returnInstr, [0xc3]),
     (223, i223, [0xb8, 0x02, 0x00, 0x00, 0x00]),
     (228, returnInstr, [0xc3]),
     (229, i229, [0xb8, 0x04, 0x00, 0x00, 0x00]),
     (234, returnInstr, [0xc3]),
     (235, i235, [0xb8, 0x03, 0x00, 0x00, 0x00]),
     (240, returnInstr, [0xc3]),
     (241, i241, [0xb8, 0x01, 0x00, 0x00, 0x00]),
     (246, returnInstr, [0xc3])]
  | .minimal =>
    [(0, i0, [0x48, 0x8b, 0x4f, 0x30]),
     (4, (i4 p), [0x48, 0xc1, 0xe9, 0x03]),
     (8, i8, [0x48, 0x8b, 0x06]),
     (11, (i11 p), [0x4c, 0x8d, 0x87, 0x58, 0x1b, 0x00, 0x00]),
     (18, i18, [0x48, 0x39, 0xc8]),
     (21, i21, [0x74, 0x17]),
     (23, i23, [0x0f, 0x87, 0xce, 0x00, 0x00, 0x00]),
     (29, i29, [0x48, 0x83, 0xe9, 0x01]),
     (33, i33, [0x48, 0x39, 0xc8]),
     (36, i36, [0x0f, 0x85, 0xc1, 0x00, 0x00, 0x00]),
     (42, i42, [0x49, 0x83, 0xe8, 0x10]),
     (46, i46, [0x49, 0x8b, 0x70, 0x08]),
     (50, i50, [0x4c, 0x8d, 0x1c, 0xf5, 0x18, 0x00, 0x00, 0x00]),
     (58, i58, [0x4c, 0x39, 0x1a]),
     (61, i61, [0x0f, 0x82, 0xae, 0x00, 0x00, 0x00]),
     (67, i67, [0x45, 0x31, 0xd2]),
     (70, i70, [0x48, 0x85, 0xf6]),
     (73, i73, [0x0f, 0x84, 0x81, 0x00, 0x00, 0x00]),
     (79, (i79 p), [0x48, 0xc1, 0xe0, 0x03]),
     (83, i83, [0x48, 0x3b, 0x47, 0x30]),
     (87, i87, [0x0f, 0x83, 0x82, 0x00, 0x00, 0x00]),
     (93, (i93 p), [0x49, 0xc7, 0xc3, 0xc0, 0xff, 0xff, 0xff]),
     (100, i100, [0x4c, 0x39, 0xd8]),
     (103, i103, [0x73, 0x7c]),
     (105, (i105 p), [0x41, 0xbb, 0x3f, 0x00, 0x00, 0x00]),
     (111, i111, [0x4c, 0x21, 0xd8]),
     (114, i114, [0x48, 0xc1, 0xe0, 0x05]),
     (118, i118, [0x48, 0x8d, 0x8c, 0x07, 0xb8, 0x00, 0x00, 0x00]),
     (126, i126, [0x4d, 0x8b, 0x00]),
     (129, i129, [0x45, 0x31, 0xc9]),
     (132, i132, [0x49, 0x39, 0xf1]),
     (135, i135, [0x73, 0x47]),
     (137, i137, [0x4a, 0x8b, 0x44, 0x07, 0x78]),
     (142, i142, [0x48, 0x3b, 0x01]),
     (145, i145, [0x75, 0x33]),
     (147, i147, [0x4a, 0x8b, 0x84, 0x07, 0x80, 0x00, 0x00, 0x00]),
     (155, i155, [0x48, 0x3b, 0x41, 0x08]),
     (159, i159, [0x75, 0x25]),
     (161, i161, [0x4a, 0x8b, 0x84, 0x07, 0x88, 0x00, 0x00, 0x00]),
     (169, i169, [0x48, 0x3b, 0x41, 0x10]),
     (173, i173, [0x75, 0x17]),
     (175, i175, [0x4a, 0x8b, 0x84, 0x07, 0x90, 0x00, 0x00, 0x00]),
     (183, i183, [0x48, 0x3b, 0x41, 0x18]),
     (187, i187, [0x75, 0x09]),
     (189, i189, [0x4e, 0x89, 0x44, 0xd2, 0x18]),
     (194, i194, [0x49, 0x83, 0xc2, 0x01]),
     (198, i198, [0x4e, 0x03, 0x04, 0x07]),
     (202, i202, [0x49, 0x83, 0xc1, 0x01]),
     (206, i206, [0xeb, 0xb4]),
     (208, i208, [0x48, 0xc7, 0x42, 0x08, 0x18, 0x00, 0x00, 0x00]),
     (216, i216, [0x4c, 0x89, 0x52, 0x10]),
     (220, zeroStatus, [0x31, 0xc0]),
     (222, returnInstr, [0xc3]),
     (223, i223, [0xb8, 0x02, 0x00, 0x00, 0x00]),
     (228, returnInstr, [0xc3]),
     (229, i229, [0xb8, 0x04, 0x00, 0x00, 0x00]),
     (234, returnInstr, [0xc3]),
     (235, i235, [0xb8, 0x03, 0x00, 0x00, 0x00]),
     (240, returnInstr, [0xc3]),
     (241, i241, [0xb8, 0x01, 0x00, 0x00, 0x00]),
     (246, returnInstr, [0xc3])]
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
    X86.step i0 s = (s.setReg .q .rcx (s.mem.readSize .q (s.regs.get .rdi + addr 48))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i0Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i0 s) :
    At e b (i+4) mem ∧ b.regs.get .rcx = (s.mem.readSize .q (s.regs.get .rdi + addr 48)) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i0Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hj rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i8Step {s : Cpu} (h : s.ms = none) :
    X86.step i8 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i8,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i8Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i8 s) :
    At e b (i+3) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i8Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i11Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i11 p) s = (s.setReg .q .r8 (s.regs.get .rdi + addr (curRef p))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i11,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i11Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i11 p) s) :
    At e b (i+7) mem ∧ b.regs.get .r8 = (s.regs.get .rdi + addr (curRef p)) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i11Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i46Step {s : Cpu} (h : s.ms = none) :
    X86.step i46 s = (s.setReg .q .rsi (s.mem.readSize .q (s.regs.get .r8 + addr 8))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i46,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i46Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i46 s) :
    At e b (i+4) mem ∧ b.regs.get .rsi = (s.mem.readSize .q (s.regs.get .r8 + addr 8)) ∧
      ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  rw [hb,i46Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrsi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i50Step {s : Cpu} (h : s.ms = none) :
    X86.step i50 s = (s.setReg .q .r11 (s.regs.get .rsi * 8 + addr 24)).setRip (s.rip + 8) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i50,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i50Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i50 s) :
    At e b (i+8) mem ∧ b.regs.get .r11 = (s.regs.get .rsi * 8 + addr 24) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i50Step h.live]
  refine ⟨h.same (len := 8) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (h11 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i93Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i93 p) s = (s.setReg .q .r11 (addr (2^64-slotsPerHistoricalRoot p))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i93,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i93Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i93 p) s) :
    At e b (i+7) mem ∧ b.regs.get .r11 = (addr (2^64-slotsPerHistoricalRoot p)) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i93Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (h11 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i105Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i105 p) s = (s.setReg .d .r11 (addr (slotsPerHistoricalRoot p-1))).setRip (s.rip + 6) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i105,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> cases p <;> rfl
theorem i105Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i105 p) s) :
    At e b (i+6) mem ∧ b.regs.get .r11 = (addr (slotsPerHistoricalRoot p-1)) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i105Step p h.live]
  refine ⟨h.same (len := 6) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (h11 rfl).elim
  · cases p <;> rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i118Step {s : Cpu} (h : s.ms = none) :
    X86.step i118 s = (s.setReg .q .rcx (s.regs.get .rdi + s.regs.get .rax + addr 184)).setRip (s.rip + 8) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i118,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i118Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i118 s) :
    At e b (i+8) mem ∧ b.regs.get .rcx = (s.regs.get .rdi + s.regs.get .rax + addr 184) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i118Step h.live]
  refine ⟨h.same (len := 8) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hj rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i126Step {s : Cpu} (h : s.ms = none) :
    X86.step i126 s = (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .r8))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i126,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i126Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i126 s) :
    At e b (i+3) mem ∧ b.regs.get .r8 = (s.mem.readSize .q (s.regs.get .r8)) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i126Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i223Step {s : Cpu} (h : s.ms = none) :
    X86.step i223 s = (s.setReg .q .rax (2)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i223,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i223Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i223 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (2) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i223Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i229Step {s : Cpu} (h : s.ms = none) :
    X86.step i229 s = (s.setReg .q .rax (4)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i229,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i229Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i229 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (4) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i229Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i235Step {s : Cpu} (h : s.ms = none) :
    X86.step i235 s = (s.setReg .q .rax (3)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i235,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i235Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i235 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (3) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i235Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i241Step {s : Cpu} (h : s.ms = none) :
    X86.step i241 s = (s.setReg .q .rax (1)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i241,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i241Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i241 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (1) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i241Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i137Step {s : Cpu} (h : s.ms = none) :
    X86.step i137 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r8 + addr 120))).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i137,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i137Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i137 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r8 + addr 120)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i137Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i147Step {s : Cpu} (h : s.ms = none) :
    X86.step i147 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r8 + addr 128))).setRip (s.rip + 8) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i147,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i147Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i147 s) :
    At e b (i+8) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r8 + addr 128)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i147Step h.live]
  refine ⟨h.same (len := 8) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i161Step {s : Cpu} (h : s.ms = none) :
    X86.step i161 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r8 + addr 136))).setRip (s.rip + 8) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i161,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i161Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i161 s) :
    At e b (i+8) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r8 + addr 136)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i161Step h.live]
  refine ⟨h.same (len := 8) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i175Step {s : Cpu} (h : s.ms = none) :
    X86.step i175 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r8 + addr 144))).setRip (s.rip + 8) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i175,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i175Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i175 s) :
    At e b (i+8) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r8 + addr 144)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i175Step h.live]
  refine ⟨h.same (len := 8) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i111Step {s : Cpu} (h : s.ms = none) :
    X86.step i111 s = ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rax &&& s.regs.get .r11) s.undefBit.1 s.flags)).setReg .q .rax (s.regs.get .rax &&& s.regs.get .r11)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i111,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i111Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i111 s) :
    At e b (i+3) mem ∧ b.regs.get .rax = (s.regs.get .rax &&& s.regs.get .r11) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i111Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i29Step {s : Cpu} (h : s.ms = none) :
    X86.step i29 s = ((s.setFlags (Flags.sub .q (s.regs.get .rcx) (1) s.flags)).setReg .q .rcx (s.regs.get .rcx - (1))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i29,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i29Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i29 s) :
    At e b (i+4) mem ∧ b.regs.get .rcx = (s.regs.get .rcx - (1)) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i29Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hj rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i42Step {s : Cpu} (h : s.ms = none) :
    X86.step i42 s = ((s.setFlags (Flags.sub .q (s.regs.get .r8) (16) s.flags)).setReg .q .r8 (s.regs.get .r8 - (16))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i42,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i42Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i42 s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = (s.regs.get .r8 - (16)) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i42Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i198Step {s : Cpu} (h : s.ms = none) :
    X86.step i198 s = ((s.setFlags (Flags.add .q (s.regs.get .r8) (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r8)) s.flags)).setReg .q .r8 (s.regs.get .r8 + (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r8)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i198,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i198Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i198 s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = (s.regs.get .r8 + (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r8))) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i198Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i202Step {s : Cpu} (h : s.ms = none) :
    X86.step i202 s = ((s.setFlags (Flags.add .q (s.regs.get .r9) (1) s.flags)).setReg .q .r9 (s.regs.get .r9 + (1))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i202,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i202Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i202 s) :
    At e b (i+4) mem ∧ b.regs.get .r9 = (s.regs.get .r9 + (1)) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i202Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i194Step {s : Cpu} (h : s.ms = none) :
    X86.step i194 s = ((s.setFlags (Flags.add .q (s.regs.get .r10) (1) s.flags)).setReg .q .r10 (s.regs.get .r10 + (1))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i194,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i194Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i194 s) :
    At e b (i+4) mem ∧ b.regs.get .r10 = (s.regs.get .r10 + (1)) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i194Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



theorem i189Step {s : Cpu} (h : s.ms = none) :
    X86.step i189 s = (s.writeMem .q (s.regs.get .rdx + s.regs.get .r10 * 8 + addr 24) (s.regs.get .r8)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i189,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i208Step {s : Cpu} (h : s.ms = none) :
    X86.step i208 s = (s.writeMem .q (s.regs.get .rdx + addr 8) 24).setRip (s.rip + 8) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i208,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i216Step {s : Cpu} (h : s.ms = none) :
    X86.step i216 s = (s.writeMem .q (s.regs.get .rdx + addr 16) (s.regs.get .r10)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i216,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
theorem i18Step {s : Cpu} (h : s.ms = none) :
    X86.step i18 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .rcx) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i18,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i18Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i18 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .rcx) s.flags)).flags := by
  rw [hb,i18Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem i33Step {s : Cpu} (h : s.ms = none) :
    X86.step i33 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .rcx) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i33,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i33Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i33 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .rcx) s.flags)).flags := by
  rw [hb,i33Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem i58Step {s : Cpu} (h : s.ms = none) :
    X86.step i58 s = (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.get .rdx)) (s.regs.get .r11) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i58,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i58Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i58 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.get .rdx)) (s.regs.get .r11) s.flags)).flags := by
  rw [hb,i58Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem i70Step {s : Cpu} (h : s.ms = none) :
    X86.step i70 s = (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rsi &&& s.regs.get .rsi) s.undefBit.1 s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i70,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i70Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i70 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rsi &&& s.regs.get .rsi) s.undefBit.1 s.flags)).flags := by
  rw [hb,i70Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem i83Step {s : Cpu} (h : s.ms = none) :
    X86.step i83 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rdi + addr 48)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i83,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i83Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i83 s) :
    At e b (i+4) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rdi + addr 48)) s.flags)).flags := by
  rw [hb,i83Step h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem i100Step {s : Cpu} (h : s.ms = none) :
    X86.step i100 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .r11) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i100,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i100Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i100 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .r11) s.flags)).flags := by
  rw [hb,i100Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem i132Step {s : Cpu} (h : s.ms = none) :
    X86.step i132 s = (s.setFlags (Flags.sub .q (s.regs.get .r9) (s.regs.get .rsi) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i132,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i132Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i132 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .r9) (s.regs.get .rsi) s.flags)).flags := by
  rw [hb,i132Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem i142Step {s : Cpu} (h : s.ms = none) :
    X86.step i142 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rcx)) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i142,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i142Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i142 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rcx)) s.flags)).flags := by
  rw [hb,i142Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem i155Step {s : Cpu} (h : s.ms = none) :
    X86.step i155 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rcx + addr 8)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i155,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i155Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i155 s) :
    At e b (i+4) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rcx + addr 8)) s.flags)).flags := by
  rw [hb,i155Step h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem i169Step {s : Cpu} (h : s.ms = none) :
    X86.step i169 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rcx + addr 16)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i169,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i169Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i169 s) :
    At e b (i+4) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rcx + addr 16)) s.flags)).flags := by
  rw [hb,i169Step h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem i183Step {s : Cpu} (h : s.ms = none) :
    X86.step i183 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rcx + addr 24)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i183,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

theorem i183Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i183 s) :
    At e b (i+4) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rcx + addr 24)) s.flags)).flags := by
  rw [hb,i183Step h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩



theorem jump21 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 21 mem) (ht : t = step i21 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .e s.flags = decide P) :
    At e t (if P then 46 else 23) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 23 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (23) = e.base + addr 46 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (23)) = true := by
    rw [jump]
    exact (img.2 ⟨46,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 46 else e.base+addr 23} := by
    rw [ht,i21,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump23 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 23 mem) (ht : t = step i23 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .a s.flags = decide P) :
    At e t (if P then 235 else 29) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 6 = e.base + addr 29 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (206) = e.base + addr 235 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (206)) = true := by
    rw [jump]
    exact (img.2 ⟨235,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 235 else e.base+addr 29} := by
    rw [ht,i23,step_jcc .a _ h.live (fun _ => canon)]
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
    At e t (if P then 235 else 42) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 6 = e.base + addr 42 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (193) = e.base + addr 235 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (193)) = true := by
    rw [jump]
    exact (img.2 ⟨235,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 235 else e.base+addr 42} := by
    rw [ht,i36,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump61 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 61 mem) (ht : t = step i61 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .b s.flags = decide P) :
    At e t (if P then 241 else 67) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 6 = e.base + addr 67 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (174) = e.base + addr 241 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (174)) = true := by
    rw [jump]
    exact (img.2 ⟨241,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 241 else e.base+addr 67} := by
    rw [ht,i61,step_jcc .b _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump73 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 73 mem) (ht : t = step i73 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .e s.flags = decide P) :
    At e t (if P then 208 else 79) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 6 = e.base + addr 79 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (129) = e.base + addr 208 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (129)) = true := by
    rw [jump]
    exact (img.2 ⟨208,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 208 else e.base+addr 79} := by
    rw [ht,i73,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump87 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 87 mem) (ht : t = step i87 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ae s.flags = decide P) :
    At e t (if P then 223 else 93) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 6 = e.base + addr 93 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (130) = e.base + addr 223 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (130)) = true := by
    rw [jump]
    exact (img.2 ⟨223,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 223 else e.base+addr 93} := by
    rw [ht,i87,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump103 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 103 mem) (ht : t = step i103 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ae s.flags = decide P) :
    At e t (if P then 229 else 105) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 105 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (124) = e.base + addr 229 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (124)) = true := by
    rw [jump]
    exact (img.2 ⟨229,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 229 else e.base+addr 105} := by
    rw [ht,i103,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump135 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 135 mem) (ht : t = step i135 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ae s.flags = decide P) :
    At e t (if P then 208 else 137) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 137 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (71) = e.base + addr 208 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (71)) = true := by
    rw [jump]
    exact (img.2 ⟨208,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 208 else e.base+addr 137} := by
    rw [ht,i135,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump145 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 145 mem) (ht : t = step i145 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 198 else 147) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 147 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (51) = e.base + addr 198 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (51)) = true := by
    rw [jump]
    exact (img.2 ⟨198,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 198 else e.base+addr 147} := by
    rw [ht,i145,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump159 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 159 mem) (ht : t = step i159 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 198 else 161) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 161 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (37) = e.base + addr 198 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (37)) = true := by
    rw [jump]
    exact (img.2 ⟨198,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 198 else e.base+addr 161} := by
    rw [ht,i159,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump173 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 173 mem) (ht : t = step i173 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 198 else 175) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 175 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (23) = e.base + addr 198 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (23)) = true := by
    rw [jump]
    exact (img.2 ⟨198,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 198 else e.base+addr 175} := by
    rw [ht,i173,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump187 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 187 mem) (ht : t = step i187 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 198 else 189) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 189 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (9) = e.base + addr 198 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (9)) = true := by
    rw [jump]
    exact (img.2 ⟨198,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 198 else e.base+addr 189} := by
    rw [ht,i187,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp



theorem jump206 {e : Env} {s t : Cpu} {a : Args} {mem : Mem}
    (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 206 mem)
    (ht : t = step i206 s) : At e t 132 mem ∧ t.regs = s.regs := by
  have loc : s.rip + addr 2 + (-76) = e.base + addr 132 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have canon : canonical (s.rip + addr 2 + (-76)) = true := by
    rw [loc];exact (img.2 ⟨132,by rw [bodySize];unfold lengthOf;decide⟩).1
  rw [ht,i206,step_jmp_rel (-76) h.live canon,loc]
  exact ⟨⟨h.live,rfl,h.memory,h.regs,h.direction,h.fp⟩,rfl⟩



theorem i67Step {s : Cpu} (h : s.ms = none) :
    X86.step i67 s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .r10 (0)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i67,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

theorem i67Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i67 s) :
    At e b (i+3) mem ∧ b.regs.get .r10 = (0) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i67Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | contradiction | rfl
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


theorem i129Step {s : Cpu} (h : s.ms = none) :
    X86.step i129 s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .r9 (0)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i129,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

theorem i129Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i129 s) :
    At e b (i+3) mem ∧ b.regs.get .r9 = (0) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i129Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | contradiction | rfl
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem i220Step {s : Cpu} (h : s.ms = none) :
    X86.step zeroStatus s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,zeroStatus,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

theorem i220Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = (0) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i220Step h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | contradiction | rfl
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem i4Step {s : Cpu} (p : Preset) (h : s.ms = none) :
    let b := step (i4 p) s
    b.ms = none ∧ b.rip = s.rip + 4 ∧ b.mem = s.mem ∧
    (∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g) ∧ b.flags.df = s.flags.df ∧
    floatingState b = floatingState s ∧ b.regs.get .rcx = s.regs.get .rcx >>> log2SlotsPerEpoch p := by
  intro b
  unfold b i4
  rw [step_shift_reg_nonzero .shr .q .rcx _ (show Live s from h) (by cases p <;> decide)]
  refine ⟨h,rfl,rfl,?_,rfl,rfl,?_⟩
  · intro g hg;cases g <;> first | rfl | exact (hg rfl).elim
  · cases p <;> simp [log2SlotsPerEpoch,Value.writeView,trunc_q,getReg_q,
      Regs.get_set_same,show Flags.shiftCount .q 5#8 = 5 from rfl,show Flags.shiftCount .q 3#8 = 3 from rfl]


theorem i4Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i4 p) s) :
    At e b (i+4) mem ∧ b.regs.get .rcx = s.regs.get .rcx >>> log2SlotsPerEpoch p ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb]
  obtain ⟨live,pc,mem,keep,df,fp,set⟩ := i4Step p h.live
  exact ⟨h.same (len := 4) live pc mem (fun g _ _ _ _ _ _ hg _ _ => keep g hg) df fp,set,keep⟩




theorem i79Step {s : Cpu} (p : Preset) (h : s.ms = none) :
    let b := step (i79 p) s
    b.ms = none ∧ b.rip = s.rip + 4 ∧ b.mem = s.mem ∧
    (∀ g, g ≠ .rax → b.regs.get g = s.regs.get g) ∧ b.flags.df = s.flags.df ∧
    floatingState b = floatingState s ∧ b.regs.get .rax = s.regs.get .rax <<< log2SlotsPerEpoch p := by
  intro b
  unfold b i79
  rw [step_shift_reg_nonzero .shl .q .rax _ (show Live s from h) (by cases p <;> decide)]
  refine ⟨h,rfl,rfl,?_,rfl,rfl,?_⟩
  · intro g hg;cases g <;> first | rfl | exact (hg rfl).elim
  · cases p <;> simp [log2SlotsPerEpoch,Value.writeView,trunc_q,getReg_q,
      Regs.get_set_same,show Flags.shiftCount .q 5#8 = 5 from rfl,show Flags.shiftCount .q 3#8 = 3 from rfl]


theorem i79Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i79 p) s) :
    At e b (i+4) mem ∧ b.regs.get .rax = s.regs.get .rax <<< log2SlotsPerEpoch p ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb]
  obtain ⟨live,pc,mem,keep,df,fp,set⟩ := i79Step p h.live
  exact ⟨h.same (len := 4) live pc mem (fun g hg _ _ _ _ _ _ _ _ => keep g hg) df fp,set,keep⟩




theorem i114Step {s : Cpu}  (h : s.ms = none) :
    let b := step i114 s
    b.ms = none ∧ b.rip = s.rip + 4 ∧ b.mem = s.mem ∧
    (∀ g, g ≠ .rax → b.regs.get g = s.regs.get g) ∧ b.flags.df = s.flags.df ∧
    floatingState b = floatingState s ∧ b.regs.get .rax = s.regs.get .rax <<< 5 := by
  intro b
  unfold b i114
  rw [step_shift_reg_nonzero .shl .q .rax _ (show Live s from h) (by decide)]
  refine ⟨h,rfl,rfl,?_,rfl,rfl,?_⟩
  · intro g hg;cases g <;> first | rfl | exact (hg rfl).elim
  · simp [log2SlotsPerEpoch,Value.writeView,trunc_q,getReg_q,
      Regs.get_set_same,show Flags.shiftCount .q 5#8 = 5 from rfl,show Flags.shiftCount .q 3#8 = 3 from rfl]


theorem i114Write  {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i114 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = s.regs.get .rax <<< 5 ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb]
  obtain ⟨live,pc,mem,keep,df,fp,set⟩ := i114Step h.live
  exact ⟨h.same (len := 4) live pc mem (fun g hg _ _ _ _ _ _ _ _ => keep g hg) df fp,set,keep⟩





def doneLog (e : Env) : Log := (e.base+addr 208,i208) :: (e.base+addr 216,i216) :: (e.base+addr 220,zeroStatus) :: (e.base+addr 222,returnInstr) :: []
def doneData (e : Env) (a : Args) : List DataAccess :=
  ⟨true,addr (a.out+8),8⟩ :: ⟨true,addr (a.out+16),8⟩ :: returnData e
def badLog (e : Env) : Log := (e.base+addr 241,i241) :: (e.base+addr 246,returnInstr) :: []
def invalidLog (e : Env) : Log := (e.base+addr 235,i235) :: (e.base+addr 240,returnInstr) :: []
def lateLog (e : Env) : Log := (e.base+addr 223,i223) :: (e.base+addr 228,returnInstr) :: []
def overLog (e : Env) : Log := (e.base+addr 229,i229) :: (e.base+addr 234,returnInstr) :: []
def advanceLog (e : Env) (tail : Log) := (e.base+addr 198,i198) :: (e.base+addr 202,i202) :: (e.base+addr 206,i206) :: tail
def advanceData (a : Args) (i : Nat) (xs : List DataAccess) := ⟨false,addr (cursor a i),8⟩ :: xs
def putLog (e : Env) (tail : Log) := (e.base+addr 189,i189) :: (e.base+addr 194,i194) :: advanceLog e tail
def putData (m : Memory) (a : Args) (i : Nat) (xs : List DataAccess) :=
  ⟨true,addr (cell a (used m a i)),8⟩ :: advanceData a i xs
def test3Log (e : Env) (m : Memory) (a : Args) (i : Nat) (tail : Log) :=
  (e.base+addr 175,i175) :: (e.base+addr 183,i183) :: (e.base+addr 187,i187) :: (if left m a i 24 = right m a 24 then putLog e tail else advanceLog e tail)
def test3Data (m : Memory) (a : Args) (i : Nat) (xs : List DataAccess) :=
  ⟨false,addr (cursor a i+144),8⟩ :: ⟨false,addr (rootAt a+24),8⟩ ::
    (if left m a i 24 = right m a 24 then putData m a i xs else advanceData a i xs)
def test2Log (e : Env) (m : Memory) (a : Args) (i : Nat) (tail : Log) :=
  (e.base+addr 161,i161) :: (e.base+addr 169,i169) :: (e.base+addr 173,i173) :: (if left m a i 16 = right m a 16 then test3Log e m a i tail else advanceLog e tail)
def test2Data (m : Memory) (a : Args) (i : Nat) (xs : List DataAccess) :=
  ⟨false,addr (cursor a i+136),8⟩ :: ⟨false,addr (rootAt a+16),8⟩ ::
    (if left m a i 16 = right m a 16 then test3Data m a i xs else advanceData a i xs)
def test1Log (e : Env) (m : Memory) (a : Args) (i : Nat) (tail : Log) :=
  (e.base+addr 147,i147) :: (e.base+addr 155,i155) :: (e.base+addr 159,i159) :: (if left m a i 8 = right m a 8 then test2Log e m a i tail else advanceLog e tail)
def test1Data (m : Memory) (a : Args) (i : Nat) (xs : List DataAccess) :=
  ⟨false,addr (cursor a i+128),8⟩ :: ⟨false,addr (rootAt a+8),8⟩ ::
    (if left m a i 8 = right m a 8 then test2Data m a i xs else advanceData a i xs)
def test0Log (e : Env) (m : Memory) (a : Args) (i : Nat) (tail : Log) :=
  (e.base+addr 137,i137) :: (e.base+addr 142,i142) :: (e.base+addr 145,i145) :: (if left m a i 0 = right m a 0 then test1Log e m a i tail else advanceLog e tail)
def test0Data (m : Memory) (a : Args) (i : Nat) (xs : List DataAccess) :=
  ⟨false,addr (cursor a i+120),8⟩ :: ⟨false,addr (rootAt a+0),8⟩ ::
    (if left m a i 0 = right m a 0 then test1Data m a i xs else advanceData a i xs)

def loopLog (e : Env) (m : Memory) (a : Args) (i : Nat) : Nat → Log
  | 0 => (e.base+addr 132,i132) :: (e.base+addr 135,i135) :: doneLog e
  | n+1 => (e.base+addr 132,i132) :: (e.base+addr 135,i135) :: test0Log e m a i (loopLog e m a (i+1) n)
def loopData (e : Env) (m : Memory) (a : Args) (i : Nat) : Nat → List DataAccess
  | 0 => doneData e a
  | n+1 => test0Data m a i (loopData e m a (i+1) n)
def rootLog (e : Env) (m : Memory) (a : Args) : Log :=
  (e.base+addr 79,(i79 (shape a))) :: (e.base+addr 83,i83) :: (e.base+addr 87,i87) :: (if first a < a.slot.toNat then
    (e.base+addr 93,(i93 (shape a))) :: (e.base+addr 100,i100) :: (e.base+addr 103,i103) :: (if first a+hist a < 2^64 then (e.base+addr 105,(i105 (shape a))) :: (e.base+addr 111,i111) :: (e.base+addr 114,i114) :: (e.base+addr 118,i118) :: (e.base+addr 126,i126) :: (e.base+addr 129,i129) :: loopLog e m a 0 a.count
      else overLog e) else lateLog e)
def rootData (e : Env) (m : Memory) (a : Args) : List DataAccess :=
  ⟨false,addr (a.state+48),8⟩ :: (if first a < a.slot.toNat then
    (if first a+hist a < 2^64 then ⟨false,addr (headAt a),8⟩ :: loopData e m a 0 a.count
      else returnData e) else returnData e)
def roomLog (e : Env) (m : Memory) (a : Args) : Log :=
  (e.base+addr 67,i67) :: (e.base+addr 70,i70) :: (e.base+addr 73,i73) :: (if a.count = 0 then doneLog e else rootLog e m a)
def roomData (e : Env) (m : Memory) (a : Args) : List DataAccess :=
  if a.count = 0 then doneData e a else rootData e m a
def selectedLog (e : Env) (m : Memory) (a : Args) : Log :=
  (e.base+addr 46,i46) :: (e.base+addr 50,i50) :: (e.base+addr 58,i58) :: (e.base+addr 61,i61) :: (if a.room < need a then badLog e else roomLog e m a)
def selectedData (e : Env) (m : Memory) (a : Args) : List DataAccess :=
  ⟨false,addr (headAt a+8),8⟩ :: ⟨false,addr a.out,8⟩ ::
    (if a.room < need a then returnData e else roomData e m a)
def olderLog (e : Env) (m : Memory) (a : Args) : Log :=
  (e.base+addr 23,i23) :: (if current a < a.query.toNat then invalidLog e else
    (e.base+addr 29,i29) :: (e.base+addr 33,i33) :: (e.base+addr 36,i36) :: (if a.query.toNat = prev a then (e.base+addr 42,i42) :: selectedLog e m a else invalidLog e))
def trace (e : Env) (m : Memory) (a : Args) : Log :=
  (e.base+addr 0,i0) :: (e.base+addr 4,(i4 (shape a))) :: (e.base+addr 8,i8) :: (e.base+addr 11,(i11 (shape a))) :: (e.base+addr 18,i18) :: (e.base+addr 21,i21) :: (if a.query.toNat = current a then selectedLog e m a else olderLog e m a)
def accesses (e : Env) (m : Memory) (a : Args) : List DataAccess :=
  ⟨false,addr (a.state+48),8⟩ :: ⟨false,addr a.epoch,8⟩ ::
    (if a.query.toNat = prev a ∨ a.query.toNat = current a then selectedData e m a else returnData e)

structure Loop (m : Memory) (a : Args) (i : Nat) (s : Cpu) : Prop where
  src : s.regs.get .rdi = addr a.state
  dst : s.regs.get .rdx = addr a.out
  count : s.regs.get .rsi = addr a.count
  cur : s.regs.get .r8 = addr (pos a i)
  idx : s.regs.get .r9 = addr i
  root : s.regs.get .rcx = addr (rootAt a)
  num : s.regs.get .r10 = addr (used m a i)

theorem finish {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (ok : Recent a) (cap : need a ≤ a.room) (good : Good a)
    {mem : Mem} (img208 : bytesLoaded (imageBytes (shape a)) e.base mem)
    (h : Scanned m a a.count mem.read)
    (s208 : Cpu) (H208 : At e s208 208 mem) (dest : s208.regs.get .rdx = addr a.out)
    (num : s208.regs.get .r10 = addr (used m a a.count)) :
    Runs e m a s208 (doneLog e) (doneData e a) := by
  have hb := he.bounds
  have room : 24+8*a.count ≤ a.room := cap
  have hu := usedBound m a a.count
  rw [← H208.memory] at img208 h
  obtain ⟨s216,eq208⟩ : ∃ t, t = step i208 s208 := ⟨_,rfl⟩
  have loc208 : s208.regs.get .rdx + addr (8) = addr (a.out+8) := by rw [dest,← BitVec.ofNat_add]
  have obs208 : accessOf i208 s208 = [⟨true,addr (a.out+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i208,Ea.addr,Ea.offset] <;> simpa [addr] using loc208
  have regs208 : s216.regs = s208.regs := by rw [eq208,i208Step H208.live];rfl
  have H216 : At e s216 216 s216.mem := by
    rw [eq208,i208Step H208.live]
    exact ⟨H208.live,by rw [Cpu.setRip_rip,H208.pc,BitVec.add_assoc];cases a.preset <;> rfl,rfl,H208.regs,H208.direction,H208.fp⟩
  have mem208 : s216.mem = s208.mem.writeSize .q (addr (a.out+8)) (addr (24)) := by
    rw [eq208,i208Step H208.live,loc208] <;> rfl
  obtain ⟨img216,w208⟩ := write ha img208 (a.out+8) (24) (by unfold Fits;omega)
    (by decide) (by intro q hq;refine ⟨⟨ok,cap,good⟩,?_⟩;unfold Within at *;omega)
  rw [← mem208] at img216 w208
  obtain ⟨s220,eq216⟩ : ∃ t, t = step i216 s216 := ⟨_,rfl⟩
  have loc216 : s216.regs.get .rdx + addr (16) = addr (a.out+16) := by rw [regs208,dest,← BitVec.ofNat_add]
  have obs216 : accessOf i216 s216 = [⟨true,addr (a.out+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i216,Ea.addr,Ea.offset] <;> simpa [addr] using loc216
  have val216 : s216.regs.get .r10 = addr (used m a a.count) := by rw [regs208,num]
  have regs216 : s220.regs = s216.regs := by rw [eq216,i216Step H216.live];rfl
  have H220 : At e s220 220 s220.mem := by
    rw [eq216,i216Step H216.live]
    exact ⟨H216.live,by rw [Cpu.setRip_rip,H216.pc,BitVec.add_assoc];cases a.preset <;> rfl,rfl,H216.regs,H216.direction,H216.fp⟩
  have mem216 : s220.mem = s216.mem.writeSize .q (addr (a.out+16)) (addr (used m a a.count)) := by
    rw [eq216,i216Step H216.live,loc216,val216] <;> rfl
  obtain ⟨img220,w216⟩ := write ha img216 (a.out+16) (used m a a.count) (by unfold Fits;omega)
    (by omega) (by intro q hq;refine ⟨⟨ok,cap,good⟩,?_⟩;unfold Within at *;omega)
  rw [← mem216] at img220 w216
  obtain ⟨s222,eq220⟩ : ∃ t, t = step zeroStatus s220 := ⟨_,rfl⟩
  obtain ⟨H222,set220,keep220⟩ := i220Write H220 eq220
  have rest := done he ha 222 (by cases shape a <;> decide) (by cases shape a <;> decide) _ H222 img220 (by rw [set220];exact h.finish he ok cap good w208 w216)
  have run220 := prepend ha H220 img220 (op := zeroStatus) (by cases shape a <;> decide) (by cases shape a <;> decide) eq220 rfl rfl rfl (items := []) rfl rest
  have run216 := prepend ha H216 img216 (op := i216) (by cases shape a <;> decide) (by cases shape a <;> decide) eq216 rfl rfl rfl obs216 run220
  have run208 := prepend ha H208 img208 (op := i208) (by cases shape a <;> decide) (by cases shape a <;> decide) eq208 rfl rfl rfl obs208 run216
  exact run208

theorem advance {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (_ok : Recent a) (cap : need a ≤ a.room) (_good : Good a) {i : Nat} (hi : i < a.count)
    {tail : Log} {xs : List DataAccess}
    (cont : ∀ mem : Mem, bytesLoaded (imageBytes (shape a)) e.base mem → Scanned m a (i+1) mem.read →
      ∀ s, At e s 132 mem → Loop m a (i+1) s → Runs e m a s tail xs)
    {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem)
    (h : Scanned m a (i+1) mem.read)
    (s198 : Cpu) (H198 : At e s198 198 mem)
    (src : s198.regs.get .rdi = addr a.state) (dst : s198.regs.get .rdx = addr a.out)
    (count : s198.regs.get .rsi = addr a.count) (cur : s198.regs.get .r8 = addr (pos a i))
    (idx : s198.regs.get .r9 = addr i) (root : s198.regs.get .rcx = addr (rootAt a))
    (num : s198.regs.get .r10 = addr (used m a (i+1))) :
    Runs e m a s198 (advanceLog e tail) (advanceData a i xs) := by
  have hb := he.bounds
  have hc := he.range hi
  obtain ⟨s202,eq198⟩ : ∃ t, t = step i198 s198 := ⟨_,rfl⟩
  obtain ⟨H202,set198,keep198⟩ := i198Write H198 eq198
  obtain ⟨s206,eq202⟩ : ∃ t, t = step i202 s202 := ⟨_,rfl⟩
  obtain ⟨H206,set202,keep202⟩ := i202Write H202 eq202
  obtain ⟨s208,eq206⟩ : ∃ t, t = step i206 s206 := ⟨_,rfl⟩
  obtain ⟨H208,regs206⟩ := jump206 img H206 eq206
  have loc198 : s198.regs.get .rdi + s198.regs.get .r8 = addr (cursor a i) := by
    rw [src,cur,← BitVec.ofNat_add];rfl
  have obs198 : accessOf i198 s198 = [⟨false,addr (cursor a i),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i198,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc198
  have next : s208.regs.get .r8 = addr (pos a (i+1)) := by
    rw [regs206,keep202 _ (by decide),set198,loc198,H198.memory,
      readSize_q_eq_ofNat_u64At _ mem.read _ (fun _ => rfl) (by unfold Fits;omega),
      h.next he cap hi,cur,← BitVec.ofNat_add,hc.2.2]
  have inc : s208.regs.get .r9 = addr (i+1) := by
    rw [regs206,set202,keep198 _ (by decide),idx];unfold addr;rw [BitVec.ofNat_add];rfl
  have rest := cont _ img h _ H208 ⟨by rw [regs206,keep202 .rdi (by decide),keep198 .rdi (by decide),src],by rw [regs206,keep202 .rdx (by decide),keep198 .rdx (by decide),dst],by rw [regs206,keep202 .rsi (by decide),keep198 .rsi (by decide),count],next,inc,by rw [regs206,keep202 .rcx (by decide),keep198 .rcx (by decide),root],by rw [regs206,keep202 .r10 (by decide),keep198 .r10 (by decide),num]⟩
  have run206 := prepend ha H206 (by rw [H206.memory];exact img) (op := i206) (by cases shape a <;> decide) (by cases shape a <;> decide) eq206 rfl rfl rfl (items := []) rfl rest
  have run202 := prepend ha H202 (by rw [H202.memory];exact img) (op := i202) (by cases shape a <;> decide) (by cases shape a <;> decide) eq202 rfl rfl rfl (items := []) rfl run206
  have run198 := prepend ha H198 (by rw [H198.memory];exact img) (op := i198) (by cases shape a <;> decide) (by cases shape a <;> decide) eq198 rfl rfl rfl obs198 run202
  exact run198

theorem emit {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (ok : Recent a) (cap : need a ≤ a.room) (good : Good a) {i : Nat} (hi : i < a.count)
    {tail : Log} {xs : List DataAccess}
    (cont : ∀ mem : Mem, bytesLoaded (imageBytes (shape a)) e.base mem → Scanned m a (i+1) mem.read →
      ∀ s, At e s 132 mem → Loop m a (i+1) s → Runs e m a s tail xs)
    {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem)
    (h : Scanned m a i mem.read)
    (s189 : Cpu) (H189 : At e s189 189 mem) (l : Loop m a i s189)
    (yes : selected m a i = true) :
    Runs e m a s189 (putLog e tail) (putData m a i xs) := by
  have hb := he.bounds
  have hn := usedBound m a i
  have hc := he.range hi
  have ps : pos a i < 2^64 := by unfold cursor at hc;omega
  have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
  obtain ⟨s194,eq189⟩ : ∃ t, t = step i189 s189 := ⟨_,rfl⟩
  have loc189 : s189.regs.get .rdx + s189.regs.get .r10 * 8 + addr 24 = addr (cell a (used m a i)) := by
    rw [l.dst,l.num,show cell a (used m a i) = a.out+used m a i*8+24 by unfold cell;omega]
    unfold addr;rw [BitVec.ofNat_add,BitVec.ofNat_add,BitVec.ofNat_mul];rfl
  have obs189 : accessOf i189 s189 = [⟨true,addr (cell a (used m a i)),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i189,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
    <;> simpa [addr] using loc189
  have regs189 : s194.regs = s189.regs := by rw [eq189,i189Step H189.live];rfl
  have H194 : At e s194 194 s194.mem := by
    rw [eq189,i189Step H189.live]
    exact ⟨H189.live,by rw [Cpu.setRip_rip,H189.pc,BitVec.add_assoc];rfl,rfl,H189.regs,H189.direction,H189.fp⟩
  have mem189 : s194.mem = mem.writeSize .q (addr (cell a (used m a i))) (addr (pos a i)) := by
    rw [eq189,i189Step H189.live,loc189,l.cur,← H189.memory] <;> rfl
  obtain ⟨img194,w189⟩ := write ha img (cell a (used m a i)) (pos a i) (by unfold Fits cell;omega)
    ps (fun _ hq => writableCell (m := m) ok good cap hi hq)
  rw [← mem189] at img194 w189
  obtain ⟨s198,eq194⟩ : ∃ t, t = step i194 s194 := ⟨_,rfl⟩
  obtain ⟨H198,set194,keep194⟩ := i194Write H194 eq194
  have num : s198.regs.get .r10 = addr (used m a (i+1)) := by
    rw [set194,regs189,l.num,usedNext yes];unfold addr;rw [BitVec.ofNat_add];rfl
  have rest := advance he ha ok cap good hi cont img194 (h.push he cap hi yes w189) _ H198
    (by rw [keep194 .rdi (by decide),regs189,l.src])
    (by rw [keep194 .rdx (by decide),regs189,l.dst])
    (by rw [keep194 .rsi (by decide),regs189,l.count])
    (by rw [keep194 .r8 (by decide),regs189,l.cur])
    (by rw [keep194 .r9 (by decide),regs189,l.idx])
    (by rw [keep194 .rcx (by decide),regs189,l.root]) num
  have run194 := prepend ha H194 img194 (op := i194) (by cases shape a <;> decide) (by cases shape a <;> decide) eq194 rfl rfl rfl (items := []) rfl rest
  have run189 := prepend ha H189 (by rw [H189.memory];exact img) (op := i189) (by cases shape a <;> decide) (by cases shape a <;> decide) eq189 rfl rfl rfl obs189 run194
  exact run189

theorem field3 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (ok : Recent a) (cap : need a ≤ a.room) (good : Good a) {i : Nat} (hi : i < a.count)
    {tail : Log} {xs : List DataAccess}
    (cont : ∀ mem : Mem, bytesLoaded (imageBytes (shape a)) e.base mem → Scanned m a (i+1) mem.read →
      ∀ s, At e s 132 mem → Loop m a (i+1) s → Runs e m a s tail xs)
    {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem)
    (h : Scanned m a i mem.read)
    (s175 : Cpu) (H175 : At e s175 175 mem) (l : Loop m a i s175) (w0 : left m a i 0 = right m a 0) (w1 : left m a i 8 = right m a 8) (w2 : left m a i 16 = right m a 16) :
    Runs e m a s175 (test3Log e m a i tail) (test3Data m a i xs) := by
  have hb := he.bounds
  have hc := he.range hi
  have hr := rootRange he
  have pair := h.fields he cap hi 24 (by decide)
  obtain ⟨s183,eq175⟩ : ∃ t, t = step i175 s175 := ⟨_,rfl⟩
  obtain ⟨H183,set175,keep175⟩ := i175Write H175 eq175
  obtain ⟨s187,eq183⟩ : ∃ t, t = step i183 s183 := ⟨_,rfl⟩
  obtain ⟨H187,regs183,flags183⟩ := i183Write H183 eq183
  obtain ⟨s189,eq187⟩ : ∃ t, t = step i187 s187 := ⟨_,rfl⟩
  have loc175 : s175.regs.get .rdi + s175.regs.get .r8 + addr 144 = addr (cursor a i+144) := by
    rw [l.src,l.cur,← BitVec.ofNat_add,← BitVec.ofNat_add];rfl
  have loc183 : s183.regs.get .rcx + addr 24 = addr (rootAt a+24) := by
    rw [keep175 _ (by decide),l.root,← BitVec.ofNat_add]
  have obs175 : accessOf i175 s175 = [⟨false,addr (cursor a i+144),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i175,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc175
  have obs183 : accessOf i183 s183 = [⟨false,addr (rootAt a+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i183,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc183
  have cmp : Cc.eval .ne s187.flags = decide (¬(left m a i 24 = right m a 24)) := by
    rw [flags183];simp only [Cpu.setFlags,neFlag,set175,loc175,loc183,H175.memory,H183.memory]
    rw [readSize_q_eq_ofNat_u64At _ mem.read _ (fun _ => rfl) (by unfold Fits;omega),
      readSize_q_eq_ofNat_u64At _ mem.read _ (fun _ => rfl) (by unfold Fits;omega)]
    rw [show u64At mem.read (cursor a i+144) = left m a i 24 from pair.1,pair.2]
    simp only [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show left m a i 24 < 2^64 from GetCurrentEpoch.u64At_lt ..),
      Nat.mod_eq_of_lt (show right m a 24 < 2^64 from GetCurrentEpoch.u64At_lt ..),decide_not]
  obtain ⟨H189,regs187⟩ := jump187 ha img H187 eq187 _ cmp
  simp only [ite_not] at H189
  have keep : Loop m a i s189 := ⟨by rw [regs187,regs183,keep175 .rdi (by decide),l.src],by rw [regs187,regs183,keep175 .rdx (by decide),l.dst],by rw [regs187,regs183,keep175 .rsi (by decide),l.count],by rw [regs187,regs183,keep175 .r8 (by decide),l.cur],by rw [regs187,regs183,keep175 .r9 (by decide),l.idx],by rw [regs187,regs183,keep175 .rcx (by decide),l.root],by rw [regs187,regs183,keep175 .r10 (by decide),l.num]⟩
  have rest : Runs e m a s189 (if left m a i 24 = right m a 24 then putLog e tail else advanceLog e tail)
      (if left m a i 24 = right m a 24 then putData m a i xs else advanceData a i xs) := by
    by_cases eq : left m a i 24 = right m a 24
    · simp only [ite_eq_left eq] at H189 ⊢
      exact emit he ha ok cap good hi cont img h _ H189 keep (by simp [selected,w0,w1,w2,eq])
    · simp only [ite_eq_right eq] at H189 ⊢
      have no : selected m a i = false := by simp [selected,eq]
      exact advance he ha ok cap good hi cont img (h.skip no) _ H189
        keep.src keep.dst keep.count keep.cur keep.idx keep.root (by rw [usedSame no,keep.num])
  have run187 := prepend ha H187 (by rw [H187.memory];exact img) (op := i187) (by cases shape a <;> decide) (by cases shape a <;> decide) eq187 rfl rfl rfl (items := []) rfl rest
  have run183 := prepend ha H183 (by rw [H183.memory];exact img) (op := i183) (by cases shape a <;> decide) (by cases shape a <;> decide) eq183 rfl rfl rfl obs183 run187
  have run175 := prepend ha H175 (by rw [H175.memory];exact img) (op := i175) (by cases shape a <;> decide) (by cases shape a <;> decide) eq175 rfl rfl rfl obs175 run183
  exact run175

theorem field2 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (ok : Recent a) (cap : need a ≤ a.room) (good : Good a) {i : Nat} (hi : i < a.count)
    {tail : Log} {xs : List DataAccess}
    (cont : ∀ mem : Mem, bytesLoaded (imageBytes (shape a)) e.base mem → Scanned m a (i+1) mem.read →
      ∀ s, At e s 132 mem → Loop m a (i+1) s → Runs e m a s tail xs)
    {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem)
    (h : Scanned m a i mem.read)
    (s161 : Cpu) (H161 : At e s161 161 mem) (l : Loop m a i s161) (w0 : left m a i 0 = right m a 0) (w1 : left m a i 8 = right m a 8) :
    Runs e m a s161 (test2Log e m a i tail) (test2Data m a i xs) := by
  have hb := he.bounds
  have hc := he.range hi
  have hr := rootRange he
  have pair := h.fields he cap hi 16 (by decide)
  obtain ⟨s169,eq161⟩ : ∃ t, t = step i161 s161 := ⟨_,rfl⟩
  obtain ⟨H169,set161,keep161⟩ := i161Write H161 eq161
  obtain ⟨s173,eq169⟩ : ∃ t, t = step i169 s169 := ⟨_,rfl⟩
  obtain ⟨H173,regs169,flags169⟩ := i169Write H169 eq169
  obtain ⟨s175,eq173⟩ : ∃ t, t = step i173 s173 := ⟨_,rfl⟩
  have loc161 : s161.regs.get .rdi + s161.regs.get .r8 + addr 136 = addr (cursor a i+136) := by
    rw [l.src,l.cur,← BitVec.ofNat_add,← BitVec.ofNat_add];rfl
  have loc169 : s169.regs.get .rcx + addr 16 = addr (rootAt a+16) := by
    rw [keep161 _ (by decide),l.root,← BitVec.ofNat_add]
  have obs161 : accessOf i161 s161 = [⟨false,addr (cursor a i+136),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i161,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc161
  have obs169 : accessOf i169 s169 = [⟨false,addr (rootAt a+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i169,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc169
  have cmp : Cc.eval .ne s173.flags = decide (¬(left m a i 16 = right m a 16)) := by
    rw [flags169];simp only [Cpu.setFlags,neFlag,set161,loc161,loc169,H161.memory,H169.memory]
    rw [readSize_q_eq_ofNat_u64At _ mem.read _ (fun _ => rfl) (by unfold Fits;omega),
      readSize_q_eq_ofNat_u64At _ mem.read _ (fun _ => rfl) (by unfold Fits;omega)]
    rw [show u64At mem.read (cursor a i+136) = left m a i 16 from pair.1,pair.2]
    simp only [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show left m a i 16 < 2^64 from GetCurrentEpoch.u64At_lt ..),
      Nat.mod_eq_of_lt (show right m a 16 < 2^64 from GetCurrentEpoch.u64At_lt ..),decide_not]
  obtain ⟨H175,regs173⟩ := jump173 ha img H173 eq173 _ cmp
  simp only [ite_not] at H175
  have keep : Loop m a i s175 := ⟨by rw [regs173,regs169,keep161 .rdi (by decide),l.src],by rw [regs173,regs169,keep161 .rdx (by decide),l.dst],by rw [regs173,regs169,keep161 .rsi (by decide),l.count],by rw [regs173,regs169,keep161 .r8 (by decide),l.cur],by rw [regs173,regs169,keep161 .r9 (by decide),l.idx],by rw [regs173,regs169,keep161 .rcx (by decide),l.root],by rw [regs173,regs169,keep161 .r10 (by decide),l.num]⟩
  have rest : Runs e m a s175 (if left m a i 16 = right m a 16 then test3Log e m a i tail else advanceLog e tail)
      (if left m a i 16 = right m a 16 then test3Data m a i xs else advanceData a i xs) := by
    by_cases eq : left m a i 16 = right m a 16
    · simp only [ite_eq_left eq] at H175 ⊢
      exact field3 he ha ok cap good hi cont img h _ H175 keep w0 w1 eq
    · simp only [ite_eq_right eq] at H175 ⊢
      have no : selected m a i = false := by simp [selected,eq]
      exact advance he ha ok cap good hi cont img (h.skip no) _ H175
        keep.src keep.dst keep.count keep.cur keep.idx keep.root (by rw [usedSame no,keep.num])
  have run173 := prepend ha H173 (by rw [H173.memory];exact img) (op := i173) (by cases shape a <;> decide) (by cases shape a <;> decide) eq173 rfl rfl rfl (items := []) rfl rest
  have run169 := prepend ha H169 (by rw [H169.memory];exact img) (op := i169) (by cases shape a <;> decide) (by cases shape a <;> decide) eq169 rfl rfl rfl obs169 run173
  have run161 := prepend ha H161 (by rw [H161.memory];exact img) (op := i161) (by cases shape a <;> decide) (by cases shape a <;> decide) eq161 rfl rfl rfl obs161 run169
  exact run161

theorem field1 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (ok : Recent a) (cap : need a ≤ a.room) (good : Good a) {i : Nat} (hi : i < a.count)
    {tail : Log} {xs : List DataAccess}
    (cont : ∀ mem : Mem, bytesLoaded (imageBytes (shape a)) e.base mem → Scanned m a (i+1) mem.read →
      ∀ s, At e s 132 mem → Loop m a (i+1) s → Runs e m a s tail xs)
    {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem)
    (h : Scanned m a i mem.read)
    (s147 : Cpu) (H147 : At e s147 147 mem) (l : Loop m a i s147) (w0 : left m a i 0 = right m a 0) :
    Runs e m a s147 (test1Log e m a i tail) (test1Data m a i xs) := by
  have hb := he.bounds
  have hc := he.range hi
  have hr := rootRange he
  have pair := h.fields he cap hi 8 (by decide)
  obtain ⟨s155,eq147⟩ : ∃ t, t = step i147 s147 := ⟨_,rfl⟩
  obtain ⟨H155,set147,keep147⟩ := i147Write H147 eq147
  obtain ⟨s159,eq155⟩ : ∃ t, t = step i155 s155 := ⟨_,rfl⟩
  obtain ⟨H159,regs155,flags155⟩ := i155Write H155 eq155
  obtain ⟨s161,eq159⟩ : ∃ t, t = step i159 s159 := ⟨_,rfl⟩
  have loc147 : s147.regs.get .rdi + s147.regs.get .r8 + addr 128 = addr (cursor a i+128) := by
    rw [l.src,l.cur,← BitVec.ofNat_add,← BitVec.ofNat_add];rfl
  have loc155 : s155.regs.get .rcx + addr 8 = addr (rootAt a+8) := by
    rw [keep147 _ (by decide),l.root,← BitVec.ofNat_add]
  have obs147 : accessOf i147 s147 = [⟨false,addr (cursor a i+128),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i147,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc147
  have obs155 : accessOf i155 s155 = [⟨false,addr (rootAt a+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i155,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc155
  have cmp : Cc.eval .ne s159.flags = decide (¬(left m a i 8 = right m a 8)) := by
    rw [flags155];simp only [Cpu.setFlags,neFlag,set147,loc147,loc155,H147.memory,H155.memory]
    rw [readSize_q_eq_ofNat_u64At _ mem.read _ (fun _ => rfl) (by unfold Fits;omega),
      readSize_q_eq_ofNat_u64At _ mem.read _ (fun _ => rfl) (by unfold Fits;omega)]
    rw [show u64At mem.read (cursor a i+128) = left m a i 8 from pair.1,pair.2]
    simp only [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show left m a i 8 < 2^64 from GetCurrentEpoch.u64At_lt ..),
      Nat.mod_eq_of_lt (show right m a 8 < 2^64 from GetCurrentEpoch.u64At_lt ..),decide_not]
  obtain ⟨H161,regs159⟩ := jump159 ha img H159 eq159 _ cmp
  simp only [ite_not] at H161
  have keep : Loop m a i s161 := ⟨by rw [regs159,regs155,keep147 .rdi (by decide),l.src],by rw [regs159,regs155,keep147 .rdx (by decide),l.dst],by rw [regs159,regs155,keep147 .rsi (by decide),l.count],by rw [regs159,regs155,keep147 .r8 (by decide),l.cur],by rw [regs159,regs155,keep147 .r9 (by decide),l.idx],by rw [regs159,regs155,keep147 .rcx (by decide),l.root],by rw [regs159,regs155,keep147 .r10 (by decide),l.num]⟩
  have rest : Runs e m a s161 (if left m a i 8 = right m a 8 then test2Log e m a i tail else advanceLog e tail)
      (if left m a i 8 = right m a 8 then test2Data m a i xs else advanceData a i xs) := by
    by_cases eq : left m a i 8 = right m a 8
    · simp only [ite_eq_left eq] at H161 ⊢
      exact field2 he ha ok cap good hi cont img h _ H161 keep w0 eq
    · simp only [ite_eq_right eq] at H161 ⊢
      have no : selected m a i = false := by simp [selected,eq]
      exact advance he ha ok cap good hi cont img (h.skip no) _ H161
        keep.src keep.dst keep.count keep.cur keep.idx keep.root (by rw [usedSame no,keep.num])
  have run159 := prepend ha H159 (by rw [H159.memory];exact img) (op := i159) (by cases shape a <;> decide) (by cases shape a <;> decide) eq159 rfl rfl rfl (items := []) rfl rest
  have run155 := prepend ha H155 (by rw [H155.memory];exact img) (op := i155) (by cases shape a <;> decide) (by cases shape a <;> decide) eq155 rfl rfl rfl obs155 run159
  have run147 := prepend ha H147 (by rw [H147.memory];exact img) (op := i147) (by cases shape a <;> decide) (by cases shape a <;> decide) eq147 rfl rfl rfl obs147 run155
  exact run147

theorem field0 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (ok : Recent a) (cap : need a ≤ a.room) (good : Good a) {i : Nat} (hi : i < a.count)
    {tail : Log} {xs : List DataAccess}
    (cont : ∀ mem : Mem, bytesLoaded (imageBytes (shape a)) e.base mem → Scanned m a (i+1) mem.read →
      ∀ s, At e s 132 mem → Loop m a (i+1) s → Runs e m a s tail xs)
    {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem)
    (h : Scanned m a i mem.read)
    (s137 : Cpu) (H137 : At e s137 137 mem) (l : Loop m a i s137)  :
    Runs e m a s137 (test0Log e m a i tail) (test0Data m a i xs) := by
  have hb := he.bounds
  have hc := he.range hi
  have hr := rootRange he
  have pair := h.fields he cap hi 0 (by decide)
  obtain ⟨s142,eq137⟩ : ∃ t, t = step i137 s137 := ⟨_,rfl⟩
  obtain ⟨H142,set137,keep137⟩ := i137Write H137 eq137
  obtain ⟨s145,eq142⟩ : ∃ t, t = step i142 s142 := ⟨_,rfl⟩
  obtain ⟨H145,regs142,flags142⟩ := i142Write H142 eq142
  obtain ⟨s147,eq145⟩ : ∃ t, t = step i145 s145 := ⟨_,rfl⟩
  have loc137 : s137.regs.get .rdi + s137.regs.get .r8 + addr 120 = addr (cursor a i+120) := by
    rw [l.src,l.cur,← BitVec.ofNat_add,← BitVec.ofNat_add];rfl
  have loc142 : s142.regs.get .rcx = addr (rootAt a+0) := by
    rw [keep137 _ (by decide),l.root,Nat.add_zero]
  have obs137 : accessOf i137 s137 = [⟨false,addr (cursor a i+120),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i137,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc137
  have obs142 : accessOf i142 s142 = [⟨false,addr (rootAt a+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i142,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc142
  have cmp : Cc.eval .ne s145.flags = decide (¬(left m a i 0 = right m a 0)) := by
    rw [flags142];simp only [Cpu.setFlags,neFlag,set137,loc137,loc142,H137.memory,H142.memory]
    rw [readSize_q_eq_ofNat_u64At _ mem.read _ (fun _ => rfl) (by unfold Fits;omega),
      readSize_q_eq_ofNat_u64At _ mem.read _ (fun _ => rfl) (by unfold Fits;omega)]
    rw [show u64At mem.read (cursor a i+120) = left m a i 0 from pair.1,pair.2]
    simp only [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show left m a i 0 < 2^64 from GetCurrentEpoch.u64At_lt ..),
      Nat.mod_eq_of_lt (show right m a 0 < 2^64 from GetCurrentEpoch.u64At_lt ..),decide_not]
  obtain ⟨H147,regs145⟩ := jump145 ha img H145 eq145 _ cmp
  simp only [ite_not] at H147
  have keep : Loop m a i s147 := ⟨by rw [regs145,regs142,keep137 .rdi (by decide),l.src],by rw [regs145,regs142,keep137 .rdx (by decide),l.dst],by rw [regs145,regs142,keep137 .rsi (by decide),l.count],by rw [regs145,regs142,keep137 .r8 (by decide),l.cur],by rw [regs145,regs142,keep137 .r9 (by decide),l.idx],by rw [regs145,regs142,keep137 .rcx (by decide),l.root],by rw [regs145,regs142,keep137 .r10 (by decide),l.num]⟩
  have rest : Runs e m a s147 (if left m a i 0 = right m a 0 then test1Log e m a i tail else advanceLog e tail)
      (if left m a i 0 = right m a 0 then test1Data m a i xs else advanceData a i xs) := by
    by_cases eq : left m a i 0 = right m a 0
    · simp only [ite_eq_left eq] at H147 ⊢
      exact field1 he ha ok cap good hi cont img h _ H147 keep  eq
    · simp only [ite_eq_right eq] at H147 ⊢
      have no : selected m a i = false := by simp [selected,eq]
      exact advance he ha ok cap good hi cont img (h.skip no) _ H147
        keep.src keep.dst keep.count keep.cur keep.idx keep.root (by rw [usedSame no,keep.num])
  have run145 := prepend ha H145 (by rw [H145.memory];exact img) (op := i145) (by cases shape a <;> decide) (by cases shape a <;> decide) eq145 rfl rfl rfl (items := []) rfl rest
  have run142 := prepend ha H142 (by rw [H142.memory];exact img) (op := i142) (by cases shape a <;> decide) (by cases shape a <;> decide) eq142 rfl rfl rfl obs142 run145
  have run137 := prepend ha H137 (by rw [H137.memory];exact img) (op := i137) (by cases shape a <;> decide) (by cases shape a <;> decide) eq137 rfl rfl rfl obs137 run142
  exact run137

theorem scanLoop {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (ok : Recent a) (cap : need a ≤ a.room) (good : Good a) (n i : Nat) (count : i+n = a.count)
    (mem : Mem) (img : bytesLoaded (imageBytes (shape a)) e.base mem)
    (h : Scanned m a i mem.read) (s132 : Cpu) (H132 : At e s132 132 mem) (l : Loop m a i s132) :
    Runs e m a s132 (loopLog e m a i n) (loopData e m a i n) := by
  induction n generalizing i mem s132 with
  | zero =>
    have hn := he.num
    obtain ⟨s135,eq132⟩ : ∃ t, t = step i132 s132 := ⟨_,rfl⟩
    obtain ⟨H135,regs132,flags132⟩ := i132Write H132 eq132
    obtain ⟨s137,eq135⟩ : ∃ t, t = step i135 s135 := ⟨_,rfl⟩
    have test : Cc.eval .ae s135.flags = decide (¬(i < a.count)) := by
      rw [flags132]
      apply Bool.eq_iff_iff.mpr
      simp only [Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,l.idx,l.count,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show i < 2^64 by omega),Nat.mod_eq_of_lt (show a.count < 2^64 by omega),Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
    obtain ⟨H137,regs135⟩ := jump135 ha img H135 eq135 _ test
    simp only [ite_not] at H137
    rw [ite_eq_right (by omega)] at H137
    have eq : i = a.count := by omega
    subst i
    have rest := finish he ha ok cap good img h _ H137 (by rw [regs135,regs132,l.dst]) (by rw [regs135,regs132,l.num])
    have run135 := prepend ha H135 (by rw [H135.memory];exact img) (op := i135) (by cases shape a <;> decide) (by cases shape a <;> decide) eq135 rfl rfl rfl (items := []) rfl rest
    have run132 := prepend ha H132 (by rw [H132.memory];exact img) (op := i132) (by cases shape a <;> decide) (by cases shape a <;> decide) eq132 rfl rfl rfl (items := []) rfl run135
    exact run132
  | succ n ih =>
    have hn := he.num
    obtain ⟨s135,eq132⟩ : ∃ t, t = step i132 s132 := ⟨_,rfl⟩
    obtain ⟨H135,regs132,flags132⟩ := i132Write H132 eq132
    obtain ⟨s137,eq135⟩ : ∃ t, t = step i135 s135 := ⟨_,rfl⟩
    have test : Cc.eval .ae s135.flags = decide (¬(i < a.count)) := by
      rw [flags132]
      apply Bool.eq_iff_iff.mpr
      simp only [Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,l.idx,l.count,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show i < 2^64 by omega),Nat.mod_eq_of_lt (show a.count < 2^64 by omega),Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
    obtain ⟨H137,regs135⟩ := jump135 ha img H135 eq135 _ test
    simp only [ite_not] at H137
    have hi : i < a.count := by omega
    rw [ite_eq_left hi] at H137
    have rest := field0 he ha ok cap good hi (ih (i+1) (by omega)) img h _ H137 ⟨by rw [regs135,regs132,l.src],by rw [regs135,regs132,l.dst],by rw [regs135,regs132,l.count],by rw [regs135,regs132,l.cur],by rw [regs135,regs132,l.idx],by rw [regs135,regs132,l.root],by rw [regs135,regs132,l.num]⟩
    have run135 := prepend ha H135 (by rw [H135.memory];exact img) (op := i135) (by cases shape a <;> decide) (by cases shape a <;> decide) eq135 rfl rfl rfl (items := []) rfl rest
    have run132 := prepend ha H132 (by rw [H132.memory];exact img) (op := i132) (by cases shape a <;> decide) (by cases shape a <;> decide) eq132 rfl rfl rfl (items := []) rfl run135
    exact run132

end Lantern.Proofs.X86_64.lantern_get_matching_target_attestations
