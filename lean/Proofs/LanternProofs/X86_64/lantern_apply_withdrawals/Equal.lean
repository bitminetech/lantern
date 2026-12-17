import LanternProofs.X86_64.lantern_db_size.Execution
import LanternProofs.ApplyWithdrawals
import LanternModels.X86_64.lantern_apply_withdrawalsImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.Proofs.X86_64.lantern_apply_withdrawals

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ApplyWithdrawals Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

def imageBytes (p : Shape) := match p with
  | .mainnetE => lantern_apply_withdrawals.bytes0
  | .mainnetG => lantern_apply_withdrawals.bytes1
  | .minimalE => lantern_apply_withdrawals.bytes2
  | .minimalG => lantern_apply_withdrawals.bytes3

def lengthOf (p : Shape) := if p.active then 148 else 93
abbrev stepBound (_ : Memory) (a : Args) : Nat := 50+50*a.count

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev contract := spec

namespace Legacy
private def i0 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := addr 16}), 4⟩
private def i4 : Instr := ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
private def i7 : Instr := ⟨.jcc .e 75, 2⟩
private def i9 (p : Shape) : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := addr (balRef p+8)}), 7⟩
private def i16 (p : Shape) : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := addr (balRef p)}), 7⟩
private def i23 : Instr := ⟨.bin .add .q (.reg .r9) (.reg .rdi), 3⟩
private def i26 : Instr := ⟨.mov .q (.reg .rdx) (.reg .rsi), 3⟩
private def i29 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdx, disp := addr 32}), 4⟩
private def i33 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r8), 3⟩
private def i36 : Instr := ⟨.jcc .ae 49, 2⟩
private def i38 : Instr := ⟨.bin .add .q (.reg .rdx) (.imm 48), 4⟩
private def i42 : Instr := ⟨.bin .sub .q (.reg .rcx) (.imm 1), 4⟩
private def i46 : Instr := ⟨.jcc .ne (-19), 2⟩
private def i48 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := addr 16}), 4⟩
private def i52 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := addr 32}), 4⟩
private def i56 : Instr := ⟨.lea .q .rax {base := some .r9, index := some .rax, scale := .s8}, 4⟩
private def i60 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rax, disp := addr 0}), 3⟩
private def i63 : Instr := ⟨.bin .sub .q (.reg .rdx) (.mem {base := some .rsi, disp := addr 64}), 4⟩
private def i67 : Instr := ⟨.jcc .ae 2, 2⟩
private def i69 : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
private def i71 : Instr := ⟨.mov .q (.mem {base := some .rax, disp := addr 0}) (.reg .rdx), 3⟩
private def i74 : Instr := ⟨.bin .add .q (.reg .rsi) (.imm 48), 4⟩
private def i78 : Instr := ⟨.bin .sub .q (.reg .rcx) (.imm 1), 4⟩
private def i82 : Instr := ⟨.jcc .ne (-32), 2⟩
private def i87 : Instr := ⟨.mov .d (.reg .rax) (.imm 31), 5⟩
end Legacy
namespace Gloas
private def i0 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := addr 16}), 4⟩
private def i4 : Instr := ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
private def i7 : Instr := ⟨.jcc .e 95, 2⟩
private def i9 (p : Shape) : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := addr (balRef p+8)}), 7⟩
private def i16 (p : Shape) : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := addr (balRef p)}), 7⟩
private def i23 : Instr := ⟨.bin .add .q (.reg .r9) (.reg .rdi), 3⟩
private def i26 : Instr := ⟨.mov .q (.reg .r10) (.imm (addr flag)), 10⟩
private def i36 : Instr := ⟨.mov .q (.reg .rdx) (.reg .rsi), 3⟩
private def i39 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdx, disp := addr 32}), 4⟩
private def i43 : Instr := ⟨.bin .test .q (.reg .rax) (.reg .r10), 3⟩
private def i46 : Instr := ⟨.jcc .ne 65, 2⟩
private def i48 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r8), 3⟩
private def i51 : Instr := ⟨.jcc .ae 54, 2⟩
private def i53 : Instr := ⟨.bin .add .q (.reg .rdx) (.imm 48), 4⟩
private def i57 : Instr := ⟨.bin .sub .q (.reg .rcx) (.imm 1), 4⟩
private def i61 : Instr := ⟨.jcc .ne (-24), 2⟩
private def i63 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := addr 16}), 4⟩
private def i67 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := addr 32}), 4⟩
private def i71 : Instr := ⟨.bin .test .q (.reg .rax) (.reg .r10), 3⟩
private def i74 : Instr := ⟨.jcc .ne 51, 2⟩
private def i76 : Instr := ⟨.lea .q .rax {base := some .r9, index := some .rax, scale := .s8}, 4⟩
private def i80 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rax, disp := addr 0}), 3⟩
private def i83 : Instr := ⟨.bin .sub .q (.reg .rdx) (.mem {base := some .rsi, disp := addr 64}), 4⟩
private def i87 : Instr := ⟨.jcc .ae 2, 2⟩
private def i89 : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
private def i91 : Instr := ⟨.mov .q (.mem {base := some .rax, disp := addr 0}) (.reg .rdx), 3⟩
private def i94 : Instr := ⟨.bin .add .q (.reg .rsi) (.imm 48), 4⟩
private def i98 : Instr := ⟨.bin .sub .q (.reg .rcx) (.imm 1), 4⟩
private def i102 : Instr := ⟨.jcc .ne (-37), 2⟩
private def i107 : Instr := ⟨.mov .d (.reg .rax) (.imm 31), 5⟩
private def i113 : Instr := ⟨.bin .sub .q (.reg .rax) (.reg .r10), 3⟩
private def i116 (p : Shape) : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rdi, disp := addr (buildRef p+8)}), 7⟩
private def i123 : Instr := ⟨.jcc .b (-72), 2⟩
private def i125 : Instr := ⟨.jmp (.rel (-20)), 2⟩
private def i127 : Instr := ⟨.bin .sub .q (.reg .rax) (.reg .r10), 3⟩
private def i130 : Instr := ⟨.imulr .q .rax (.reg .rax) (some (addr 96)), 4⟩
private def i134 (p : Shape) : Instr := ⟨.bin .add .q (.reg .rax) (.mem {base := some .rdi, disp := addr (buildRef p)}), 7⟩
private def i141 : Instr := ⟨.lea .q .rax {base := some .rdi, index := some .rax, disp := addr 72}, 5⟩
private def i146 : Instr := ⟨.jmp (.rel (-68)), 2⟩
end Gloas
def program (p : Shape) : List (Nat × Instr × List UInt8) := match p with
  | .mainnetE =>
    [(0, Legacy.i0, [0x48, 0x8b, 0x4e, 0x10]),
     (4, Legacy.i4, [0x48, 0x85, 0xc9]),
     (7, Legacy.i7, [0x74, 0x4b]),
     (9, (Legacy.i9 p), [0x4c, 0x8b, 0x87, 0x40, 0x01, 0x08, 0x00]),
     (16, (Legacy.i16 p), [0x4c, 0x8b, 0x8f, 0x38, 0x01, 0x08, 0x00]),
     (23, Legacy.i23, [0x49, 0x01, 0xf9]),
     (26, Legacy.i26, [0x48, 0x89, 0xf2]),
     (29, Legacy.i29, [0x48, 0x8b, 0x42, 0x20]),
     (33, Legacy.i33, [0x4c, 0x39, 0xc0]),
     (36, Legacy.i36, [0x73, 0x31]),
     (38, Legacy.i38, [0x48, 0x83, 0xc2, 0x30]),
     (42, Legacy.i42, [0x48, 0x83, 0xe9, 0x01]),
     (46, Legacy.i46, [0x75, 0xed]),
     (48, Legacy.i48, [0x48, 0x8b, 0x4e, 0x10]),
     (52, Legacy.i52, [0x48, 0x8b, 0x46, 0x20]),
     (56, Legacy.i56, [0x49, 0x8d, 0x04, 0xc1]),
     (60, Legacy.i60, [0x48, 0x8b, 0x10]),
     (63, Legacy.i63, [0x48, 0x2b, 0x56, 0x40]),
     (67, Legacy.i67, [0x73, 0x02]),
     (69, Legacy.i69, [0x31, 0xd2]),
     (71, Legacy.i71, [0x48, 0x89, 0x10]),
     (74, Legacy.i74, [0x48, 0x83, 0xc6, 0x30]),
     (78, Legacy.i78, [0x48, 0x83, 0xe9, 0x01]),
     (82, Legacy.i82, [0x75, 0xe0]),
     (84, zeroStatus, [0x31, 0xc0]),
     (86, returnInstr, [0xc3]),
     (87, Legacy.i87, [0xb8, 0x1f, 0x00, 0x00, 0x00]),
     (92, returnInstr, [0xc3])]
  | .mainnetG =>
    [(0, Gloas.i0, [0x48, 0x8b, 0x4e, 0x10]),
     (4, Gloas.i4, [0x48, 0x85, 0xc9]),
     (7, Gloas.i7, [0x74, 0x5f]),
     (9, (Gloas.i9 p), [0x4c, 0x8b, 0x87, 0x40, 0x01, 0x08, 0x00]),
     (16, (Gloas.i16 p), [0x4c, 0x8b, 0x8f, 0x38, 0x01, 0x08, 0x00]),
     (23, Gloas.i23, [0x49, 0x01, 0xf9]),
     (26, Gloas.i26, [0x49, 0xba, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00]),
     (36, Gloas.i36, [0x48, 0x89, 0xf2]),
     (39, Gloas.i39, [0x48, 0x8b, 0x42, 0x20]),
     (43, Gloas.i43, [0x4c, 0x85, 0xd0]),
     (46, Gloas.i46, [0x75, 0x41]),
     (48, Gloas.i48, [0x4c, 0x39, 0xc0]),
     (51, Gloas.i51, [0x73, 0x36]),
     (53, Gloas.i53, [0x48, 0x83, 0xc2, 0x30]),
     (57, Gloas.i57, [0x48, 0x83, 0xe9, 0x01]),
     (61, Gloas.i61, [0x75, 0xe8]),
     (63, Gloas.i63, [0x48, 0x8b, 0x4e, 0x10]),
     (67, Gloas.i67, [0x48, 0x8b, 0x46, 0x20]),
     (71, Gloas.i71, [0x4c, 0x85, 0xd0]),
     (74, Gloas.i74, [0x75, 0x33]),
     (76, Gloas.i76, [0x49, 0x8d, 0x04, 0xc1]),
     (80, Gloas.i80, [0x48, 0x8b, 0x10]),
     (83, Gloas.i83, [0x48, 0x2b, 0x56, 0x40]),
     (87, Gloas.i87, [0x73, 0x02]),
     (89, Gloas.i89, [0x31, 0xd2]),
     (91, Gloas.i91, [0x48, 0x89, 0x10]),
     (94, Gloas.i94, [0x48, 0x83, 0xc6, 0x30]),
     (98, Gloas.i98, [0x48, 0x83, 0xe9, 0x01]),
     (102, Gloas.i102, [0x75, 0xdb]),
     (104, zeroStatus, [0x31, 0xc0]),
     (106, returnInstr, [0xc3]),
     (107, Gloas.i107, [0xb8, 0x1f, 0x00, 0x00, 0x00]),
     (112, returnInstr, [0xc3]),
     (113, Gloas.i113, [0x4c, 0x29, 0xd0]),
     (116, (Gloas.i116 p), [0x48, 0x3b, 0x87, 0x00, 0xc5, 0x29, 0x00]),
     (123, Gloas.i123, [0x72, 0xb8]),
     (125, Gloas.i125, [0xeb, 0xec]),
     (127, Gloas.i127, [0x4c, 0x29, 0xd0]),
     (130, Gloas.i130, [0x48, 0x6b, 0xc0, 0x60]),
     (134, (Gloas.i134 p), [0x48, 0x03, 0x87, 0xf8, 0xc4, 0x29, 0x00]),
     (141, Gloas.i141, [0x48, 0x8d, 0x44, 0x07, 0x48]),
     (146, Gloas.i146, [0xeb, 0xbc])]
  | .minimalE =>
    [(0, Legacy.i0, [0x48, 0x8b, 0x4e, 0x10]),
     (4, Legacy.i4, [0x48, 0x85, 0xc9]),
     (7, Legacy.i7, [0x74, 0x4b]),
     (9, (Legacy.i9 p), [0x4c, 0x8b, 0x87, 0x40, 0x11, 0x00, 0x00]),
     (16, (Legacy.i16 p), [0x4c, 0x8b, 0x8f, 0x38, 0x11, 0x00, 0x00]),
     (23, Legacy.i23, [0x49, 0x01, 0xf9]),
     (26, Legacy.i26, [0x48, 0x89, 0xf2]),
     (29, Legacy.i29, [0x48, 0x8b, 0x42, 0x20]),
     (33, Legacy.i33, [0x4c, 0x39, 0xc0]),
     (36, Legacy.i36, [0x73, 0x31]),
     (38, Legacy.i38, [0x48, 0x83, 0xc2, 0x30]),
     (42, Legacy.i42, [0x48, 0x83, 0xe9, 0x01]),
     (46, Legacy.i46, [0x75, 0xed]),
     (48, Legacy.i48, [0x48, 0x8b, 0x4e, 0x10]),
     (52, Legacy.i52, [0x48, 0x8b, 0x46, 0x20]),
     (56, Legacy.i56, [0x49, 0x8d, 0x04, 0xc1]),
     (60, Legacy.i60, [0x48, 0x8b, 0x10]),
     (63, Legacy.i63, [0x48, 0x2b, 0x56, 0x40]),
     (67, Legacy.i67, [0x73, 0x02]),
     (69, Legacy.i69, [0x31, 0xd2]),
     (71, Legacy.i71, [0x48, 0x89, 0x10]),
     (74, Legacy.i74, [0x48, 0x83, 0xc6, 0x30]),
     (78, Legacy.i78, [0x48, 0x83, 0xe9, 0x01]),
     (82, Legacy.i82, [0x75, 0xe0]),
     (84, zeroStatus, [0x31, 0xc0]),
     (86, returnInstr, [0xc3]),
     (87, Legacy.i87, [0xb8, 0x1f, 0x00, 0x00, 0x00]),
     (92, returnInstr, [0xc3])]
  | .minimalG =>
    [(0, Gloas.i0, [0x48, 0x8b, 0x4e, 0x10]),
     (4, Gloas.i4, [0x48, 0x85, 0xc9]),
     (7, Gloas.i7, [0x74, 0x5f]),
     (9, (Gloas.i9 p), [0x4c, 0x8b, 0x87, 0x40, 0x11, 0x00, 0x00]),
     (16, (Gloas.i16 p), [0x4c, 0x8b, 0x8f, 0x38, 0x11, 0x00, 0x00]),
     (23, Gloas.i23, [0x49, 0x01, 0xf9]),
     (26, Gloas.i26, [0x49, 0xba, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00]),
     (36, Gloas.i36, [0x48, 0x89, 0xf2]),
     (39, Gloas.i39, [0x48, 0x8b, 0x42, 0x20]),
     (43, Gloas.i43, [0x4c, 0x85, 0xd0]),
     (46, Gloas.i46, [0x75, 0x41]),
     (48, Gloas.i48, [0x4c, 0x39, 0xc0]),
     (51, Gloas.i51, [0x73, 0x36]),
     (53, Gloas.i53, [0x48, 0x83, 0xc2, 0x30]),
     (57, Gloas.i57, [0x48, 0x83, 0xe9, 0x01]),
     (61, Gloas.i61, [0x75, 0xe8]),
     (63, Gloas.i63, [0x48, 0x8b, 0x4e, 0x10]),
     (67, Gloas.i67, [0x48, 0x8b, 0x46, 0x20]),
     (71, Gloas.i71, [0x4c, 0x85, 0xd0]),
     (74, Gloas.i74, [0x75, 0x33]),
     (76, Gloas.i76, [0x49, 0x8d, 0x04, 0xc1]),
     (80, Gloas.i80, [0x48, 0x8b, 0x10]),
     (83, Gloas.i83, [0x48, 0x2b, 0x56, 0x40]),
     (87, Gloas.i87, [0x73, 0x02]),
     (89, Gloas.i89, [0x31, 0xd2]),
     (91, Gloas.i91, [0x48, 0x89, 0x10]),
     (94, Gloas.i94, [0x48, 0x83, 0xc6, 0x30]),
     (98, Gloas.i98, [0x48, 0x83, 0xe9, 0x01]),
     (102, Gloas.i102, [0x75, 0xdb]),
     (104, zeroStatus, [0x31, 0xc0]),
     (106, returnInstr, [0xc3]),
     (107, Gloas.i107, [0xb8, 0x1f, 0x00, 0x00, 0x00]),
     (112, returnInstr, [0xc3]),
     (113, Gloas.i113, [0x4c, 0x29, 0xd0]),
     (116, (Gloas.i116 p), [0x48, 0x3b, 0x87, 0x80, 0x29, 0x00, 0x00]),
     (123, Gloas.i123, [0x72, 0xb8]),
     (125, Gloas.i125, [0xeb, 0xec]),
     (127, Gloas.i127, [0x4c, 0x29, 0xd0]),
     (130, Gloas.i130, [0x48, 0x6b, 0xc0, 0x60]),
     (134, (Gloas.i134 p), [0x48, 0x03, 0x87, 0x78, 0x29, 0x00, 0x00]),
     (141, Gloas.i141, [0x48, 0x8d, 0x44, 0x07, 0x48]),
     (146, Gloas.i146, [0xeb, 0xbc])]
theorem encodingMatches (p : Shape) : (program p).flatMap (·.2.2) = (imageBytes p).data.toList := by cases p <;> decide

def instrAt (p : Shape) (offset : Nat) : Option Instr :=
  ((program p).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize (p : Shape) : (imageBytes p).size = lengthOf p := by cases p <;> decide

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

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdi → g ≠ .r8 → g ≠ .r10 → g ≠ .rsi → g ≠ .rcx → g ≠ .rdx → g ≠ .r11 → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd he8 h10 hs hj hk h11 => (regs g hg hc hd he8 h10 hs hj hk h11).trans (h.regs g hg hc hd he8 h10 hs hj hk h11),
    direction.trans h.direction, fp.trans h.fp⟩

private theorem zeroFP {s : Cpu} (h : s.ms = none) :
    floatingState (X86.step zeroStatus s) = floatingState s := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, zeroStatus, Lantern.Proofs.X86_64.lantern_app_fork.i34,
    hlive, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand]
  rfl

private theorem returnFP {s : Cpu} (h : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    floatingState (X86.step returnInstr s) = floatingState s := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, returnInstr, Lantern.Proofs.X86_64.lantern_app_fork.i36,
    Op.lockIllegal, Cpu.readMem, hlive, hcan, floatingState]
  constructor <;> rfl

private theorem encodedFetch {e : Env} {s : Cpu} {off : Nat} {i : Instr}
    {p : Shape} (h : Image e p) (hl : bytesLoaded (imageBytes p) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : (instrAt p) off = some i)
    (fits : off + i.len ≤ (imageBytes p).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded (imageBytes p) (instrAt p) e.base s off i hl pc hi fits (by have := bodySize p;unfold lengthOf at *;split at * <;> omega)

private theorem codeRetAddr (e : Env) {p : Shape} (h : Image e p) (j : Nat) (hj : j < 8) :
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

private theorem loaded {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) :
    bytesLoaded (imageBytes (shape a)) e.base s.mem := by
  rw [h.memory, ← ha.1.loaded]
  exact ha.2.loaded

private theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem write {a : Args} {e : Env} {m : Memory} (ha : admitted e m a)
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
      Nat.mod_eq_of_lt (by have : j.val < (imageBytes (shape a)).size := j.isLt; have := bodySize (shape a);unfold lengthOf at *;split at * <;> omega)]
    exact j.isLt
  rw [outside _ (fun hw => ha.2.dataApart _ (allow _ hw) inCode)]
  exact (codeOK.2 j).2

private theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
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

private theorem done {e : Env} {m : Memory} {a : Args} (_he : Entry m a) (ha : admitted e m a)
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
private theorem cc_eq (a b : Val) (f : Flags) :
    Cc.eval .e (Flags.sub .q a b f) = decide (a = b) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega
private theorem natEq (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) :
    addr x = addr y ↔ x = y := by
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]
private theorem neFlag (x y : Val) (f : Flags) :
    Cc.eval .ne (Flags.sub .q x y f) = !decide (x = y) := by rw [← cc_eq];rfl
def returnData (e : Env) : List DataAccess := [⟨false,e.cpu.regs.get .rsp,8⟩]
private theorem builderOffset {a : Args} {m f : Memory} {i : Nat} (he : Entry m a) (hg : active a)
    (h : Paid m a i f) : u64At f (buildHead a) = a.builders := by
  rw [← he.buildEq hg]
  apply readCongr
  intro k hk
  apply h.frame
  rintro ⟨r,_,ok,hw⟩
  have hb := he.bounds
  have hd := he.bBounds hg
  have low : valBase a ≤ cell a r := by
    unfold cell
    split
    · unfold buildCell;omega
    · unfold valCell;omega
  unfold Within at hw
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : buildHead a + k < 2^64)] at hw
  omega
def okAccess (e : Env) (a : Args) (x : DataAccess) : Prop :=
  x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨
  (∃ p n, Fits p n ∧ (∀ q, Within p n q → Readable a q) ∧ x = ⟨false,addr p,n⟩) ∨
  (∃ p n, Fits p n ∧ (∀ q, Within p n q → Writable a q) ∧ x = ⟨true,addr p,n⟩)

private def Allowed (e : Env) (a : Args) (xs : List DataAccess) := ∀ x ∈ xs, okAccess e a x
private theorem Allowed.add {e : Env} {a : Args} {xs : List DataAccess} {z : DataAccess}
    (h : Allowed e a xs) (ok : okAccess e a z) : Allowed e a (z :: xs) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact ok
  · exact h y hy
namespace Legacy

private theorem i0Step {s : Cpu} (h : s.ms = none) :
    X86.step i0 s = (s.setReg .q .rcx (s.mem.readSize .q (s.regs.get .rsi + addr 16))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i0Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i0 s) :
    At e b (i+4) mem ∧ b.regs.get .rcx = (s.mem.readSize .q (s.regs.get .rsi + addr 16)) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i0Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hj rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i9Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i9 p) s = (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rdi + addr (balRef p+8)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i9,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i9Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i9 p) s) :
    At e b (i+7) mem ∧ b.regs.get .r8 = (s.mem.readSize .q (s.regs.get .rdi + addr (balRef p+8))) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i9Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i16Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i16 p) s = (s.setReg .q .r9 (s.mem.readSize .q (s.regs.get .rdi + addr (balRef p)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i16,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i16Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i16 p) s) :
    At e b (i+7) mem ∧ b.regs.get .r9 = (s.mem.readSize .q (s.regs.get .rdi + addr (balRef p))) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i16Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i29Step {s : Cpu} (h : s.ms = none) :
    X86.step i29 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdx + addr 32))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i29,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i29Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i29 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rdx + addr 32)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i29Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i48Step {s : Cpu} (h : s.ms = none) :
    X86.step i48 s = (s.setReg .q .rcx (s.mem.readSize .q (s.regs.get .rsi + addr 16))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i48,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i48Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i48 s) :
    At e b (i+4) mem ∧ b.regs.get .rcx = (s.mem.readSize .q (s.regs.get .rsi + addr 16)) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i48Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hj rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i52Step {s : Cpu} (h : s.ms = none) :
    X86.step i52 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi + addr 32))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i52,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i52Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i52 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi + addr 32)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i52Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i60Step {s : Cpu} (h : s.ms = none) :
    X86.step i60 s = (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rax + addr 0))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i60,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i60Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i60 s) :
    At e b (i+3) mem ∧ b.regs.get .rdx = (s.mem.readSize .q (s.regs.get .rax + addr 0)) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i60Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i71Step {s : Cpu} (h : s.ms = none) :
    X86.step i71 s = (s.writeMem .q (s.regs.get .rax + addr 0) (s.regs.get .rdx)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i71,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i23Step {s : Cpu} (h : s.ms = none) :
    X86.step i23 s = ((s.setFlags (Flags.add .q (s.regs.get .r9) (s.regs.get .rdi) s.flags)).setReg .q .r9 (s.regs.get .r9 + (s.regs.get .rdi))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i23,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i23Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i23 s) :
    At e b (i+3) mem ∧ b.regs.get .r9 = (s.regs.get .r9 + (s.regs.get .rdi)) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i23Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i38Step {s : Cpu} (h : s.ms = none) :
    X86.step i38 s = ((s.setFlags (Flags.add .q (s.regs.get .rdx) (48) s.flags)).setReg .q .rdx (s.regs.get .rdx + (48))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i38,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i38Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i38 s) :
    At e b (i+4) mem ∧ b.regs.get .rdx = (s.regs.get .rdx + (48)) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i38Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i42Step {s : Cpu} (h : s.ms = none) :
    X86.step i42 s = ((s.setFlags (Flags.sub .q (s.regs.get .rcx) (1) s.flags)).setReg .q .rcx (s.regs.get .rcx - (1))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i42,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i42Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i42 s) :
    At e b (i+4) mem ∧ b.regs.get .rcx = (s.regs.get .rcx - (1)) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i42Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hj rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i74Step {s : Cpu} (h : s.ms = none) :
    X86.step i74 s = ((s.setFlags (Flags.add .q (s.regs.get .rsi) (48) s.flags)).setReg .q .rsi (s.regs.get .rsi + (48))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i74,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i74Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i74 s) :
    At e b (i+4) mem ∧ b.regs.get .rsi = (s.regs.get .rsi + (48)) ∧
      ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  rw [hb,i74Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrsi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i78Step {s : Cpu} (h : s.ms = none) :
    X86.step i78 s = ((s.setFlags (Flags.sub .q (s.regs.get .rcx) (1) s.flags)).setReg .q .rcx (s.regs.get .rcx - (1))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i78,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i78Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i78 s) :
    At e b (i+4) mem ∧ b.regs.get .rcx = (s.regs.get .rcx - (1)) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i78Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hj rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i63Step {s : Cpu} (h : s.ms = none) :
    X86.step i63 s = ((s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.mem.readSize .q (s.regs.get .rsi + addr 64)) s.flags)).setReg .q .rdx (s.regs.get .rdx - (s.mem.readSize .q (s.regs.get .rsi + addr 64)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i63,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i63Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i63 s) :
    At e b (i+4) mem ∧ b.regs.get .rdx = (s.regs.get .rdx - (s.mem.readSize .q (s.regs.get .rsi + addr 64))) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i63Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i26Step {s : Cpu} (h : s.ms = none) :
    X86.step i26 s = (s.setReg .q .rdx (s.regs.get .rsi)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i26,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i26Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i26 s) :
    At e b (i+3) mem ∧ b.regs.get .rdx = (s.regs.get .rsi) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i26Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i56Step {s : Cpu} (h : s.ms = none) :
    X86.step i56 s = (s.setReg .q .rax (s.regs.get .r9 + s.regs.get .rax * 8)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i56,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i56Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i56 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.regs.get .r9 + s.regs.get .rax * 8) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i56Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i87Step {s : Cpu} (h : s.ms = none) :
    X86.step i87 s = (s.setReg .q .rax (31)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i87,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i87Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i87 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (31) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i87Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i4Step {s : Cpu} (h : s.ms = none) :
    X86.step i4 s = (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rcx &&& s.regs.get .rcx) s.undefBit.1 s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i4,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i4Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i4 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rcx &&& s.regs.get .rcx) s.undefBit.1 s.flags)).flags := by
  rw [hb,i4Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩
private theorem i33Step {s : Cpu} (h : s.ms = none) :
    X86.step i33 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .r8) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i33,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i33Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i33 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .r8) s.flags)).flags := by
  rw [hb,i33Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩
private theorem jump7 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) (hg : (shape a).active = false) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 7 mem) (ht : t = step i7 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .e s.flags = decide P) :
    At e t (if P then 84 else 9) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 9 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (75) = e.base + addr 84 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (75)) = true := by
    rw [jump]
    exact (img.2 ⟨84,by rw [bodySize];unfold lengthOf;rw [hg];decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 84 else e.base+addr 9} := by
    rw [ht,i7,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump36 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) (hg : (shape a).active = false) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 36 mem) (ht : t = step i36 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ae s.flags = decide P) :
    At e t (if P then 87 else 38) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 38 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (49) = e.base + addr 87 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (49)) = true := by
    rw [jump]
    exact (img.2 ⟨87,by rw [bodySize];unfold lengthOf;rw [hg];decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 87 else e.base+addr 38} := by
    rw [ht,i36,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump46 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) (hg : (shape a).active = false) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 46 mem) (ht : t = step i46 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 29 else 48) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 48 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (-19) = e.base + addr 29 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-19)) = true := by
    rw [jump]
    exact (img.2 ⟨29,by rw [bodySize];unfold lengthOf;rw [hg];decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 29 else e.base+addr 48} := by
    rw [ht,i46,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump67 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) (hg : (shape a).active = false) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 67 mem) (ht : t = step i67 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ae s.flags = decide P) :
    At e t (if P then 71 else 69) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 69 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (2) = e.base + addr 71 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (2)) = true := by
    rw [jump]
    exact (img.2 ⟨71,by rw [bodySize];unfold lengthOf;rw [hg];decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 71 else e.base+addr 69} := by
    rw [ht,i67,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump82 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) (hg : (shape a).active = false) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 82 mem) (ht : t = step i82 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 52 else 84) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 84 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (-32) = e.base + addr 52 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-32)) = true := by
    rw [jump]
    exact (img.2 ⟨52,by rw [bodySize];unfold lengthOf;rw [hg];decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 52 else e.base+addr 84} := by
    rw [ht,i82,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem i84Step {s : Cpu} (h : s.ms = none) :
    X86.step zeroStatus s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,zeroStatus,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i84Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = (0) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i84Step h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | contradiction | rfl
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i69Step {s : Cpu} (h : s.ms = none) :
    X86.step i69 s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rdx (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i69,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i69Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i69 s) :
    At e b (i+2) mem ∧ b.regs.get .rdx = (0) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i69Step h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | contradiction | rfl
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
def badLog (e : Env) : Log := (e.base+addr 87,i87) :: (e.base+addr 92,returnInstr) :: []
def doneLog (e : Env) : Log := (e.base+addr 84,zeroStatus) :: (e.base+addr 86,returnInstr) :: []
def storeLog (e : Env) (rest : Log) : Log := (e.base+addr 71,i71) :: (e.base+addr 74,i74) :: (e.base+addr 78,i78) :: (e.base+addr 82,i82) :: rest
def debitLog (e : Env) (a : Args) (m : Memory) (i : Nat) (rest : Log) : Log := (e.base+addr 60,i60) :: (e.base+addr 63,i63) :: (e.base+addr 67,i67) ::
  (if amount a i ≤ remaining m a i i then storeLog e rest else (e.base+addr 69,i69) :: storeLog e rest)
def debitData (a : Args) (i : Nat) (rest : List DataAccess) : List DataAccess :=
  ⟨false,addr (cell a i),8⟩ :: ⟨false,addr (cursor a i+64),8⟩ :: ⟨true,addr (cell a i),8⟩ :: rest
def payLog (e : Env) (m : Memory) (a : Args) (i : Nat) : Nat → Log
  | 0 => doneLog e
  | n+1 => (e.base+addr 52,i52) ::
    (e.base+addr 56,i56) ::
      debitLog e a m i (payLog e m a (i+1) n)
def payData (e : Env) (a : Args) (i : Nat) : Nat → List DataAccess
  | 0 => returnData e
  | n+1 => ⟨false,addr (cursor a i+32),8⟩ ::

      debitData a i (payData e a (i+1) n)
def nextLog (e : Env) (rest : Log) : Log := (e.base+addr 38,i38) :: (e.base+addr 42,i42) :: (e.base+addr 46,i46) :: rest
def checkLog (e : Env) (m : Memory) (a : Args) (i : Nat) : Nat → Log
  | 0 => (e.base+addr 48,i48) :: payLog e m a 0 a.count
  | n+1 => (e.base+addr 29,i29) ::
    (e.base+addr 33,i33) :: (e.base+addr 36,i36) ::
      (if valid a i then nextLog e (checkLog e m a (i+1) n) else badLog e)
def checkData (e : Env) (a : Args) (i : Nat) : Nat → List DataAccess
  | 0 => ⟨false,addr (a.list+16),8⟩ :: payData e a 0 a.count
  | n+1 => ⟨false,addr (cursor a i+32),8⟩ ::

      (if valid a i then checkData e a (i+1) n else returnData e)
def path (e : Env) (m : Memory) (a : Args) := (e.base+addr 0,i0) :: (e.base+addr 4,i4) :: (e.base+addr 7,i7) ::
  (if a.count = 0 then doneLog e else (e.base+addr 9,(i9 (shape a))) :: (e.base+addr 16,(i16 (shape a))) :: (e.base+addr 23,i23) :: (e.base+addr 26,i26) :: checkLog e m a 0 a.count)
def data (e : Env) (a : Args) : List DataAccess := ⟨false,addr (a.list+16),8⟩ ::
  (if a.count = 0 then returnData e else
    ⟨false,addr (balHead a+8),8⟩ :: ⟨false,addr (balHead a),8⟩ :: checkData e a 0 a.count)
private structure Paying (a : Args) (i n : Nat) (s : Cpu) : Prop where
  cur : s.regs.get .rsi = addr (cursor a i)
  left : s.regs.get .rcx = addr (n)
  vals : s.regs.get .r9 = addr (valBase a)
private structure Checking (a : Args) (i n : Nat) (s : Cpu) : Prop where
  src : s.regs.get .rsi = addr (a.list)
  cur : s.regs.get .rdx = addr (cursor a i)
  left : s.regs.get .rcx = addr (n)
  vals : s.regs.get .r9 = addr (valBase a)
  len : s.regs.get .r8 = addr (a.vals)
private theorem finish84 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hg : (shape a).active = false) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem)
    (s84 : Cpu) (H84 : At e s84 84 mem) (ok : Post m a 0 mem.read) :
    Runs e m a s84 (doneLog e) (returnData e) := by
  obtain ⟨s86,eq84⟩ : ∃ t, t = step zeroStatus s84 := ⟨_,rfl⟩
  obtain ⟨H86,set84,keep84⟩ := i84Write H84 eq84
  have post : Post m a (s86.regs.get .rax).toNat mem.read := by rw [set84];exact ok
  have rest := done he ha 86 (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by unfold lengthOf;rw [hg];decide) s86 H86 img post
  exact prepend ha H84 (by rw [H84.memory];exact img) (op := zeroStatus) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide)
    eq84 rfl rfl rfl (items := []) rfl rest
private theorem finish87 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hg : (shape a).active = false) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem)
    (s87 : Cpu) (H87 : At e s87 87 mem) (ok : Post m a 31 mem.read) :
    Runs e m a s87 (badLog e) (returnData e) := by
  obtain ⟨s92,eq87⟩ : ∃ t, t = step i87 s87 := ⟨_,rfl⟩
  obtain ⟨H92,set87,keep87⟩ := i87Write H87 eq87
  have post : Post m a (s92.regs.get .rax).toNat mem.read := by rw [set87];exact ok
  have rest := done he ha 92 (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by unfold lengthOf;rw [hg];decide) s92 H92 img post
  exact prepend ha H87 (by rw [H87.memory];exact img) (op := i87) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide)
    eq87 rfl rfl rfl (items := []) rfl rest

private theorem store {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hg : (shape a).active = false) {i n : Nat} (count : i+(n+1) = a.count)
    {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (paid : Paid m a i mem.read)
    (s71 : Cpu) (H71 : At e s71 71 mem) (l : Paying a i (n+1) s71)
    (ok : valid a i) (ptr : s71.regs.get .rax = addr (cell a i))
    (val : s71.regs.get .rdx = addr (after mem.read a i)) (cont : ∀ mem : Mem, bytesLoaded (imageBytes (shape a)) e.base mem → Paid m a (i+1) mem.read →
      ∀ s, At e s (if n = 0 then 84 else 52) mem → Paying a (i+1) n s →
        Runs e m a s (payLog e m a (i+1) n) (payData e a (i+1) n)) :
    Runs e m a s71 (storeLog e (payLog e m a (i+1) n)) (⟨true,addr (cell a i),8⟩ :: payData e a (i+1) n) := by
  have hb := he.bounds
  have hi : i < a.count := by omega
  have hc := he.cellBounds ok
  have img71 : bytesLoaded (imageBytes (shape a)) e.base s71.mem := by rw [H71.memory];exact img
  obtain ⟨s74,eq71⟩ : ∃ t, t = step i71 s71 := ⟨_,rfl⟩
  have loc71 : s71.regs.get .rax + addr (0) = addr (cell a i) := by rw [ptr];exact BitVec.add_zero _
  have obs71 : accessOf i71 s71 = [⟨true,addr (cell a i),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i71,Ea.addr,Ea.offset] <;> simpa [addr] using loc71
  have val71 : s71.regs.get .rdx = addr (after mem.read a i) := by exact val
  have regs71 : s74.regs = s71.regs := by rw [eq71,i71Step H71.live];rfl
  have H74 : At e s74 74 s74.mem := by
    rw [eq71,i71Step H71.live]
    exact ⟨H71.live,by rw [Cpu.setRip_rip,H71.pc,BitVec.add_assoc];cases a.preset <;> rfl,rfl,H71.regs,H71.direction,H71.fp⟩
  have mem71 : s74.mem = s71.mem.writeSize .q (addr (cell a i)) (addr (after mem.read a i)) := by
    rw [eq71,i71Step H71.live,loc71,val71] <;> rfl
  obtain ⟨img74,w71⟩ := write ha img71 (cell a i) (after mem.read a i) (by unfold Fits;omega)
    (afterBound ..) (fun q h => ⟨i,hi,ok,h⟩)
  rw [← mem71] at img74 w71
  rw [H71.memory] at w71
  have post := paid.step he hi ok w71
  obtain ⟨s78,eq74⟩ : ∃ t, t = step i74 s74 := ⟨_,rfl⟩
  obtain ⟨H78,set74,keep74⟩ := i74Write H74 eq74
  obtain ⟨s82,eq78⟩ : ∃ t, t = step i78 s78 := ⟨_,rfl⟩
  obtain ⟨H82,set78,keep78⟩ := i78Write H78 eq78
  obtain ⟨s84,eq82⟩ : ∃ t, t = step i82 s82 := ⟨_,rfl⟩
  have rem : s78.regs.get .rcx = addr (n+1) := by rw [keep74 .rcx (by decide),regs71,l.left]
  have test : Cc.eval .ne s82.flags = decide (n ≠ 0) := by
    have eq : addr (n+1) = 1#64 ↔ n+1 = 1 := natEq (n+1) 1 (by omega) (by decide)
    rw [eq78,i78Step H78.live]
    change Cc.eval .ne (Flags.sub .q (s78.regs.get .rcx) 1 s78.flags) = _
    rw [neFlag,rem]
    simp [eq]
  obtain ⟨H84,regs82⟩ := jump82 ha hg img74 H82 eq82 _ test
  simp only [ne_eq,ite_not] at H84
  have adv : s84.regs.get .rsi = addr (cursor a (i+1)) := by
    rw [regs82,keep78 _ (by decide),set74,regs71,l.cur,show cursor a (i+1) = cursor a i+48 by unfold cursor;omega]
    unfold addr;rw [BitVec.ofNat_add];rfl
  have left : s84.regs.get .rcx = addr n := by
    rw [regs82,set78,rem]
    unfold addr;rw [BitVec.ofNat_add];simp [BitVec.add_sub_cancel]
  have rest := cont _ img74 post _ H84 ⟨adv,left,by rw [regs82,keep78 .r9 (by decide),keep74 .r9 (by decide),regs71,l.vals]⟩
  have run82 := prepend ha H82 (by rw [H82.memory];exact img74) (op := i82) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq82 rfl rfl rfl (items := []) rfl rest
  have run78 := prepend ha H78 (by rw [H78.memory];exact img74) (op := i78) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq78 rfl rfl rfl (items := []) rfl run82
  have run74 := prepend ha H74 (by rw [H74.memory];exact img74) (op := i74) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq74 rfl rfl rfl (items := []) rfl run78
  have run71 := prepend ha H71 img71 (op := i71) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq71 rfl rfl rfl obs71 run74
  exact run71

private theorem advance {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hg : (shape a).active = false) {i n : Nat} (count : i+(n+1) = a.count)
    (s38 : Cpu) (H38 : At e s38 38 e.cpu.mem) (l : Checking a i (n+1) s38)
    (cont : ∀ s, At e s (if n = 0 then 48 else 29) e.cpu.mem → Checking a (i+1) n s →
      Runs e m a s (checkLog e m a (i+1) n) (checkData e a (i+1) n)) :
    Runs e m a s38 (nextLog e (checkLog e m a (i+1) n)) (checkData e a (i+1) n) := by
  have hb := he.bounds
  have hi : i < a.count := by omega
  obtain ⟨s42,eq38⟩ : ∃ t, t = step i38 s38 := ⟨_,rfl⟩
  obtain ⟨H42,set38,keep38⟩ := i38Write H38 eq38
  obtain ⟨s46,eq42⟩ : ∃ t, t = step i42 s42 := ⟨_,rfl⟩
  obtain ⟨H46,set42,keep42⟩ := i42Write H42 eq42
  obtain ⟨s48,eq46⟩ : ∃ t, t = step i46 s46 := ⟨_,rfl⟩
  have rem : s42.regs.get .rcx = addr (n+1) := by rw [keep38 .rcx (by decide),l.left]
  have test : Cc.eval .ne s46.flags = decide (n ≠ 0) := by
    have eq : addr (n+1) = 1#64 ↔ n+1 = 1 := natEq (n+1) 1 (by omega) (by decide)
    rw [eq42,i42Step H42.live]
    change Cc.eval .ne (Flags.sub .q (s42.regs.get .rcx) 1 s42.flags) = _
    rw [neFlag,rem]
    simp [eq]
  obtain ⟨H48,regs46⟩ := jump46 ha hg (by rw [← ha.1.loaded];exact ha.2.loaded) H46 eq46 _ test
  simp only [ne_eq,ite_not] at H48
  have adv : s48.regs.get .rdx = addr (cursor a (i+1)) := by
    rw [regs46,keep42 _ (by decide),set38,l.cur,show cursor a (i+1) = cursor a i+48 by unfold cursor;omega]
    unfold addr;rw [BitVec.ofNat_add];rfl
  have left : s48.regs.get .rcx = addr n := by
    rw [regs46,set42,rem]
    unfold addr;rw [BitVec.ofNat_add];simp [BitVec.add_sub_cancel]
  have rest := cont _ H48 ⟨by rw [regs46,keep42 .rsi (by decide),keep38 .rsi (by decide),l.src],adv,left,by rw [regs46,keep42 .r9 (by decide),keep38 .r9 (by decide),l.vals],by rw [regs46,keep42 .r8 (by decide),keep38 .r8 (by decide),l.len]⟩
  have run46 := prepend ha H46 (loaded ha H46) (op := i46) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq46 rfl rfl rfl (items := []) rfl rest
  have run42 := prepend ha H42 (loaded ha H42) (op := i42) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq42 rfl rfl rfl (items := []) rfl run46
  have run38 := prepend ha H38 (loaded ha H38) (op := i38) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq38 rfl rfl rfl (items := []) rfl run42
  exact run38

private theorem debit {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hg : (shape a).active = false) {i n : Nat} (count : i+(n+1) = a.count)
    {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (paid : Paid m a i mem.read)
    (s60 : Cpu) (H60 : At e s60 60 mem) (l : Paying a i (n+1) s60)
    (ok : valid a i) (ptr : s60.regs.get .rax = addr (cell a i)) (cont : ∀ mem : Mem, bytesLoaded (imageBytes (shape a)) e.base mem → Paid m a (i+1) mem.read →
      ∀ s, At e s (if n = 0 then 84 else 52) mem → Paying a (i+1) n s →
        Runs e m a s (payLog e m a (i+1) n) (payData e a (i+1) n)) :
    Runs e m a s60 (debitLog e a m i (payLog e m a (i+1) n)) (debitData a i (payData e a (i+1) n)) := by
  have hb := he.bounds
  have hi : i < a.count := by omega
  have hc := he.cellBounds ok
  have hu := he.cursorBounds hi
  obtain ⟨s63,eq60⟩ : ∃ t, t = step i60 s60 := ⟨_,rfl⟩
  obtain ⟨H63,set60,keep60⟩ := i60Write H60 eq60
  obtain ⟨s67,eq63⟩ : ∃ t, t = step i63 s63 := ⟨_,rfl⟩
  obtain ⟨H67,set63,keep63⟩ := i63Write H63 eq63
  obtain ⟨s69,eq67⟩ : ∃ t, t = step i67 s67 := ⟨_,rfl⟩
  have loc60 : s60.regs.get .rax + addr 0 = addr (cell a i) := by rw [ptr];exact BitVec.add_zero _
  have obs60 : accessOf i60 s60 = [⟨false,addr (cell a i),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i60,Ea.addr,Ea.offset] <;> simpa [addr] using loc60
  have val60 : s63.regs.get .rdx = addr (remaining m a i i) := by
    rw [set60,loc60,H60.memory,readSize_q_eq_ofNat_u64At _ mem.read _ (fun _ => rfl) (by unfold Fits;omega),paid.current i hi ok]
  have loc63 : s63.regs.get .rsi + addr 64 = addr (cursor a i+64) := by rw [keep60 _ (by decide),l.cur,← BitVec.ofNat_add]
  have obs63 : accessOf i63 s63 = [⟨false,addr (cursor a i+64),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i63,Ea.addr,Ea.offset] <;> simpa [addr] using loc63
  have val63 : s63.mem.readSize .q (s63.regs.get .rsi + addr 64) = addr (amount a i) := by
    rw [loc63,H63.memory,readSize_q_eq_ofNat_u64At _ mem.read _ (fun _ => rfl) (by unfold Fits;omega),paid.amountEq he hi]
  have up : remaining m a i i < 2^64 := by rw [← paid.current i hi ok];exact GetCurrentEpoch.u64At_lt ..
  have low := (values a i).2.2
  have test : Cc.eval .ae s67.flags = decide (amount a i ≤ remaining m a i i) := by
    rw [eq63,i63Step H63.live]
    change Cc.eval .ae (Flags.sub .q (s63.regs.get .rdx)
      (s63.mem.readSize .q (s63.regs.get .rsi + addr 64)) s63.flags) = _
    simp only [Cc.eval,Flags.sub,Flags.subCF,uval_q,val60,val63,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt up,Nat.mod_eq_of_lt low]
    by_cases h : amount a i ≤ remaining m a i i
    · simp [h,Nat.not_lt.mpr h]
    · simp [h,Nat.lt_of_not_ge h]
  obtain ⟨H69,regs67⟩ := jump67 ha hg img H67 eq67 _ test
  have rest : Runs e m a s69
      (if amount a i ≤ remaining m a i i then storeLog e (payLog e m a (i+1) n)
       else (e.base+addr 69,i69) :: storeLog e (payLog e m a (i+1) n))
      (⟨true,addr (cell a i),8⟩ :: payData e a (i+1) n) := by
    by_cases h : amount a i ≤ remaining m a i i
    · rw [ite_eq_left h] at H69 ⊢
      have value : s69.regs.get .rdx = addr (after mem.read a i) := by
        rw [regs67,set63,val60,val63,after,paid.current i hi ok]
        have eq : remaining m a i i = (remaining m a i i-amount a i)+amount a i := by omega
        conv => lhs;lhs;rw [eq]
        unfold addr;rw [BitVec.ofNat_add,BitVec.add_sub_cancel]
      exact store he ha hg count img paid _ H69 ⟨by rw [regs67,keep63 .rsi (by decide),keep60 .rsi (by decide),l.cur],by rw [regs67,keep63 .rcx (by decide),keep60 .rcx (by decide),l.left],by rw [regs67,keep63 .r9 (by decide),keep60 .r9 (by decide),l.vals]⟩ ok (by rw [regs67,keep63 .rax (by decide),keep60 .rax (by decide),ptr]) value cont
    · rw [ite_eq_right h] at H69 ⊢
      obtain ⟨s71,eq69⟩ : ∃ t, t = step i69 s69 := ⟨_,rfl⟩
      obtain ⟨H71,set69,keep69⟩ := i69Write H69 eq69
      have value : s71.regs.get .rdx = addr (after mem.read a i) := by
        rw [set69,after,paid.current i hi ok,Nat.sub_eq_zero_of_le (by omega)];rfl
      have rest := store he ha hg count img paid _ H71 ⟨by rw [keep69 .rsi (by decide),regs67,keep63 .rsi (by decide),keep60 .rsi (by decide),l.cur],by rw [keep69 .rcx (by decide),regs67,keep63 .rcx (by decide),keep60 .rcx (by decide),l.left],by rw [keep69 .r9 (by decide),regs67,keep63 .r9 (by decide),keep60 .r9 (by decide),l.vals]⟩ ok (by rw [keep69 .rax (by decide),regs67,keep63 .rax (by decide),keep60 .rax (by decide),ptr]) value cont
      have run69 := prepend ha H69 (by rw [H69.memory];exact img) (op := i69) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq69 rfl rfl rfl (items := []) rfl rest
      exact run69
  have run67 := prepend ha H67 (by rw [H67.memory];exact img) (op := i67) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq67 rfl rfl rfl (items := []) rfl rest
  have run63 := prepend ha H63 (by rw [H63.memory];exact img) (op := i63) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq63 rfl rfl rfl obs63 run67
  have run60 := prepend ha H60 (by rw [H60.memory];exact img) (op := i60) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq60 rfl rfl rfl obs60 run63
  exact run60

private theorem payVal {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hg : (shape a).active = false) {i n : Nat} (count : i+(n+1) = a.count)
    {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (paid : Paid m a i mem.read)
    (s56 : Cpu) (H56 : At e s56 56 mem) (l : Paying a i (n+1) s56)
    (idx : s56.regs.get .rax = addr (raw a i)) (ok : valid a i)
    (sel : ¬isBuild a i) (cont : ∀ mem : Mem, bytesLoaded (imageBytes (shape a)) e.base mem → Paid m a (i+1) mem.read →
      ∀ s, At e s (if n = 0 then 84 else 52) mem → Paying a (i+1) n s →
        Runs e m a s (payLog e m a (i+1) n) (payData e a (i+1) n)) :
    Runs e m a s56 ((e.base+addr 56,i56) :: debitLog e a m i (payLog e m a (i+1) n)) (debitData a i (payData e a (i+1) n)) := by
  have hb := he.bounds
  have hi : i < a.count := by omega
  obtain ⟨s60,eq56⟩ : ∃ t, t = step i56 s56 := ⟨_,rfl⟩
  obtain ⟨H60,set56,keep56⟩ := i56Write H56 eq56
  have ptr : s60.regs.get .rax = addr (cell a i) := by
    rw [set56,l.vals,idx,show (8 : Val) = addr 8 from rfl,← BitVec.ofNat_mul,
      ← BitVec.ofNat_add,cellVal sel,valCell,Nat.mul_comm 8]
  have rest := debit he ha hg count img paid _ H60 ⟨by rw [keep56 .rsi (by decide),l.cur],by rw [keep56 .rcx (by decide),l.left],by rw [keep56 .r9 (by decide),l.vals]⟩ ok ptr cont
  have run56 := prepend ha H56 (by rw [H56.memory];exact img) (op := i56) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq56 rfl rfl rfl (items := []) rfl rest
  exact run56

private theorem pay {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hg : (shape a).active = false) (all : allValid a) (n i : Nat) (count : i+n = a.count)
    (mem : Mem) (img : bytesLoaded (imageBytes (shape a)) e.base mem) (paid : Paid m a i mem.read)
    (s52 : Cpu) (H52 : At e s52 (if n = 0 then 84 else 52) mem) (l : Paying a i n s52) :
    Runs e m a s52 (payLog e m a i n) (payData e a i n) := by
  induction n generalizing i mem s52 with
  | zero =>
    have eq : i = a.count := by omega
    subst i
    exact finish84 he ha hg img _ H52 (paid.toApplied.finish all)
  | succ n ih =>
    have hi : i < a.count := by omega
    have hu := he.cursorBounds hi
    have hb := he.bounds
    have H52 : At e s52 52 mem := H52
    have cont := ih (i+1) (by omega)
    rw [payLog,payData]
    obtain ⟨s56,eq52⟩ : ∃ t, t = step i52 s52 := ⟨_,rfl⟩
    obtain ⟨H56,set52,keep52⟩ := i52Write H52 eq52
    have loc52 : s52.regs.get .rsi + addr 32 = addr (cursor a i+32) := by rw [l.cur,← BitVec.ofNat_add]
    have obs52 : accessOf i52 s52 = [⟨false,addr (cursor a i+32),8⟩] := by
      simp [accessOf,dataAccesses,operandAccess,i52,Ea.addr,Ea.offset] <;> simpa [addr] using loc52
    have val52 : s56.regs.get .rax = addr (raw a i) := by
      rw [set52,loc52,H52.memory,readSize_q_eq_ofNat_u64At _ mem.read _ (fun _ => rfl) (by unfold Fits;omega),paid.rawEq he hi]
    have rest := payVal he ha hg count img paid _ H56 ⟨by rw [keep52 .rsi (by decide),l.cur],by rw [keep52 .rcx (by decide),l.left],by rw [keep52 .r9 (by decide),l.vals]⟩ val52 (all i hi)
      (by simp [isBuild,active,hg]) cont
    have run52 := prepend ha H52 (by rw [H52.memory];exact img) (op := i52) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq52 rfl rfl rfl obs52 rest
    exact run52

private theorem checkVal {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hg : (shape a).active = false) {i n : Nat} (count : i+(n+1) = a.count)
    (s33 : Cpu) (H33 : At e s33 33 e.cpu.mem) (l : Checking a i (n+1) s33)
    (idx : s33.regs.get .rax = addr (raw a i))
    (sel : ¬isBuild a i) (cont : valid a i → ∀ s, At e s 38 e.cpu.mem →
      Checking a i (n+1) s → Runs e m a s (nextLog e (checkLog e m a (i+1) n)) (checkData e a (i+1) n)) :
    Runs e m a s33 ((e.base+addr 33,i33) :: (e.base+addr 36,i36) :: (if valid a i then nextLog e (checkLog e m a (i+1) n) else badLog e)) ((if valid a i then checkData e a (i+1) n else returnData e)) := by
  have hb := he.bounds
  have hi : i < a.count := by omega
  obtain ⟨s36,eq33⟩ : ∃ t, t = step i33 s33 := ⟨_,rfl⟩
  obtain ⟨H36,regs33,flags33⟩ := i33Write H33 eq33
  obtain ⟨s38,eq36⟩ : ∃ t, t = step i36 s36 := ⟨_,rfl⟩
  have hr := values a i
  have lo : raw a i < 2^64 := by omega
  have up : a.vals < 2^64 := by omega
  have validEq : valid a i ↔ raw a i < a.vals := by unfold valid;rw [ite_eq_right sel]
  have test : Cc.eval .ae s36.flags = decide (¬valid a i) := by
    rw [flags33]
    apply Bool.eq_iff_iff.mpr
    simp only [Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,idx,l.len,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt up,Nat.mod_eq_of_lt lo,validEq,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
  obtain ⟨H38,regs36⟩ := jump36 ha hg (by rw [← ha.1.loaded];exact ha.2.loaded) H36 eq36 _ test
  simp only [ite_not] at H38
  have rest : Runs e m a s38 (if valid a i then nextLog e (checkLog e m a (i+1) n) else badLog e) (if valid a i then checkData e a (i+1) n else returnData e) := by
    by_cases ok : valid a i
    · simp only [ite_eq_left ok] at H38 ⊢
      exact cont ok _ H38 ⟨by rw [regs36,regs33,l.src],by rw [regs36,regs33,l.cur],by rw [regs36,regs33,l.left],by rw [regs36,regs33,l.vals],by rw [regs36,regs33,l.len]⟩
    · simp only [ite_eq_right ok] at H38 ⊢
      have bad : Post m a 31 e.cpu.mem.read := by
        rw [show e.cpu.mem.read = m from funext ha.2.memory]
        exact postError (fun h => ok (h i hi))
      exact finish87 he ha hg (by rw [← ha.1.loaded];exact ha.2.loaded) _ H38 bad
  have run36 := prepend ha H36 (loaded ha H36) (op := i36) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq36 rfl rfl rfl (items := []) rfl rest
  have run33 := prepend ha H33 (loaded ha H33) (op := i33) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq33 rfl rfl rfl (items := []) rfl run36
  exact run33

private theorem scan {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hg : (shape a).active = false) (pos : a.count ≠ 0) (n i : Nat) (count : i+n = a.count)
    (s : Cpu) (h : At e s (if n = 0 then 48 else 29) e.cpu.mem) (l : Checking a i n s)
    (checked : validThrough a i) : Runs e m a s (checkLog e m a i n) (checkData e a i n) := by
  have hb := he.bounds
  induction n generalizing i s with
  | zero =>
    have eq : i = a.count := by omega
    subst i
    let s48 := s
    have H48 : At e s48 48 e.cpu.mem := h
    obtain ⟨s52,eq48⟩ : ∃ t, t = step i48 s48 := ⟨_,rfl⟩
    obtain ⟨H52,set48,keep48⟩ := i48Write H48 eq48
    have loc48 : s48.regs.get .rsi + addr 16 = addr (a.list+16) := by rw [l.src,← BitVec.ofNat_add]
    have obs48 : accessOf i48 s48 = [⟨false,addr (a.list+16),8⟩] := by
      simp [accessOf,dataAccesses,operandAccess,i48,Ea.addr,Ea.offset] <;> simpa [addr] using loc48
    have val48 : s52.regs.get .rcx = addr (a.count) := by
      rw [set48,loc48,H48.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),he.countEq]
    have paid : Paid m a 0 e.cpu.mem.read := by
      rw [show e.cpu.mem.read = m from funext ha.2.memory]
      exact beginPay m a
    have rest := pay he ha hg checked a.count 0 (by omega) e.cpu.mem (by rw [← ha.1.loaded];exact ha.2.loaded)
      paid s52 (by rw [ite_eq_right pos];exact H52) ⟨(keep48 _ (by decide)).trans l.src,val48,by rw [keep48 .r9 (by decide),l.vals]⟩
    have run48 := prepend ha H48 (loaded ha H48) (op := i48) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq48 rfl rfl rfl obs48 rest
    exact run48
  | succ n ih =>
    have hi : i < a.count := by omega
    have hu := he.cursorBounds hi
    let s29 := s
    have H29 : At e s29 29 e.cpu.mem := h
    have cont (ok : valid a i) (w : Cpu) (hw : At e w 38 e.cpu.mem) (r : Checking a i (n+1) w) :
        Runs e m a w (nextLog e (checkLog e m a (i+1) n)) (checkData e a (i+1) n) :=
      advance he ha hg count w hw r (fun p hp q => ih (i+1) (by omega) p hp q (checkedNext checked ok))
    rw [checkLog,checkData]
    obtain ⟨s33,eq29⟩ : ∃ t, t = step i29 s29 := ⟨_,rfl⟩
    obtain ⟨H33,set29,keep29⟩ := i29Write H29 eq29
    have loc29 : s29.regs.get .rdx + addr 32 = addr (cursor a i+32) := by rw [l.cur,← BitVec.ofNat_add]
    have obs29 : accessOf i29 s29 = [⟨false,addr (cursor a i+32),8⟩] := by
      simp [accessOf,dataAccesses,operandAccess,i29,Ea.addr,Ea.offset] <;> simpa [addr] using loc29
    have val29 : s33.regs.get .rax = addr (raw a i) := by
      rw [set29,loc29,H29.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),he.rawEq hi]
    have rest := checkVal he ha hg count _ H33 ⟨by rw [keep29 .rsi (by decide),l.src],by rw [keep29 .rdx (by decide),l.cur],by rw [keep29 .rcx (by decide),l.left],by rw [keep29 .r9 (by decide),l.vals],by rw [keep29 .r8 (by decide),l.len]⟩ val29
      (by simp [isBuild,active,hg]) cont
    have run29 := prepend ha H29 (loaded ha H29) (op := i29) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq29 rfl rfl rfl obs29 rest
    exact run29
private theorem prepare {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hg : (shape a).active = false) (s9 : Cpu) (H9 : At e s9 9 e.cpu.mem)
    (st : s9.regs.get .rdi = addr a.state) (src : s9.regs.get .rsi = addr a.list)
    (cnt : s9.regs.get .rcx = addr a.count) (pos : a.count ≠ 0) :
    Runs e m a s9 ((e.base+addr 9,(i9 (shape a))) :: (e.base+addr 16,(i16 (shape a))) :: (e.base+addr 23,i23) :: (e.base+addr 26,i26) :: checkLog e m a 0 a.count)
      (⟨false,addr (balHead a+8),8⟩ :: ⟨false,addr (balHead a),8⟩ :: checkData e a 0 a.count) := by
  have hb := he.bounds
  obtain ⟨s16,eq9⟩ : ∃ t, t = step (i9 (shape a)) s9 := ⟨_,rfl⟩
  obtain ⟨H16,set9,keep9⟩ := i9Write (shape a) H9 eq9
  obtain ⟨s23,eq16⟩ : ∃ t, t = step (i16 (shape a)) s16 := ⟨_,rfl⟩
  obtain ⟨H23,set16,keep16⟩ := i16Write (shape a) H16 eq16
  have loc9 : s9.regs.get .rdi + addr (balRef (shape a)+8) = addr (balHead a+8) := by rw [st,← BitVec.ofNat_add];unfold balHead;rw [Nat.add_assoc]
  have obs9 : accessOf (i9 (shape a)) s9 = [⟨false,addr (balHead a+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i9,Ea.addr,Ea.offset] <;> simpa [addr] using loc9
  have val9 : s16.regs.get .r8 = addr (a.vals) := by
    rw [set9,loc9,H9.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),he.valsEq]
  have loc16 : s16.regs.get .rdi + addr (balRef (shape a)) = addr (balHead a) := by rw [keep9 _ (by decide),st,← BitVec.ofNat_add];rfl
  have obs16 : accessOf (i16 (shape a)) s16 = [⟨false,addr (balHead a),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i16,Ea.addr,Ea.offset] <;> simpa [addr] using loc16
  have val16 : s23.regs.get .r9 = addr (a.bals) := by
    rw [set16,loc16,H16.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),he.balEq]
  obtain ⟨s26,eq23⟩ : ∃ t, t = step i23 s23 := ⟨_,rfl⟩
  obtain ⟨H26,set23,keep23⟩ := i23Write H23 eq23
  obtain ⟨s29,eq26⟩ : ∃ t, t = step i26 s26 := ⟨_,rfl⟩
  obtain ⟨H29,set26,keep26⟩ := i26Write H26 eq26
  have vals : s26.regs.get .r9 = addr (valBase a) := by
    rw [set23,val16,keep16 _ (by decide),keep9 _ (by decide),st,← BitVec.ofNat_add,Nat.add_comm];rfl
  have cur : s29.regs.get .rdx = addr (cursor a 0) := by
    rw [set26,keep23 .rsi (by decide),keep16 .rsi (by decide),keep9 .rsi (by decide),src];rfl
  have rest := scan he ha hg pos a.count 0 (by omega) s29 (by rw [ite_eq_right pos];exact H29)
    ⟨by rw [keep26 .rsi (by decide),keep23 .rsi (by decide),keep16 .rsi (by decide),keep9 .rsi (by decide),src],cur,by rw [keep26 .rcx (by decide),keep23 .rcx (by decide),keep16 .rcx (by decide),keep9 .rcx (by decide),cnt],by rw [keep26 .r9 (by decide),vals],by rw [keep26 .r8 (by decide),keep23 .r8 (by decide),keep16 .r8 (by decide),val9]⟩ (by intro i hi;omega)
  have run26 := prepend ha H26 (loaded ha H26) (op := i26) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq26 rfl rfl rfl (items := []) rfl rest
  have run23 := prepend ha H23 (loaded ha H23) (op := i23) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq23 rfl rfl rfl (items := []) rfl run26
  have run16 := prepend ha H16 (loaded ha H16) (op := (i16 (shape a))) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq16 rfl rfl rfl obs16 run23
  have run9 := prepend ha H9 (loaded ha H9) (op := (i9 (shape a))) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq9 rfl rfl rfl obs9 run16
  exact run9
theorem run (e : Env) (m : Memory) (a : Args) (hg : (shape a).active = false) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (path e m a) (data e a) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  let s0 := e.cpu
  have state : s0.regs.get .rdi = addr a.state := ha.2.argValues 0 (by simp [argsList])
  have body : s0.regs.get .rsi = addr a.list := ha.2.argValues 1 (by simp [argsList])
  have hb := he.bounds
  obtain ⟨s4,eq0⟩ : ∃ t, t = step i0 s0 := ⟨_,rfl⟩
  obtain ⟨H4,set0,keep0⟩ := i0Write H0 eq0
  obtain ⟨s7,eq4⟩ : ∃ t, t = step i4 s4 := ⟨_,rfl⟩
  obtain ⟨H7,regs4,flags4⟩ := i4Write H4 eq4
  obtain ⟨s9,eq7⟩ : ∃ t, t = step i7 s7 := ⟨_,rfl⟩
  have loc0 : s0.regs.get .rsi + addr 16 = addr (a.list+16) := by rw [body,← BitVec.ofNat_add]
  have obs0 : accessOf i0 s0 = [⟨false,addr (a.list+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset] <;> simpa [addr] using loc0
  have val0 : s4.regs.get .rcx = addr (a.count) := by
    rw [set0,loc0,H0.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),he.countEq]
  have test : Cc.eval .e s7.flags = decide (a.count = 0) := by
    rw [flags4]
    have zero : addr a.count = 0 ↔ a.count = 0 := natEq a.count 0 (by omega) (by decide)
    simp only [Cpu.setFlags,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q,val0,BitVec.and_self]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,decide_eq_true_eq]
    exact zero
  have init : bytesLoaded (imageBytes (shape a)) e.base e.cpu.mem := by rw [← ha.1.loaded];exact ha.2.loaded
  obtain ⟨H9,regs7⟩ := jump7 ha hg init H7 eq7 _ test
  have rest : Runs e m a s9 (if a.count = 0 then doneLog e else (e.base+addr 9,(i9 (shape a))) :: (e.base+addr 16,(i16 (shape a))) :: (e.base+addr 23,i23) :: (e.base+addr 26,i26) :: checkLog e m a 0 a.count)
      (if a.count = 0 then returnData e else
        ⟨false,addr (balHead a+8),8⟩ :: ⟨false,addr (balHead a),8⟩ :: checkData e a 0 a.count) := by
    by_cases hz : a.count = 0
    · simp only [ite_eq_left hz] at H9 ⊢
      apply finish84 he ha hg init _ H9
      rw [show e.cpu.mem.read = m from funext ha.2.memory]
      exact Applied.finish (by rw [hz];exact start m a) (by unfold allValid;rw [hz];intro i hi;omega)
    · simp only [ite_eq_right hz] at H9 ⊢
      exact prepare he ha hg _ H9 (by rw [regs7,regs4,keep0 .rdi (by decide),state]) (by rw [regs7,regs4,keep0 .rsi (by decide),body])
        (by rw [regs7,regs4,val0]) hz
  have run7 := prepend ha H7 (loaded ha H7) (op := i7) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq7 rfl rfl rfl (items := []) rfl rest
  have run4 := prepend ha H4 (loaded ha H4) (op := i4) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq4 rfl rfl rfl (items := []) rfl run7
  have run0 := prepend ha H0 (loaded ha H0) (op := i0) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq0 rfl rfl rfl obs0 run4
  exact run0
theorem allowed (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    Allowed e a (data e a) := by
  have hb := he.bounds
  have ret : Allowed e a (returnData e) := fun _ h => .inl (List.mem_singleton.mp h)
  have state (p : Nat) (lo : a.state ≤ p) (hi : p+8 ≤ a.state+a.extent) :
      okAccess e a ⟨false,addr p,8⟩ :=
    .inr (.inl ⟨p,8,by unfold Fits;omega,fun q h => .inl (by unfold Within at h ⊢;omega),rfl⟩)
  have src (p : Nat) (lo : a.list ≤ p) (hi : p+8 ≤ a.list+a.listBytes) :
      okAccess e a ⟨false,addr p,8⟩ :=
    .inr (.inl ⟨p,8,by unfold Fits;omega,fun q h => .inr (by unfold Within at h ⊢;omega),rfl⟩)
  have payOk (all : allValid a) (n i : Nat) (ct : i+n = a.count) : Allowed e a (payData e a i n) := by
    induction n generalizing i with
    | zero => exact ret
    | succ n ih =>
      have hi : i < a.count := by omega
      have hu := he.cursorBounds hi
      have ok := all i hi
      have hc := he.cellBounds ok
      have wr : okAccess e a ⟨true,addr (cell a i),8⟩ :=
        .inr (.inr ⟨cell a i,8,by unfold Fits;omega,fun q h => ⟨i,hi,ok,h⟩,rfl⟩)
      have deb : Allowed e a (debitData a i (payData e a (i+1) n)) :=
        (((ih (i+1) (by omega)).add wr).add (src _ (by omega) (by omega))).add (state _ (by omega) (by omega))
      rw [payData]
      refine Allowed.add ?_ (src _ (by omega) (by omega))
      exact deb
  have checkOk (n i : Nat) (checked : validThrough a i) (ct : i+n = a.count) :
      Allowed e a (checkData e a i n) := by
    induction n generalizing i with
    | zero =>
      have eq : i = a.count := by omega
      subst i
      exact (payOk checked a.count 0 (by omega)).add (src _ (by omega) (by omega))
    | succ n ih =>
      have hi : i < a.count := by omega
      have hu := he.cursorBounds hi
      have rest : Allowed e a (if valid a i then checkData e a (i+1) n else returnData e) := by
        split
        · next ok => exact ih (i+1) (checkedNext checked ok) (by omega)
        · exact ret
      rw [checkData]
      refine Allowed.add ?_ (src _ (by omega) (by omega))
      exact rest
  unfold data
  refine Allowed.add ?_ (src _ (by omega) (by omega))
  split
  · exact ret
  · have ok := checkOk a.count 0 (by intro i hi;omega) (by omega)
    exact (ok.add (state _ (by omega) (by omega))).add (state _ (by omega) (by omega))

theorem short (e : Env) (m : Memory) (a : Args) :
    (path e m a).length ≤ stepBound m a ∧ observe e.cpu ((path e m a).map Prod.snd) ≠ [] := by
  have p (n i : Nat) : (payLog e m a i n).length ≤ 2+20*n := by
    induction n generalizing i with
    | zero => simp [payLog,doneLog]
    | succ n ih =>
      have := ih (i+1)
      rw [payLog]
      simp only [debitLog,storeLog,List.length_append,List.length_cons]
      repeat' split
      all_goals simp only [List.length_cons,List.length_nil] <;> omega
  have c (n i : Nat) : (checkLog e m a i n).length ≤ 3+20*a.count+12*n := by
    induction n generalizing i with
    | zero => have := p a.count 0;rw [checkLog,List.length_cons];omega
    | succ n ih =>
      have := ih (i+1)
      rw [checkLog]
      simp only [nextLog,badLog,List.length_cons]
      repeat' split
      all_goals simp only [List.length_cons,List.length_nil] <;> omega
  constructor
  · have := c a.count 0
    unfold path stepBound
    split <;> simp only [doneLog,List.length_cons,List.length_nil] <;> omega
  · simp only [path,List.map_cons,observe,ne_eq,List.cons_ne_nil,not_false_eq_true]

theorem same {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂) (hm : ∀ p, Readable a p → m₁ p = m₂ p) :
    path e₁ m₁ a = path e₂ m₂ a ∧ data e₁ a = data e₂ a := by
  have p (n i : Nat) (all : allValid a) (ct : i+n = a.count) : payLog e₁ m₁ a i n = payLog e₂ m₂ a i n := by
    induction n generalizing i with
    | zero => simp only [payLog,doneLog,hp.1]
    | succ n ih =>
      have eq := sameRemaining he hm (all i (by omega)) i
      rw [payLog,payLog]
      simp only [debitLog,storeLog,eq,ih (i+1) (by omega),hp.1]
  have c (n i : Nat) (checked : validThrough a i) (ct : i+n = a.count) :
      checkLog e₁ m₁ a i n = checkLog e₂ m₂ a i n := by
    induction n generalizing i with
    | zero =>
      have eq : i = a.count := by omega
      subst i
      simp only [checkLog,p a.count 0 checked (by omega),hp.1]
    | succ n ih =>
      rw [checkLog,checkLog]
      by_cases ok : valid a i
      · simp only [ite_eq_left ok,nextLog,ih (i+1) (checkedNext checked ok) (by omega),hp.1]
      · simp only [ite_eq_right ok,badLog,hp.1]
  have pd (n i : Nat) : payData e₁ a i n = payData e₂ a i n := by
    induction n generalizing i with
    | zero => simp only [payData,returnData,hp.2.2.2.2.2.1]
    | succ n ih => rw [payData,payData,ih]
  have cd (n i : Nat) : checkData e₁ a i n = checkData e₂ a i n := by
    induction n generalizing i with
    | zero => rw [checkData,checkData,pd]
    | succ n ih => rw [checkData,checkData,ih];simp only [returnData,hp.2.2.2.2.2.1]
  have scan := c a.count 0 (by intro i hi;omega) (by omega)
  constructor
  · simp only [path,scan,doneLog,hp.1]
  · simp only [data,cd,returnData,hp.2.2.2.2.2.1]
end Legacy
namespace Gloas

private theorem i0Step {s : Cpu} (h : s.ms = none) :
    X86.step i0 s = (s.setReg .q .rcx (s.mem.readSize .q (s.regs.get .rsi + addr 16))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i0Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i0 s) :
    At e b (i+4) mem ∧ b.regs.get .rcx = (s.mem.readSize .q (s.regs.get .rsi + addr 16)) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i0Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hj rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i9Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i9 p) s = (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rdi + addr (balRef p+8)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i9,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i9Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i9 p) s) :
    At e b (i+7) mem ∧ b.regs.get .r8 = (s.mem.readSize .q (s.regs.get .rdi + addr (balRef p+8))) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i9Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i16Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i16 p) s = (s.setReg .q .r9 (s.mem.readSize .q (s.regs.get .rdi + addr (balRef p)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i16,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i16Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i16 p) s) :
    At e b (i+7) mem ∧ b.regs.get .r9 = (s.mem.readSize .q (s.regs.get .rdi + addr (balRef p))) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i16Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i39Step {s : Cpu} (h : s.ms = none) :
    X86.step i39 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdx + addr 32))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i39,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i39Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i39 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rdx + addr 32)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i39Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i63Step {s : Cpu} (h : s.ms = none) :
    X86.step i63 s = (s.setReg .q .rcx (s.mem.readSize .q (s.regs.get .rsi + addr 16))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i63,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i63Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i63 s) :
    At e b (i+4) mem ∧ b.regs.get .rcx = (s.mem.readSize .q (s.regs.get .rsi + addr 16)) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i63Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hj rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i67Step {s : Cpu} (h : s.ms = none) :
    X86.step i67 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi + addr 32))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i67,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i67Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i67 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi + addr 32)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i67Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i80Step {s : Cpu} (h : s.ms = none) :
    X86.step i80 s = (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rax + addr 0))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i80,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i80Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i80 s) :
    At e b (i+3) mem ∧ b.regs.get .rdx = (s.mem.readSize .q (s.regs.get .rax + addr 0)) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i80Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i91Step {s : Cpu} (h : s.ms = none) :
    X86.step i91 s = (s.writeMem .q (s.regs.get .rax + addr 0) (s.regs.get .rdx)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i91,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i23Step {s : Cpu} (h : s.ms = none) :
    X86.step i23 s = ((s.setFlags (Flags.add .q (s.regs.get .r9) (s.regs.get .rdi) s.flags)).setReg .q .r9 (s.regs.get .r9 + (s.regs.get .rdi))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i23,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i23Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i23 s) :
    At e b (i+3) mem ∧ b.regs.get .r9 = (s.regs.get .r9 + (s.regs.get .rdi)) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i23Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i53Step {s : Cpu} (h : s.ms = none) :
    X86.step i53 s = ((s.setFlags (Flags.add .q (s.regs.get .rdx) (48) s.flags)).setReg .q .rdx (s.regs.get .rdx + (48))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i53,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i53Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i53 s) :
    At e b (i+4) mem ∧ b.regs.get .rdx = (s.regs.get .rdx + (48)) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i53Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i57Step {s : Cpu} (h : s.ms = none) :
    X86.step i57 s = ((s.setFlags (Flags.sub .q (s.regs.get .rcx) (1) s.flags)).setReg .q .rcx (s.regs.get .rcx - (1))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i57,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i57Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i57 s) :
    At e b (i+4) mem ∧ b.regs.get .rcx = (s.regs.get .rcx - (1)) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i57Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hj rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i94Step {s : Cpu} (h : s.ms = none) :
    X86.step i94 s = ((s.setFlags (Flags.add .q (s.regs.get .rsi) (48) s.flags)).setReg .q .rsi (s.regs.get .rsi + (48))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i94,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i94Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i94 s) :
    At e b (i+4) mem ∧ b.regs.get .rsi = (s.regs.get .rsi + (48)) ∧
      ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  rw [hb,i94Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrsi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i98Step {s : Cpu} (h : s.ms = none) :
    X86.step i98 s = ((s.setFlags (Flags.sub .q (s.regs.get .rcx) (1) s.flags)).setReg .q .rcx (s.regs.get .rcx - (1))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i98,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i98Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i98 s) :
    At e b (i+4) mem ∧ b.regs.get .rcx = (s.regs.get .rcx - (1)) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i98Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hj rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i83Step {s : Cpu} (h : s.ms = none) :
    X86.step i83 s = ((s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.mem.readSize .q (s.regs.get .rsi + addr 64)) s.flags)).setReg .q .rdx (s.regs.get .rdx - (s.mem.readSize .q (s.regs.get .rsi + addr 64)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i83,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i83Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i83 s) :
    At e b (i+4) mem ∧ b.regs.get .rdx = (s.regs.get .rdx - (s.mem.readSize .q (s.regs.get .rsi + addr 64))) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i83Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i113Step {s : Cpu} (h : s.ms = none) :
    X86.step i113 s = ((s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .r10) s.flags)).setReg .q .rax (s.regs.get .rax - (s.regs.get .r10))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i113,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i113Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i113 s) :
    At e b (i+3) mem ∧ b.regs.get .rax = (s.regs.get .rax - (s.regs.get .r10)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i113Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i127Step {s : Cpu} (h : s.ms = none) :
    X86.step i127 s = ((s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .r10) s.flags)).setReg .q .rax (s.regs.get .rax - (s.regs.get .r10))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i127,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i127Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i127 s) :
    At e b (i+3) mem ∧ b.regs.get .rax = (s.regs.get .rax - (s.regs.get .r10)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i127Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i134Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i134 p) s = ((s.setFlags (Flags.add .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rdi + addr (buildRef p))) s.flags)).setReg .q .rax (s.regs.get .rax + (s.mem.readSize .q (s.regs.get .rdi + addr (buildRef p))))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i134,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i134Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i134 p) s) :
    At e b (i+7) mem ∧ b.regs.get .rax = (s.regs.get .rax + (s.mem.readSize .q (s.regs.get .rdi + addr (buildRef p)))) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i134Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i36Step {s : Cpu} (h : s.ms = none) :
    X86.step i36 s = (s.setReg .q .rdx (s.regs.get .rsi)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i36,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i36Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i36 s) :
    At e b (i+3) mem ∧ b.regs.get .rdx = (s.regs.get .rsi) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i36Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i76Step {s : Cpu} (h : s.ms = none) :
    X86.step i76 s = (s.setReg .q .rax (s.regs.get .r9 + s.regs.get .rax * 8)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i76,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i76Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i76 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.regs.get .r9 + s.regs.get .rax * 8) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i76Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i107Step {s : Cpu} (h : s.ms = none) :
    X86.step i107 s = (s.setReg .q .rax (31)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i107,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i107Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i107 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (31) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i107Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i26Step {s : Cpu} (h : s.ms = none) :
    X86.step i26 s = (s.setReg .q .r10 (addr flag)).setRip (s.rip + 10) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i26,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i26Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i26 s) :
    At e b (i+10) mem ∧ b.regs.get .r10 = (addr flag) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i26Step h.live]
  refine ⟨h.same (len := 10) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i141Step {s : Cpu} (h : s.ms = none) :
    X86.step i141 s = (s.setReg .q .rax (s.regs.get .rdi + s.regs.get .rax + addr 72)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i141,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i141Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i141 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (s.regs.get .rdi + s.regs.get .rax + addr 72) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i141Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem mulExact (x y : Val) : (Value.imulPair .q x y).1 = x*y := by
  let z := Value.sval .q x * Value.sval .q y
  change BitVec.ofNat 64 ((z % (2^128 : Int)).toNat % 2^64) = _
  have mod64 (x : Val) : Value.sval .q x % 2^64 = (x.toNat : Int) := by
    have h := x.isLt
    simp only [Value.sval,uval_q,Size.bits]
    split <;> omega
  have h : (z % (2^128 : Int)).toNat % 2^64 = (x.toNat * y.toNat) % 2^64 := by
    apply Int.ofNat_inj.mp
    rw [Int.natCast_emod,Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)),Int.natCast_emod,
      Int.natCast_mul,Int.natCast_pow,show ((2 : Nat) : Int) = 2 from rfl,Int.emod_emod_of_dvd _ (by decide : (2:Int)^64 ∣ 2^128)]
    unfold z
    rw [Int.mul_emod (Value.sval .q x),mod64,mod64]
  rw [h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat,BitVec.toNat_mul,Nat.mod_mod]
private theorem i130Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i130 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = s.regs.get .rax * addr 96 ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i130,step_imulr .q .rax _ (some (addr 96)) (show Live s from h.live) rfl rfl]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hg _ _ _ _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Cpu.readOperand,getReg_q,Value.writeView,Regs.get_set_same,mulExact,trunc_q]
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i4Step {s : Cpu} (h : s.ms = none) :
    X86.step i4 s = (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rcx &&& s.regs.get .rcx) s.undefBit.1 s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i4,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i4Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i4 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rcx &&& s.regs.get .rcx) s.undefBit.1 s.flags)).flags := by
  rw [hb,i4Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩
private theorem i48Step {s : Cpu} (h : s.ms = none) :
    X86.step i48 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .r8) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i48,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i48Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i48 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .r8) s.flags)).flags := by
  rw [hb,i48Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩
private theorem i43Step {s : Cpu} (h : s.ms = none) :
    X86.step i43 s = (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rax &&& s.regs.get .r10) s.undefBit.1 s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i43,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i43Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i43 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rax &&& s.regs.get .r10) s.undefBit.1 s.flags)).flags := by
  rw [hb,i43Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩
private theorem i71Step {s : Cpu} (h : s.ms = none) :
    X86.step i71 s = (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rax &&& s.regs.get .r10) s.undefBit.1 s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i71,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i71Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i71 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rax &&& s.regs.get .r10) s.undefBit.1 s.flags)).flags := by
  rw [hb,i71Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩
private theorem i116Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i116 p) s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rdi + addr (buildRef p+8))) s.flags)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i116,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i116Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i116 p) s) :
    At e b (i+7) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rdi + addr (buildRef p+8))) s.flags)).flags := by
  rw [hb,i116Step p h.live]
  exact ⟨h.same (len := 7) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩
private theorem jump7 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) (hg : (shape a).active = true) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 7 mem) (ht : t = step i7 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .e s.flags = decide P) :
    At e t (if P then 104 else 9) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 9 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (95) = e.base + addr 104 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (95)) = true := by
    rw [jump]
    exact (img.2 ⟨104,by rw [bodySize];unfold lengthOf;rw [hg];decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 104 else e.base+addr 9} := by
    rw [ht,i7,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump46 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) (hg : (shape a).active = true) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 46 mem) (ht : t = step i46 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 113 else 48) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 48 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (65) = e.base + addr 113 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (65)) = true := by
    rw [jump]
    exact (img.2 ⟨113,by rw [bodySize];unfold lengthOf;rw [hg];decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 113 else e.base+addr 48} := by
    rw [ht,i46,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump51 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) (hg : (shape a).active = true) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 51 mem) (ht : t = step i51 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ae s.flags = decide P) :
    At e t (if P then 107 else 53) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 53 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (54) = e.base + addr 107 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (54)) = true := by
    rw [jump]
    exact (img.2 ⟨107,by rw [bodySize];unfold lengthOf;rw [hg];decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 107 else e.base+addr 53} := by
    rw [ht,i51,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump61 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) (hg : (shape a).active = true) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 61 mem) (ht : t = step i61 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 39 else 63) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 63 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (-24) = e.base + addr 39 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-24)) = true := by
    rw [jump]
    exact (img.2 ⟨39,by rw [bodySize];unfold lengthOf;rw [hg];decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 39 else e.base+addr 63} := by
    rw [ht,i61,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump74 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) (hg : (shape a).active = true) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 74 mem) (ht : t = step i74 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 127 else 76) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 76 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (51) = e.base + addr 127 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (51)) = true := by
    rw [jump]
    exact (img.2 ⟨127,by rw [bodySize];unfold lengthOf;rw [hg];decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 127 else e.base+addr 76} := by
    rw [ht,i74,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump87 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) (hg : (shape a).active = true) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 87 mem) (ht : t = step i87 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ae s.flags = decide P) :
    At e t (if P then 91 else 89) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 89 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (2) = e.base + addr 91 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (2)) = true := by
    rw [jump]
    exact (img.2 ⟨91,by rw [bodySize];unfold lengthOf;rw [hg];decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 91 else e.base+addr 89} := by
    rw [ht,i87,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump102 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) (hg : (shape a).active = true) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 102 mem) (ht : t = step i102 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 67 else 104) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 104 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (-37) = e.base + addr 67 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-37)) = true := by
    rw [jump]
    exact (img.2 ⟨67,by rw [bodySize];unfold lengthOf;rw [hg];decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 67 else e.base+addr 104} := by
    rw [ht,i102,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump123 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) (hg : (shape a).active = true) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 123 mem) (ht : t = step i123 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .b s.flags = decide P) :
    At e t (if P then 53 else 125) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 125 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (-72) = e.base + addr 53 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-72)) = true := by
    rw [jump]
    exact (img.2 ⟨53,by rw [bodySize];unfold lengthOf;rw [hg];decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 53 else e.base+addr 125} := by
    rw [ht,i123,step_jcc .b _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump125 {e : Env} {s t : Cpu} {a : Args} (hg : (shape a).active = true) {mem : Mem}
    (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 125 mem)
    (ht : t = step i125 s) : At e t 107 mem ∧ t.regs = s.regs := by
  have loc : s.rip + addr 2 + (-20) = e.base + addr 107 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have canon : canonical (s.rip + addr 2 + (-20)) = true := by
    rw [loc];exact (img.2 ⟨107,by rw [bodySize];unfold lengthOf;rw [hg];decide⟩).1
  rw [ht,i125,step_jmp_rel (-20) h.live canon,loc]
  exact ⟨⟨h.live,rfl,h.memory,h.regs,h.direction,h.fp⟩,rfl⟩
private theorem jump146 {e : Env} {s t : Cpu} {a : Args} (hg : (shape a).active = true) {mem : Mem}
    (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 146 mem)
    (ht : t = step i146 s) : At e t 80 mem ∧ t.regs = s.regs := by
  have loc : s.rip + addr 2 + (-68) = e.base + addr 80 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have canon : canonical (s.rip + addr 2 + (-68)) = true := by
    rw [loc];exact (img.2 ⟨80,by rw [bodySize];unfold lengthOf;rw [hg];decide⟩).1
  rw [ht,i146,step_jmp_rel (-68) h.live canon,loc]
  exact ⟨⟨h.live,rfl,h.memory,h.regs,h.direction,h.fp⟩,rfl⟩
private theorem i104Step {s : Cpu} (h : s.ms = none) :
    X86.step zeroStatus s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,zeroStatus,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i104Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = (0) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i104Step h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | contradiction | rfl
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i89Step {s : Cpu} (h : s.ms = none) :
    X86.step i89 s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rdx (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i89,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i89Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i89 s) :
    At e b (i+2) mem ∧ b.regs.get .rdx = (0) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i89Step h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | contradiction | rfl
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
def badLog (e : Env) : Log := (e.base+addr 107,i107) :: (e.base+addr 112,returnInstr) :: []
def doneLog (e : Env) : Log := (e.base+addr 104,zeroStatus) :: (e.base+addr 106,returnInstr) :: []
def storeLog (e : Env) (rest : Log) : Log := (e.base+addr 91,i91) :: (e.base+addr 94,i94) :: (e.base+addr 98,i98) :: (e.base+addr 102,i102) :: rest
def debitLog (e : Env) (a : Args) (m : Memory) (i : Nat) (rest : Log) : Log := (e.base+addr 80,i80) :: (e.base+addr 83,i83) :: (e.base+addr 87,i87) ::
  (if amount a i ≤ remaining m a i i then storeLog e rest else (e.base+addr 89,i89) :: storeLog e rest)
def debitData (a : Args) (i : Nat) (rest : List DataAccess) : List DataAccess :=
  ⟨false,addr (cell a i),8⟩ :: ⟨false,addr (cursor a i+64),8⟩ :: ⟨true,addr (cell a i),8⟩ :: rest
def payLog (e : Env) (m : Memory) (a : Args) (i : Nat) : Nat → Log
  | 0 => doneLog e
  | n+1 => (e.base+addr 67,i67) :: (e.base+addr 71,i71) :: (e.base+addr 74,i74) ::
    (if isBuild a i then (e.base+addr 127,i127) :: (e.base+addr 130,i130) :: (e.base+addr 134,(i134 (shape a))) :: (e.base+addr 141,i141) :: (e.base+addr 146,i146) :: [] else (e.base+addr 76,i76) :: []) ++
      debitLog e a m i (payLog e m a (i+1) n)
def payData (e : Env) (a : Args) (i : Nat) : Nat → List DataAccess
  | 0 => returnData e
  | n+1 => ⟨false,addr (cursor a i+32),8⟩ ::
    (if isBuild a i then [⟨false,addr (buildHead a),8⟩] else []) ++
      debitData a i (payData e a (i+1) n)
def nextLog (e : Env) (rest : Log) : Log := (e.base+addr 53,i53) :: (e.base+addr 57,i57) :: (e.base+addr 61,i61) :: rest
def checkLog (e : Env) (m : Memory) (a : Args) (i : Nat) : Nat → Log
  | 0 => (e.base+addr 63,i63) :: payLog e m a 0 a.count
  | n+1 => (e.base+addr 39,i39) :: (e.base+addr 43,i43) :: (e.base+addr 46,i46) ::
    (if isBuild a i then (e.base+addr 113,i113) :: (e.base+addr 116,(i116 (shape a))) :: (e.base+addr 123,i123) :: (if valid a i then nextLog e (checkLog e m a (i+1) n) else (e.base+addr 125,i125) :: badLog e) else (e.base+addr 48,i48) :: (e.base+addr 51,i51) ::
      (if valid a i then nextLog e (checkLog e m a (i+1) n) else badLog e))
def checkData (e : Env) (a : Args) (i : Nat) : Nat → List DataAccess
  | 0 => ⟨false,addr (a.list+16),8⟩ :: payData e a 0 a.count
  | n+1 => ⟨false,addr (cursor a i+32),8⟩ ::
    (if isBuild a i then [⟨false,addr (buildHead a+8),8⟩] else []) ++
      (if valid a i then checkData e a (i+1) n else returnData e)
def path (e : Env) (m : Memory) (a : Args) := (e.base+addr 0,i0) :: (e.base+addr 4,i4) :: (e.base+addr 7,i7) ::
  (if a.count = 0 then doneLog e else (e.base+addr 9,(i9 (shape a))) :: (e.base+addr 16,(i16 (shape a))) :: (e.base+addr 23,i23) :: (e.base+addr 26,i26) :: (e.base+addr 36,i36) :: checkLog e m a 0 a.count)
def data (e : Env) (a : Args) : List DataAccess := ⟨false,addr (a.list+16),8⟩ ::
  (if a.count = 0 then returnData e else
    ⟨false,addr (balHead a+8),8⟩ :: ⟨false,addr (balHead a),8⟩ :: checkData e a 0 a.count)
private structure Paying (a : Args) (i n : Nat) (s : Cpu) : Prop where
  cur : s.regs.get .rsi = addr (cursor a i)
  left : s.regs.get .rcx = addr (n)
  vals : s.regs.get .r9 = addr (valBase a)
  st : s.regs.get .rdi = addr (a.state)
  flagReg : s.regs.get .r10 = addr (flag)
private structure Checking (a : Args) (i n : Nat) (s : Cpu) : Prop where
  src : s.regs.get .rsi = addr (a.list)
  cur : s.regs.get .rdx = addr (cursor a i)
  left : s.regs.get .rcx = addr (n)
  vals : s.regs.get .r9 = addr (valBase a)
  st : s.regs.get .rdi = addr (a.state)
  flagReg : s.regs.get .r10 = addr (flag)
  len : s.regs.get .r8 = addr (a.vals)
private theorem finish104 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hg : (shape a).active = true) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem)
    (s104 : Cpu) (H104 : At e s104 104 mem) (ok : Post m a 0 mem.read) :
    Runs e m a s104 (doneLog e) (returnData e) := by
  obtain ⟨s106,eq104⟩ : ∃ t, t = step zeroStatus s104 := ⟨_,rfl⟩
  obtain ⟨H106,set104,keep104⟩ := i104Write H104 eq104
  have post : Post m a (s106.regs.get .rax).toNat mem.read := by rw [set104];exact ok
  have rest := done he ha 106 (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by unfold lengthOf;rw [hg];decide) s106 H106 img post
  exact prepend ha H104 (by rw [H104.memory];exact img) (op := zeroStatus) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide)
    eq104 rfl rfl rfl (items := []) rfl rest
private theorem finish107 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hg : (shape a).active = true) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem)
    (s107 : Cpu) (H107 : At e s107 107 mem) (ok : Post m a 31 mem.read) :
    Runs e m a s107 (badLog e) (returnData e) := by
  obtain ⟨s112,eq107⟩ : ∃ t, t = step i107 s107 := ⟨_,rfl⟩
  obtain ⟨H112,set107,keep107⟩ := i107Write H107 eq107
  have post : Post m a (s112.regs.get .rax).toNat mem.read := by rw [set107];exact ok
  have rest := done he ha 112 (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by unfold lengthOf;rw [hg];decide) s112 H112 img post
  exact prepend ha H107 (by rw [H107.memory];exact img) (op := i107) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide)
    eq107 rfl rfl rfl (items := []) rfl rest

private theorem store {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hg : (shape a).active = true) {i n : Nat} (count : i+(n+1) = a.count)
    {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (paid : Paid m a i mem.read)
    (s91 : Cpu) (H91 : At e s91 91 mem) (l : Paying a i (n+1) s91)
    (ok : valid a i) (ptr : s91.regs.get .rax = addr (cell a i))
    (val : s91.regs.get .rdx = addr (after mem.read a i)) (cont : ∀ mem : Mem, bytesLoaded (imageBytes (shape a)) e.base mem → Paid m a (i+1) mem.read →
      ∀ s, At e s (if n = 0 then 104 else 67) mem → Paying a (i+1) n s →
        Runs e m a s (payLog e m a (i+1) n) (payData e a (i+1) n)) :
    Runs e m a s91 (storeLog e (payLog e m a (i+1) n)) (⟨true,addr (cell a i),8⟩ :: payData e a (i+1) n) := by
  have hb := he.bounds
  have hi : i < a.count := by omega
  have hc := he.cellBounds ok
  have img91 : bytesLoaded (imageBytes (shape a)) e.base s91.mem := by rw [H91.memory];exact img
  obtain ⟨s94,eq91⟩ : ∃ t, t = step i91 s91 := ⟨_,rfl⟩
  have loc91 : s91.regs.get .rax + addr (0) = addr (cell a i) := by rw [ptr];exact BitVec.add_zero _
  have obs91 : accessOf i91 s91 = [⟨true,addr (cell a i),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i91,Ea.addr,Ea.offset] <;> simpa [addr] using loc91
  have val91 : s91.regs.get .rdx = addr (after mem.read a i) := by exact val
  have regs91 : s94.regs = s91.regs := by rw [eq91,i91Step H91.live];rfl
  have H94 : At e s94 94 s94.mem := by
    rw [eq91,i91Step H91.live]
    exact ⟨H91.live,by rw [Cpu.setRip_rip,H91.pc,BitVec.add_assoc];cases a.preset <;> rfl,rfl,H91.regs,H91.direction,H91.fp⟩
  have mem91 : s94.mem = s91.mem.writeSize .q (addr (cell a i)) (addr (after mem.read a i)) := by
    rw [eq91,i91Step H91.live,loc91,val91] <;> rfl
  obtain ⟨img94,w91⟩ := write ha img91 (cell a i) (after mem.read a i) (by unfold Fits;omega)
    (afterBound ..) (fun q h => ⟨i,hi,ok,h⟩)
  rw [← mem91] at img94 w91
  rw [H91.memory] at w91
  have post := paid.step he hi ok w91
  obtain ⟨s98,eq94⟩ : ∃ t, t = step i94 s94 := ⟨_,rfl⟩
  obtain ⟨H98,set94,keep94⟩ := i94Write H94 eq94
  obtain ⟨s102,eq98⟩ : ∃ t, t = step i98 s98 := ⟨_,rfl⟩
  obtain ⟨H102,set98,keep98⟩ := i98Write H98 eq98
  obtain ⟨s104,eq102⟩ : ∃ t, t = step i102 s102 := ⟨_,rfl⟩
  have rem : s98.regs.get .rcx = addr (n+1) := by rw [keep94 .rcx (by decide),regs91,l.left]
  have test : Cc.eval .ne s102.flags = decide (n ≠ 0) := by
    have eq : addr (n+1) = 1#64 ↔ n+1 = 1 := natEq (n+1) 1 (by omega) (by decide)
    rw [eq98,i98Step H98.live]
    change Cc.eval .ne (Flags.sub .q (s98.regs.get .rcx) 1 s98.flags) = _
    rw [neFlag,rem]
    simp [eq]
  obtain ⟨H104,regs102⟩ := jump102 ha hg img94 H102 eq102 _ test
  simp only [ne_eq,ite_not] at H104
  have adv : s104.regs.get .rsi = addr (cursor a (i+1)) := by
    rw [regs102,keep98 _ (by decide),set94,regs91,l.cur,show cursor a (i+1) = cursor a i+48 by unfold cursor;omega]
    unfold addr;rw [BitVec.ofNat_add];rfl
  have left : s104.regs.get .rcx = addr n := by
    rw [regs102,set98,rem]
    unfold addr;rw [BitVec.ofNat_add];simp [BitVec.add_sub_cancel]
  have rest := cont _ img94 post _ H104 ⟨adv,left,by rw [regs102,keep98 .r9 (by decide),keep94 .r9 (by decide),regs91,l.vals],by rw [regs102,keep98 .rdi (by decide),keep94 .rdi (by decide),regs91,l.st],by rw [regs102,keep98 .r10 (by decide),keep94 .r10 (by decide),regs91,l.flagReg]⟩
  have run102 := prepend ha H102 (by rw [H102.memory];exact img94) (op := i102) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq102 rfl rfl rfl (items := []) rfl rest
  have run98 := prepend ha H98 (by rw [H98.memory];exact img94) (op := i98) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq98 rfl rfl rfl (items := []) rfl run102
  have run94 := prepend ha H94 (by rw [H94.memory];exact img94) (op := i94) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq94 rfl rfl rfl (items := []) rfl run98
  have run91 := prepend ha H91 img91 (op := i91) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq91 rfl rfl rfl obs91 run94
  exact run91

private theorem advance {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hg : (shape a).active = true) {i n : Nat} (count : i+(n+1) = a.count)
    (s53 : Cpu) (H53 : At e s53 53 e.cpu.mem) (l : Checking a i (n+1) s53)
    (cont : ∀ s, At e s (if n = 0 then 63 else 39) e.cpu.mem → Checking a (i+1) n s →
      Runs e m a s (checkLog e m a (i+1) n) (checkData e a (i+1) n)) :
    Runs e m a s53 (nextLog e (checkLog e m a (i+1) n)) (checkData e a (i+1) n) := by
  have hb := he.bounds
  have hi : i < a.count := by omega
  obtain ⟨s57,eq53⟩ : ∃ t, t = step i53 s53 := ⟨_,rfl⟩
  obtain ⟨H57,set53,keep53⟩ := i53Write H53 eq53
  obtain ⟨s61,eq57⟩ : ∃ t, t = step i57 s57 := ⟨_,rfl⟩
  obtain ⟨H61,set57,keep57⟩ := i57Write H57 eq57
  obtain ⟨s63,eq61⟩ : ∃ t, t = step i61 s61 := ⟨_,rfl⟩
  have rem : s57.regs.get .rcx = addr (n+1) := by rw [keep53 .rcx (by decide),l.left]
  have test : Cc.eval .ne s61.flags = decide (n ≠ 0) := by
    have eq : addr (n+1) = 1#64 ↔ n+1 = 1 := natEq (n+1) 1 (by omega) (by decide)
    rw [eq57,i57Step H57.live]
    change Cc.eval .ne (Flags.sub .q (s57.regs.get .rcx) 1 s57.flags) = _
    rw [neFlag,rem]
    simp [eq]
  obtain ⟨H63,regs61⟩ := jump61 ha hg (by rw [← ha.1.loaded];exact ha.2.loaded) H61 eq61 _ test
  simp only [ne_eq,ite_not] at H63
  have adv : s63.regs.get .rdx = addr (cursor a (i+1)) := by
    rw [regs61,keep57 _ (by decide),set53,l.cur,show cursor a (i+1) = cursor a i+48 by unfold cursor;omega]
    unfold addr;rw [BitVec.ofNat_add];rfl
  have left : s63.regs.get .rcx = addr n := by
    rw [regs61,set57,rem]
    unfold addr;rw [BitVec.ofNat_add];simp [BitVec.add_sub_cancel]
  have rest := cont _ H63 ⟨by rw [regs61,keep57 .rsi (by decide),keep53 .rsi (by decide),l.src],adv,left,by rw [regs61,keep57 .r9 (by decide),keep53 .r9 (by decide),l.vals],by rw [regs61,keep57 .rdi (by decide),keep53 .rdi (by decide),l.st],by rw [regs61,keep57 .r10 (by decide),keep53 .r10 (by decide),l.flagReg],by rw [regs61,keep57 .r8 (by decide),keep53 .r8 (by decide),l.len]⟩
  have run61 := prepend ha H61 (loaded ha H61) (op := i61) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq61 rfl rfl rfl (items := []) rfl rest
  have run57 := prepend ha H57 (loaded ha H57) (op := i57) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq57 rfl rfl rfl (items := []) rfl run61
  have run53 := prepend ha H53 (loaded ha H53) (op := i53) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq53 rfl rfl rfl (items := []) rfl run57
  exact run53

private theorem debit {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hg : (shape a).active = true) {i n : Nat} (count : i+(n+1) = a.count)
    {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (paid : Paid m a i mem.read)
    (s80 : Cpu) (H80 : At e s80 80 mem) (l : Paying a i (n+1) s80)
    (ok : valid a i) (ptr : s80.regs.get .rax = addr (cell a i)) (cont : ∀ mem : Mem, bytesLoaded (imageBytes (shape a)) e.base mem → Paid m a (i+1) mem.read →
      ∀ s, At e s (if n = 0 then 104 else 67) mem → Paying a (i+1) n s →
        Runs e m a s (payLog e m a (i+1) n) (payData e a (i+1) n)) :
    Runs e m a s80 (debitLog e a m i (payLog e m a (i+1) n)) (debitData a i (payData e a (i+1) n)) := by
  have hb := he.bounds
  have hi : i < a.count := by omega
  have hc := he.cellBounds ok
  have hu := he.cursorBounds hi
  obtain ⟨s83,eq80⟩ : ∃ t, t = step i80 s80 := ⟨_,rfl⟩
  obtain ⟨H83,set80,keep80⟩ := i80Write H80 eq80
  obtain ⟨s87,eq83⟩ : ∃ t, t = step i83 s83 := ⟨_,rfl⟩
  obtain ⟨H87,set83,keep83⟩ := i83Write H83 eq83
  obtain ⟨s89,eq87⟩ : ∃ t, t = step i87 s87 := ⟨_,rfl⟩
  have loc80 : s80.regs.get .rax + addr 0 = addr (cell a i) := by rw [ptr];exact BitVec.add_zero _
  have obs80 : accessOf i80 s80 = [⟨false,addr (cell a i),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i80,Ea.addr,Ea.offset] <;> simpa [addr] using loc80
  have val80 : s83.regs.get .rdx = addr (remaining m a i i) := by
    rw [set80,loc80,H80.memory,readSize_q_eq_ofNat_u64At _ mem.read _ (fun _ => rfl) (by unfold Fits;omega),paid.current i hi ok]
  have loc83 : s83.regs.get .rsi + addr 64 = addr (cursor a i+64) := by rw [keep80 _ (by decide),l.cur,← BitVec.ofNat_add]
  have obs83 : accessOf i83 s83 = [⟨false,addr (cursor a i+64),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i83,Ea.addr,Ea.offset] <;> simpa [addr] using loc83
  have val83 : s83.mem.readSize .q (s83.regs.get .rsi + addr 64) = addr (amount a i) := by
    rw [loc83,H83.memory,readSize_q_eq_ofNat_u64At _ mem.read _ (fun _ => rfl) (by unfold Fits;omega),paid.amountEq he hi]
  have up : remaining m a i i < 2^64 := by rw [← paid.current i hi ok];exact GetCurrentEpoch.u64At_lt ..
  have low := (values a i).2.2
  have test : Cc.eval .ae s87.flags = decide (amount a i ≤ remaining m a i i) := by
    rw [eq83,i83Step H83.live]
    change Cc.eval .ae (Flags.sub .q (s83.regs.get .rdx)
      (s83.mem.readSize .q (s83.regs.get .rsi + addr 64)) s83.flags) = _
    simp only [Cc.eval,Flags.sub,Flags.subCF,uval_q,val80,val83,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt up,Nat.mod_eq_of_lt low]
    by_cases h : amount a i ≤ remaining m a i i
    · simp [h,Nat.not_lt.mpr h]
    · simp [h,Nat.lt_of_not_ge h]
  obtain ⟨H89,regs87⟩ := jump87 ha hg img H87 eq87 _ test
  have rest : Runs e m a s89
      (if amount a i ≤ remaining m a i i then storeLog e (payLog e m a (i+1) n)
       else (e.base+addr 89,i89) :: storeLog e (payLog e m a (i+1) n))
      (⟨true,addr (cell a i),8⟩ :: payData e a (i+1) n) := by
    by_cases h : amount a i ≤ remaining m a i i
    · rw [ite_eq_left h] at H89 ⊢
      have value : s89.regs.get .rdx = addr (after mem.read a i) := by
        rw [regs87,set83,val80,val83,after,paid.current i hi ok]
        have eq : remaining m a i i = (remaining m a i i-amount a i)+amount a i := by omega
        conv => lhs;lhs;rw [eq]
        unfold addr;rw [BitVec.ofNat_add,BitVec.add_sub_cancel]
      exact store he ha hg count img paid _ H89 ⟨by rw [regs87,keep83 .rsi (by decide),keep80 .rsi (by decide),l.cur],by rw [regs87,keep83 .rcx (by decide),keep80 .rcx (by decide),l.left],by rw [regs87,keep83 .r9 (by decide),keep80 .r9 (by decide),l.vals],by rw [regs87,keep83 .rdi (by decide),keep80 .rdi (by decide),l.st],by rw [regs87,keep83 .r10 (by decide),keep80 .r10 (by decide),l.flagReg]⟩ ok (by rw [regs87,keep83 .rax (by decide),keep80 .rax (by decide),ptr]) value cont
    · rw [ite_eq_right h] at H89 ⊢
      obtain ⟨s91,eq89⟩ : ∃ t, t = step i89 s89 := ⟨_,rfl⟩
      obtain ⟨H91,set89,keep89⟩ := i89Write H89 eq89
      have value : s91.regs.get .rdx = addr (after mem.read a i) := by
        rw [set89,after,paid.current i hi ok,Nat.sub_eq_zero_of_le (by omega)];rfl
      have rest := store he ha hg count img paid _ H91 ⟨by rw [keep89 .rsi (by decide),regs87,keep83 .rsi (by decide),keep80 .rsi (by decide),l.cur],by rw [keep89 .rcx (by decide),regs87,keep83 .rcx (by decide),keep80 .rcx (by decide),l.left],by rw [keep89 .r9 (by decide),regs87,keep83 .r9 (by decide),keep80 .r9 (by decide),l.vals],by rw [keep89 .rdi (by decide),regs87,keep83 .rdi (by decide),keep80 .rdi (by decide),l.st],by rw [keep89 .r10 (by decide),regs87,keep83 .r10 (by decide),keep80 .r10 (by decide),l.flagReg]⟩ ok (by rw [keep89 .rax (by decide),regs87,keep83 .rax (by decide),keep80 .rax (by decide),ptr]) value cont
      have run89 := prepend ha H89 (by rw [H89.memory];exact img) (op := i89) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq89 rfl rfl rfl (items := []) rfl rest
      exact run89
  have run87 := prepend ha H87 (by rw [H87.memory];exact img) (op := i87) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq87 rfl rfl rfl (items := []) rfl rest
  have run83 := prepend ha H83 (by rw [H83.memory];exact img) (op := i83) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq83 rfl rfl rfl obs83 run87
  have run80 := prepend ha H80 (by rw [H80.memory];exact img) (op := i80) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq80 rfl rfl rfl obs80 run83
  exact run80

private theorem payVal {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hg : (shape a).active = true) {i n : Nat} (count : i+(n+1) = a.count)
    {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (paid : Paid m a i mem.read)
    (s76 : Cpu) (H76 : At e s76 76 mem) (l : Paying a i (n+1) s76)
    (idx : s76.regs.get .rax = addr (raw a i)) (ok : valid a i)
    (sel : ¬isBuild a i) (cont : ∀ mem : Mem, bytesLoaded (imageBytes (shape a)) e.base mem → Paid m a (i+1) mem.read →
      ∀ s, At e s (if n = 0 then 104 else 67) mem → Paying a (i+1) n s →
        Runs e m a s (payLog e m a (i+1) n) (payData e a (i+1) n)) :
    Runs e m a s76 ((e.base+addr 76,i76) :: debitLog e a m i (payLog e m a (i+1) n)) (debitData a i (payData e a (i+1) n)) := by
  have hb := he.bounds
  have hi : i < a.count := by omega
  obtain ⟨s80,eq76⟩ : ∃ t, t = step i76 s76 := ⟨_,rfl⟩
  obtain ⟨H80,set76,keep76⟩ := i76Write H76 eq76
  have ptr : s80.regs.get .rax = addr (cell a i) := by
    rw [set76,l.vals,idx,show (8 : Val) = addr 8 from rfl,← BitVec.ofNat_mul,
      ← BitVec.ofNat_add,cellVal sel,valCell,Nat.mul_comm 8]
  have rest := debit he ha hg count img paid _ H80 ⟨by rw [keep76 .rsi (by decide),l.cur],by rw [keep76 .rcx (by decide),l.left],by rw [keep76 .r9 (by decide),l.vals],by rw [keep76 .rdi (by decide),l.st],by rw [keep76 .r10 (by decide),l.flagReg]⟩ ok ptr cont
  have run76 := prepend ha H76 (by rw [H76.memory];exact img) (op := i76) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq76 rfl rfl rfl (items := []) rfl rest
  exact run76

private theorem payBuilder {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hg : (shape a).active = true) {i n : Nat} (count : i+(n+1) = a.count)
    {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (paid : Paid m a i mem.read)
    (s127 : Cpu) (H127 : At e s127 127 mem) (l : Paying a i (n+1) s127)
    (idx : s127.regs.get .rax = addr (raw a i)) (ok : valid a i)
    (sel : isBuild a i) (cont : ∀ mem : Mem, bytesLoaded (imageBytes (shape a)) e.base mem → Paid m a (i+1) mem.read →
      ∀ s, At e s (if n = 0 then 104 else 67) mem → Paying a (i+1) n s →
        Runs e m a s (payLog e m a (i+1) n) (payData e a (i+1) n)) :
    Runs e m a s127 ((e.base+addr 127,i127) :: (e.base+addr 130,i130) :: (e.base+addr 134,(i134 (shape a))) :: (e.base+addr 141,i141) :: (e.base+addr 146,i146) :: debitLog e a m i (payLog e m a (i+1) n)) (⟨false,addr (buildHead a),8⟩ :: debitData a i (payData e a (i+1) n)) := by
  have hb := he.bounds
  have hi : i < a.count := by omega
  have hd := he.bBounds hg
  obtain ⟨s130,eq127⟩ : ∃ t, t = step i127 s127 := ⟨_,rfl⟩
  obtain ⟨H130,set127,keep127⟩ := i127Write H127 eq127
  have rawIdx : s130.regs.get .rax = addr (builder a i) := by
    rw [set127,idx,l.flagReg,clear sel.2]
  obtain ⟨s134,eq130⟩ : ∃ t, t = step i130 s130 := ⟨_,rfl⟩
  obtain ⟨H134,set130,keep130⟩ := i130Write H130 eq130
  obtain ⟨s141,eq134⟩ : ∃ t, t = step (i134 (shape a)) s134 := ⟨_,rfl⟩
  obtain ⟨H141,set134,keep134⟩ := i134Write (shape a) H134 eq134
  have loc134 : s134.regs.get .rdi + addr (buildRef (shape a)) = addr (buildHead a) := by rw [keep130 .rdi (by decide),keep127 .rdi (by decide),l.st,← BitVec.ofNat_add];rfl
  have obs134 : accessOf (i134 (shape a)) s134 = [⟨false,addr (buildHead a),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i134,Ea.addr,Ea.offset] <;> simpa [addr] using loc134
  have val134 : s134.mem.readSize .q (s134.regs.get .rdi + addr (buildRef (shape a))) = addr (a.builders) := by
    rw [loc134,H134.memory,readSize_q_eq_ofNat_u64At _ mem.read _ (fun _ => rfl) (by unfold Fits;omega),builderOffset he hg paid]
  obtain ⟨s146,eq141⟩ : ∃ t, t = step i141 s141 := ⟨_,rfl⟩
  obtain ⟨H146,set141,keep141⟩ := i141Write H141 eq141
  obtain ⟨s148,eq146⟩ : ∃ t, t = step i146 s146 := ⟨_,rfl⟩
  obtain ⟨H148,regs146⟩ := jump146 hg img H146 eq146
  have st : s141.regs.get .rdi = addr a.state := by rw [keep134 .rdi (by decide),keep130 .rdi (by decide),keep127 .rdi (by decide),l.st]
  have ptr : s148.regs.get .rax = addr (cell a i) := by
    rw [regs146,set141,st,set134,val134,set130,rawIdx,← BitVec.ofNat_mul,
      ← BitVec.ofNat_add,← BitVec.ofNat_add,← BitVec.ofNat_add,cellBuild sel,buildCell,buildBase]
    congr 1;omega
  have rest := debit he ha hg count img paid _ H148 ⟨by rw [regs146,keep141 .rsi (by decide),keep134 .rsi (by decide),keep130 .rsi (by decide),keep127 .rsi (by decide),l.cur],by rw [regs146,keep141 .rcx (by decide),keep134 .rcx (by decide),keep130 .rcx (by decide),keep127 .rcx (by decide),l.left],by rw [regs146,keep141 .r9 (by decide),keep134 .r9 (by decide),keep130 .r9 (by decide),keep127 .r9 (by decide),l.vals],by rw [regs146,keep141 .rdi (by decide),keep134 .rdi (by decide),keep130 .rdi (by decide),keep127 .rdi (by decide),l.st],by rw [regs146,keep141 .r10 (by decide),keep134 .r10 (by decide),keep130 .r10 (by decide),keep127 .r10 (by decide),l.flagReg]⟩ ok ptr cont
  have run146 := prepend ha H146 (by rw [H146.memory];exact img) (op := i146) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq146 rfl rfl rfl (items := []) rfl rest
  have run141 := prepend ha H141 (by rw [H141.memory];exact img) (op := i141) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq141 rfl rfl rfl (items := []) rfl run146
  have run134 := prepend ha H134 (by rw [H134.memory];exact img) (op := (i134 (shape a))) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq134 rfl rfl rfl obs134 run141
  have run130 := prepend ha H130 (by rw [H130.memory];exact img) (op := i130) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq130 rfl rfl rfl (items := []) rfl run134
  have run127 := prepend ha H127 (by rw [H127.memory];exact img) (op := i127) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq127 rfl rfl rfl (items := []) rfl run130
  exact run127

private theorem pay {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hg : (shape a).active = true) (all : allValid a) (n i : Nat) (count : i+n = a.count)
    (mem : Mem) (img : bytesLoaded (imageBytes (shape a)) e.base mem) (paid : Paid m a i mem.read)
    (s67 : Cpu) (H67 : At e s67 (if n = 0 then 104 else 67) mem) (l : Paying a i n s67) :
    Runs e m a s67 (payLog e m a i n) (payData e a i n) := by
  induction n generalizing i mem s67 with
  | zero =>
    have eq : i = a.count := by omega
    subst i
    exact finish104 he ha hg img _ H67 (paid.toApplied.finish all)
  | succ n ih =>
    have hi : i < a.count := by omega
    have hu := he.cursorBounds hi
    have hb := he.bounds
    have H67 : At e s67 67 mem := H67
    have cont := ih (i+1) (by omega)
    rw [payLog,payData]
    obtain ⟨s71,eq67⟩ : ∃ t, t = step i67 s67 := ⟨_,rfl⟩
    obtain ⟨H71,set67,keep67⟩ := i67Write H67 eq67
    have loc67 : s67.regs.get .rsi + addr 32 = addr (cursor a i+32) := by rw [l.cur,← BitVec.ofNat_add]
    have obs67 : accessOf i67 s67 = [⟨false,addr (cursor a i+32),8⟩] := by
      simp [accessOf,dataAccesses,operandAccess,i67,Ea.addr,Ea.offset] <;> simpa [addr] using loc67
    have val67 : s71.regs.get .rax = addr (raw a i) := by
      rw [set67,loc67,H67.memory,readSize_q_eq_ofNat_u64At _ mem.read _ (fun _ => rfl) (by unfold Fits;omega),paid.rawEq he hi]
    obtain ⟨s74,eq71⟩ : ∃ t, t = step i71 s71 := ⟨_,rfl⟩
    obtain ⟨H74,regs71,flags71⟩ := i71Write H71 eq71
    obtain ⟨s76,eq74⟩ : ∃ t, t = step i74 s74 := ⟨_,rfl⟩
    have test : Cc.eval .ne s74.flags = decide (isBuild a i) := by
      rw [flags71]
      have fl : s71.regs.get .r10 = addr flag := (keep67 _ (by decide)).trans l.flagReg
      simp only [Cpu.setFlags,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q,val67,fl]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.not_eq_true',beq_eq_false_iff_ne,decide_eq_true_eq,isBuild,active,hg,true_and,markedIff]
    obtain ⟨H76,regs74⟩ := jump74 ha hg img H74 eq74 _ test
    have idx : s76.regs.get .rax = addr (raw a i) := by rw [regs74,regs71,val67]
    have rest : Runs e m a s76
        ((if isBuild a i then (e.base+addr 127,i127) :: (e.base+addr 130,i130) :: (e.base+addr 134,(i134 (shape a))) :: (e.base+addr 141,i141) :: (e.base+addr 146,i146) :: [] else (e.base+addr 76,i76) :: []) ++ debitLog e a m i (payLog e m a (i+1) n))
        ((if isBuild a i then [⟨false,addr (buildHead a),8⟩] else []) ++ debitData a i (payData e a (i+1) n)) := by
      by_cases sel : isBuild a i
      · simp only [ite_eq_left sel] at H76 ⊢
        exact payBuilder he ha hg count img paid _ H76 ⟨by rw [regs74,regs71,keep67 .rsi (by decide),l.cur],by rw [regs74,regs71,keep67 .rcx (by decide),l.left],by rw [regs74,regs71,keep67 .r9 (by decide),l.vals],by rw [regs74,regs71,keep67 .rdi (by decide),l.st],by rw [regs74,regs71,keep67 .r10 (by decide),l.flagReg]⟩ idx (all i hi) sel cont
      · simp only [ite_eq_right sel] at H76 ⊢
        exact payVal he ha hg count img paid _ H76 ⟨by rw [regs74,regs71,keep67 .rsi (by decide),l.cur],by rw [regs74,regs71,keep67 .rcx (by decide),l.left],by rw [regs74,regs71,keep67 .r9 (by decide),l.vals],by rw [regs74,regs71,keep67 .rdi (by decide),l.st],by rw [regs74,regs71,keep67 .r10 (by decide),l.flagReg]⟩ idx (all i hi) sel cont
    have run74 := prepend ha H74 (by rw [H74.memory];exact img) (op := i74) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq74 rfl rfl rfl (items := []) rfl rest
    have run71 := prepend ha H71 (by rw [H71.memory];exact img) (op := i71) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq71 rfl rfl rfl (items := []) rfl run74
    have run67 := prepend ha H67 (by rw [H67.memory];exact img) (op := i67) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq67 rfl rfl rfl obs67 run71
    exact run67

private theorem checkVal {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hg : (shape a).active = true) {i n : Nat} (count : i+(n+1) = a.count)
    (s48 : Cpu) (H48 : At e s48 48 e.cpu.mem) (l : Checking a i (n+1) s48)
    (idx : s48.regs.get .rax = addr (raw a i))
    (sel : ¬isBuild a i) (cont : valid a i → ∀ s, At e s 53 e.cpu.mem →
      Checking a i (n+1) s → Runs e m a s (nextLog e (checkLog e m a (i+1) n)) (checkData e a (i+1) n)) :
    Runs e m a s48 ((e.base+addr 48,i48) :: (e.base+addr 51,i51) :: (if valid a i then nextLog e (checkLog e m a (i+1) n) else badLog e)) ((if valid a i then checkData e a (i+1) n else returnData e)) := by
  have hb := he.bounds
  have hi : i < a.count := by omega
  obtain ⟨s51,eq48⟩ : ∃ t, t = step i48 s48 := ⟨_,rfl⟩
  obtain ⟨H51,regs48,flags48⟩ := i48Write H48 eq48
  obtain ⟨s53,eq51⟩ : ∃ t, t = step i51 s51 := ⟨_,rfl⟩
  have hr := values a i
  have lo : raw a i < 2^64 := by omega
  have up : a.vals < 2^64 := by omega
  have validEq : valid a i ↔ raw a i < a.vals := by unfold valid;rw [ite_eq_right sel]
  have test : Cc.eval .ae s51.flags = decide (¬valid a i) := by
    rw [flags48]
    apply Bool.eq_iff_iff.mpr
    simp only [Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,idx,l.len,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt up,Nat.mod_eq_of_lt lo,validEq,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
  obtain ⟨H53,regs51⟩ := jump51 ha hg (by rw [← ha.1.loaded];exact ha.2.loaded) H51 eq51 _ test
  simp only [ite_not] at H53
  have rest : Runs e m a s53 (if valid a i then nextLog e (checkLog e m a (i+1) n) else badLog e) (if valid a i then checkData e a (i+1) n else returnData e) := by
    by_cases ok : valid a i
    · simp only [ite_eq_left ok] at H53 ⊢
      exact cont ok _ H53 ⟨by rw [regs51,regs48,l.src],by rw [regs51,regs48,l.cur],by rw [regs51,regs48,l.left],by rw [regs51,regs48,l.vals],by rw [regs51,regs48,l.st],by rw [regs51,regs48,l.flagReg],by rw [regs51,regs48,l.len]⟩
    · simp only [ite_eq_right ok] at H53 ⊢
      have bad : Post m a 31 e.cpu.mem.read := by
        rw [show e.cpu.mem.read = m from funext ha.2.memory]
        exact postError (fun h => ok (h i hi))
      exact finish107 he ha hg (by rw [← ha.1.loaded];exact ha.2.loaded) _ H53 bad
  have run51 := prepend ha H51 (loaded ha H51) (op := i51) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq51 rfl rfl rfl (items := []) rfl rest
  have run48 := prepend ha H48 (loaded ha H48) (op := i48) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq48 rfl rfl rfl (items := []) rfl run51
  exact run48

private theorem checkBuilder {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hg : (shape a).active = true) {i n : Nat} (count : i+(n+1) = a.count)
    (s113 : Cpu) (H113 : At e s113 113 e.cpu.mem) (l : Checking a i (n+1) s113)
    (idx : s113.regs.get .rax = addr (raw a i))
    (sel : isBuild a i) (cont : valid a i → ∀ s, At e s 53 e.cpu.mem →
      Checking a i (n+1) s → Runs e m a s (nextLog e (checkLog e m a (i+1) n)) (checkData e a (i+1) n)) :
    Runs e m a s113 ((e.base+addr 113,i113) :: (e.base+addr 116,(i116 (shape a))) :: (e.base+addr 123,i123) :: (if valid a i then nextLog e (checkLog e m a (i+1) n) else (e.base+addr 125,i125) :: badLog e)) (⟨false,addr (buildHead a+8),8⟩ :: (if valid a i then checkData e a (i+1) n else returnData e)) := by
  have hb := he.bounds
  have hi : i < a.count := by omega
  have hd := he.bBounds hg
  obtain ⟨s116,eq113⟩ : ∃ t, t = step i113 s113 := ⟨_,rfl⟩
  obtain ⟨H116,set113,keep113⟩ := i113Write H113 eq113
  have rawIdx : s116.regs.get .rax = addr (builder a i) := by
    rw [set113,idx,l.flagReg,clear sel.2]
  obtain ⟨s123,eq116⟩ : ∃ t, t = step (i116 (shape a)) s116 := ⟨_,rfl⟩
  obtain ⟨H123,regs116,flags116⟩ := i116Write (shape a) H116 eq116
  obtain ⟨s125,eq123⟩ : ∃ t, t = step i123 s123 := ⟨_,rfl⟩
  have loc116 : s116.regs.get .rdi + addr (buildRef (shape a)+8) = addr (buildHead a+8) := by rw [keep113 _ (by decide),l.st,← BitVec.ofNat_add];unfold buildHead;rw [Nat.add_assoc]
  have obs116 : accessOf (i116 (shape a)) s116 = [⟨false,addr (buildHead a+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i116,Ea.addr,Ea.offset] <;> simpa [addr] using loc116
  have val116 : s116.mem.readSize .q (s116.regs.get .rdi + addr (buildRef (shape a)+8)) = addr (a.size) := by
    rw [loc116,H116.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),he.lenEq hg]
  have hr := values a i
  have lo : builder a i < 2^64 := by omega
  have up : a.size < 2^64 := by omega
  have validEq : valid a i ↔ builder a i < a.size := by unfold valid;rw [ite_eq_left sel]
  have test : Cc.eval .b s123.flags = decide (valid a i) := by
    rw [flags116]
    apply Bool.eq_iff_iff.mpr
    simp only [Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,rawIdx,val116,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt up,Nat.mod_eq_of_lt lo,validEq,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
  obtain ⟨H125,regs123⟩ := jump123 ha hg (by rw [← ha.1.loaded];exact ha.2.loaded) H123 eq123 _ test
  have rest : Runs e m a s125 (if valid a i then nextLog e (checkLog e m a (i+1) n) else (e.base+addr 125,i125) :: badLog e) (if valid a i then checkData e a (i+1) n else returnData e) := by
    by_cases ok : valid a i
    · simp only [ite_eq_left ok] at H125 ⊢
      exact cont ok _ H125 ⟨by rw [regs123,regs116,keep113 .rsi (by decide),l.src],by rw [regs123,regs116,keep113 .rdx (by decide),l.cur],by rw [regs123,regs116,keep113 .rcx (by decide),l.left],by rw [regs123,regs116,keep113 .r9 (by decide),l.vals],by rw [regs123,regs116,keep113 .rdi (by decide),l.st],by rw [regs123,regs116,keep113 .r10 (by decide),l.flagReg],by rw [regs123,regs116,keep113 .r8 (by decide),l.len]⟩
    · simp only [ite_eq_right ok] at H125 ⊢
      have bad : Post m a 31 e.cpu.mem.read := by
        rw [show e.cpu.mem.read = m from funext ha.2.memory]
        exact postError (fun h => ok (h i hi))
      obtain ⟨s127,eq125⟩ : ∃ t, t = step i125 s125 := ⟨_,rfl⟩
      obtain ⟨H127,regs125⟩ := jump125 hg (by rw [← ha.1.loaded];exact ha.2.loaded) H125 eq125
      have rest := finish107 he ha hg (by rw [← ha.1.loaded];exact ha.2.loaded) _ H127 bad
      have run125 := prepend ha H125 (loaded ha H125) (op := i125) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq125 rfl rfl rfl (items := []) rfl rest
      exact run125
  have run123 := prepend ha H123 (loaded ha H123) (op := i123) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq123 rfl rfl rfl (items := []) rfl rest
  have run116 := prepend ha H116 (loaded ha H116) (op := (i116 (shape a))) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq116 rfl rfl rfl obs116 run123
  have run113 := prepend ha H113 (loaded ha H113) (op := i113) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq113 rfl rfl rfl (items := []) rfl run116
  exact run113

private theorem scan {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hg : (shape a).active = true) (pos : a.count ≠ 0) (n i : Nat) (count : i+n = a.count)
    (s : Cpu) (h : At e s (if n = 0 then 63 else 39) e.cpu.mem) (l : Checking a i n s)
    (checked : validThrough a i) : Runs e m a s (checkLog e m a i n) (checkData e a i n) := by
  have hb := he.bounds
  induction n generalizing i s with
  | zero =>
    have eq : i = a.count := by omega
    subst i
    let s63 := s
    have H63 : At e s63 63 e.cpu.mem := h
    obtain ⟨s67,eq63⟩ : ∃ t, t = step i63 s63 := ⟨_,rfl⟩
    obtain ⟨H67,set63,keep63⟩ := i63Write H63 eq63
    have loc63 : s63.regs.get .rsi + addr 16 = addr (a.list+16) := by rw [l.src,← BitVec.ofNat_add]
    have obs63 : accessOf i63 s63 = [⟨false,addr (a.list+16),8⟩] := by
      simp [accessOf,dataAccesses,operandAccess,i63,Ea.addr,Ea.offset] <;> simpa [addr] using loc63
    have val63 : s67.regs.get .rcx = addr (a.count) := by
      rw [set63,loc63,H63.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),he.countEq]
    have paid : Paid m a 0 e.cpu.mem.read := by
      rw [show e.cpu.mem.read = m from funext ha.2.memory]
      exact beginPay m a
    have rest := pay he ha hg checked a.count 0 (by omega) e.cpu.mem (by rw [← ha.1.loaded];exact ha.2.loaded)
      paid s67 (by rw [ite_eq_right pos];exact H67) ⟨(keep63 _ (by decide)).trans l.src,val63,by rw [keep63 .r9 (by decide),l.vals],by rw [keep63 .rdi (by decide),l.st],by rw [keep63 .r10 (by decide),l.flagReg]⟩
    have run63 := prepend ha H63 (loaded ha H63) (op := i63) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq63 rfl rfl rfl obs63 rest
    exact run63
  | succ n ih =>
    have hi : i < a.count := by omega
    have hu := he.cursorBounds hi
    let s39 := s
    have H39 : At e s39 39 e.cpu.mem := h
    have cont (ok : valid a i) (w : Cpu) (hw : At e w 53 e.cpu.mem) (r : Checking a i (n+1) w) :
        Runs e m a w (nextLog e (checkLog e m a (i+1) n)) (checkData e a (i+1) n) :=
      advance he ha hg count w hw r (fun p hp q => ih (i+1) (by omega) p hp q (checkedNext checked ok))
    rw [checkLog,checkData]
    obtain ⟨s43,eq39⟩ : ∃ t, t = step i39 s39 := ⟨_,rfl⟩
    obtain ⟨H43,set39,keep39⟩ := i39Write H39 eq39
    have loc39 : s39.regs.get .rdx + addr 32 = addr (cursor a i+32) := by rw [l.cur,← BitVec.ofNat_add]
    have obs39 : accessOf i39 s39 = [⟨false,addr (cursor a i+32),8⟩] := by
      simp [accessOf,dataAccesses,operandAccess,i39,Ea.addr,Ea.offset] <;> simpa [addr] using loc39
    have val39 : s43.regs.get .rax = addr (raw a i) := by
      rw [set39,loc39,H39.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),he.rawEq hi]
    obtain ⟨s46,eq43⟩ : ∃ t, t = step i43 s43 := ⟨_,rfl⟩
    obtain ⟨H46,regs43,flags43⟩ := i43Write H43 eq43
    obtain ⟨s48,eq46⟩ : ∃ t, t = step i46 s46 := ⟨_,rfl⟩
    have test : Cc.eval .ne s46.flags = decide (isBuild a i) := by
      rw [flags43]
      have fl : s43.regs.get .r10 = addr flag := (keep39 _ (by decide)).trans l.flagReg
      simp only [Cpu.setFlags,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q,val39,fl]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.not_eq_true',beq_eq_false_iff_ne,decide_eq_true_eq,isBuild,active,hg,true_and,markedIff]
    obtain ⟨H48,regs46⟩ := jump46 ha hg (by rw [← ha.1.loaded];exact ha.2.loaded) H46 eq46 _ test
    have idx : s48.regs.get .rax = addr (raw a i) := by rw [regs46,regs43,val39]
    have rest : Runs e m a s48
        (if isBuild a i then (e.base+addr 113,i113) :: (e.base+addr 116,(i116 (shape a))) :: (e.base+addr 123,i123) :: (if valid a i then nextLog e (checkLog e m a (i+1) n) else (e.base+addr 125,i125) :: badLog e) else (e.base+addr 48,i48) :: (e.base+addr 51,i51) :: (if valid a i then nextLog e (checkLog e m a (i+1) n) else badLog e))
        ((if isBuild a i then [⟨false,addr (buildHead a+8),8⟩] else []) ++ (if valid a i then checkData e a (i+1) n else returnData e)) := by
      by_cases sel : isBuild a i
      · simp only [ite_eq_left sel] at H48 ⊢
        exact checkBuilder he ha hg count _ H48 ⟨by rw [regs46,regs43,keep39 .rsi (by decide),l.src],by rw [regs46,regs43,keep39 .rdx (by decide),l.cur],by rw [regs46,regs43,keep39 .rcx (by decide),l.left],by rw [regs46,regs43,keep39 .r9 (by decide),l.vals],by rw [regs46,regs43,keep39 .rdi (by decide),l.st],by rw [regs46,regs43,keep39 .r10 (by decide),l.flagReg],by rw [regs46,regs43,keep39 .r8 (by decide),l.len]⟩ idx sel cont
      · simp only [ite_eq_right sel] at H48 ⊢
        exact checkVal he ha hg count _ H48 ⟨by rw [regs46,regs43,keep39 .rsi (by decide),l.src],by rw [regs46,regs43,keep39 .rdx (by decide),l.cur],by rw [regs46,regs43,keep39 .rcx (by decide),l.left],by rw [regs46,regs43,keep39 .r9 (by decide),l.vals],by rw [regs46,regs43,keep39 .rdi (by decide),l.st],by rw [regs46,regs43,keep39 .r10 (by decide),l.flagReg],by rw [regs46,regs43,keep39 .r8 (by decide),l.len]⟩ idx sel cont
    have run46 := prepend ha H46 (loaded ha H46) (op := i46) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq46 rfl rfl rfl (items := []) rfl rest
    have run43 := prepend ha H43 (loaded ha H43) (op := i43) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq43 rfl rfl rfl (items := []) rfl run46
    have run39 := prepend ha H39 (loaded ha H39) (op := i39) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq39 rfl rfl rfl obs39 run43
    exact run39
private theorem prepare {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hg : (shape a).active = true) (s9 : Cpu) (H9 : At e s9 9 e.cpu.mem)
    (st : s9.regs.get .rdi = addr a.state) (src : s9.regs.get .rsi = addr a.list)
    (cnt : s9.regs.get .rcx = addr a.count) (pos : a.count ≠ 0) :
    Runs e m a s9 ((e.base+addr 9,(i9 (shape a))) :: (e.base+addr 16,(i16 (shape a))) :: (e.base+addr 23,i23) :: (e.base+addr 26,i26) :: (e.base+addr 36,i36) :: checkLog e m a 0 a.count)
      (⟨false,addr (balHead a+8),8⟩ :: ⟨false,addr (balHead a),8⟩ :: checkData e a 0 a.count) := by
  have hb := he.bounds
  obtain ⟨s16,eq9⟩ : ∃ t, t = step (i9 (shape a)) s9 := ⟨_,rfl⟩
  obtain ⟨H16,set9,keep9⟩ := i9Write (shape a) H9 eq9
  obtain ⟨s23,eq16⟩ : ∃ t, t = step (i16 (shape a)) s16 := ⟨_,rfl⟩
  obtain ⟨H23,set16,keep16⟩ := i16Write (shape a) H16 eq16
  have loc9 : s9.regs.get .rdi + addr (balRef (shape a)+8) = addr (balHead a+8) := by rw [st,← BitVec.ofNat_add];unfold balHead;rw [Nat.add_assoc]
  have obs9 : accessOf (i9 (shape a)) s9 = [⟨false,addr (balHead a+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i9,Ea.addr,Ea.offset] <;> simpa [addr] using loc9
  have val9 : s16.regs.get .r8 = addr (a.vals) := by
    rw [set9,loc9,H9.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),he.valsEq]
  have loc16 : s16.regs.get .rdi + addr (balRef (shape a)) = addr (balHead a) := by rw [keep9 _ (by decide),st,← BitVec.ofNat_add];rfl
  have obs16 : accessOf (i16 (shape a)) s16 = [⟨false,addr (balHead a),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i16,Ea.addr,Ea.offset] <;> simpa [addr] using loc16
  have val16 : s23.regs.get .r9 = addr (a.bals) := by
    rw [set16,loc16,H16.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),he.balEq]
  obtain ⟨s26,eq23⟩ : ∃ t, t = step i23 s23 := ⟨_,rfl⟩
  obtain ⟨H26,set23,keep23⟩ := i23Write H23 eq23
  obtain ⟨s36,eq26⟩ : ∃ t, t = step i26 s26 := ⟨_,rfl⟩
  obtain ⟨H36,set26,keep26⟩ := i26Write H26 eq26
  obtain ⟨s39,eq36⟩ : ∃ t, t = step i36 s36 := ⟨_,rfl⟩
  obtain ⟨H39,set36,keep36⟩ := i36Write H36 eq36
  have vals : s26.regs.get .r9 = addr (valBase a) := by
    rw [set23,val16,keep16 _ (by decide),keep9 _ (by decide),st,← BitVec.ofNat_add,Nat.add_comm];rfl
  have cur : s39.regs.get .rdx = addr (cursor a 0) := by
    rw [set36,keep26 .rsi (by decide),keep23 .rsi (by decide),keep16 .rsi (by decide),keep9 .rsi (by decide),src];rfl
  have rest := scan he ha hg pos a.count 0 (by omega) s39 (by rw [ite_eq_right pos];exact H39)
    ⟨by rw [keep36 .rsi (by decide),keep26 .rsi (by decide),keep23 .rsi (by decide),keep16 .rsi (by decide),keep9 .rsi (by decide),src],cur,by rw [keep36 .rcx (by decide),keep26 .rcx (by decide),keep23 .rcx (by decide),keep16 .rcx (by decide),keep9 .rcx (by decide),cnt],by rw [keep36 .r9 (by decide),keep26 .r9 (by decide),vals],by rw [keep36 .rdi (by decide),keep26 .rdi (by decide),keep23 .rdi (by decide),keep16 .rdi (by decide),keep9 .rdi (by decide),st],by rw [keep36 .r10 (by decide),set26],by rw [keep36 .r8 (by decide),keep26 .r8 (by decide),keep23 .r8 (by decide),keep16 .r8 (by decide),val9]⟩ (by intro i hi;omega)
  have run36 := prepend ha H36 (loaded ha H36) (op := i36) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq36 rfl rfl rfl (items := []) rfl rest
  have run26 := prepend ha H26 (loaded ha H26) (op := i26) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq26 rfl rfl rfl (items := []) rfl run36
  have run23 := prepend ha H23 (loaded ha H23) (op := i23) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq23 rfl rfl rfl (items := []) rfl run26
  have run16 := prepend ha H16 (loaded ha H16) (op := (i16 (shape a))) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq16 rfl rfl rfl obs16 run23
  have run9 := prepend ha H9 (loaded ha H9) (op := (i9 (shape a))) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq9 rfl rfl rfl obs9 run16
  exact run9
theorem run (e : Env) (m : Memory) (a : Args) (hg : (shape a).active = true) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (path e m a) (data e a) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  let s0 := e.cpu
  have state : s0.regs.get .rdi = addr a.state := ha.2.argValues 0 (by simp [argsList])
  have body : s0.regs.get .rsi = addr a.list := ha.2.argValues 1 (by simp [argsList])
  have hb := he.bounds
  obtain ⟨s4,eq0⟩ : ∃ t, t = step i0 s0 := ⟨_,rfl⟩
  obtain ⟨H4,set0,keep0⟩ := i0Write H0 eq0
  obtain ⟨s7,eq4⟩ : ∃ t, t = step i4 s4 := ⟨_,rfl⟩
  obtain ⟨H7,regs4,flags4⟩ := i4Write H4 eq4
  obtain ⟨s9,eq7⟩ : ∃ t, t = step i7 s7 := ⟨_,rfl⟩
  have loc0 : s0.regs.get .rsi + addr 16 = addr (a.list+16) := by rw [body,← BitVec.ofNat_add]
  have obs0 : accessOf i0 s0 = [⟨false,addr (a.list+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset] <;> simpa [addr] using loc0
  have val0 : s4.regs.get .rcx = addr (a.count) := by
    rw [set0,loc0,H0.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),he.countEq]
  have test : Cc.eval .e s7.flags = decide (a.count = 0) := by
    rw [flags4]
    have zero : addr a.count = 0 ↔ a.count = 0 := natEq a.count 0 (by omega) (by decide)
    simp only [Cpu.setFlags,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q,val0,BitVec.and_self]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,decide_eq_true_eq]
    exact zero
  have init : bytesLoaded (imageBytes (shape a)) e.base e.cpu.mem := by rw [← ha.1.loaded];exact ha.2.loaded
  obtain ⟨H9,regs7⟩ := jump7 ha hg init H7 eq7 _ test
  have rest : Runs e m a s9 (if a.count = 0 then doneLog e else (e.base+addr 9,(i9 (shape a))) :: (e.base+addr 16,(i16 (shape a))) :: (e.base+addr 23,i23) :: (e.base+addr 26,i26) :: (e.base+addr 36,i36) :: checkLog e m a 0 a.count)
      (if a.count = 0 then returnData e else
        ⟨false,addr (balHead a+8),8⟩ :: ⟨false,addr (balHead a),8⟩ :: checkData e a 0 a.count) := by
    by_cases hz : a.count = 0
    · simp only [ite_eq_left hz] at H9 ⊢
      apply finish104 he ha hg init _ H9
      rw [show e.cpu.mem.read = m from funext ha.2.memory]
      exact Applied.finish (by rw [hz];exact start m a) (by unfold allValid;rw [hz];intro i hi;omega)
    · simp only [ite_eq_right hz] at H9 ⊢
      exact prepare he ha hg _ H9 (by rw [regs7,regs4,keep0 .rdi (by decide),state]) (by rw [regs7,regs4,keep0 .rsi (by decide),body])
        (by rw [regs7,regs4,val0]) hz
  have run7 := prepend ha H7 (loaded ha H7) (op := i7) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq7 rfl rfl rfl (items := []) rfl rest
  have run4 := prepend ha H4 (loaded ha H4) (op := i4) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq4 rfl rfl rfl (items := []) rfl run7
  have run0 := prepend ha H0 (loaded ha H0) (op := i0) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) (by have h := hg;revert h;generalize shape a = p;cases p <;> decide) eq0 rfl rfl rfl obs0 run4
  exact run0
theorem allowed (e : Env) (m : Memory) (a : Args) (hg : active a) (he : Entry m a) :
    Allowed e a (data e a) := by
  have hb := he.bounds
  have ret : Allowed e a (returnData e) := fun _ h => .inl (List.mem_singleton.mp h)
  have state (p : Nat) (lo : a.state ≤ p) (hi : p+8 ≤ a.state+a.extent) :
      okAccess e a ⟨false,addr p,8⟩ :=
    .inr (.inl ⟨p,8,by unfold Fits;omega,fun q h => .inl (by unfold Within at h ⊢;omega),rfl⟩)
  have src (p : Nat) (lo : a.list ≤ p) (hi : p+8 ≤ a.list+a.listBytes) :
      okAccess e a ⟨false,addr p,8⟩ :=
    .inr (.inl ⟨p,8,by unfold Fits;omega,fun q h => .inr (by unfold Within at h ⊢;omega),rfl⟩)
  have hd := he.bBounds hg
  have payOk (all : allValid a) (n i : Nat) (ct : i+n = a.count) : Allowed e a (payData e a i n) := by
    induction n generalizing i with
    | zero => exact ret
    | succ n ih =>
      have hi : i < a.count := by omega
      have hu := he.cursorBounds hi
      have ok := all i hi
      have hc := he.cellBounds ok
      have wr : okAccess e a ⟨true,addr (cell a i),8⟩ :=
        .inr (.inr ⟨cell a i,8,by unfold Fits;omega,fun q h => ⟨i,hi,ok,h⟩,rfl⟩)
      have deb : Allowed e a (debitData a i (payData e a (i+1) n)) :=
        (((ih (i+1) (by omega)).add wr).add (src _ (by omega) (by omega))).add (state _ (by omega) (by omega))
      rw [payData]
      refine Allowed.add ?_ (src _ (by omega) (by omega))
      split
      · exact deb.add (state _ (by omega) (by omega))
      · exact deb
  have checkOk (n i : Nat) (checked : validThrough a i) (ct : i+n = a.count) :
      Allowed e a (checkData e a i n) := by
    induction n generalizing i with
    | zero =>
      have eq : i = a.count := by omega
      subst i
      exact (payOk checked a.count 0 (by omega)).add (src _ (by omega) (by omega))
    | succ n ih =>
      have hi : i < a.count := by omega
      have hu := he.cursorBounds hi
      have rest : Allowed e a (if valid a i then checkData e a (i+1) n else returnData e) := by
        split
        · next ok => exact ih (i+1) (checkedNext checked ok) (by omega)
        · exact ret
      rw [checkData]
      refine Allowed.add ?_ (src _ (by omega) (by omega))
      split
      · exact rest.add (state _ (by omega) (by omega))
      · exact rest
  unfold data
  refine Allowed.add ?_ (src _ (by omega) (by omega))
  split
  · exact ret
  · have ok := checkOk a.count 0 (by intro i hi;omega) (by omega)
    exact (ok.add (state _ (by omega) (by omega))).add (state _ (by omega) (by omega))

theorem short (e : Env) (m : Memory) (a : Args) :
    (path e m a).length ≤ stepBound m a ∧ observe e.cpu ((path e m a).map Prod.snd) ≠ [] := by
  have p (n i : Nat) : (payLog e m a i n).length ≤ 2+20*n := by
    induction n generalizing i with
    | zero => simp [payLog,doneLog]
    | succ n ih =>
      have := ih (i+1)
      rw [payLog]
      simp only [debitLog,storeLog,List.length_append,List.length_cons]
      repeat' split
      all_goals simp only [List.length_cons,List.length_nil] <;> omega
  have c (n i : Nat) : (checkLog e m a i n).length ≤ 3+20*a.count+12*n := by
    induction n generalizing i with
    | zero => have := p a.count 0;rw [checkLog,List.length_cons];omega
    | succ n ih =>
      have := ih (i+1)
      rw [checkLog]
      simp only [nextLog,badLog,List.length_cons]
      repeat' split
      all_goals simp only [List.length_cons,List.length_nil] <;> omega
  constructor
  · have := c a.count 0
    unfold path stepBound
    split <;> simp only [doneLog,List.length_cons,List.length_nil] <;> omega
  · simp only [path,List.map_cons,observe,ne_eq,List.cons_ne_nil,not_false_eq_true]

theorem same {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂) (hm : ∀ p, Readable a p → m₁ p = m₂ p) :
    path e₁ m₁ a = path e₂ m₂ a ∧ data e₁ a = data e₂ a := by
  have p (n i : Nat) (all : allValid a) (ct : i+n = a.count) : payLog e₁ m₁ a i n = payLog e₂ m₂ a i n := by
    induction n generalizing i with
    | zero => simp only [payLog,doneLog,hp.1]
    | succ n ih =>
      have eq := sameRemaining he hm (all i (by omega)) i
      rw [payLog,payLog]
      simp only [debitLog,storeLog,eq,ih (i+1) (by omega),hp.1]
  have c (n i : Nat) (checked : validThrough a i) (ct : i+n = a.count) :
      checkLog e₁ m₁ a i n = checkLog e₂ m₂ a i n := by
    induction n generalizing i with
    | zero =>
      have eq : i = a.count := by omega
      subst i
      simp only [checkLog,p a.count 0 checked (by omega),hp.1]
    | succ n ih =>
      rw [checkLog,checkLog]
      by_cases ok : valid a i
      · simp only [ite_eq_left ok,nextLog,ih (i+1) (checkedNext checked ok) (by omega),hp.1]
      · simp only [ite_eq_right ok,badLog,hp.1]
  have pd (n i : Nat) : payData e₁ a i n = payData e₂ a i n := by
    induction n generalizing i with
    | zero => simp only [payData,returnData,hp.2.2.2.2.2.1]
    | succ n ih => rw [payData,payData,ih]
  have cd (n i : Nat) : checkData e₁ a i n = checkData e₂ a i n := by
    induction n generalizing i with
    | zero => rw [checkData,checkData,pd]
    | succ n ih => rw [checkData,checkData,ih];simp only [returnData,hp.2.2.2.2.2.1]
  have scan := c a.count 0 (by intro i hi;omega) (by omega)
  constructor
  · simp only [path,scan,doneLog,hp.1]
  · simp only [data,cd,returnData,hp.2.2.2.2.2.1]
end Gloas
def trace (e : Env) (m : Memory) (a : Args) :=
  if active a then Gloas.path e m a else Legacy.path e m a

def accesses (e : Env) (_m : Memory) (a : Args) :=
  if active a then Gloas.data e a else Legacy.data e a

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  unfold trace accesses;split
  · next hg => exact Gloas.run e m a hg he ha
  · next hg => exact Legacy.run e m a (Bool.eq_false_iff.mpr hg) he ha

theorem allowed (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    Allowed e a (accesses e m a) := by
  unfold accesses;split
  · next hg => exact Gloas.allowed e m a hg he
  · exact Legacy.allowed e m a he
private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e (shape a)) (he : Entry m a) (hacc : accessList obs = accesses e m a)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then contract.writable m a q else contract.readable m a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hraw := (List.mem_filter.mp hx).1
  clear hx hq
  rcases allowed e m a he x hraw with rfl | ⟨d,n,fit,perm,rfl⟩ | ⟨d,n,fit,perm,rfl⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside
  all_goals
    rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have h : j < n := List.mem_range.mp hj
    apply perm
    unfold Fits at fit
    unfold Within
    rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn

theorem short (e : Env) (m : Memory) (a : Args) :
    (trace e m a).length ≤ stepBound m a ∧ observe e.cpu ((trace e m a).map Prod.snd) ≠ [] := by
  unfold trace;split
  · exact Gloas.short e m a
  · exact Legacy.short e m a
attribute [local irreducible] result
private theorem contractAt (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a)
    (tr : Log) (hlen : tr.length ≤ stepBound m a) (hn : observe e.cpu (tr.map Prod.snd) ≠ [])
    (h : Runs e m a e.cpu tr (accesses e m a)) :
    (∃ f run, machine.exec e f run) ∧
    ∀ f run, machine.exec e f run → spec.Guarantees .x86_64 stepBound (machine.stack e) m a run ∧ machine.returned e f := by
  obtain ⟨f, hr, hcl, hs, habi, hacc, hc, hsp⟩ := h
  refine ⟨⟨f, project e f tr, ⟨tr, hr, hcl, rfl⟩⟩, ?_⟩
  intro f' run ⟨tr', hr', hcl', hrun⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun]
  have w := dataAllowed ha.1 he hacc true
  have r := dataAllowed ha.1 he hacc false
  have hh := stackExact hsp hn
  refine ⟨⟨?_,fun q hq => Or.inl (w q hq),fun q hq => Or.inl (r q hq),
    fun q hq _ _ => hs.2 q hq, rollback hs, fun _ => rfl, ?_, Nat.le_of_eq hh, hlen,rfl⟩,habi.1⟩
  · change result m a (f.regs.get .rax).toNat f.mem.read
    exact hs.1
  · intro c hmem
    change c ∈ calls e (observe e.cpu (tr.map Prod.snd)) at hmem
    rw [hc] at hmem
    exact (List.not_mem_nil hmem).elim

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  obtain ⟨hlen,hn⟩ := short e m a
  exact contractAt e m a he ha _ hlen hn (execution e m a he ha)

private theorem sameData {e₁ e₂ : Env} {l₁ l₂ : List (Cpu × Instr)}
    (hpub : SamePublic e₁ e₂) (hacc : accessList l₁ = accessList l₂) (w : Bool) :
    dataBytes e₁ w l₁ = dataBytes e₂ w l₂ := by
  obtain ⟨base, text, _, bound, _, sp, _⟩ := hpub
  unfold dataBytes
  rw [hacc]
  simp only [stack, stackLow, Lantern.Proofs.X86_64.Contract.code, base, text, bound, sp]
  rfl
private theorem samePath {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (_he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (_hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a := by
  unfold trace accesses;split
  · exact Gloas.same _he hp (fun q h => _hm q h (fun h => h))
  · exact Legacy.same _he hp (fun q h => _hm q h (fun h => h))
theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂

  have u := execution e₁ m₁ a he₁ ha₁
  have v := execution e₂ m₂ a he₂ ha₂
  obtain ⟨ht,hd⟩ := samePath he₁ hpub hm
  generalize trace e₁ m₁ a = t₁ at u ht
  generalize trace e₂ m₂ a = t₂ at v ht
  generalize accesses e₁ m₁ a = x₁ at u hd
  generalize accesses e₂ m₂ a = x₂ at v hd
  obtain ⟨_,hw₁,hcl₁,_,_,hacc₁,hc₁,_⟩ := u
  obtain ⟨_,hw₂,hcl₂,_,_,hacc₂,hc₂,_⟩ := v
  obtain ⟨l₁, hr₁, hclose₁, hp₁⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, hp₂⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  have heq := hacc₁.trans (hd.trans hacc₂.symm)
  rw [hp₁, hp₂]
  exact ⟨sameData hpub heq false, sameData hpub heq true, hc₁.trans hc₂.symm, rfl,
    congrArg List.length ht⟩

def controlExecution (e : Env) (f : Cpu) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ l, Run e.fetch e.cpu l f ∧ closes 0 l = true ∧ pcs = l.map Prod.fst

abbrev ControlTrace : Prop := Lantern.Reference.ApplyWithdrawals.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨q₂, hw₂, hcl₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨l₁, hr₁, hclose₁, rfl⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, rfl⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  exact congrArg (List.map Prod.fst) (samePath he₁ hpub hm).1

set_option maxHeartbeats 7000000 in
theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000
  let args : Args := ⟨.minimal,.capella,0x20000,0x30000,0x8000,24,0x4000,0,0,0,#[]⟩
  let mem : Mem := ((((mkCodeMem base (imageBytes .minimalE)).write 0x20001 128).write 0x30000 24).write 0x30008 24).write 0x21139 64
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((Regs.set default .rdi (addr args.state)).set .rsi (addr args.list)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .minimalE).size, fetchAt (imageBytes .minimalE) (instrAt .minimalE) base, bytesLoaded (imageBytes .minimalE) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (intro i hi;change i < 0 at hi;omega)
      | (decide +kernel)
  have hload : bytesLoaded (imageBytes .minimalE) base mem := by
    exact ⟨by decide, by decide⟩
  have hstack (q : Val) (h : stack e q) : 0x10008 ≤ q.toNat ∧ q.toNat < 0x10010 := by
    change (q - (0x10008#64 + 8 - 8#64)).toNat < 8 at h
    rw [show (0x10008#64 + 8 - 8#64 : Val) = 0x10008#64 from rfl] at h
    bv_omega
  refine ⟨e, mem.read, args, ent, ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩, ?_⟩
  · refine { valid := trivial
             loaded := hload
             live := rfl
             pc := by simp [e, c]
             memory := fun _ => rfl
             argCount := by decide
             argFit := ?_
             argValues := ?_
             direction := rfl
             aligned := by decide
             stackFits := by decide
             returnCanonical := by decide
             stackApart := ?_
             dataApart := ?_
             codePerm := fun _ _ => ⟨trivial, trivial⟩
             stackPerm := fun _ _ => ⟨trivial, trivial⟩
             readPerm := fun _ _ => trivial
             writePerm := fun _ _ => ⟨trivial, trivial⟩ }
    · intro i hi; simp only [argsList, args, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
      rcases h with rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes .minimalE).size)
        rw [bodySize,show lengthOf .minimalE = 93 by decide]; bv_omega
      · change ¬(Within 0x20000 0x8000 p ∨ Within 0x30000 24 p)
        unfold Within
        omega
      · intro w;have hw := ent.written w; change Within 0x20000 0x8000 p at hw;unfold Within at hw;omega
    · intro p hp
      have hw := ent.written hp
      change Within 0x20000 0x8000 p at hw
      unfold Within at hw
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimalE).size)
      rw [bodySize,show lengthOf .minimalE = 93 by decide]; bv_omega

end Lantern.Proofs.X86_64.lantern_apply_withdrawals

namespace Lantern.X86_64.lantern_apply_withdrawals

abbrev machine := Lantern.Proofs.X86_64.lantern_apply_withdrawals.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_apply_withdrawals.stepBound

theorem equal : Lantern.Reference.ApplyWithdrawals.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_apply_withdrawals.equal

theorem publicTrace : Lantern.Reference.ApplyWithdrawals.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_apply_withdrawals.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ApplyWithdrawals.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_apply_withdrawals.nonVacuity

theorem controlTrace : Lantern.Proofs.X86_64.lantern_apply_withdrawals.ControlTrace :=
  Lantern.Proofs.X86_64.lantern_apply_withdrawals.controlTrace

end Lantern.X86_64.lantern_apply_withdrawals
