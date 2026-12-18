import LanternProofs.X86_64.lantern_validator_room.Steps
import LanternProofs.UpgradeHeader
import LanternModels.X86_64.lantern_upgrade_headerImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.lantern_upgrade_header.Deneb

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.UpgradeHeader Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000


set_option maxRecDepth 30000

abbrev stepBound (_ : Memory) (_ : Args) := 165

abbrev imageBytes := lantern_upgrade_header.bytes1
private abbrev bodyLen := 1023

private def readWord (rd base : GPR) (d len : Nat) : Instr :=
  ⟨.mov .q (.reg rd) (.mem {base := some base,disp := addr d}),len⟩

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev next (s : Cpu) (k : Nat) : Cpu := {s with rip := s.rip + addr k}
private abbrev put (s : Cpu) (r : GPR) (v : Val) : Cpu := {s with regs := s.regs.set r v}
private abbrev plus (v : Val) : Instr := ⟨.bin .add .q (.reg .rax) (.imm v),6⟩
private abbrev mask : Instr := ⟨.bin .and .q (.reg .rax) (.imm (-8)),4⟩
private abbrev mov (v : Val) : Instr := ⟨.mov .d (.reg .rax) (.imm v),5⟩
private abbrev left32 : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 32),4⟩
private abbrev right32 : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 32),4⟩
private def writeWord (r base : GPR) (off len : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some base,disp := addr off}) (.reg r),len⟩

def program : List (Nat × Instr × List UInt8) :=
  [(0, readWord .rax .rdi 456 7, [0x48,0x8b,0x87,0xc8,0x01,0x00,0x00]),
   (7, plus 615, [0x48,0x05,0x67,0x02,0x00,0x00]),
   (13, mask, [0x48,0x83,0xe0,0xf8]),
   (17, writeWord .rax .rdx 0 3, [0x48,0x89,0x02]),
   (20, readWord .rax .rdi 8 4, [0x48,0x8b,0x47,0x08]),
   (24, writeWord .rax .rdx 8 4, [0x48,0x89,0x42,0x08]),
   (28, readWord .rax .rdi 16 4, [0x48,0x8b,0x47,0x10]),
   (32, writeWord .rax .rdx 16 4, [0x48,0x89,0x42,0x10]),
   (36, readWord .rax .rdi 24 4, [0x48,0x8b,0x47,0x18]),
   (40, writeWord .rax .rdx 24 4, [0x48,0x89,0x42,0x18]),
   (44, readWord .rax .rdi 32 4, [0x48,0x8b,0x47,0x20]),
   (48, writeWord .rax .rdx 32 4, [0x48,0x89,0x42,0x20]),
   (52, readWord .rax .rdi 40 4, [0x48,0x8b,0x47,0x28]),
   (56, writeWord .rax .rdx 40 4, [0x48,0x89,0x42,0x28]),
   (60, readWord .rax .rdi 48 4, [0x48,0x8b,0x47,0x30]),
   (64, writeWord .rax .rdx 48 4, [0x48,0x89,0x42,0x30]),
   (68, readWord .rax .rdi 56 4, [0x48,0x8b,0x47,0x38]),
   (72, writeWord .rax .rdx 56 4, [0x48,0x89,0x42,0x38]),
   (76, readWord .rax .rdi 64 4, [0x48,0x8b,0x47,0x40]),
   (80, writeWord .rax .rdx 64 4, [0x48,0x89,0x42,0x40]),
   (84, readWord .rax .rdi 72 4, [0x48,0x8b,0x47,0x48]),
   (88, writeWord .rax .rdx 72 4, [0x48,0x89,0x42,0x48]),
   (92, readWord .rax .rdi 80 4, [0x48,0x8b,0x47,0x50]),
   (96, writeWord .rax .rdx 80 4, [0x48,0x89,0x42,0x50]),
   (100, readWord .rax .rdi 88 4, [0x48,0x8b,0x47,0x58]),
   (104, writeWord .rax .rdx 88 4, [0x48,0x89,0x42,0x58]),
   (108, readWord .rax .rdi 96 4, [0x48,0x8b,0x47,0x60]),
   (112, writeWord .rax .rdx 96 4, [0x48,0x89,0x42,0x60]),
   (116, readWord .rax .rdi 104 4, [0x48,0x8b,0x47,0x68]),
   (120, writeWord .rax .rdx 104 4, [0x48,0x89,0x42,0x68]),
   (124, readWord .rax .rdi 112 4, [0x48,0x8b,0x47,0x70]),
   (128, writeWord .rax .rdx 112 4, [0x48,0x89,0x42,0x70]),
   (132, readWord .rax .rdi 120 4, [0x48,0x8b,0x47,0x78]),
   (136, writeWord .rax .rdx 120 4, [0x48,0x89,0x42,0x78]),
   (140, readWord .rax .rdi 128 7, [0x48,0x8b,0x87,0x80,0x00,0x00,0x00]),
   (147, writeWord .rax .rdx 128 7, [0x48,0x89,0x82,0x80,0x00,0x00,0x00]),
   (154, readWord .rax .rdi 136 7, [0x48,0x8b,0x87,0x88,0x00,0x00,0x00]),
   (161, writeWord .rax .rdx 136 7, [0x48,0x89,0x82,0x88,0x00,0x00,0x00]),
   (168, readWord .rax .rdi 144 7, [0x48,0x8b,0x87,0x90,0x00,0x00,0x00]),
   (175, writeWord .rax .rdx 144 7, [0x48,0x89,0x82,0x90,0x00,0x00,0x00]),
   (182, readWord .rax .rdi 152 7, [0x48,0x8b,0x87,0x98,0x00,0x00,0x00]),
   (189, writeWord .rax .rdx 152 7, [0x48,0x89,0x82,0x98,0x00,0x00,0x00]),
   (196, readWord .rax .rdi 160 7, [0x48,0x8b,0x87,0xa0,0x00,0x00,0x00]),
   (203, writeWord .rax .rdx 160 7, [0x48,0x89,0x82,0xa0,0x00,0x00,0x00]),
   (210, readWord .rax .rdi 168 7, [0x48,0x8b,0x87,0xa8,0x00,0x00,0x00]),
   (217, writeWord .rax .rdx 168 7, [0x48,0x89,0x82,0xa8,0x00,0x00,0x00]),
   (224, readWord .rax .rdi 176 7, [0x48,0x8b,0x87,0xb0,0x00,0x00,0x00]),
   (231, writeWord .rax .rdx 176 7, [0x48,0x89,0x82,0xb0,0x00,0x00,0x00]),
   (238, readWord .rax .rdi 184 7, [0x48,0x8b,0x87,0xb8,0x00,0x00,0x00]),
   (245, writeWord .rax .rdx 184 7, [0x48,0x89,0x82,0xb8,0x00,0x00,0x00]),
   (252, readWord .rax .rdi 192 7, [0x48,0x8b,0x87,0xc0,0x00,0x00,0x00]),
   (259, writeWord .rax .rdx 192 7, [0x48,0x89,0x82,0xc0,0x00,0x00,0x00]),
   (266, readWord .rax .rdi 200 7, [0x48,0x8b,0x87,0xc8,0x00,0x00,0x00]),
   (273, writeWord .rax .rdx 200 7, [0x48,0x89,0x82,0xc8,0x00,0x00,0x00]),
   (280, readWord .rax .rdi 208 7, [0x48,0x8b,0x87,0xd0,0x00,0x00,0x00]),
   (287, writeWord .rax .rdx 208 7, [0x48,0x89,0x82,0xd0,0x00,0x00,0x00]),
   (294, readWord .rax .rdi 216 7, [0x48,0x8b,0x87,0xd8,0x00,0x00,0x00]),
   (301, writeWord .rax .rdx 216 7, [0x48,0x89,0x82,0xd8,0x00,0x00,0x00]),
   (308, readWord .rax .rdi 224 7, [0x48,0x8b,0x87,0xe0,0x00,0x00,0x00]),
   (315, writeWord .rax .rdx 224 7, [0x48,0x89,0x82,0xe0,0x00,0x00,0x00]),
   (322, readWord .rax .rdi 232 7, [0x48,0x8b,0x87,0xe8,0x00,0x00,0x00]),
   (329, writeWord .rax .rdx 232 7, [0x48,0x89,0x82,0xe8,0x00,0x00,0x00]),
   (336, readWord .rax .rdi 240 7, [0x48,0x8b,0x87,0xf0,0x00,0x00,0x00]),
   (343, writeWord .rax .rdx 240 7, [0x48,0x89,0x82,0xf0,0x00,0x00,0x00]),
   (350, readWord .rax .rdi 248 7, [0x48,0x8b,0x87,0xf8,0x00,0x00,0x00]),
   (357, writeWord .rax .rdx 248 7, [0x48,0x89,0x82,0xf8,0x00,0x00,0x00]),
   (364, readWord .rax .rdi 256 7, [0x48,0x8b,0x87,0x00,0x01,0x00,0x00]),
   (371, writeWord .rax .rdx 256 7, [0x48,0x89,0x82,0x00,0x01,0x00,0x00]),
   (378, readWord .rax .rdi 264 7, [0x48,0x8b,0x87,0x08,0x01,0x00,0x00]),
   (385, writeWord .rax .rdx 264 7, [0x48,0x89,0x82,0x08,0x01,0x00,0x00]),
   (392, readWord .rax .rdi 272 7, [0x48,0x8b,0x87,0x10,0x01,0x00,0x00]),
   (399, writeWord .rax .rdx 272 7, [0x48,0x89,0x82,0x10,0x01,0x00,0x00]),
   (406, readWord .rax .rdi 280 7, [0x48,0x8b,0x87,0x18,0x01,0x00,0x00]),
   (413, writeWord .rax .rdx 280 7, [0x48,0x89,0x82,0x18,0x01,0x00,0x00]),
   (420, readWord .rax .rdi 288 7, [0x48,0x8b,0x87,0x20,0x01,0x00,0x00]),
   (427, writeWord .rax .rdx 288 7, [0x48,0x89,0x82,0x20,0x01,0x00,0x00]),
   (434, readWord .rax .rdi 296 7, [0x48,0x8b,0x87,0x28,0x01,0x00,0x00]),
   (441, writeWord .rax .rdx 296 7, [0x48,0x89,0x82,0x28,0x01,0x00,0x00]),
   (448, readWord .rax .rdi 304 7, [0x48,0x8b,0x87,0x30,0x01,0x00,0x00]),
   (455, writeWord .rax .rdx 304 7, [0x48,0x89,0x82,0x30,0x01,0x00,0x00]),
   (462, readWord .rax .rdi 312 7, [0x48,0x8b,0x87,0x38,0x01,0x00,0x00]),
   (469, writeWord .rax .rdx 312 7, [0x48,0x89,0x82,0x38,0x01,0x00,0x00]),
   (476, readWord .rax .rdi 320 7, [0x48,0x8b,0x87,0x40,0x01,0x00,0x00]),
   (483, writeWord .rax .rdx 320 7, [0x48,0x89,0x82,0x40,0x01,0x00,0x00]),
   (490, readWord .rax .rdi 328 7, [0x48,0x8b,0x87,0x48,0x01,0x00,0x00]),
   (497, writeWord .rax .rdx 328 7, [0x48,0x89,0x82,0x48,0x01,0x00,0x00]),
   (504, readWord .rax .rdi 336 7, [0x48,0x8b,0x87,0x50,0x01,0x00,0x00]),
   (511, writeWord .rax .rdx 336 7, [0x48,0x89,0x82,0x50,0x01,0x00,0x00]),
   (518, readWord .rax .rdi 344 7, [0x48,0x8b,0x87,0x58,0x01,0x00,0x00]),
   (525, writeWord .rax .rdx 344 7, [0x48,0x89,0x82,0x58,0x01,0x00,0x00]),
   (532, readWord .rax .rdi 352 7, [0x48,0x8b,0x87,0x60,0x01,0x00,0x00]),
   (539, writeWord .rax .rdx 352 7, [0x48,0x89,0x82,0x60,0x01,0x00,0x00]),
   (546, readWord .rax .rdi 360 7, [0x48,0x8b,0x87,0x68,0x01,0x00,0x00]),
   (553, writeWord .rax .rdx 360 7, [0x48,0x89,0x82,0x68,0x01,0x00,0x00]),
   (560, readWord .rax .rdi 368 7, [0x48,0x8b,0x87,0x70,0x01,0x00,0x00]),
   (567, writeWord .rax .rdx 368 7, [0x48,0x89,0x82,0x70,0x01,0x00,0x00]),
   (574, readWord .rax .rdi 376 7, [0x48,0x8b,0x87,0x78,0x01,0x00,0x00]),
   (581, writeWord .rax .rdx 376 7, [0x48,0x89,0x82,0x78,0x01,0x00,0x00]),
   (588, readWord .rax .rdi 384 7, [0x48,0x8b,0x87,0x80,0x01,0x00,0x00]),
   (595, writeWord .rax .rdx 384 7, [0x48,0x89,0x82,0x80,0x01,0x00,0x00]),
   (602, readWord .rax .rdi 392 7, [0x48,0x8b,0x87,0x88,0x01,0x00,0x00]),
   (609, writeWord .rax .rdx 392 7, [0x48,0x89,0x82,0x88,0x01,0x00,0x00]),
   (616, readWord .rax .rdi 400 7, [0x48,0x8b,0x87,0x90,0x01,0x00,0x00]),
   (623, writeWord .rax .rdx 400 7, [0x48,0x89,0x82,0x90,0x01,0x00,0x00]),
   (630, readWord .rax .rdi 408 7, [0x48,0x8b,0x87,0x98,0x01,0x00,0x00]),
   (637, left32, [0x48,0xc1,0xe0,0x20]),
   (641, right32, [0x48,0xc1,0xe8,0x20]),
   (645, writeWord .rax .rdx 408 7, [0x48,0x89,0x82,0x98,0x01,0x00,0x00]),
   (652, readWord .rax .rdi 416 7, [0x48,0x8b,0x87,0xa0,0x01,0x00,0x00]),
   (659, writeWord .rax .rdx 416 7, [0x48,0x89,0x82,0xa0,0x01,0x00,0x00]),
   (666, readWord .rax .rdi 424 7, [0x48,0x8b,0x87,0xa8,0x01,0x00,0x00]),
   (673, writeWord .rax .rdx 424 7, [0x48,0x89,0x82,0xa8,0x01,0x00,0x00]),
   (680, readWord .rax .rdi 432 7, [0x48,0x8b,0x87,0xb0,0x01,0x00,0x00]),
   (687, writeWord .rax .rdx 432 7, [0x48,0x89,0x82,0xb0,0x01,0x00,0x00]),
   (694, readWord .rax .rdi 440 7, [0x48,0x8b,0x87,0xb8,0x01,0x00,0x00]),
   (701, writeWord .rax .rdx 440 7, [0x48,0x89,0x82,0xb8,0x01,0x00,0x00]),
   (708, mov 608, [0xb8,0x60,0x02,0x00,0x00]),
   (713, writeWord .rax .rdx 448 7, [0x48,0x89,0x82,0xc0,0x01,0x00,0x00]),
   (720, readWord .rax .rdi 456 7, [0x48,0x8b,0x87,0xc8,0x01,0x00,0x00]),
   (727, writeWord .rax .rdx 456 7, [0x48,0x89,0x82,0xc8,0x01,0x00,0x00]),
   (734, readWord .rax .rdi 464 7, [0x48,0x8b,0x87,0xd0,0x01,0x00,0x00]),
   (741, writeWord .rax .rdx 464 7, [0x48,0x89,0x82,0xd0,0x01,0x00,0x00]),
   (748, readWord .rax .rdi 472 7, [0x48,0x8b,0x87,0xd8,0x01,0x00,0x00]),
   (755, writeWord .rax .rdx 472 7, [0x48,0x89,0x82,0xd8,0x01,0x00,0x00]),
   (762, readWord .rax .rdi 480 7, [0x48,0x8b,0x87,0xe0,0x01,0x00,0x00]),
   (769, writeWord .rax .rdx 480 7, [0x48,0x89,0x82,0xe0,0x01,0x00,0x00]),
   (776, readWord .rax .rdi 488 7, [0x48,0x8b,0x87,0xe8,0x01,0x00,0x00]),
   (783, writeWord .rax .rdx 488 7, [0x48,0x89,0x82,0xe8,0x01,0x00,0x00]),
   (790, readWord .rax .rdi 496 7, [0x48,0x8b,0x87,0xf0,0x01,0x00,0x00]),
   (797, writeWord .rax .rdx 496 7, [0x48,0x89,0x82,0xf0,0x01,0x00,0x00]),
   (804, readWord .rax .rdi 504 7, [0x48,0x8b,0x87,0xf8,0x01,0x00,0x00]),
   (811, writeWord .rax .rdx 504 7, [0x48,0x89,0x82,0xf8,0x01,0x00,0x00]),
   (818, readWord .rax .rdi 512 7, [0x48,0x8b,0x87,0x00,0x02,0x00,0x00]),
   (825, writeWord .rax .rdx 512 7, [0x48,0x89,0x82,0x00,0x02,0x00,0x00]),
   (832, readWord .rax .rdi 520 7, [0x48,0x8b,0x87,0x08,0x02,0x00,0x00]),
   (839, writeWord .rax .rdx 520 7, [0x48,0x89,0x82,0x08,0x02,0x00,0x00]),
   (846, readWord .rax .rdi 528 7, [0x48,0x8b,0x87,0x10,0x02,0x00,0x00]),
   (853, writeWord .rax .rdx 528 7, [0x48,0x89,0x82,0x10,0x02,0x00,0x00]),
   (860, readWord .rax .rdi 536 7, [0x48,0x8b,0x87,0x18,0x02,0x00,0x00]),
   (867, writeWord .rax .rdx 536 7, [0x48,0x89,0x82,0x18,0x02,0x00,0x00]),
   (874, readWord .rax .rdi 544 7, [0x48,0x8b,0x87,0x20,0x02,0x00,0x00]),
   (881, writeWord .rax .rdx 544 7, [0x48,0x89,0x82,0x20,0x02,0x00,0x00]),
   (888, readWord .rax .rdi 552 7, [0x48,0x8b,0x87,0x28,0x02,0x00,0x00]),
   (895, writeWord .rax .rdx 552 7, [0x48,0x89,0x82,0x28,0x02,0x00,0x00]),
   (902, readWord .rax .rdi 560 7, [0x48,0x8b,0x87,0x30,0x02,0x00,0x00]),
   (909, writeWord .rax .rdx 560 7, [0x48,0x89,0x82,0x30,0x02,0x00,0x00]),
   (916, readWord .rax .rdi 568 7, [0x48,0x8b,0x87,0x38,0x02,0x00,0x00]),
   (923, writeWord .rax .rdx 568 7, [0x48,0x89,0x82,0x38,0x02,0x00,0x00]),
   (930, readWord .rax .rdi 576 7, [0x48,0x8b,0x87,0x40,0x02,0x00,0x00]),
   (937, writeWord .rax .rdx 576 7, [0x48,0x89,0x82,0x40,0x02,0x00,0x00]),
   (944, readWord .rax .rdi 584 7, [0x48,0x8b,0x87,0x48,0x02,0x00,0x00]),
   (951, writeWord .rax .rdx 584 7, [0x48,0x89,0x82,0x48,0x02,0x00,0x00]),
   (958, mov 0, [0xb8,0x00,0x00,0x00,0x00]),
   (963, writeWord .rax .rdx 592 7, [0x48,0x89,0x82,0x50,0x02,0x00,0x00]),
   (970, writeWord .rax .rdx 600 7, [0x48,0x89,0x82,0x58,0x02,0x00,0x00]),
   (977, readWord .rax .rsi 0 3, [0x48,0x8b,0x06]),
   (980, writeWord .rax .rdx 608 7, [0x48,0x89,0x82,0x60,0x02,0x00,0x00]),
   (987, readWord .rax .rsi 8 4, [0x48,0x8b,0x46,0x08]),
   (991, writeWord .rax .rdx 616 7, [0x48,0x89,0x82,0x68,0x02,0x00,0x00]),
   (998, readWord .rax .rsi 16 4, [0x48,0x8b,0x46,0x10]),
   (1002, writeWord .rax .rdx 624 7, [0x48,0x89,0x82,0x70,0x02,0x00,0x00]),
   (1009, readWord .rax .rsi 24 4, [0x48,0x8b,0x46,0x18]),
   (1013, writeWord .rax .rdx 632 7, [0x48,0x89,0x82,0x78,0x02,0x00,0x00]),
   (1020, zeroStatus, [0x31,0xc0]),
   (1022, returnInstr, [0xc3])]

theorem encodingMatches : (program).flatMap (·.2.2) = (imageBytes).data.toList := by
  decide

def instrAt (offset : Nat) : Option Instr :=
  ((program).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize : (imageBytes).size = bodyLen := by decide

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = ((imageBytes)).size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt ((imageBytes)) ((instrAt)) e.base
  loaded : e.loaded = bytesLoaded ((imageBytes)) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image e ∧ Admissible (argsList a) ((spec).readable m a) ((spec).writable m a) e m

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Cpu
  admissible := fun e m a => admitted e m a ∧ a.stage = .deneb
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.cpu
  samePublic := SamePublic



structure At (e : Env) (s : Cpu) (off : Nat) (mem : Mem) : Prop where
  live : s.ms = none
  pc : s.rip = e.base + addr off
  memory : s.mem = mem
  regs : ∀ g, g ≠ .rax → g ≠ .rcx → (g ≠ .r8 ∧ g ≠ .r9) → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .rcx → (g ≠ .r8 ∧ g ≠ .r9) → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd => (regs g hg hc hd).trans (h.regs g hg hc hd),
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

private theorem codeRetAddr (e : Env) (h : Image e) (j : Nat) (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp + addr j) := by
  unfold stack stackLow
  rw [h.bound]
  change ((e.cpu.regs.get .rsp + addr j) - (e.cpu.regs.get .rsp + 8#64 - 8#64)).toNat < 8
  rw [BitVec.add_sub_cancel, BitVec.add_comm (e.cpu.regs.get .rsp), BitVec.add_sub_cancel]
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] using hj

private theorem encodedFetch {e : Env} {s : Cpu} {off : Nat} {i : Instr}
    (h : Image e) (hl : bytesLoaded ((imageBytes)) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : ((instrAt)) off = some i)
    (fits : off + i.len ≤ ((imageBytes)).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded ((imageBytes)) ((instrAt)) e.base s off i hl pc hi fits (by rw [bodySize] at fits; simp [bodyLen] at fits <;> omega)

abbrev Log := List (Val × Instr)

private def Runs (e : Env) (m : Memory) (a : Args) (s : Cpu) (tr : Log) (acc : List DataAccess) : Prop :=
  ∃ f, Run e.fetch s tr f ∧ closes 0 tr = true ∧
    (machine).returned e f ∧ ((spec).result m a (f.regs.get .rax).toNat f.mem.read ∧
    (∀ q, ¬(spec).writable m a q → f.mem.read q = m q)) ∧ accessList (observe s (tr.map Prod.snd)) = acc ∧
    calls e (observe s (tr.map Prod.snd)) = [] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp)

private theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide)


private theorem loaded {e : Env} {a : Args} {m : Memory} (ha : admitted e m a)
    {mem : Mem} (unchanged : ∀ p, ¬Writable a p → mem.read p = m p) :
    bytesLoaded (imageBytes) e.base mem := by
  have hcode : bytesLoaded (imageBytes) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  refine ⟨hcode.1,fun j => ⟨(hcode.2 j).1,?_⟩⟩
  have inCode : code e (e.base + addr j.val) := by
    unfold code
    rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans j.isLt (by decide : (imageBytes).size < 2^64))]
    exact j.isLt
  rw [unchanged _ (fun hw => ha.2.dataApart _ hw inCode),← ha.2.memory]
  exact (hcode.2 j).2

private theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) (bytes : bytesLoaded (imageBytes) e.base s.mem)
    {op : Instr} (found : (instrAt) i = some op)
    (fits : i + op.len ≤ (bodyLen)) (ht : t = step op s)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    {items : List DataAccess} (acc : accessOf op s = items)
    {rest : Log} {remaining : List DataAccess}
    (tail : Runs e m a t rest remaining) :
    Runs e m a s ((e.base+addr i,op)::rest) (items ++ remaining) := by
  obtain ⟨f,walk,closed,abi,frame,data,callsTail,sp⟩ := tail
  have obs : observe s (((e.base+addr i,op)::rest).map Prod.snd) =
      (s,op)::observe t (rest.map Prod.snd) := by
    rw [ht]; rfl
  refine ⟨f,?_,?_,abi,frame,?_,?_,?_⟩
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


private theorem done {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    (i : Nat) (op : (instrAt) i = some returnInstr) (bound : i+1 ≤ (bodyLen))
    (s : Cpu) {mem : Mem} (p : At e s i mem) (status : Val) (zero : s.regs.get .rax = status)
    (ok : result m a status.toNat mem.read ∧ (∀ q, ¬Writable a q → mem.read q = m q)) :
    Runs e m a s [(e.base + addr i,returnInstr)] [⟨false,e.cpu.regs.get .rsp,8⟩] := by
  have returnWord : s.mem.readSize .q (s.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [p.memory,p.sp]
    unfold Mem.readSize
    apply Mem.readN_congr
    intro j hj
    rw [ok.2 _ (fun hw => (ha.2.stackApart _ (codeRetAddr e ha.1 j hj)).2.2 hw),ha.2.memory]
  have can : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true := returnWord.symm ▸ ha.2.returnCanonical
  let f := step returnInstr s
  obtain ⟨_,mf,pcf,dff,spf,gf⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 s p.live can
  have preserved : Returned e f := by
    refine ⟨pcf.trans returnWord,spf.trans (congrArg (· + 8) p.sp),?_,dff.trans p.direction⟩
    intro g hg
    simp [sysvCalleeSaved] at hg
    have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .rcx ∧ (g ≠ .r8 ∧ g ≠ .r9) := by
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (gf g hr.1).trans (p.regs g hr.2.1 hr.2.2.1 hr.2.2.2)
  have post : (f.regs.get .rax).toNat = status.toNat :=
    congrArg BitVec.toNat ((gf .rax (by decide)).trans zero)
  refine ⟨f,?_,rfl,⟨preserved,(returnFP p.live can).trans p.fp⟩,?_,?_,rfl,?_⟩
  · rw [← p.pc]
    exact .step p.live (encodedFetch ha.1 (p.memory.symm ▸ loaded ha ok.2) p.pc op
      (by rw [bodySize]; exact bound)) (.nil _)
  · rw [post,show f.mem = mem from mf.trans p.memory]
    exact ok
  · rw [← p.sp]; rfl
  · intro x hx
    change x ∈ [(s,returnInstr)] at hx
    rw [List.mem_singleton.mp hx]
    exact p.sp

private theorem zeroed {e : Env} {s b : Cpu} {mem : Mem} {i : Nat}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = 0 := by
  obtain ⟨l,m,pc,df,v,g⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i34 s h.live
  rw [hb]
  exact ⟨h.same (len := 2) l pc m (fun x hx _ _ => g x hx) df (zeroFP h.live),v⟩


private theorem readStep {s : Cpu} (h : s.ms = none) (rd base : GPR) (d len : Nat) :
    step (readWord rd base d len) s = (s.setReg .q rd
      (s.mem.readSize .q (s.regs.get base + addr d))).setRip (s.rip + addr len) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,readWord,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset]
  <;> rfl



private theorem writeStep {s : Cpu} (h : s.ms = none) (r base : GPR) (d len : Nat) :
    step (writeWord r base d len) s =
      (s.writeMem .q (s.regs.get base + addr d) (s.regs.get r)).setRip (s.rip + addr len) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,writeWord,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,getReg_q,addr] <;> rfl

private theorem plusStep (s : Cpu) (h : Live s) (v : Val) :
    step (plus v) s = next {put s .rax (s.regs.get .rax + v) with
      flags := Flags.add .q (s.regs.get .rax) v s.flags} 6 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
    Cpu.writeOperand,Cpu.setReg,Cpu.setFlags,Cpu.setRip,getReg_q,Value.writeView,trunc_q,Flags.addResult] <;> rfl

private theorem maskStep (s : Cpu) (h : Live s) :
    step mask s = next {put s .rax (s.regs.get .rax &&& (-8#64)) with
      flags := Flags.logic .q (s.regs.get .rax &&& (-8#64)) (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor + 1}} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
    Cpu.writeOperand,Cpu.setReg,Cpu.setFlags,Cpu.setRip,getReg_q,Value.writeView,trunc_q,Cpu.undefBit,Oracle.draw] <;> rfl

private theorem movStep (s : Cpu) (h : Live s) (v : Val) :
    step (mov v) s = next (put s .rax (Value.trunc .d v)) 5 := by
  rw [step_mov_reg_imm .d .rax v h]
  simp [Value.writeView,Value.trunc,BitVec.and_assoc]

variable {e : Env} {m : Memory} {a : Args}

variable {s : Cpu} {n i : Nat}

private structure Ready (e : Env) (m : Memory) (a : Args) (n i : Nat) (s : Cpu) : Prop where
  cpu : At e s i s.mem
  filled : Copied m a n s.mem.read

private abbrev base (b : Nat) := if b = 0 then GPR.rdi else GPR.rsi

private theorem rd (ha : admitted e m a) (he : Entry m a) (h : Ready e m a n i s)
    (b d l : Nat) (hb : b < 2) (lim : d+8 ≤ extent a b)
    (op : instrAt i = some (readWord .rax (base b) d l)) (fits : i+l ≤ bodyLen)
    (tr : Log) (acc : List DataAccess)
    (next : ∀ t, Ready e m a n (i+l) t → t.regs.get .rax = addr (u64At m (origin a b+d)) → Runs e m a t tr acc) :
    Runs e m a s ((e.base+addr i,readWord .rax (base b) d l)::tr)
      (⟨false,addr (origin a b+d),8⟩::acc) := by
  have ptr : s.regs.get (base b) + addr d = addr (origin a b+d) := by
    have hb' : b = 0 ∨ b = 1 := by omega
    rcases hb' with rfl | rfl
    · rw [h.cpu.regs _ (by decide) (by decide) (by decide)]
      change e.cpu.regs.get .rdi + addr d = _
      rw [show e.cpu.regs.get .rdi = addr a.pre from ha.2.argValues 0 (by simp [argsList]),← BitVec.ofNat_add] <;> rfl
    rw [h.cpu.regs _ (by decide) (by decide) (by decide)]
    change e.cpu.regs.get .rsi + addr d = _
    rw [show e.cpu.regs.get .rsi = addr a.extra from ha.2.argValues 1 (by simp [argsList]),← BitVec.ofNat_add] <;> rfl
  obtain ⟨t,ht⟩ : ∃ t, t = step (readWord .rax (base b) d l) s := ⟨_,rfl⟩
  have last : Ready e m a n (i+l) t := by
    rw [ht,readStep h.cpu.live]
    refine ⟨h.cpu.same (len := l) h.cpu.live rfl rfl ?_ rfl rfl,h.filled⟩
    intro g x _ _
    cases g <;> first | exact (x rfl).elim | rfl
  have val : t.regs.get .rax = addr (u64At m (origin a b+d)) := by
    rw [ht,readStep h.cpu.live,Cpu.setRip_regs,setReg_q_same,ptr,← readSame he h.filled b d lim]
    exact readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (inputFit he b d lim)
  refine prepend ha h.cpu (loaded ha h.filled.frame) op fits ht rfl rfl rfl
    (items := [⟨false,addr (origin a b+d),8⟩]) ?_ (next t last val)
  simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset,ptr]

private theorem wr (ha : admitted e m a) (he : Entry m a) (h : Ready e m a n i s)
    (l : Nat) (hn : n < slots a.stage)
    (op : instrAt i = some (writeWord .rax .rdx (n*8) l)) (fits : i+l ≤ bodyLen)
    (v : s.regs.get .rax = addr (field m a n))
    (tr : Log) (acc : List DataAccess)
    (next : ∀ t, Ready e m a (n+1) (i+l) t → t.regs.get .rax = s.regs.get .rax → Runs e m a t tr acc) :
    Runs e m a s ((e.base+addr i,writeWord .rax .rdx (n*8) l)::tr)
      (⟨true,addr (cell a n),8⟩::acc) := by
  have ptr : s.regs.get .rdx + addr (n*8) = addr (cell a n) := by
    rw [h.cpu.regs _ (by decide) (by decide) (by decide),
      show e.cpu.regs.get .rdx = addr a.header from ha.2.argValues 2 (by simp [argsList]),← BitVec.ofNat_add] <;> rfl
  obtain ⟨t,ht⟩ : ∃ t, t = step (writeWord .rax .rdx (n*8) l) s := ⟨_,rfl⟩
  have last : Ready e m a (n+1) (i+l) t := by
    rw [ht,writeStep h.cpu.live]
    refine ⟨⟨h.cpu.live,?_,rfl,h.cpu.regs,h.cpu.direction,h.cpu.fp⟩,?_⟩
    · change s.rip + addr l = _
      rw [h.cpu.pc,BitVec.add_assoc,← BitVec.ofNat_add]
    change Copied _ _ _ (s.mem.writeSize .q _ _).read
    rw [ptr,v]
    exact h.filled.next he hn
      ⟨bound he n,(readLE_write8 s.mem _ (addr (field m a n)) (he.wordFit hn)).trans
        (Nat.mod_eq_of_lt (bound he n))⟩
      (writeSize_q_unchanged s.mem _ _ (he.wordFit hn))
  refine prepend ha h.cpu (loaded ha h.filled.frame) op fits ht rfl rfl rfl
    (items := [⟨true,addr (cell a n),8⟩]) ?_ (next t last (by rw [ht,writeStep h.cpu.live];rfl))
  simp [accessOf,dataAccesses,operandAccess,writeWord,Ea.addr,Ea.offset,ptr]

private def trace (e : Env) : Log := program.map fun r => (e.base+addr r.1,r.2.1)

private def layout : List (Nat × Nat) :=
  [(0,456), (2,0), (0,8), (2,8),
    (0,16), (2,16), (0,24), (2,24),
    (0,32), (2,32), (0,40), (2,40),
    (0,48), (2,48), (0,56), (2,56),
    (0,64), (2,64), (0,72), (2,72),
    (0,80), (2,80), (0,88), (2,88),
    (0,96), (2,96), (0,104), (2,104),
    (0,112), (2,112), (0,120), (2,120),
    (0,128), (2,128), (0,136), (2,136),
    (0,144), (2,144), (0,152), (2,152),
    (0,160), (2,160), (0,168), (2,168),
    (0,176), (2,176), (0,184), (2,184),
    (0,192), (2,192), (0,200), (2,200),
    (0,208), (2,208), (0,216), (2,216),
    (0,224), (2,224), (0,232), (2,232),
    (0,240), (2,240), (0,248), (2,248),
    (0,256), (2,256), (0,264), (2,264),
    (0,272), (2,272), (0,280), (2,280),
    (0,288), (2,288), (0,296), (2,296),
    (0,304), (2,304), (0,312), (2,312),
    (0,320), (2,320), (0,328), (2,328),
    (0,336), (2,336), (0,344), (2,344),
    (0,352), (2,352), (0,360), (2,360),
    (0,368), (2,368), (0,376), (2,376),
    (0,384), (2,384), (0,392), (2,392),
    (0,400), (2,400), (0,408), (2,408),
    (0,416), (2,416), (0,424), (2,424),
    (0,432), (2,432), (0,440), (2,440),
    (2,448), (0,456), (2,456), (0,464),
    (2,464), (0,472), (2,472), (0,480),
    (2,480), (0,488), (2,488), (0,496),
    (2,496), (0,504), (2,504), (0,512),
    (2,512), (0,520), (2,520), (0,528),
    (2,528), (0,536), (2,536), (0,544),
    (2,544), (0,552), (2,552), (0,560),
    (2,560), (0,568), (2,568), (0,576),
    (2,576), (0,584), (2,584), (2,592),
    (2,600), (1,0), (2,608), (1,8),
    (2,616), (1,16), (2,624), (1,24),
    (2,632)]

private def item (a : Args) (v : Nat × Nat) : DataAccess :=
  if v.1 = 2 then ⟨true,addr (a.header+v.2),8⟩
  else ⟨false,addr (origin a v.1+v.2),8⟩

private theorem checked : ∀ v ∈ layout,
    v.2+8 ≤ (if v.1 = 2 then 640 else if v.1 = 0 then 592 else 32) := by
  decide +kernel

private def accesses (e : Env) (a : Args) : List DataAccess :=
  layout.map (item a) ++ [⟨false,e.cpu.regs.get .rsp,8⟩]

private theorem shiftedReady (h : Ready e m a n i s) (k : ShiftKind) (v : Val) :
    Ready e m a n (i+4) (Lantern.Proofs.X86_64.lantern_validator_room.shifted s k .rax 32 v 4) := by
  refine ⟨h.cpu.same (t := Lantern.Proofs.X86_64.lantern_validator_room.shifted s k .rax 32 v 4)
    (len := 4) h.cpu.live rfl rfl ?_ rfl rfl,h.filled⟩
  intro g x _ _
  cases g <;> first | exact (x rfl).elim | rfl

private theorem part144 (ha : admitted e m a) (he : Entry m a) (hs : a.stage = .deneb)
    {s144 : Cpu} (H144 : Ready e m a 70 902 s144) :
    Runs e m a s144 ((trace e).drop 144) ((accesses e a).drop 139) := by
  refine rd ha he H144 0 560 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s145 H145 V145
  refine wr ha he H145 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V145]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s146 H146 keep146
  refine rd ha he H146 0 568 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s147 H147 V147
  refine wr ha he H147 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V147]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s148 H148 keep148
  refine rd ha he H148 0 576 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s149 H149 V149
  refine wr ha he H149 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V149]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s150 H150 keep150
  refine rd ha he H150 0 584 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s151 H151 V151
  refine wr ha he H151 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V151]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s152 H152 keep152
  obtain ⟨s153,S152⟩ : ∃ b, b = step (mov 0) s152 := ⟨_,rfl⟩
  have H153 : Ready e m a 74 963 s153 := by
    rw [S152,movStep _ H152.cpu.live]
    refine ⟨H152.cpu.same (len := 5) H152.cpu.live rfl rfl ?_ rfl rfl,H152.filled⟩
    intro g x _ _
    cases g <;> first | exact (x rfl).elim | rfl
  have V153 : s153.regs.get .rax = addr 0 := by
    rw [S152,movStep _ H152.cpu.live]
    rfl
  refine prepend ha H152.cpu (loaded ha H152.filled.frame) (op := mov 0) rfl (by decide) S152
    rfl rfl rfl (items := []) rfl ?_
  refine wr ha he H153 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V153]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s154 H154 keep154
  refine wr ha he H154 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [keep154,V153]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s155 H155 keep155
  refine rd ha he H155 1 0 3 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s156 H156 V156
  refine wr ha he H156 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V156]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s157 H157 keep157
  refine rd ha he H157 1 8 4 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s158 H158 V158
  refine wr ha he H158 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V158]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s159 H159 keep159
  refine rd ha he H159 1 16 4 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s160 H160 V160
  refine wr ha he H160 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V160]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s161 H161 keep161
  refine rd ha he H161 1 24 4 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s162 H162 V162
  refine wr ha he H162 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V162]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s163 H163 keep163
  obtain ⟨s164,S163⟩ : ∃ b, b = step zeroStatus s163 := ⟨_,rfl⟩
  obtain ⟨H164,v164⟩ := zeroed H163.cpu S163
  exact prepend ha H163.cpu (loaded ha H163.filled.frame) (op := zeroStatus) rfl (by decide) S163
    rfl rfl rfl (items := []) rfl (done ha 1022 rfl (by decide) s164 H164 0 v164
      (Copied.finish (by rw [hs];exact H163.filled)))

private theorem part126 (ha : admitted e m a) (he : Entry m a) (hs : a.stage = .deneb)
    {s126 : Cpu} (H126 : Ready e m a 61 776 s126) :
    Runs e m a s126 ((trace e).drop 126) ((accesses e a).drop 121) := by
  refine rd ha he H126 0 488 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s127 H127 V127
  refine wr ha he H127 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V127]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s128 H128 keep128
  refine rd ha he H128 0 496 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s129 H129 V129
  refine wr ha he H129 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V129]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s130 H130 keep130
  refine rd ha he H130 0 504 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s131 H131 V131
  refine wr ha he H131 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V131]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s132 H132 keep132
  refine rd ha he H132 0 512 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s133 H133 V133
  refine wr ha he H133 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V133]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s134 H134 keep134
  refine rd ha he H134 0 520 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s135 H135 V135
  refine wr ha he H135 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V135]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s136 H136 keep136
  refine rd ha he H136 0 528 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s137 H137 V137
  refine wr ha he H137 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V137]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s138 H138 keep138
  refine rd ha he H138 0 536 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s139 H139 V139
  refine wr ha he H139 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V139]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s140 H140 keep140
  refine rd ha he H140 0 544 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s141 H141 V141
  refine wr ha he H141 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V141]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s142 H142 keep142
  refine rd ha he H142 0 552 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s143 H143 V143
  refine wr ha he H143 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V143]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s144 H144 keep144
  exact part144 ha he hs H144

private theorem part108 (ha : admitted e m a) (he : Entry m a) (hs : a.stage = .deneb)
    {s108 : Cpu} (H108 : Ready e m a 52 652 s108) :
    Runs e m a s108 ((trace e).drop 108) ((accesses e a).drop 104) := by
  refine rd ha he H108 0 416 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s109 H109 V109
  refine wr ha he H109 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V109]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s110 H110 keep110
  refine rd ha he H110 0 424 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s111 H111 V111
  refine wr ha he H111 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V111]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s112 H112 keep112
  refine rd ha he H112 0 432 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s113 H113 V113
  refine wr ha he H113 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V113]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s114 H114 keep114
  refine rd ha he H114 0 440 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s115 H115 V115
  refine wr ha he H115 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V115]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s116 H116 keep116
  obtain ⟨s117,S116⟩ : ∃ b, b = step (mov 608) s116 := ⟨_,rfl⟩
  have H117 : Ready e m a 56 713 s117 := by
    rw [S116,movStep _ H116.cpu.live]
    refine ⟨H116.cpu.same (len := 5) H116.cpu.live rfl rfl ?_ rfl rfl,H116.filled⟩
    intro g x _ _
    cases g <;> first | exact (x rfl).elim | rfl
  have V117 : s117.regs.get .rax = addr 608 := by
    rw [S116,movStep _ H116.cpu.live]
    rfl
  refine prepend ha H116.cpu (loaded ha H116.filled.frame) (op := mov 608) rfl (by decide) S116
    rfl rfl rfl (items := []) rfl ?_
  refine wr ha he H117 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V117]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s118 H118 keep118
  refine rd ha he H118 0 456 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s119 H119 V119
  refine wr ha he H119 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V119]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s120 H120 keep120
  refine rd ha he H120 0 464 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s121 H121 V121
  refine wr ha he H121 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V121]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s122 H122 keep122
  refine rd ha he H122 0 472 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s123 H123 V123
  refine wr ha he H123 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V123]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s124 H124 keep124
  refine rd ha he H124 0 480 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s125 H125 V125
  refine wr ha he H125 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V125]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s126 H126 keep126
  exact part126 ha he hs H126

private theorem part90 (ha : admitted e m a) (he : Entry m a) (hs : a.stage = .deneb)
    {s90 : Cpu} (H90 : Ready e m a 44 532 s90) :
    Runs e m a s90 ((trace e).drop 90) ((accesses e a).drop 88) := by
  refine rd ha he H90 0 352 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s91 H91 V91
  refine wr ha he H91 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V91]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s92 H92 keep92
  refine rd ha he H92 0 360 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s93 H93 V93
  refine wr ha he H93 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V93]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s94 H94 keep94
  refine rd ha he H94 0 368 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s95 H95 V95
  refine wr ha he H95 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V95]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s96 H96 keep96
  refine rd ha he H96 0 376 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s97 H97 V97
  refine wr ha he H97 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V97]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s98 H98 keep98
  refine rd ha he H98 0 384 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s99 H99 V99
  refine wr ha he H99 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V99]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s100 H100 keep100
  refine rd ha he H100 0 392 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s101 H101 V101
  refine wr ha he H101 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V101]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s102 H102 keep102
  refine rd ha he H102 0 400 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s103 H103 V103
  refine wr ha he H103 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V103]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s104 H104 keep104
  refine rd ha he H104 0 408 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s105 H105 V105
  obtain ⟨s106,S105⟩ : ∃ b, b = step (left32) s105 := ⟨_,rfl⟩
  have H106 : Ready e m a 51 641 s106 := by
    rw [S105,Lantern.Proofs.X86_64.lantern_validator_room.shlStep s105 .rax 32 32 4 H105.cpu.live rfl (by decide)]
    exact shiftedReady H105 .shl _
  have V106 : s106.regs.get .rax = (addr (u64At m (a.pre+408)) <<< (32 : Nat)) := by
    rw [S105,Lantern.Proofs.X86_64.lantern_validator_room.shlStep s105 .rax 32 32 4 H105.cpu.live rfl (by decide)]
    exact congrArg (fun x : Val => x <<< (32 : Nat)) V105
  refine prepend ha H105.cpu (loaded ha H105.filled.frame) (op := left32) rfl (by decide) S105
    rfl rfl rfl (items := []) rfl ?_
  obtain ⟨s107,S106⟩ : ∃ b, b = step (right32) s106 := ⟨_,rfl⟩
  have H107 : Ready e m a 51 645 s107 := by
    rw [S106,Lantern.Proofs.X86_64.lantern_validator_room.shrStep s106 .rax 32 32 4 H106.cpu.live rfl (by decide)]
    exact shiftedReady H106 .shr _
  have V107 : s107.regs.get .rax = (addr (clean (u64At m (a.pre+408)))) := by
    rw [S106,Lantern.Proofs.X86_64.lantern_validator_room.shrStep s106 .rax 32 32 4 H106.cpu.live rfl (by decide)]
    exact (congrArg (fun x : Val => x >>> (32 : Nat)) V106).trans (cleanWord _)
  refine prepend ha H106.cpu (loaded ha H106.filled.frame) (op := right32) rfl (by decide) S106
    rfl rfl rfl (items := []) rfl ?_
  refine wr ha he H107 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V107]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s108 H108 keep108
  exact part108 ha he hs H108

private theorem part72 (ha : admitted e m a) (he : Entry m a) (hs : a.stage = .deneb)
    {s72 : Cpu} (H72 : Ready e m a 35 406 s72) :
    Runs e m a s72 ((trace e).drop 72) ((accesses e a).drop 70) := by
  refine rd ha he H72 0 280 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s73 H73 V73
  refine wr ha he H73 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V73]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s74 H74 keep74
  refine rd ha he H74 0 288 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s75 H75 V75
  refine wr ha he H75 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V75]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s76 H76 keep76
  refine rd ha he H76 0 296 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s77 H77 V77
  refine wr ha he H77 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V77]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s78 H78 keep78
  refine rd ha he H78 0 304 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s79 H79 V79
  refine wr ha he H79 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V79]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s80 H80 keep80
  refine rd ha he H80 0 312 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s81 H81 V81
  refine wr ha he H81 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V81]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s82 H82 keep82
  refine rd ha he H82 0 320 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s83 H83 V83
  refine wr ha he H83 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V83]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s84 H84 keep84
  refine rd ha he H84 0 328 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s85 H85 V85
  refine wr ha he H85 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V85]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s86 H86 keep86
  refine rd ha he H86 0 336 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s87 H87 V87
  refine wr ha he H87 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V87]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s88 H88 keep88
  refine rd ha he H88 0 344 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s89 H89 V89
  refine wr ha he H89 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V89]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s90 H90 keep90
  exact part90 ha he hs H90

private theorem part54 (ha : admitted e m a) (he : Entry m a) (hs : a.stage = .deneb)
    {s54 : Cpu} (H54 : Ready e m a 26 280 s54) :
    Runs e m a s54 ((trace e).drop 54) ((accesses e a).drop 52) := by
  refine rd ha he H54 0 208 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s55 H55 V55
  refine wr ha he H55 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V55]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s56 H56 keep56
  refine rd ha he H56 0 216 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s57 H57 V57
  refine wr ha he H57 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V57]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s58 H58 keep58
  refine rd ha he H58 0 224 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s59 H59 V59
  refine wr ha he H59 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V59]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s60 H60 keep60
  refine rd ha he H60 0 232 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s61 H61 V61
  refine wr ha he H61 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V61]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s62 H62 keep62
  refine rd ha he H62 0 240 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s63 H63 V63
  refine wr ha he H63 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V63]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s64 H64 keep64
  refine rd ha he H64 0 248 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s65 H65 V65
  refine wr ha he H65 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V65]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s66 H66 keep66
  refine rd ha he H66 0 256 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s67 H67 V67
  refine wr ha he H67 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V67]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s68 H68 keep68
  refine rd ha he H68 0 264 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s69 H69 V69
  refine wr ha he H69 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V69]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s70 H70 keep70
  refine rd ha he H70 0 272 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s71 H71 V71
  refine wr ha he H71 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V71]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s72 H72 keep72
  exact part72 ha he hs H72

private theorem part36 (ha : admitted e m a) (he : Entry m a) (hs : a.stage = .deneb)
    {s36 : Cpu} (H36 : Ready e m a 17 154 s36) :
    Runs e m a s36 ((trace e).drop 36) ((accesses e a).drop 34) := by
  refine rd ha he H36 0 136 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s37 H37 V37
  refine wr ha he H37 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V37]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s38 H38 keep38
  refine rd ha he H38 0 144 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s39 H39 V39
  refine wr ha he H39 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V39]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s40 H40 keep40
  refine rd ha he H40 0 152 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s41 H41 V41
  refine wr ha he H41 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V41]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s42 H42 keep42
  refine rd ha he H42 0 160 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s43 H43 V43
  refine wr ha he H43 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V43]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s44 H44 keep44
  refine rd ha he H44 0 168 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s45 H45 V45
  refine wr ha he H45 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V45]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s46 H46 keep46
  refine rd ha he H46 0 176 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s47 H47 V47
  refine wr ha he H47 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V47]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s48 H48 keep48
  refine rd ha he H48 0 184 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s49 H49 V49
  refine wr ha he H49 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V49]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s50 H50 keep50
  refine rd ha he H50 0 192 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s51 H51 V51
  refine wr ha he H51 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V51]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s52 H52 keep52
  refine rd ha he H52 0 200 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s53 H53 V53
  refine wr ha he H53 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V53]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s54 H54 keep54
  exact part54 ha he hs H54

private theorem part18 (ha : admitted e m a) (he : Entry m a) (hs : a.stage = .deneb)
    {s18 : Cpu} (H18 : Ready e m a 8 76 s18) :
    Runs e m a s18 ((trace e).drop 18) ((accesses e a).drop 16) := by
  refine rd ha he H18 0 64 4 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s19 H19 V19
  refine wr ha he H19 4 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V19]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s20 H20 keep20
  refine rd ha he H20 0 72 4 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s21 H21 V21
  refine wr ha he H21 4 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V21]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s22 H22 keep22
  refine rd ha he H22 0 80 4 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s23 H23 V23
  refine wr ha he H23 4 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V23]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s24 H24 keep24
  refine rd ha he H24 0 88 4 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s25 H25 V25
  refine wr ha he H25 4 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V25]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s26 H26 keep26
  refine rd ha he H26 0 96 4 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s27 H27 V27
  refine wr ha he H27 4 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V27]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s28 H28 keep28
  refine rd ha he H28 0 104 4 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s29 H29 V29
  refine wr ha he H29 4 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V29]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s30 H30 keep30
  refine rd ha he H30 0 112 4 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s31 H31 V31
  refine wr ha he H31 4 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V31]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s32 H32 keep32
  refine rd ha he H32 0 120 4 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s33 H33 V33
  refine wr ha he H33 4 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V33]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s34 H34 keep34
  refine rd ha he H34 0 128 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s35 H35 V35
  refine wr ha he H35 7 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V35]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s36 H36 keep36
  exact part36 ha he hs H36

private theorem part0 (ha : admitted e m a) (he : Entry m a) (hs : a.stage = .deneb)
    {s0 : Cpu} (H0 : Ready e m a 0 0 s0) :
    Runs e m a s0 ((trace e).drop 0) ((accesses e a).drop 0) := by
  refine rd ha he H0 0 456 7 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s1 H1 V1
  obtain ⟨s2,S1⟩ : ∃ b, b = step (plus 615) s1 := ⟨_,rfl⟩
  have H2 : Ready e m a 0 13 s2 := by
    rw [S1,plusStep _ H1.cpu.live]
    refine ⟨H1.cpu.same (len := 6) H1.cpu.live rfl rfl ?_ rfl rfl,H1.filled⟩
    intro g x _ _
    cases g <;> first | exact (x rfl).elim | rfl
  have V2 : s2.regs.get .rax = (addr (count m a) + addr 615) := by
    rw [S1,plusStep _ H1.cpu.live]
    change s1.regs.get .rax + addr 615 = _
    rw [V1] <;> rfl
  refine prepend ha H1.cpu (loaded ha H1.filled.frame) (op := plus 615) rfl (by decide) S1
    rfl rfl rfl (items := []) rfl ?_
  obtain ⟨s3,S2⟩ : ∃ b, b = step (mask) s2 := ⟨_,rfl⟩
  have H3 : Ready e m a 0 17 s3 := by
    rw [S2,maskStep _ H2.cpu.live]
    refine ⟨H2.cpu.same (len := 4) H2.cpu.live rfl rfl ?_ rfl rfl,H2.filled⟩
    intro g x _ _
    cases g <;> first | exact (x rfl).elim | rfl
  have V3 : s3.regs.get .rax = (addr (608 + roundUp8 (count m a))) := by
    rw [S2,maskStep _ H2.cpu.live]
    change (s2.regs.get .rax &&& (-8#64)) = _
    rw [V2]
    exact sizeWord .deneb _ he.bound
  refine prepend ha H2.cpu (loaded ha H2.filled.frame) (op := mask) rfl (by decide) S2
    rfl rfl rfl (items := []) rfl ?_
  refine wr ha he H3 3 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V3]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s4 H4 keep4
  refine rd ha he H4 0 8 4 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s5 H5 V5
  refine wr ha he H5 4 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V5]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s6 H6 keep6
  refine rd ha he H6 0 16 4 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s7 H7 V7
  refine wr ha he H7 4 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V7]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s8 H8 keep8
  refine rd ha he H8 0 24 4 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s9 H9 V9
  refine wr ha he H9 4 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V9]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s10 H10 keep10
  refine rd ha he H10 0 32 4 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s11 H11 V11
  refine wr ha he H11 4 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V11]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s12 H12 keep12
  refine rd ha he H12 0 40 4 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s13 H13 V13
  refine wr ha he H13 4 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V13]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s14 H14 keep14
  refine rd ha he H14 0 48 4 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s15 H15 V15
  refine wr ha he H15 4 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V15]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s16 H16 keep16
  refine rd ha he H16 0 56 4 (by decide) (by unfold extent;rw [hs];decide) rfl (by decide) _ _ ?_
  intro s17 H17 V17
  refine wr ha he H17 4 (by rw [hs];decide) rfl (by decide) ?_ _ _ ?_
  · rw [V17]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s18 H18 keep18
  exact part18 ha he hs H18

theorem execution (hx : machine.admissible e m a) (he : Entry m a) :
    Runs e m a e.cpu (trace e) (accesses e a) := by
  obtain ⟨ha,hs⟩ := hx
  exact part0 ha he hs ⟨⟨ha.2.live,by rw [← ha.1.offset];exact ha.2.pc,rfl,fun _ _ _ _ => rfl,
    ha.2.direction,rfl⟩,initial a ha.2.memory⟩

private theorem accessInside {p n off len : Nat} {w : Bool} {q : Val}
    (fit : Fits p n) (limit : off+len ≤ n)
    (hp : q ∈ (DataAccess.mk w (addr (p+off)) len).addresses) : Within p n q := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  have hj' : j < len := List.mem_range.mp hj
  have hjn : off+j < n := by omega
  simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add fit hjn

private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e) (he : Entry m a) (hs : a.stage = .deneb) (hacc : accessList obs = accesses e a)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then (spec).writable m a q else (spec).readable m a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hraw := (List.mem_filter.mp hx).1
  clear hx hq

  rcases List.mem_append.mp hraw with hx | hx
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    rw [← hwrite]
    have h := checked v hv
    by_cases test : v.1 = 2
    · simp only [item,test,ite_true] at h hp ⊢
      apply accessInside (w := true) (off := v.2) (len := 8) he.outFits _ hp
      rw [hs];exact h
    simp only [item,test,ite_false] at h hp ⊢
    have lim : v.2+8 ≤ extent a v.1 := by unfold extent;rw [hs];exact h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have hfit := inputFit he _ _ lim
    apply inInput _ _ lim
    exact within_of_add hfit (List.mem_range.mp hj)
  have := List.mem_singleton.mp hx
  subst x
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside

private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn

theorem equal : (spec).Equal .x86_64 stepBound (machine) := by
  intro e m a he ha
  obtain ⟨f, hr, hcl, habi, ⟨hres,hframe⟩, hacc, hc, hsp⟩ := execution ha he
  refine ⟨⟨f, project e f (trace e), ⟨trace e, hr, hcl, rfl⟩⟩, ?_⟩
  intro f' run ⟨tr', hr', hcl', hrun⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun]
  refine ⟨{ result := hres
            writes := fun q hq => Or.inl (dataAllowed ha.1.1 he ha.2 hacc true q hq)
            reads := fun q hq => Or.inl (dataAllowed ha.1.1 he ha.2 hacc false q hq)
            unchanged := fun q hq _ _ => hframe q hq
            rollback := fun h _ _ => (h hres.1).elim
            noFailedEffects := fun _ => rfl
            calls := by change ∀ _, _ ∈ calls e _ → _; rw [hc]; simp
            effects := rfl
            stack := by change stackUse e _ ≤ 8; rw [stackExact hsp (by intro h; cases h)]
                        exact Nat.le_refl _
            steps := (by decide : 165 ≤ 165) }, habi⟩

private theorem sameData {e₁ e₂ : Env} {l₁ l₂ : List (Cpu × Instr)}
    (hpub : SamePublic e₁ e₂) (hacc : accessList l₁ = accessList l₂) (w : Bool) :
    dataBytes e₁ w l₁ = dataBytes e₂ w l₂ := by
  obtain ⟨base, text, _, bound, _, sp, _⟩ := hpub
  unfold dataBytes
  rw [hacc]
  simp only [stack, stackLow, code, base, text, bound, sp]
  rfl

theorem publicTrace : (spec).PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub _ hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _, _, hacc₁, hc₁, _⟩ := execution ha₁ he₁
  obtain ⟨q₂, hw₂, hcl₂, _, _, hacc₂, hc₂, _⟩ := execution ha₂ he₂
  obtain ⟨l₁, hr₁, hclose₁, hp₁⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, hp₂⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  have accessesEq : accesses e₁ a = accesses e₂ a := by
    simp only [accesses, hpub.2.2.2.2.2.1]
  have heq := hacc₁.trans (accessesEq.trans hacc₂.symm)
  rw [hp₁, hp₂]
  refine ⟨sameData hpub heq false, sameData hpub heq true, hc₁.trans hc₂.symm, ?_, ?_⟩ <;> rfl

def controlExecution (e : Env) (f : Cpu) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ l, Run e.fetch e.cpu l f ∧ closes 0 l = true ∧ pcs = l.map Prod.fst

abbrev ControlTrace : Prop := Lantern.Reference.UpgradeHeader.ControlTrace (machine) controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub _ hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _⟩ := execution ha₁ he₁
  obtain ⟨q₂, hw₂, hcl₂, _⟩ := execution ha₂ he₂
  obtain ⟨l₁, hr₁, hclose₁, rfl⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, rfl⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  simp only [trace, hpub.1]

set_option maxHeartbeats 7000000 in

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000
  let args : Args := ⟨.deneb, 0x20038, 0x28000, 0x30000⟩
  let mem : Mem := mkCodeMem base imageBytes
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((Regs.set default .rdi (addr args.pre)).set .rsi (addr args.extra)).set .rdx (addr args.header)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes).size, fetchAt (imageBytes) (instrAt) base, bytesLoaded (imageBytes) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | decide | (decide +kernel)
  have hload : bytesLoaded (imageBytes) base mem := by
    exact mkCodeMem_bytesLoaded base imageBytes (by rw [bodySize];decide) (by rw [bodySize];decide)
  have hstack (q : Val) (h : stack e q) : 0x10008 ≤ q.toNat ∧ q.toNat < 0x10010 := by
    change (q - (0x10008#64 + 8 - 8#64)).toNat < 8 at h
    rw [show (0x10008#64 + 8 - 8#64 : Val) = 0x10008#64 from rfl] at h
    bv_omega
  refine ⟨e, mem.read, args, ent, ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩, ?_⟩,rfl⟩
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
      rcases hi with rfl | rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 ∨ i = 2 := by change i < 3 at hi; omega
      rcases h with rfl | rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes).size)
        rw [bodySize]; unfold bodyLen; bv_omega
      · change ¬(Within 0x20038 592 p ∨ Within 0x28000 32 p); unfold Within; omega
      · change ¬(Within 0x30000 640 p); unfold Within; omega
    · intro p hp
      change Within 0x30000 640 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; unfold bodyLen; bv_omega

end Lantern.X86_64.lantern_upgrade_header.Deneb
