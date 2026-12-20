import LanternProofs.X86_64.lantern_trie_hp.Steps
import LanternReference.BlockRoom
import LanternModels.X86_64.lantern_block_roomImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.BlockRoom

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.BlockRoom Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 750000
set_option maxRecDepth 8192

abbrev contract := spec
abbrev stepBound (_ : Memory) (a : Args) := budget a

def displacement (e : Env) (a : Args) := addr a.table - (e.base+7)

def byte (d : Val) (j : Nat) := (d >>> (8*j)).toNat.toUInt8

def imageBytes (d : Val) : ByteArray := ⟨(((lantern_block_room.bytes0.data.set!
  3 (byte d 0)).set! 4 (byte d 1)).set! 5 (byte d 2)).set! 6 (byte d 3)⟩

abbrev i0 (d : Val) : Instr := ⟨.lea .q .r10 { ripRel := true, disp := d }, 7⟩
abbrev i7 : Instr := ⟨.mov .d (.reg .r11) (.imm 1),6⟩
abbrev i13 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .r10}),3⟩
abbrev i16 : Instr := ⟨.bin .add .q (.reg .rcx) (.reg .rdi),3⟩
abbrev i19 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .r10, disp := 8}),4⟩
abbrev i23 : Instr := ⟨.bin .add .q (.reg .rdx) (.reg .rdi),3⟩
abbrev i26 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rdx}),3⟩
abbrev i29 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx}),3⟩
abbrev i32 : Instr := ⟨.bin .sub .q (.reg .rdx) (.reg .rax),3⟩
abbrev i35 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 8}),4⟩
abbrev i39 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r11),3⟩
abbrev i42 : Instr := ⟨.shift .shr .q (.reg .rdx) (.imm8 3),4⟩
abbrev i46 : Instr := ⟨.mov .d (.reg .rcx) (.imm 9),5⟩
abbrev i51 : Instr := ⟨.imulr .q .rax (.reg .rcx) none,4⟩
abbrev i55 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .rax),3⟩
abbrev i58 : Instr := ⟨.jcc .b (798),6⟩
abbrev i64 : Instr := ⟨.mov .d (.reg .r11) (.imm 0),6⟩
abbrev i70 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .r10, disp := 16}),4⟩
abbrev i74 : Instr := ⟨.bin .test .q (.reg .rcx) (.reg .rcx),3⟩
abbrev i77 : Instr := ⟨.jcc .e (242),6⟩
abbrev i83 : Instr := ⟨.mov .q (.reg .r11) (.mem {base := some .rsi, disp := 264}),7⟩
abbrev i90 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .r10, disp := 8}),4⟩
abbrev i94 : Instr := ⟨.bin .add .q (.reg .rcx) (.reg .rdi),3⟩
abbrev i97 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .r10, disp := 16}),4⟩
abbrev i101 : Instr := ⟨.bin .add .q (.reg .rdx) (.reg .rdi),3⟩
abbrev i104 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rdx}),3⟩
abbrev i107 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx}),3⟩
abbrev i110 : Instr := ⟨.bin .sub .q (.reg .rdx) (.reg .rax),3⟩
abbrev i113 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 8}),4⟩
abbrev i117 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r11),3⟩
abbrev i120 : Instr := ⟨.mov .d (.reg .rcx) (.imm 128),5⟩
abbrev i125 : Instr := ⟨.imulr .q .rax (.reg .rcx) none,4⟩
abbrev i129 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .rax),3⟩
abbrev i132 : Instr := ⟨.jcc .b (724),6⟩
abbrev i138 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .r10, disp := 16}),4⟩
abbrev i142 : Instr := ⟨.bin .add .q (.reg .rcx) (.reg .rdi),3⟩
abbrev i145 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .r10, disp := 24}),4⟩
abbrev i149 : Instr := ⟨.bin .add .q (.reg .rdx) (.reg .rdi),3⟩
abbrev i152 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rdx}),3⟩
abbrev i155 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx}),3⟩
abbrev i158 : Instr := ⟨.bin .sub .q (.reg .rdx) (.reg .rax),3⟩
abbrev i161 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 8}),4⟩
abbrev i165 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r11),3⟩
abbrev i168 : Instr := ⟨.mov .d (.reg .rcx) (.imm 8),5⟩
abbrev i173 : Instr := ⟨.imulr .q .rax (.reg .rcx) none,4⟩
abbrev i177 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .rax),3⟩
abbrev i180 : Instr := ⟨.jcc .b (676),6⟩
abbrev i186 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .r10, disp := 40}),4⟩
abbrev i190 : Instr := ⟨.bin .test .q (.reg .rcx) (.reg .rcx),3⟩
abbrev i193 : Instr := ⟨.jcc .e (538),6⟩
abbrev i199 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .r10, disp := 24}),4⟩
abbrev i203 : Instr := ⟨.bin .add .q (.reg .rcx) (.reg .rdi),3⟩
abbrev i206 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .r10, disp := 32}),4⟩
abbrev i210 : Instr := ⟨.bin .add .q (.reg .rdx) (.reg .rdi),3⟩
abbrev i213 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rdx}),3⟩
abbrev i216 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx}),3⟩
abbrev i219 : Instr := ⟨.bin .sub .q (.reg .rdx) (.reg .rax),3⟩
abbrev i222 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 8}),4⟩
abbrev i226 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r11),3⟩
abbrev i229 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .rax),3⟩
abbrev i232 : Instr := ⟨.jcc .b (624),6⟩
abbrev i238 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .r10, disp := 32}),4⟩
abbrev i242 : Instr := ⟨.bin .add .q (.reg .rcx) (.reg .rdi),3⟩
abbrev i245 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .r10, disp := 40}),4⟩
abbrev i249 : Instr := ⟨.bin .add .q (.reg .rdx) (.reg .rdi),3⟩
abbrev i252 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rdx}),3⟩
abbrev i255 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx}),3⟩
abbrev i258 : Instr := ⟨.bin .sub .q (.reg .rdx) (.reg .rax),3⟩
abbrev i261 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 8}),4⟩
abbrev i265 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r11),3⟩
abbrev i268 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .rax),3⟩
abbrev i271 : Instr := ⟨.jcc .b (585),6⟩
abbrev i277 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .r10, disp := 40}),4⟩
abbrev i281 : Instr := ⟨.bin .add .q (.reg .rcx) (.reg .rdi),3⟩
abbrev i284 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .r10, disp := 48}),4⟩
abbrev i288 : Instr := ⟨.bin .add .q (.reg .rdx) (.reg .rdi),3⟩
abbrev i291 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rdx}),3⟩
abbrev i294 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx}),3⟩
abbrev i297 : Instr := ⟨.bin .sub .q (.reg .rdx) (.reg .rax),3⟩
abbrev i300 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 8}),4⟩
abbrev i304 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r11),3⟩
abbrev i307 : Instr := ⟨.mov .d (.reg .rcx) (.imm 8),5⟩
abbrev i312 : Instr := ⟨.imulr .q .rax (.reg .rcx) none,4⟩
abbrev i316 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .rax),3⟩
abbrev i319 : Instr := ⟨.jcc .b (537),6⟩
abbrev i325 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .r10, disp := 56}),4⟩
abbrev i329 : Instr := ⟨.bin .test .q (.reg .r8) (.reg .r8),3⟩
abbrev i332 : Instr := ⟨.jcc .e (518),6⟩
abbrev i338 : Instr := ⟨.bin .add .q (.reg .r8) (.reg .rsi),3⟩
abbrev i341 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .r8}),3⟩
abbrev i344 : Instr := ⟨.bin .add .q (.reg .r8) (.reg .rsi),3⟩
abbrev i347 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .r8, disp := 16}),4⟩
abbrev i351 : Instr := ⟨.bin .add .q (.reg .r11) (.reg .rcx),3⟩
abbrev i354 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .r8, disp := 48}),4⟩
abbrev i358 : Instr := ⟨.bin .add .q (.reg .r11) (.reg .rcx),3⟩
abbrev i361 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .r10, disp := 64}),4⟩
abbrev i365 : Instr := ⟨.bin .add .q (.reg .rcx) (.reg .rdi),3⟩
abbrev i368 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .r10, disp := 72}),4⟩
abbrev i372 : Instr := ⟨.bin .add .q (.reg .rdx) (.reg .rdi),3⟩
abbrev i375 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rdx}),3⟩
abbrev i378 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx}),3⟩
abbrev i381 : Instr := ⟨.bin .sub .q (.reg .rdx) (.reg .rax),3⟩
abbrev i384 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 8}),4⟩
abbrev i388 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r11),3⟩
abbrev i391 : Instr := ⟨.shift .shr .q (.reg .rdx) (.imm8 3),4⟩
abbrev i395 : Instr := ⟨.mov .d (.reg .rcx) (.imm 24),5⟩
abbrev i400 : Instr := ⟨.imulr .q .rax (.reg .rcx) none,4⟩
abbrev i404 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .rax),3⟩
abbrev i407 : Instr := ⟨.jcc .b (449),6⟩
abbrev i413 : Instr := ⟨.mov .q (.reg .r11) (.mem {base := some .r8, disp := 32}),4⟩
abbrev i417 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .r10, disp := 72}),4⟩
abbrev i421 : Instr := ⟨.bin .add .q (.reg .rcx) (.reg .rdi),3⟩
abbrev i424 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .r10, disp := 80}),4⟩
abbrev i428 : Instr := ⟨.bin .add .q (.reg .rdx) (.reg .rdi),3⟩
abbrev i431 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rdx}),3⟩
abbrev i434 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx}),3⟩
abbrev i437 : Instr := ⟨.bin .sub .q (.reg .rdx) (.reg .rax),3⟩
abbrev i440 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 8}),4⟩
abbrev i444 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r11),3⟩
abbrev i447 : Instr := ⟨.shift .shr .q (.reg .rdx) (.imm8 3),4⟩
abbrev i451 : Instr := ⟨.mov .d (.reg .rcx) (.imm 3),5⟩
abbrev i456 : Instr := ⟨.imulr .q .rax (.reg .rcx) none,4⟩
abbrev i460 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .rax),3⟩
abbrev i463 : Instr := ⟨.jcc .b (393),6⟩
abbrev i469 : Instr := ⟨.mov .q (.reg .r11) (.mem {base := some .r8, disp := 48}),4⟩
abbrev i473 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .r10, disp := 80}),4⟩
abbrev i477 : Instr := ⟨.bin .add .q (.reg .rcx) (.reg .rdi),3⟩
abbrev i480 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .r10, disp := 88}),4⟩
abbrev i484 : Instr := ⟨.bin .add .q (.reg .rdx) (.reg .rdi),3⟩
abbrev i487 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rdx}),3⟩
abbrev i490 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx}),3⟩
abbrev i493 : Instr := ⟨.bin .sub .q (.reg .rdx) (.reg .rax),3⟩
abbrev i496 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 8}),4⟩
abbrev i500 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r11),3⟩
abbrev i503 : Instr := ⟨.shift .shr .q (.reg .rdx) (.imm8 3),4⟩
abbrev i507 : Instr := ⟨.mov .d (.reg .rcx) (.imm 2),5⟩
abbrev i512 : Instr := ⟨.imulr .q .rax (.reg .rcx) none,4⟩
abbrev i516 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .rax),3⟩
abbrev i519 : Instr := ⟨.jcc .b (337),6⟩
abbrev i525 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .r10, disp := 88}),4⟩
abbrev i529 : Instr := ⟨.bin .test .q (.reg .rcx) (.reg .rcx),3⟩
abbrev i532 : Instr := ⟨.jcc .e (318),6⟩
abbrev i538 : Instr := ⟨.mov .q (.reg .r11) (.mem {base := some .r8, disp := 64}),4⟩
abbrev i542 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .r10, disp := 88}),4⟩
abbrev i546 : Instr := ⟨.bin .add .q (.reg .rcx) (.reg .rdi),3⟩
abbrev i549 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .r10, disp := 96}),4⟩
abbrev i553 : Instr := ⟨.bin .add .q (.reg .rdx) (.reg .rdi),3⟩
abbrev i556 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rdx}),3⟩
abbrev i559 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx}),3⟩
abbrev i562 : Instr := ⟨.bin .sub .q (.reg .rdx) (.reg .rax),3⟩
abbrev i565 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 8}),4⟩
abbrev i569 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r11),3⟩
abbrev i572 : Instr := ⟨.shift .shr .q (.reg .rdx) (.imm8 3),4⟩
abbrev i576 : Instr := ⟨.mov .d (.reg .rcx) (.imm 12),5⟩
abbrev i581 : Instr := ⟨.imulr .q .rax (.reg .rcx) none,4⟩
abbrev i585 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .rax),3⟩
abbrev i588 : Instr := ⟨.jcc .b (268),6⟩
abbrev i594 : Instr := ⟨.mov .d (.reg .r11) (.imm 1),6⟩
abbrev i600 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .r10, disp := 96}),4⟩
abbrev i604 : Instr := ⟨.bin .add .q (.reg .rcx) (.reg .rdi),3⟩
abbrev i607 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .r10, disp := 104}),4⟩
abbrev i611 : Instr := ⟨.bin .add .q (.reg .rdx) (.reg .rdi),3⟩
abbrev i614 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rdx}),3⟩
abbrev i617 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx}),3⟩
abbrev i620 : Instr := ⟨.bin .sub .q (.reg .rdx) (.reg .rax),3⟩
abbrev i623 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 8}),4⟩
abbrev i627 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r11),3⟩
abbrev i630 : Instr := ⟨.shift .shr .q (.reg .rdx) (.imm8 3),4⟩
abbrev i634 : Instr := ⟨.mov .d (.reg .rcx) (.imm 5),5⟩
abbrev i639 : Instr := ⟨.imulr .q .rax (.reg .rcx) none,4⟩
abbrev i643 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .rax),3⟩
abbrev i646 : Instr := ⟨.jcc .b (210),6⟩
abbrev i652 : Instr := ⟨.mov .q (.reg .r11) (.mem {base := some .r10, disp := 120}),4⟩
abbrev i656 : Instr := ⟨.bin .add .q (.reg .r11) (.reg .rsi),3⟩
abbrev i659 : Instr := ⟨.mov .q (.reg .r11) (.mem {base := some .r11}),3⟩
abbrev i662 : Instr := ⟨.bin .add .q (.reg .r11) (.reg .rsi),3⟩
abbrev i665 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .r11, disp := 8}),4⟩
abbrev i669 : Instr := ⟨.bin .add .q (.reg .r11) (.reg .rcx),3⟩
abbrev i672 : Instr := ⟨.mov .q (.reg .r11) (.mem {base := some .r11}),3⟩
abbrev i675 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .r10, disp := 104}),4⟩
abbrev i679 : Instr := ⟨.bin .add .q (.reg .rcx) (.reg .rdi),3⟩
abbrev i682 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .r10, disp := 112}),4⟩
abbrev i686 : Instr := ⟨.bin .add .q (.reg .rdx) (.reg .rdi),3⟩
abbrev i689 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rdx}),3⟩
abbrev i692 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx}),3⟩
abbrev i695 : Instr := ⟨.bin .sub .q (.reg .rdx) (.reg .rax),3⟩
abbrev i698 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .r11),3⟩
abbrev i701 : Instr := ⟨.jcc .b (155),6⟩
abbrev i707 : Instr := ⟨.mov .q (.reg .r11) (.mem {base := some .r10, disp := 128}),7⟩
abbrev i714 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .r10, disp := 112}),4⟩
abbrev i718 : Instr := ⟨.bin .add .q (.reg .rcx) (.reg .rdi),3⟩
abbrev i721 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi}),3⟩
abbrev i724 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx}),3⟩
abbrev i727 : Instr := ⟨.bin .sub .q (.reg .rdx) (.reg .rax),3⟩
abbrev i730 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .r11),3⟩
abbrev i733 : Instr := ⟨.jcc .b (127),2⟩
abbrev i735 : Instr := ⟨.jmp (.rel (119)),2⟩
abbrev i737 : Instr := ⟨.mov .q (.reg .r11) (.mem {base := some .rsi, disp := 248}),7⟩
abbrev i744 : Instr := ⟨.mov .d (.reg .rcx) (.imm 424),5⟩
abbrev i749 : Instr := ⟨.imulr .q .r11 (.reg .rcx) none,4⟩
abbrev i753 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .r10, disp := 24}),4⟩
abbrev i757 : Instr := ⟨.bin .add .q (.reg .rcx) (.reg .rdi),3⟩
abbrev i760 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .r10, disp := 32}),4⟩
abbrev i764 : Instr := ⟨.bin .add .q (.reg .rdx) (.reg .rdi),3⟩
abbrev i767 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rdx}),3⟩
abbrev i770 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx}),3⟩
abbrev i773 : Instr := ⟨.bin .sub .q (.reg .rdx) (.reg .rax),3⟩
abbrev i776 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rcx, disp := 8}),4⟩
abbrev i780 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rdi),3⟩
abbrev i783 : Instr := ⟨.bin .test .q (.reg .r9) (.reg .r9),3⟩
abbrev i786 : Instr := ⟨.jcc .e (15),2⟩
abbrev i788 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rax}),3⟩
abbrev i791 : Instr := ⟨.bin .sub .q (.reg .rdx) (.reg .rcx),3⟩
abbrev i794 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rcx),3⟩
abbrev i797 : Instr := ⟨.bin .sub .q (.reg .r9) (.imm 1),4⟩
abbrev i801 : Instr := ⟨.jmp (.rel (-20)),2⟩
abbrev i803 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .r11),3⟩
abbrev i806 : Instr := ⟨.jcc .b (54),2⟩
abbrev i808 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .r10, disp := 32}),4⟩
abbrev i812 : Instr := ⟨.bin .add .q (.reg .rcx) (.reg .rdi),3⟩
abbrev i815 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi}),3⟩
abbrev i818 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx}),3⟩
abbrev i821 : Instr := ⟨.bin .sub .q (.reg .rdx) (.reg .rax),3⟩
abbrev i824 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rcx, disp := 8}),4⟩
abbrev i828 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rdi),3⟩
abbrev i831 : Instr := ⟨.bin .test .q (.reg .r9) (.reg .r9),3⟩
abbrev i834 : Instr := ⟨.jcc .e (15),2⟩
abbrev i836 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rax}),3⟩
abbrev i839 : Instr := ⟨.bin .sub .q (.reg .rdx) (.reg .rcx),3⟩
abbrev i842 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rcx),3⟩
abbrev i845 : Instr := ⟨.bin .sub .q (.reg .r9) (.imm 1),4⟩
abbrev i849 : Instr := ⟨.jmp (.rel (-20)),2⟩
abbrev i851 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .r11),3⟩
abbrev i854 : Instr := ⟨.jcc .b (6),2⟩
abbrev i856 : Instr := ⟨.mov .d (.reg .rax) (.imm 0),5⟩
abbrev i861 : Instr := ⟨.ret,1⟩
abbrev i862 : Instr := ⟨.mov .d (.reg .rax) (.imm 1),5⟩
abbrev i867 : Instr := ⟨.ret,1⟩

def program (d : Val) : List (Nat × Instr × List UInt8) :=
  [(0,i0 d,[0x4c,0x8d,0x15,byte d 0,byte d 1,byte d 2,byte d 3]),
   (7, i7, [0x41,0xbb,0x1,0x0,0x0,0x0]),
   (13, i13, [0x49,0x8b,0xa]),
   (16, i16, [0x48,0x1,0xf9]),
   (19, i19, [0x49,0x8b,0x52,0x8]),
   (23, i23, [0x48,0x1,0xfa]),
   (26, i26, [0x48,0x8b,0x12]),
   (29, i29, [0x48,0x8b,0x1]),
   (32, i32, [0x48,0x29,0xc2]),
   (35, i35, [0x48,0x8b,0x41,0x8]),
   (39, i39, [0x4c,0x1,0xd8]),
   (42, i42, [0x48,0xc1,0xea,0x3]),
   (46, i46, [0xb9,0x9,0x0,0x0,0x0]),
   (51, i51, [0x48,0xf,0xaf,0xc1]),
   (55, i55, [0x48,0x39,0xc2]),
   (58, i58, [0xf,0x82,0x1e,0x3,0x0,0x0]),
   (64, i64, [0x41,0xbb,0x0,0x0,0x0,0x0]),
   (70, i70, [0x49,0x8b,0x4a,0x10]),
   (74, i74, [0x48,0x85,0xc9]),
   (77, i77, [0xf,0x84,0xf2,0x0,0x0,0x0]),
   (83, i83, [0x4c,0x8b,0x9e,0x8,0x1,0x0,0x0]),
   (90, i90, [0x49,0x8b,0x4a,0x8]),
   (94, i94, [0x48,0x1,0xf9]),
   (97, i97, [0x49,0x8b,0x52,0x10]),
   (101, i101, [0x48,0x1,0xfa]),
   (104, i104, [0x48,0x8b,0x12]),
   (107, i107, [0x48,0x8b,0x1]),
   (110, i110, [0x48,0x29,0xc2]),
   (113, i113, [0x48,0x8b,0x41,0x8]),
   (117, i117, [0x4c,0x1,0xd8]),
   (120, i120, [0xb9,0x80,0x0,0x0,0x0]),
   (125, i125, [0x48,0xf,0xaf,0xc1]),
   (129, i129, [0x48,0x39,0xc2]),
   (132, i132, [0xf,0x82,0xd4,0x2,0x0,0x0]),
   (138, i138, [0x49,0x8b,0x4a,0x10]),
   (142, i142, [0x48,0x1,0xf9]),
   (145, i145, [0x49,0x8b,0x52,0x18]),
   (149, i149, [0x48,0x1,0xfa]),
   (152, i152, [0x48,0x8b,0x12]),
   (155, i155, [0x48,0x8b,0x1]),
   (158, i158, [0x48,0x29,0xc2]),
   (161, i161, [0x48,0x8b,0x41,0x8]),
   (165, i165, [0x4c,0x1,0xd8]),
   (168, i168, [0xb9,0x8,0x0,0x0,0x0]),
   (173, i173, [0x48,0xf,0xaf,0xc1]),
   (177, i177, [0x48,0x39,0xc2]),
   (180, i180, [0xf,0x82,0xa4,0x2,0x0,0x0]),
   (186, i186, [0x49,0x8b,0x4a,0x28]),
   (190, i190, [0x48,0x85,0xc9]),
   (193, i193, [0xf,0x84,0x1a,0x2,0x0,0x0]),
   (199, i199, [0x49,0x8b,0x4a,0x18]),
   (203, i203, [0x48,0x1,0xf9]),
   (206, i206, [0x49,0x8b,0x52,0x20]),
   (210, i210, [0x48,0x1,0xfa]),
   (213, i213, [0x48,0x8b,0x12]),
   (216, i216, [0x48,0x8b,0x1]),
   (219, i219, [0x48,0x29,0xc2]),
   (222, i222, [0x48,0x8b,0x41,0x8]),
   (226, i226, [0x4c,0x1,0xd8]),
   (229, i229, [0x48,0x39,0xc2]),
   (232, i232, [0xf,0x82,0x70,0x2,0x0,0x0]),
   (238, i238, [0x49,0x8b,0x4a,0x20]),
   (242, i242, [0x48,0x1,0xf9]),
   (245, i245, [0x49,0x8b,0x52,0x28]),
   (249, i249, [0x48,0x1,0xfa]),
   (252, i252, [0x48,0x8b,0x12]),
   (255, i255, [0x48,0x8b,0x1]),
   (258, i258, [0x48,0x29,0xc2]),
   (261, i261, [0x48,0x8b,0x41,0x8]),
   (265, i265, [0x4c,0x1,0xd8]),
   (268, i268, [0x48,0x39,0xc2]),
   (271, i271, [0xf,0x82,0x49,0x2,0x0,0x0]),
   (277, i277, [0x49,0x8b,0x4a,0x28]),
   (281, i281, [0x48,0x1,0xf9]),
   (284, i284, [0x49,0x8b,0x52,0x30]),
   (288, i288, [0x48,0x1,0xfa]),
   (291, i291, [0x48,0x8b,0x12]),
   (294, i294, [0x48,0x8b,0x1]),
   (297, i297, [0x48,0x29,0xc2]),
   (300, i300, [0x48,0x8b,0x41,0x8]),
   (304, i304, [0x4c,0x1,0xd8]),
   (307, i307, [0xb9,0x8,0x0,0x0,0x0]),
   (312, i312, [0x48,0xf,0xaf,0xc1]),
   (316, i316, [0x48,0x39,0xc2]),
   (319, i319, [0xf,0x82,0x19,0x2,0x0,0x0]),
   (325, i325, [0x4d,0x8b,0x42,0x38]),
   (329, i329, [0x4d,0x85,0xc0]),
   (332, i332, [0xf,0x84,0x6,0x2,0x0,0x0]),
   (338, i338, [0x49,0x1,0xf0]),
   (341, i341, [0x4d,0x8b,0x0]),
   (344, i344, [0x49,0x1,0xf0]),
   (347, i347, [0x49,0x8b,0x48,0x10]),
   (351, i351, [0x49,0x1,0xcb]),
   (354, i354, [0x49,0x8b,0x48,0x30]),
   (358, i358, [0x49,0x1,0xcb]),
   (361, i361, [0x49,0x8b,0x4a,0x40]),
   (365, i365, [0x48,0x1,0xf9]),
   (368, i368, [0x49,0x8b,0x52,0x48]),
   (372, i372, [0x48,0x1,0xfa]),
   (375, i375, [0x48,0x8b,0x12]),
   (378, i378, [0x48,0x8b,0x1]),
   (381, i381, [0x48,0x29,0xc2]),
   (384, i384, [0x48,0x8b,0x41,0x8]),
   (388, i388, [0x4c,0x1,0xd8]),
   (391, i391, [0x48,0xc1,0xea,0x3]),
   (395, i395, [0xb9,0x18,0x0,0x0,0x0]),
   (400, i400, [0x48,0xf,0xaf,0xc1]),
   (404, i404, [0x48,0x39,0xc2]),
   (407, i407, [0xf,0x82,0xc1,0x1,0x0,0x0]),
   (413, i413, [0x4d,0x8b,0x58,0x20]),
   (417, i417, [0x49,0x8b,0x4a,0x48]),
   (421, i421, [0x48,0x1,0xf9]),
   (424, i424, [0x49,0x8b,0x52,0x50]),
   (428, i428, [0x48,0x1,0xfa]),
   (431, i431, [0x48,0x8b,0x12]),
   (434, i434, [0x48,0x8b,0x1]),
   (437, i437, [0x48,0x29,0xc2]),
   (440, i440, [0x48,0x8b,0x41,0x8]),
   (444, i444, [0x4c,0x1,0xd8]),
   (447, i447, [0x48,0xc1,0xea,0x3]),
   (451, i451, [0xb9,0x3,0x0,0x0,0x0]),
   (456, i456, [0x48,0xf,0xaf,0xc1]),
   (460, i460, [0x48,0x39,0xc2]),
   (463, i463, [0xf,0x82,0x89,0x1,0x0,0x0]),
   (469, i469, [0x4d,0x8b,0x58,0x30]),
   (473, i473, [0x49,0x8b,0x4a,0x50]),
   (477, i477, [0x48,0x1,0xf9]),
   (480, i480, [0x49,0x8b,0x52,0x58]),
   (484, i484, [0x48,0x1,0xfa]),
   (487, i487, [0x48,0x8b,0x12]),
   (490, i490, [0x48,0x8b,0x1]),
   (493, i493, [0x48,0x29,0xc2]),
   (496, i496, [0x48,0x8b,0x41,0x8]),
   (500, i500, [0x4c,0x1,0xd8]),
   (503, i503, [0x48,0xc1,0xea,0x3]),
   (507, i507, [0xb9,0x2,0x0,0x0,0x0]),
   (512, i512, [0x48,0xf,0xaf,0xc1]),
   (516, i516, [0x48,0x39,0xc2]),
   (519, i519, [0xf,0x82,0x51,0x1,0x0,0x0]),
   (525, i525, [0x49,0x8b,0x4a,0x58]),
   (529, i529, [0x48,0x85,0xc9]),
   (532, i532, [0xf,0x84,0x3e,0x1,0x0,0x0]),
   (538, i538, [0x4d,0x8b,0x58,0x40]),
   (542, i542, [0x49,0x8b,0x4a,0x58]),
   (546, i546, [0x48,0x1,0xf9]),
   (549, i549, [0x49,0x8b,0x52,0x60]),
   (553, i553, [0x48,0x1,0xfa]),
   (556, i556, [0x48,0x8b,0x12]),
   (559, i559, [0x48,0x8b,0x1]),
   (562, i562, [0x48,0x29,0xc2]),
   (565, i565, [0x48,0x8b,0x41,0x8]),
   (569, i569, [0x4c,0x1,0xd8]),
   (572, i572, [0x48,0xc1,0xea,0x3]),
   (576, i576, [0xb9,0xc,0x0,0x0,0x0]),
   (581, i581, [0x48,0xf,0xaf,0xc1]),
   (585, i585, [0x48,0x39,0xc2]),
   (588, i588, [0xf,0x82,0xc,0x1,0x0,0x0]),
   (594, i594, [0x41,0xbb,0x1,0x0,0x0,0x0]),
   (600, i600, [0x49,0x8b,0x4a,0x60]),
   (604, i604, [0x48,0x1,0xf9]),
   (607, i607, [0x49,0x8b,0x52,0x68]),
   (611, i611, [0x48,0x1,0xfa]),
   (614, i614, [0x48,0x8b,0x12]),
   (617, i617, [0x48,0x8b,0x1]),
   (620, i620, [0x48,0x29,0xc2]),
   (623, i623, [0x48,0x8b,0x41,0x8]),
   (627, i627, [0x4c,0x1,0xd8]),
   (630, i630, [0x48,0xc1,0xea,0x3]),
   (634, i634, [0xb9,0x5,0x0,0x0,0x0]),
   (639, i639, [0x48,0xf,0xaf,0xc1]),
   (643, i643, [0x48,0x39,0xc2]),
   (646, i646, [0xf,0x82,0xd2,0x0,0x0,0x0]),
   (652, i652, [0x4d,0x8b,0x5a,0x78]),
   (656, i656, [0x49,0x1,0xf3]),
   (659, i659, [0x4d,0x8b,0x1b]),
   (662, i662, [0x49,0x1,0xf3]),
   (665, i665, [0x49,0x8b,0x4b,0x8]),
   (669, i669, [0x49,0x1,0xcb]),
   (672, i672, [0x4d,0x8b,0x1b]),
   (675, i675, [0x49,0x8b,0x4a,0x68]),
   (679, i679, [0x48,0x1,0xf9]),
   (682, i682, [0x49,0x8b,0x52,0x70]),
   (686, i686, [0x48,0x1,0xfa]),
   (689, i689, [0x48,0x8b,0x12]),
   (692, i692, [0x48,0x8b,0x1]),
   (695, i695, [0x48,0x29,0xc2]),
   (698, i698, [0x4c,0x39,0xda]),
   (701, i701, [0xf,0x82,0x9b,0x0,0x0,0x0]),
   (707, i707, [0x4d,0x8b,0x9a,0x80,0x0,0x0,0x0]),
   (714, i714, [0x49,0x8b,0x4a,0x70]),
   (718, i718, [0x48,0x1,0xf9]),
   (721, i721, [0x48,0x8b,0x17]),
   (724, i724, [0x48,0x8b,0x1]),
   (727, i727, [0x48,0x29,0xc2]),
   (730, i730, [0x4c,0x39,0xda]),
   (733, i733, [0x72,0x7f]),
   (735, i735, [0xeb,0x77]),
   (737, i737, [0x4c,0x8b,0x9e,0xf8,0x0,0x0,0x0]),
   (744, i744, [0xb9,0xa8,0x1,0x0,0x0]),
   (749, i749, [0x4c,0xf,0xaf,0xd9]),
   (753, i753, [0x49,0x8b,0x4a,0x18]),
   (757, i757, [0x48,0x1,0xf9]),
   (760, i760, [0x49,0x8b,0x52,0x20]),
   (764, i764, [0x48,0x1,0xfa]),
   (767, i767, [0x48,0x8b,0x12]),
   (770, i770, [0x48,0x8b,0x1]),
   (773, i773, [0x48,0x29,0xc2]),
   (776, i776, [0x4c,0x8b,0x49,0x8]),
   (780, i780, [0x48,0x1,0xf8]),
   (783, i783, [0x4d,0x85,0xc9]),
   (786, i786, [0x74,0xf]),
   (788, i788, [0x48,0x8b,0x8]),
   (791, i791, [0x48,0x29,0xca]),
   (794, i794, [0x48,0x1,0xc8]),
   (797, i797, [0x49,0x83,0xe9,0x1]),
   (801, i801, [0xeb,0xec]),
   (803, i803, [0x4c,0x39,0xda]),
   (806, i806, [0x72,0x36]),
   (808, i808, [0x49,0x8b,0x4a,0x20]),
   (812, i812, [0x48,0x1,0xf9]),
   (815, i815, [0x48,0x8b,0x17]),
   (818, i818, [0x48,0x8b,0x1]),
   (821, i821, [0x48,0x29,0xc2]),
   (824, i824, [0x4c,0x8b,0x49,0x8]),
   (828, i828, [0x48,0x1,0xf8]),
   (831, i831, [0x4d,0x85,0xc9]),
   (834, i834, [0x74,0xf]),
   (836, i836, [0x48,0x8b,0x8]),
   (839, i839, [0x48,0x29,0xca]),
   (842, i842, [0x48,0x1,0xc8]),
   (845, i845, [0x49,0x83,0xe9,0x1]),
   (849, i849, [0xeb,0xec]),
   (851, i851, [0x4c,0x39,0xda]),
   (854, i854, [0x72,0x6]),
   (856, i856, [0xb8,0x0,0x0,0x0,0x0]),
   (861, i861, [0xc3]),
   (862, i862, [0xb8,0x1,0x0,0x0,0x0]),
   (867, i867, [0xc3])]

theorem encodingMatches (d : Val) : (program d).flatMap (·.2.2) = (imageBytes d).data.toList := by rfl

def instrAt (d : Val) (offset : Nat) : Option Instr :=
  ((program d).find? (·.1 == offset)).map (·.2.1)

theorem bodySize (d : Val) : (imageBytes d).size = 868 := by rfl

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (e : Env) (a : Args) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = (imageBytes (displacement e a)).size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt (imageBytes (displacement e a)) (instrAt (displacement e a)) e.base
  loaded : e.loaded = bytesLoaded (imageBytes (displacement e a)) e.base
  placed : e.base.toNat + 868 ≤ 2^64
  signed : ((displacement e a).truncate 32).signExtend 64 = displacement e a

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image e a ∧ Admissible (argsList a) (contract.readable m a) (contract.writable m a) e m

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Cpu
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.cpu
  samePublic := SamePublic


end Lantern.X86_64.BlockRoom
