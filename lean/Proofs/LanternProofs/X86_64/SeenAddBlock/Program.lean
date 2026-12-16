import LanternProofs.X86_64.RootLookup
import LanternReference.SeenAddBlock
import LanternModels.X86_64.lantern_seen_add_blockImage
import LanternProofs.X86_64.ValidatorReward.Witness

namespace Lantern.Proofs.X86_64.SeenAddBlock

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.SeenAddBlock
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

abbrev bytes := lantern_seen_add_block.bytes0

def linkedBytes (disp : Val) : ByteArray :=
  bytes.extract 0 105 ++ BaseReward.dispBytes disp ++ bytes.extract 109 245

theorem linkedBytes_size (disp : Val) : (linkedBytes disp).size = 245 := by
  have sz : (BaseReward.dispBytes disp).size = 4 := rfl
  simp only [linkedBytes,ByteArray.size_append,sz]
  decide +kernel

abbrev i0 : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm (104)),4⟩
abbrev i4 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rdx}),3⟩
abbrev i7 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rcx}),3⟩
abbrev i10 : Instr := ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi),4⟩
abbrev i14 : Instr := ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rsi),5⟩
abbrev i19 : Instr := ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdx),5⟩
abbrev i24 : Instr := ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rcx),5⟩
abbrev i29 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 40}),4⟩
abbrev i33 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := 48}),4⟩
abbrev i37 : Instr := ⟨.bin .add .q (.reg .rdi) (.reg .rax),3⟩
abbrev i40 : Instr := ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.reg .rdi),5⟩
abbrev i45 : Instr := ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rcx),5⟩
abbrev i50 : Instr := ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.imm (48)),9⟩
abbrev i59 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}),3⟩
abbrev i62 : Instr := ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax),5⟩
abbrev i67 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 8}),4⟩
abbrev i71 : Instr := ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rax),5⟩
abbrev i76 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 16}),4⟩
abbrev i80 : Instr := ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rax),5⟩
abbrev i85 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 24}),4⟩
abbrev i89 : Instr := ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rax),5⟩
abbrev i94 : Instr := ⟨.lea .q .rsi {base := some .rsp, disp := 32},5⟩
abbrev i99 : Instr := ⟨.lea .q .rdx {base := some .rsp, disp := 80},5⟩
abbrev i104 (disp : Val) : Instr := ⟨.call (.rel disp),5⟩
abbrev i109 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 80}),5⟩
abbrev i114 : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm (-1)),4⟩
abbrev i118 : Instr := ⟨.jcc .e 11,2⟩
abbrev i120 : Instr := ⟨.imulr .q .rax (.reg .rax) (some 48),4⟩
abbrev i124 : Instr := ⟨.bin .add .q (.reg .rax) (.mem {base := some .rsp, disp := 88}),5⟩
abbrev i129 : Instr := ⟨.jmp (.rel 2),2⟩
abbrev i131 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
abbrev i133 : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩
abbrev i136 : Instr := ⟨.jcc .ne 72,2⟩
abbrev i138 : Instr := ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}),4⟩
abbrev i142 : Instr := ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}),5⟩
abbrev i147 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 96}),4⟩
abbrev i151 : Instr := ⟨.bin .sub .q (.reg .rax) (.mem {base := some .rdi, disp := 40}),4⟩
abbrev i155 : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx),2⟩
abbrev i157 : Instr := ⟨.mov .d (.reg .rcx) (.imm (48)),5⟩
abbrev i162 : Instr := ⟨.muldiv .div .q (.reg .rcx),3⟩
abbrev i165 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 48}),4⟩
abbrev i169 : Instr := ⟨.bin .cmp .q (.reg .r8) (.reg .rax),3⟩
abbrev i172 : Instr := ⟨.jcc .ae 61,2⟩
abbrev i174 : Instr := ⟨.imulr .q .rax (.reg .r8) (some 48),4⟩
abbrev i178 : Instr := ⟨.bin .add .q (.reg .rax) (.mem {base := some .rdi, disp := 40}),4⟩
abbrev i182 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rdi),3⟩
abbrev i185 : Instr := ⟨.un .inc .q (.reg .r8),3⟩
abbrev i188 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := 48}) (.reg .r8),4⟩
abbrev i192 : Instr := ⟨.vload .dqu .x0 {base := some .rsi},4⟩
abbrev i196 : Instr := ⟨.vload .dqu .x1 {base := some .rsi, disp := 16},5⟩
abbrev i201 : Instr := ⟨.vstore .dqu {base := some .rax} .x0,4⟩
abbrev i205 : Instr := ⟨.vstore .dqu {base := some .rax, disp := 16} .x1,5⟩
abbrev i210 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 16}),5⟩
abbrev i215 : Instr := ⟨.mov .q (.mem {base := some .rax, disp := 32}) (.reg .rdx),4⟩
abbrev i219 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 24}),5⟩
abbrev i224 : Instr := ⟨.mov .q (.mem {base := some .rax, disp := 40}) (.reg .rdx),4⟩
abbrev i228 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
abbrev i230 : Instr := ⟨.bin .add .q (.reg .rsp) (.imm (104)),4⟩
abbrev i234 : Instr := ⟨.ret,1⟩
abbrev i235 : Instr := ⟨.mov .d (.reg .rax) (.imm (1)),5⟩
abbrev i240 : Instr := ⟨.bin .add .q (.reg .rsp) (.imm (104)),4⟩
abbrev i244 : Instr := ⟨.ret,1⟩

def instrAt (disp : Val) : Nat → Option Instr
  | 0 => some i0
  | 4 => some i4
  | 7 => some i7
  | 10 => some i10
  | 14 => some i14
  | 19 => some i19
  | 24 => some i24
  | 29 => some i29
  | 33 => some i33
  | 37 => some i37
  | 40 => some i40
  | 45 => some i45
  | 50 => some i50
  | 59 => some i59
  | 62 => some i62
  | 67 => some i67
  | 71 => some i71
  | 76 => some i76
  | 80 => some i80
  | 85 => some i85
  | 89 => some i89
  | 94 => some i94
  | 99 => some i99
  | 104 => some (i104 disp)
  | 109 => some i109
  | 114 => some i114
  | 118 => some i118
  | 120 => some i120
  | 124 => some i124
  | 129 => some i129
  | 131 => some i131
  | 133 => some i133
  | 136 => some i136
  | 138 => some i138
  | 142 => some i142
  | 147 => some i147
  | 151 => some i151
  | 155 => some i155
  | 157 => some i157
  | 162 => some i162
  | 165 => some i165
  | 169 => some i169
  | 172 => some i172
  | 174 => some i174
  | 178 => some i178
  | 182 => some i182
  | 185 => some i185
  | 188 => some i188
  | 192 => some i192
  | 196 => some i196
  | 201 => some i201
  | 205 => some i205
  | 210 => some i210
  | 215 => some i215
  | 219 => some i219
  | 224 => some i224
  | 228 => some i228
  | 230 => some i230
  | 234 => some i234
  | 235 => some i235
  | 240 => some i240
  | 244 => some i244
  | _ => none

theorem instrAt_lt {disp n i} (h : instrAt disp n = some i) : n < 245 := by
  unfold instrAt at h
  split at h <;> first | omega | contradiction

end Lantern.Proofs.X86_64.SeenAddBlock
