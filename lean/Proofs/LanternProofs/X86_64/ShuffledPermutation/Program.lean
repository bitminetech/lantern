import LanternProofs.X86_64.lantern_sha256_short.Equal
import LanternProofs.X86_64.lantern_sr_hash.Equal
import LanternProofs.ShuffledPermutation
import LanternModels.X86_64.lantern_compute_shuffled_permutationImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.ShuffledPermutation

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress)
open Lantern.Proofs.X86_64.lantern_sha256_short (linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


abbrev stepBound (m : Memory) (a : Args) :=
  110 + 8*u64At m a.count + (300 + Crypto.X86_64.callSteps 33 +
    (140 + Crypto.X86_64.callSteps 37)*buckets (u64At m a.count) + 40*u64At m a.count)*rounds a.preset
abbrev Log := List (Val × Instr)
abbrev origin (e : Env) := e.base + 384#64

def rawImage : Preset → ByteArray
  | .mainnet => lantern_compute_shuffled_permutation.bytes0
  | .minimal => lantern_compute_shuffled_permutation.bytes1

theorem relocationTargets : lantern_compute_shuffled_permutation.relocations0 =
    [⟨218,"lantern_sha256_short","rel32"⟩,⟨298,"lantern_sha256_short","rel32"⟩] ∧
    lantern_compute_shuffled_permutation.relocations1 = lantern_compute_shuffled_permutation.relocations0 := by decide

/-- Both relative calls enter the short SHA routine 384 bytes before this function. -/
def imageBytes (pr : Preset) : ByteArray :=
  ⟨(((((((((rawImage pr).data.set! 218 0xa2).set! 219 0xfd).set! 220 0xff).set! 221 0xff).set! 298 0x52).set! 299 0xfd).set! 300 0xff).set! 301 0xff)⟩

abbrev i0 : Instr := ⟨.push .q (.reg .rbx),1⟩
abbrev i1 : Instr := ⟨.push .q (.reg .rbp),1⟩
abbrev i2 : Instr := ⟨.push .q (.reg .r12),2⟩
abbrev i4 : Instr := ⟨.push .q (.reg .r13),2⟩
abbrev i6 : Instr := ⟨.push .q (.reg .r14),2⟩
abbrev i8 : Instr := ⟨.push .q (.reg .r15),2⟩
abbrev i10 : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 120),4⟩
abbrev i14 : Instr := ⟨.mov .q (.reg .rbx) (.mem {base := some .rdi}),3⟩
abbrev i17 : Instr := ⟨.mov .q (.reg .rbp) (.reg .rsi),3⟩
abbrev i20 : Instr := ⟨.mov .q (.reg .r12) (.reg .rdx),3⟩
abbrev i23 : Instr := ⟨.mov .q (.reg .r13) (.reg .rcx),3⟩
abbrev i26 : Instr := ⟨.mov .d (.reg .rax) (.imm 1),5⟩
abbrev i31 : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 40),4⟩
abbrev i35 : Instr := ⟨.bin .cmp .q (.reg .rbx) (.reg .rax),3⟩
abbrev i38 : Instr := ⟨.jcc .a (364),6⟩
abbrev i44 : Instr := ⟨.lea .q .rax {base := some .rbx, disp := 255},7⟩
abbrev i51 : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 8),4⟩
abbrev i55 : Instr := ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax),4⟩
abbrev i59 : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 5),4⟩
abbrev i63 : Instr := ⟨.bin .add .q (.reg .rax) (.imm 8),4⟩
abbrev i67 : Instr := ⟨.bin .cmp .q (.mem {base := some .r12}) (.reg .rax),4⟩
abbrev i71 : Instr := ⟨.jcc .b (351),6⟩
abbrev i77 : Instr := ⟨.lea .q .rax {index := some .rbx, scale := .s8, disp := 24},8⟩
abbrev i85 : Instr := ⟨.bin .cmp .q (.mem {base := some .r13}) (.reg .rax),4⟩
abbrev i89 : Instr := ⟨.jcc .b (333),6⟩
abbrev i95 : Instr := ⟨.mov .q (.mem {base := some .r13, disp := 8}) (.imm 24),8⟩
abbrev i103 : Instr := ⟨.mov .q (.mem {base := some .r13, disp := 16}) (.reg .rbx),4⟩
abbrev i107 : Instr := ⟨.bin .test .q (.reg .rbx) (.reg .rbx),3⟩
abbrev i110 : Instr := ⟨.jcc .e (275),6⟩
abbrev i116 : Instr := ⟨.bin .add .q (.reg .r13) (.imm 24),4⟩
abbrev i120 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
abbrev i122 : Instr := ⟨.mov .q (.mem {base := some .r13, index := some .rax, scale := .s8}) (.reg .rax),5⟩
abbrev i127 : Instr := ⟨.un .inc .q (.reg .rax),3⟩
abbrev i130 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .rbx),3⟩
abbrev i133 : Instr := ⟨.jcc .b (-13),2⟩
abbrev i135 : Instr := ⟨.bin .add .q (.reg .r12) (.imm 8),4⟩
abbrev i139 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rbp}),4⟩
abbrev i143 : Instr := ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax),5⟩
abbrev i148 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 8}),4⟩
abbrev i152 : Instr := ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rax),5⟩
abbrev i157 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 16}),4⟩
abbrev i161 : Instr := ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rax),5⟩
abbrev i166 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 24}),4⟩
abbrev i170 : Instr := ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rax),5⟩
abbrev i175 : Instr := ⟨.bin .xor .d (.reg .r14) (.reg .r14),3⟩
abbrev i178 (pr : Preset) : Instr := ⟨.bin .cmp .q (.reg .r14) (.imm (addr (rounds pr))),4⟩
abbrev i182 : Instr := ⟨.jcc .ae (203),6⟩
abbrev i188 : Instr := ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .r14),5⟩
abbrev i193 : Instr := ⟨.lea .q .rdi {base := some .rsp, disp := 32},5⟩
abbrev i198 : Instr := ⟨.mov .q (.mem {base := some .rsp, disp := 104}) (.imm 33),9⟩
abbrev i207 : Instr := ⟨.lea .q .rsi {base := some .rsp, disp := 104},5⟩
abbrev i212 : Instr := ⟨.lea .q .rdx {base := some .rsp, disp := 72},5⟩
abbrev i217 : Instr := ⟨.call (.rel (-606)),5⟩
abbrev i222 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 72}),5⟩
abbrev i227 : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx),2⟩
abbrev i229 : Instr := ⟨.muldiv .div .q (.reg .rbx),3⟩
abbrev i232 : Instr := ⟨.mov .q (.reg .r15) (.reg .rdx),3⟩
abbrev i235 : Instr := ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.imm 0),9⟩
abbrev i244 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}),5⟩
abbrev i249 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsp}),4⟩
abbrev i253 : Instr := ⟨.jcc .ae (54),2⟩
abbrev i255 : Instr := ⟨.mov .q (.reg .rcx) (.reg .rax),3⟩
abbrev i258 : Instr := ⟨.shift .shl .q (.reg .rcx) (.imm8 8),4⟩
abbrev i262 : Instr := ⟨.bin .or .q (.reg .rcx) (.reg .r14),3⟩
abbrev i265 : Instr := ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rcx),5⟩
abbrev i270 : Instr := ⟨.lea .q .rdi {base := some .rsp, disp := 32},5⟩
abbrev i275 : Instr := ⟨.mov .q (.mem {base := some .rsp, disp := 104}) (.imm 37),9⟩
abbrev i284 : Instr := ⟨.lea .q .rsi {base := some .rsp, disp := 104},5⟩
abbrev i289 : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 5),4⟩
abbrev i293 : Instr := ⟨.lea .q .rdx {base := some .r12, index := some .rax},4⟩
abbrev i297 : Instr := ⟨.call (.rel (-686)),5⟩
abbrev i302 : Instr := ⟨.un .inc .q (.mem {base := some .rsp, disp := 8}),5⟩
abbrev i307 : Instr := ⟨.jmp (.rel (-65)),2⟩
abbrev i309 : Instr := ⟨.bin .xor .d (.reg .r8) (.reg .r8),3⟩
abbrev i312 : Instr := ⟨.mov .q (.reg .rsi) (.mem {base := some .r13, index := some .r8, scale := .s8}),5⟩
abbrev i317 : Instr := ⟨.lea .q .rdi {base := some .r15, index := some .rbx},4⟩
abbrev i321 : Instr := ⟨.bin .sub .q (.reg .rdi) (.reg .rsi),3⟩
abbrev i324 : Instr := ⟨.mov .q (.reg .rax) (.reg .rdi),3⟩
abbrev i327 : Instr := ⟨.bin .sub .q (.reg .rax) (.reg .rbx),3⟩
abbrev i330 : Instr := ⟨.bin .cmp .q (.reg .rdi) (.reg .rbx),3⟩
abbrev i333 : Instr := ⟨.cmov .ae .q .rdi (.reg .rax),4⟩
abbrev i337 : Instr := ⟨.mov .q (.reg .rax) (.reg .rdi),3⟩
abbrev i340 : Instr := ⟨.bin .cmp .q (.reg .rsi) (.reg .rdi),3⟩
abbrev i343 : Instr := ⟨.cmov .a .q .rax (.reg .rsi),4⟩
abbrev i347 : Instr := ⟨.mov .q (.reg .rcx) (.reg .rax),3⟩
abbrev i350 : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 3),4⟩
abbrev i354 : Instr := ⟨.movx .zero .d .b .rax (.mem {base := some .r12, index := some .rax}),5⟩
abbrev i359 : Instr := ⟨.bin .and .d (.reg .rcx) (.imm 7),3⟩
abbrev i362 : Instr := ⟨.shift .shr .d (.reg .rax) .cl,2⟩
abbrev i364 : Instr := ⟨.bin .test .b (.reg .rax) (.imm 1),2⟩
abbrev i366 : Instr := ⟨.cmov .ne .q .rsi (.reg .rdi),4⟩
abbrev i370 : Instr := ⟨.mov .q (.mem {base := some .r13, index := some .r8, scale := .s8}) (.reg .rsi),5⟩
abbrev i375 : Instr := ⟨.un .inc .q (.reg .r8),3⟩
abbrev i378 : Instr := ⟨.bin .cmp .q (.reg .r8) (.reg .rbx),3⟩
abbrev i381 : Instr := ⟨.jcc .b (-71),2⟩
abbrev i383 : Instr := ⟨.un .inc .q (.reg .r14),3⟩
abbrev i386 : Instr := ⟨.jmp (.rel (-213)),5⟩
abbrev i391 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
abbrev i393 : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 120),4⟩
abbrev i397 : Instr := ⟨.pop .q (.reg .r15),2⟩
abbrev i399 : Instr := ⟨.pop .q (.reg .r14),2⟩
abbrev i401 : Instr := ⟨.pop .q (.reg .r13),2⟩
abbrev i403 : Instr := ⟨.pop .q (.reg .r12),2⟩
abbrev i405 : Instr := ⟨.pop .q (.reg .rbp),1⟩
abbrev i406 : Instr := ⟨.pop .q (.reg .rbx),1⟩
abbrev i407 : Instr := ⟨.ret,1⟩
abbrev i408 : Instr := ⟨.mov .d (.reg .rax) (.imm 5),5⟩
abbrev i413 : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 120),4⟩
abbrev i417 : Instr := ⟨.pop .q (.reg .r15),2⟩
abbrev i419 : Instr := ⟨.pop .q (.reg .r14),2⟩
abbrev i421 : Instr := ⟨.pop .q (.reg .r13),2⟩
abbrev i423 : Instr := ⟨.pop .q (.reg .r12),2⟩
abbrev i425 : Instr := ⟨.pop .q (.reg .rbp),1⟩
abbrev i426 : Instr := ⟨.pop .q (.reg .rbx),1⟩
abbrev i427 : Instr := ⟨.ret,1⟩
abbrev i428 : Instr := ⟨.mov .d (.reg .rax) (.imm 1),5⟩
abbrev i433 : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 120),4⟩
abbrev i437 : Instr := ⟨.pop .q (.reg .r15),2⟩
abbrev i439 : Instr := ⟨.pop .q (.reg .r14),2⟩
abbrev i441 : Instr := ⟨.pop .q (.reg .r13),2⟩
abbrev i443 : Instr := ⟨.pop .q (.reg .r12),2⟩
abbrev i445 : Instr := ⟨.pop .q (.reg .rbp),1⟩
abbrev i446 : Instr := ⟨.pop .q (.reg .rbx),1⟩
abbrev i447 : Instr := ⟨.ret,1⟩

def program (pr : Preset) : List (Nat × Instr × List UInt8) :=
  [(0,i0,[0x53]),
   (1,i1,[0x55]),
   (2,i2,[0x41, 0x54]),
   (4,i4,[0x41, 0x55]),
   (6,i6,[0x41, 0x56]),
   (8,i8,[0x41, 0x57]),
   (10,i10,[0x48, 0x83, 0xec, 0x78]),
   (14,i14,[0x48, 0x8b, 0x1f]),
   (17,i17,[0x48, 0x89, 0xf5]),
   (20,i20,[0x49, 0x89, 0xd4]),
   (23,i23,[0x49, 0x89, 0xcd]),
   (26,i26,[0xb8, 0x01, 0x00, 0x00, 0x00]),
   (31,i31,[0x48, 0xc1, 0xe0, 0x28]),
   (35,i35,[0x48, 0x39, 0xc3]),
   (38,i38,[0x0f, 0x87, 0x6c, 0x01, 0x00, 0x00]),
   (44,i44,[0x48, 0x8d, 0x83, 0xff, 0x00, 0x00, 0x00]),
   (51,i51,[0x48, 0xc1, 0xe8, 0x08]),
   (55,i55,[0x48, 0x89, 0x04, 0x24]),
   (59,i59,[0x48, 0xc1, 0xe0, 0x05]),
   (63,i63,[0x48, 0x83, 0xc0, 0x08]),
   (67,i67,[0x49, 0x39, 0x04, 0x24]),
   (71,i71,[0x0f, 0x82, 0x5f, 0x01, 0x00, 0x00]),
   (77,i77,[0x48, 0x8d, 0x04, 0xdd, 0x18, 0x00, 0x00, 0x00]),
   (85,i85,[0x49, 0x39, 0x45, 0x00]),
   (89,i89,[0x0f, 0x82, 0x4d, 0x01, 0x00, 0x00]),
   (95,i95,[0x49, 0xc7, 0x45, 0x08, 0x18, 0x00, 0x00, 0x00]),
   (103,i103,[0x49, 0x89, 0x5d, 0x10]),
   (107,i107,[0x48, 0x85, 0xdb]),
   (110,i110,[0x0f, 0x84, 0x13, 0x01, 0x00, 0x00]),
   (116,i116,[0x49, 0x83, 0xc5, 0x18]),
   (120,i120,[0x31, 0xc0]),
   (122,i122,[0x49, 0x89, 0x44, 0xc5, 0x00]),
   (127,i127,[0x48, 0xff, 0xc0]),
   (130,i130,[0x48, 0x39, 0xd8]),
   (133,i133,[0x72, 0xf3]),
   (135,i135,[0x49, 0x83, 0xc4, 0x08]),
   (139,i139,[0x48, 0x8b, 0x45, 0x00]),
   (143,i143,[0x48, 0x89, 0x44, 0x24, 0x20]),
   (148,i148,[0x48, 0x8b, 0x45, 0x08]),
   (152,i152,[0x48, 0x89, 0x44, 0x24, 0x28]),
   (157,i157,[0x48, 0x8b, 0x45, 0x10]),
   (161,i161,[0x48, 0x89, 0x44, 0x24, 0x30]),
   (166,i166,[0x48, 0x8b, 0x45, 0x18]),
   (170,i170,[0x48, 0x89, 0x44, 0x24, 0x38]),
   (175,i175,[0x45, 0x31, 0xf6]),
   (178,i178 pr,[0x49, 0x83, 0xfe, UInt8.ofNat (rounds pr)]),
   (182,i182,[0x0f, 0x83, 0xcb, 0x00, 0x00, 0x00]),
   (188,i188,[0x4c, 0x89, 0x74, 0x24, 0x40]),
   (193,i193,[0x48, 0x8d, 0x7c, 0x24, 0x20]),
   (198,i198,[0x48, 0xc7, 0x44, 0x24, 0x68, 0x21, 0x00, 0x00, 0x00]),
   (207,i207,[0x48, 0x8d, 0x74, 0x24, 0x68]),
   (212,i212,[0x48, 0x8d, 0x54, 0x24, 0x48]),
   (217,i217,[0xe8, 0xa2, 0xfd, 0xff, 0xff]),
   (222,i222,[0x48, 0x8b, 0x44, 0x24, 0x48]),
   (227,i227,[0x31, 0xd2]),
   (229,i229,[0x48, 0xf7, 0xf3]),
   (232,i232,[0x49, 0x89, 0xd7]),
   (235,i235,[0x48, 0xc7, 0x44, 0x24, 0x08, 0x00, 0x00, 0x00, 0x00]),
   (244,i244,[0x48, 0x8b, 0x44, 0x24, 0x08]),
   (249,i249,[0x48, 0x3b, 0x04, 0x24]),
   (253,i253,[0x73, 0x36]),
   (255,i255,[0x48, 0x89, 0xc1]),
   (258,i258,[0x48, 0xc1, 0xe1, 0x08]),
   (262,i262,[0x4c, 0x09, 0xf1]),
   (265,i265,[0x48, 0x89, 0x4c, 0x24, 0x40]),
   (270,i270,[0x48, 0x8d, 0x7c, 0x24, 0x20]),
   (275,i275,[0x48, 0xc7, 0x44, 0x24, 0x68, 0x25, 0x00, 0x00, 0x00]),
   (284,i284,[0x48, 0x8d, 0x74, 0x24, 0x68]),
   (289,i289,[0x48, 0xc1, 0xe0, 0x05]),
   (293,i293,[0x49, 0x8d, 0x14, 0x04]),
   (297,i297,[0xe8, 0x52, 0xfd, 0xff, 0xff]),
   (302,i302,[0x48, 0xff, 0x44, 0x24, 0x08]),
   (307,i307,[0xeb, 0xbf]),
   (309,i309,[0x45, 0x31, 0xc0]),
   (312,i312,[0x4b, 0x8b, 0x74, 0xc5, 0x00]),
   (317,i317,[0x49, 0x8d, 0x3c, 0x1f]),
   (321,i321,[0x48, 0x29, 0xf7]),
   (324,i324,[0x48, 0x89, 0xf8]),
   (327,i327,[0x48, 0x29, 0xd8]),
   (330,i330,[0x48, 0x39, 0xdf]),
   (333,i333,[0x48, 0x0f, 0x43, 0xf8]),
   (337,i337,[0x48, 0x89, 0xf8]),
   (340,i340,[0x48, 0x39, 0xfe]),
   (343,i343,[0x48, 0x0f, 0x47, 0xc6]),
   (347,i347,[0x48, 0x89, 0xc1]),
   (350,i350,[0x48, 0xc1, 0xe8, 0x03]),
   (354,i354,[0x41, 0x0f, 0xb6, 0x04, 0x04]),
   (359,i359,[0x83, 0xe1, 0x07]),
   (362,i362,[0xd3, 0xe8]),
   (364,i364,[0xa8, 0x01]),
   (366,i366,[0x48, 0x0f, 0x45, 0xf7]),
   (370,i370,[0x4b, 0x89, 0x74, 0xc5, 0x00]),
   (375,i375,[0x49, 0xff, 0xc0]),
   (378,i378,[0x49, 0x39, 0xd8]),
   (381,i381,[0x72, 0xb9]),
   (383,i383,[0x49, 0xff, 0xc6]),
   (386,i386,[0xe9, 0x2b, 0xff, 0xff, 0xff]),
   (391,i391,[0x31, 0xc0]),
   (393,i393,[0x48, 0x83, 0xc4, 0x78]),
   (397,i397,[0x41, 0x5f]),
   (399,i399,[0x41, 0x5e]),
   (401,i401,[0x41, 0x5d]),
   (403,i403,[0x41, 0x5c]),
   (405,i405,[0x5d]),
   (406,i406,[0x5b]),
   (407,i407,[0xc3]),
   (408,i408,[0xb8, 0x05, 0x00, 0x00, 0x00]),
   (413,i413,[0x48, 0x83, 0xc4, 0x78]),
   (417,i417,[0x41, 0x5f]),
   (419,i419,[0x41, 0x5e]),
   (421,i421,[0x41, 0x5d]),
   (423,i423,[0x41, 0x5c]),
   (425,i425,[0x5d]),
   (426,i426,[0x5b]),
   (427,i427,[0xc3]),
   (428,i428,[0xb8, 0x01, 0x00, 0x00, 0x00]),
   (433,i433,[0x48, 0x83, 0xc4, 0x78]),
   (437,i437,[0x41, 0x5f]),
   (439,i439,[0x41, 0x5e]),
   (441,i441,[0x41, 0x5d]),
   (443,i443,[0x41, 0x5c]),
   (445,i445,[0x5d]),
   (446,i446,[0x5b]),
   (447,i447,[0xc3])]

theorem encodingMatches (pr : Preset) : (program pr).flatMap (·.2.2) = (imageBytes pr).data.toList := by
  cases pr <;> decide
def instrAt (pr : Preset) (offset : Nat) : Option Instr :=
  ((program pr).find? (·.1 == offset)).map (·.2.1)
theorem bodySize (pr : Preset) : (imageBytes pr).size = 448 := by cases pr <;> decide

def callDisp (e : Env) := shaAddress e - (e.base + 59#64)
abbrev shaOps := Lantern.Proofs.X86_64.lantern_sha256_short.instrAt
def tailFetch (e : Env) := fetchWithSha
  (fetchAt (linkedBytes (callDisp e)) (shaOps (callDisp e)) e.base) (shaAddress e)
def tailLoaded (e : Env) (mem : Mem) :=
  bytesLoaded (linkedBytes (callDisp e)) e.base mem ∧ Crypto.X86_64.ImageLoaded (shaAddress e) mem
def tailEnv (e : Env) (s : Cpu) : Env :=
  { e with cpu := s, entryOffset := 0, bound := 656, fetch := tailFetch e, loaded := tailLoaded e }
def fetch (pr : Preset) (e : Env) (s : Cpu) :=
  (tailFetch e s).or (fetchAt (imageBytes pr) (instrAt pr) (origin e) s)
structure Image (e : Env) (pr : Preset) : Prop where
  offset : e.entryOffset = 384
  space : 832 ≤ shaOffset e
  tail : Lantern.Proofs.X86_64.lantern_sha256_short.ImageAt (tailEnv e e.cpu) (shaAddress e)
  name : e.calleeName e.base = "lantern_sha256_short"
  fetchEq : e.fetch = fetch pr e
  loaded : e.loaded = fun mem => bytesLoaded (imageBytes pr) (origin e) mem ∧ tailLoaded e mem

def machine : Lantern.Contract.Machine Args :=
  { Lantern.Proofs.X86_64.Contract.machine spec argsList (fun _ => True) with
    admissible := fun e m a => Image e a.preset ∧ Admissible (argsList a) (Readable a) (Writable a) e m ∧ e.bound = 832
    returned := fun e f => Returned e f ∧ Crypto.X86_64.platformState f = Crypto.X86_64.platformState e.cpu }
abbrev admitted (e : Env) (m : Memory) (a : Args) :=
  Image e a.preset ∧ Admissible (argsList a) (Readable a) (Writable a) e m ∧ e.bound = 832

variable {pr : Preset}

theorem Image.placed (h : Image e pr) : e.base.toNat + e.textSize ≤ 2^64 := h.tail.2.2.1
theorem initial (ha : admitted e m a) : bytesLoaded (imageBytes a.preset) (origin e) e.cpu.mem ∧ tailLoaded e e.cpu.mem :=
  by have h := ha.2.1.loaded;rw [ha.1.loaded] at h;exact h

theorem liftRun {l : Log} (h : Image e pr) (r : Run (tailFetch e) s l t) : Run e.fetch s l t := by
  induction r with
  | nil => exact .nil _
  | step live ok _ ih =>
    exact .step live (by rw [h.fetchEq,fetch,ok];rfl) ih

private theorem shaOps_lt {disp : Val} {n : Nat} {i : Instr} (h : shaOps disp n = some i) :
    69 ≤ n → False := by
  intro hge
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hge
  simp [shaOps,Lantern.Proofs.X86_64.lantern_sha256_short.instrAt] at h

private theorem fetchAt_localOnly (disp : Val) (base : Val) (s : Cpu)
    (h : 69 ≤ (s.rip - base).toNat) :
    fetchAt (linkedBytes disp) (shaOps disp) base s = none := by
  unfold fetchAt
  dsimp only
  cases hi : shaOps disp (s.rip - base).toNat with
  | none => rfl
  | some ins => exact absurd hi (fun h' => shaOps_lt h' h)


theorem absent (h : Image e pr) (pc : s.rip = origin e + addr i) (bound : i < 448) :
    tailFetch e s = none := by
  have x := h.space
  have y := h.placed
  have z : shaOffset e + 1200 = e.textSize := by unfold shaOffset at *;omega
  have gap : (s.rip - e.base).toNat = 384+i := by
    rw [pc,origin,BitVec.add_assoc,BitVec.add_comm e.base,BitVec.add_sub_cancel,
      show (384#64 : Val) = addr 384 from rfl,← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have far : ¬(s.rip - shaAddress e).toNat < Crypto.X86_64.codeEnd := by
    have cancel (x y z : Val) : x + y - (x+z) = y-z := by bv_omega
    rw [pc,origin,BitVec.add_assoc,shaAddress,cancel,
      show (384#64 : Val) = addr 384 from rfl,← BitVec.ofNat_add,BitVec.toNat_sub,
      BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 384+i < 2^64),
      Nat.mod_eq_of_lt (by omega : shaOffset e < 2^64),Nat.mod_eq_of_lt (by omega)]
    unfold Crypto.X86_64.codeEnd
    omega
  have away : Crypto.X86_64.fetch (shaAddress e) s = none := by
    simp only [Crypto.X86_64.fetch,guard,far,ite_false]
    rfl
  rw [tailFetch,fetchWithSha,fetchAt_localOnly _ _ _ (by omega),away];rfl

theorem getOp (h : Image e pr) (load : bytesLoaded (imageBytes pr) (origin e) s.mem)
    {op : Instr} (pc : s.rip = origin e + addr i) (code : instrAt pr i = some op)
    (bound : i < 448 ∧ i + op.len ≤ 448) : e.fetch s = some op := by
  rw [h.fetchEq,fetch,absent h pc bound.1]
  exact fetchAt_of_loaded _ _ _ _ i op load pc code (by rw [bodySize];exact bound.2) (by omega)

end Lantern.X86_64.ShuffledPermutation
