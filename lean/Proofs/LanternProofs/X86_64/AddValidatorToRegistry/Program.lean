import LanternProofs.X86_64.lantern_get_validator_from_deposit.Equal
import LanternProofs.AddValidatorToRegistry.Profile
import LanternModels.X86_64.lantern_add_validator_to_registryImage
import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.AddValidatorToRegistry

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.AddValidatorToRegistry
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000


def imageBytes : Profile → ByteArray
  | .mainPhase => lantern_add_validator_to_registry.bytes0
  | .mainAltair => lantern_add_validator_to_registry.bytes1
  | .mainBellatrix => lantern_add_validator_to_registry.bytes2
  | .mainElectra => lantern_add_validator_to_registry.bytes3
  | .mainGloas => lantern_add_validator_to_registry.bytes4
  | .miniPhase => lantern_add_validator_to_registry.bytes5
  | .miniAltair => lantern_add_validator_to_registry.bytes6
  | .miniBellatrix => lantern_add_validator_to_registry.bytes7
  | .miniElectra => lantern_add_validator_to_registry.bytes8
  | .miniGloas => lantern_add_validator_to_registry.bytes9

abbrev i0 (pr : Profile) : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := (match pr with | .mainPhase => 524592 | .mainAltair => 524592 | .mainBellatrix => 524592 | .mainElectra => 524592 | .mainGloas => 524592 | .miniPhase => 4400 | .miniAltair => 4400 | .miniBellatrix => 4400 | .miniElectra => 4400 | .miniGloas => 4400)}),7⟩
abbrev i7 : Instr := ⟨.mov .q (.reg .rax) (.reg .r8),3⟩
abbrev i10 (pr : Profile) : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 (match pr with | .mainPhase => 40 | .mainAltair => 40 | .mainBellatrix => 40 | .mainElectra => 40 | .mainGloas => 63 | .miniPhase => 40 | .miniAltair => 40 | .miniBellatrix => 40 | .miniElectra => 40 | .miniGloas => 63)),4⟩
abbrev i14 : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩
abbrev i17 : Instr := ⟨.jcc .ne (448),6⟩
abbrev i23 (pr : Profile) : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := (match pr with | .mainPhase => 524600 | .mainAltair => 524600 | .mainBellatrix => 524600 | .mainElectra => 524600 | .mainGloas => 524600 | .miniPhase => 4408 | .miniAltair => 4408 | .miniBellatrix => 4408 | .miniElectra => 4408 | .miniGloas => 4408)}),7⟩
abbrev i30 (pr : Profile) : Instr := ⟨.bin .sub .q (.reg .rax) (.mem {base := some .rdi, disp := (match pr with | .mainPhase => 524584 | .mainAltair => 524584 | .mainBellatrix => 524584 | .mainElectra => 524584 | .mainGloas => 524584 | .miniPhase => 4392 | .miniAltair => 4392 | .miniBellatrix => 4392 | .miniElectra => 4392 | .miniGloas => 4392)}),7⟩
abbrev i37 : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 7),4⟩
abbrev i41 : Instr := ⟨.bin .cmp .q (.reg .r8) (.reg .rax),3⟩
abbrev i44 : Instr := ⟨.jcc .ae (421),6⟩
abbrev i50 (pr : Profile) : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := (match pr with | .mainPhase => 2687304 | .mainAltair => 2687304 | .mainBellatrix => 2687304 | .mainElectra => 2687304 | .mainGloas => 2687304 | .miniPhase => 6984 | .miniAltair => 6984 | .miniBellatrix => 6984 | .miniElectra => 6984 | .miniGloas => 6984)}),7⟩
abbrev i57 (pr : Profile) : Instr := ⟨.bin .sub .q (.reg .rax) (.mem {base := some .rdi, disp := (match pr with | .mainPhase => 524600 | .mainAltair => 524600 | .mainBellatrix => 524600 | .mainElectra => 524600 | .mainGloas => 524600 | .miniPhase => 4408 | .miniAltair => 4408 | .miniBellatrix => 4408 | .miniElectra => 4408 | .miniGloas => 4408)}),7⟩
abbrev i64 : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 3),4⟩
abbrev i68 : Instr := ⟨.bin .cmp .q (.reg .r8) (.reg .rax),3⟩
abbrev i71 : Instr := ⟨.jcc .ae (394),6⟩
abbrev i77 : Instr := ⟨.mov .q (.reg .r9) (.reg .r8),3⟩
abbrev i80 : Instr := ⟨.bin .add .q (.reg .r9) (.imm 1),4⟩
abbrev i84 (pr : Profile) : Instr := ⟨.mov .d (.reg .rax) (.imm (match pr with | .mainPhase => 0 | .mainAltair => 1 | .mainBellatrix => 1 | .mainElectra => 1 | .mainGloas => 1 | .miniPhase => 0 | .miniAltair => 1 | .miniBellatrix => 1 | .miniElectra => 1 | .miniGloas => 1)),5⟩
abbrev i89 : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩
abbrev i92 : Instr := ⟨.jcc .e (152),6⟩
abbrev i98 (pr : Profile) : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := (match pr with | .mainPhase => 2687320 | .mainAltair => 2687320 | .mainBellatrix => 2687320 | .mainElectra => 2687320 | .mainGloas => 2687320 | .miniPhase => 7000 | .miniAltair => 7000 | .miniBellatrix => 7000 | .miniElectra => 7000 | .miniGloas => 7000)}),7⟩
abbrev i105 (pr : Profile) : Instr := ⟨.bin .sub .q (.reg .rax) (.mem {base := some .rdi, disp := (match pr with | .mainPhase => 2687304 | .mainAltair => 2687304 | .mainBellatrix => 2687304 | .mainElectra => 2687304 | .mainGloas => 2687304 | .miniPhase => 6984 | .miniAltair => 6984 | .miniBellatrix => 6984 | .miniElectra => 6984 | .miniGloas => 6984)}),7⟩
abbrev i112 : Instr := ⟨.bin .cmp .q (.reg .r8) (.reg .rax),3⟩
abbrev i115 : Instr := ⟨.jcc .ae (350),6⟩
abbrev i121 (pr : Profile) : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := (match pr with | .mainPhase => 2687464 | .mainAltair => 2687464 | .mainBellatrix => 2687464 | .mainElectra => 2687464 | .mainGloas => 2687464 | .miniPhase => 7144 | .miniAltair => 7144 | .miniBellatrix => 7144 | .miniElectra => 7144 | .miniGloas => 7144)}),7⟩
abbrev i128 (pr : Profile) : Instr := ⟨.bin .sub .q (.reg .rax) (.mem {base := some .rdi, disp := (match pr with | .mainPhase => 2687320 | .mainAltair => 2687320 | .mainBellatrix => 2687320 | .mainElectra => 2687320 | .mainGloas => 2687320 | .miniPhase => 7000 | .miniAltair => 7000 | .miniBellatrix => 7000 | .miniElectra => 7000 | .miniGloas => 7000)}),7⟩
abbrev i135 : Instr := ⟨.bin .cmp .q (.reg .r8) (.reg .rax),3⟩
abbrev i138 : Instr := ⟨.jcc .ae (327),6⟩
abbrev i144 (pr : Profile) : Instr := ⟨.mov .d (.reg .rax) (.imm (match pr with | .mainPhase => 0 | .mainAltair => 0 | .mainBellatrix => 2736728 | .mainElectra => 2736728 | .mainGloas => 2736776 | .miniPhase => 0 | .miniAltair => 0 | .miniBellatrix => 10328 | .miniElectra => 10328 | .miniGloas => 10376)),5⟩
abbrev i149 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rdi),3⟩
abbrev i152 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rax}),3⟩
abbrev i155 (pr : Profile) : Instr := ⟨.bin .sub .q (.reg .rax) (.mem {base := some .rdi, disp := (match pr with | .mainPhase => 2687464 | .mainAltair => 2687464 | .mainBellatrix => 2687464 | .mainElectra => 2687464 | .mainGloas => 2687464 | .miniPhase => 7144 | .miniAltair => 7144 | .miniBellatrix => 7144 | .miniElectra => 7144 | .miniGloas => 7144)}),7⟩
abbrev i162 : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 3),4⟩
abbrev i166 : Instr := ⟨.bin .cmp .q (.reg .r8) (.reg .rax),3⟩
abbrev i169 : Instr := ⟨.jcc .ae (296),6⟩
abbrev i175 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
abbrev i177 (pr : Profile) : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rdi, disp := (match pr with | .mainPhase => 2687304 | .mainAltair => 2687304 | .mainBellatrix => 2687304 | .mainElectra => 2687304 | .mainGloas => 2687304 | .miniPhase => 6984 | .miniAltair => 6984 | .miniBellatrix => 6984 | .miniElectra => 6984 | .miniGloas => 6984)}),7⟩
abbrev i184 : Instr := ⟨.bin .add .q (.reg .r10) (.reg .rdi),3⟩
abbrev i187 : Instr := ⟨.bin .add .q (.reg .r10) (.reg .r8),3⟩
abbrev i190 : Instr := ⟨.mov .b (.mem {base := some .r10}) (.reg .rax),3⟩
abbrev i193 (pr : Profile) : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := (match pr with | .mainPhase => 2687312 | .mainAltair => 2687312 | .mainBellatrix => 2687312 | .mainElectra => 2687312 | .mainGloas => 2687312 | .miniPhase => 6992 | .miniAltair => 6992 | .miniBellatrix => 6992 | .miniElectra => 6992 | .miniGloas => 6992)}) (.reg .r9),7⟩
abbrev i200 (pr : Profile) : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .rdi, disp := (match pr with | .mainPhase => 2687320 | .mainAltair => 2687320 | .mainBellatrix => 2687320 | .mainElectra => 2687320 | .mainGloas => 2687320 | .miniPhase => 7000 | .miniAltair => 7000 | .miniBellatrix => 7000 | .miniElectra => 7000 | .miniGloas => 7000)}),7⟩
abbrev i207 : Instr := ⟨.bin .add .q (.reg .r10) (.reg .rdi),3⟩
abbrev i210 : Instr := ⟨.bin .add .q (.reg .r10) (.reg .r8),3⟩
abbrev i213 : Instr := ⟨.mov .b (.mem {base := some .r10}) (.reg .rax),3⟩
abbrev i216 (pr : Profile) : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := (match pr with | .mainPhase => 2687328 | .mainAltair => 2687328 | .mainBellatrix => 2687328 | .mainElectra => 2687328 | .mainGloas => 2687328 | .miniPhase => 7008 | .miniAltair => 7008 | .miniBellatrix => 7008 | .miniElectra => 7008 | .miniGloas => 7008)}) (.reg .r9),7⟩
abbrev i223 : Instr := ⟨.mov .q (.reg .r10) (.reg .r8),3⟩
abbrev i226 : Instr := ⟨.shift .shl .q (.reg .r10) (.imm8 3),4⟩
abbrev i230 (pr : Profile) : Instr := ⟨.bin .add .q (.reg .r10) (.mem {base := some .rdi, disp := (match pr with | .mainPhase => 2687464 | .mainAltair => 2687464 | .mainBellatrix => 2687464 | .mainElectra => 2687464 | .mainGloas => 2687464 | .miniPhase => 7144 | .miniAltair => 7144 | .miniBellatrix => 7144 | .miniElectra => 7144 | .miniGloas => 7144)}),7⟩
abbrev i237 : Instr := ⟨.bin .add .q (.reg .r10) (.reg .rdi),3⟩
abbrev i240 : Instr := ⟨.mov .q (.mem {base := some .r10}) (.reg .rax),3⟩
abbrev i243 (pr : Profile) : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := (match pr with | .mainPhase => 2687472 | .mainAltair => 2687472 | .mainBellatrix => 2687472 | .mainElectra => 2687472 | .mainGloas => 2687472 | .miniPhase => 7152 | .miniAltair => 7152 | .miniBellatrix => 7152 | .miniElectra => 7152 | .miniGloas => 7152)}) (.reg .r9),7⟩
abbrev i250 : Instr := ⟨.mov .q (.reg .r10) (.reg .r8),3⟩
abbrev i253 : Instr := ⟨.shift .shl .q (.reg .r10) (.imm8 3),4⟩
abbrev i257 (pr : Profile) : Instr := ⟨.bin .add .q (.reg .r10) (.mem {base := some .rdi, disp := (match pr with | .mainPhase => 524600 | .mainAltair => 524600 | .mainBellatrix => 524600 | .mainElectra => 524600 | .mainGloas => 524600 | .miniPhase => 4408 | .miniAltair => 4408 | .miniBellatrix => 4408 | .miniElectra => 4408 | .miniGloas => 4408)}),7⟩
abbrev i264 : Instr := ⟨.bin .add .q (.reg .r10) (.reg .rdi),3⟩
abbrev i267 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx}),3⟩
abbrev i270 : Instr := ⟨.mov .q (.mem {base := some .r10}) (.reg .rax),3⟩
abbrev i273 (pr : Profile) : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := (match pr with | .mainPhase => 524608 | .mainAltair => 524608 | .mainBellatrix => 524608 | .mainElectra => 524608 | .mainGloas => 524608 | .miniPhase => 4416 | .miniAltair => 4416 | .miniBellatrix => 4416 | .miniElectra => 4416 | .miniGloas => 4416)}) (.reg .r9),7⟩
abbrev i280 : Instr := ⟨.shift .shl .q (.reg .r8) (.imm8 7),4⟩
abbrev i284 (pr : Profile) : Instr := ⟨.bin .add .q (.reg .r8) (.mem {base := some .rdi, disp := (match pr with | .mainPhase => 524584 | .mainAltair => 524584 | .mainBellatrix => 524584 | .mainElectra => 524584 | .mainGloas => 524584 | .miniPhase => 4392 | .miniAltair => 4392 | .miniBellatrix => 4392 | .miniElectra => 4392 | .miniGloas => 4392)}),7⟩
abbrev i291 : Instr := ⟨.bin .add .q (.reg .r8) (.reg .rdi),3⟩
abbrev i294 (pr : Profile) : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := (match pr with | .mainPhase => 524592 | .mainAltair => 524592 | .mainBellatrix => 524592 | .mainElectra => 524592 | .mainGloas => 524592 | .miniPhase => 4400 | .miniAltair => 4400 | .miniBellatrix => 4400 | .miniElectra => 4400 | .miniGloas => 4400)}) (.reg .r9),7⟩
abbrev i301 : Instr := ⟨.mov .q (.reg .rdi) (.reg .rsi),3⟩
abbrev i304 : Instr := ⟨.mov .q (.reg .rsi) (.reg .rdx),3⟩
abbrev i307 : Instr := ⟨.mov .q (.reg .rdx) (.reg .rcx),3⟩
abbrev i310 : Instr := ⟨.mov .q (.reg .rcx) (.reg .r8),3⟩
abbrev i313 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdx}), 3⟩
abbrev i316 : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
abbrev i318 : Instr := ⟨.mov .d (.reg .r8) (.imm 1000000000), 6⟩
abbrev i324 : Instr := ⟨.muldiv .div .q (.reg .r8), 3⟩
abbrev i327 : Instr := ⟨.mov .d (.reg .r9) (.imm 32), 6⟩
abbrev i333 (pr : Profile) : Instr := ⟨.mov .d (.reg .r10) (.imm (addr (GetValidatorFromDeposit.cap (newCap pr)))), 6⟩
abbrev i339 : Instr := ⟨.bin .cmp .b (.mem {base := some .rsi}) (.imm 2), 3⟩
abbrev i342 : Instr := ⟨.cmov .e .q .r9 (.reg .r10), 4⟩
abbrev i346 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r9), 3⟩
abbrev i349 : Instr := ⟨.cmov .ae .q .rax (.reg .r9), 4⟩
abbrev i353 : Instr := ⟨.imulr .q .rax (.reg .rax) (some (addr 1000000000)), 7⟩
abbrev i360 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := addr 0}), 3⟩
abbrev i363 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := addr 0}) (.reg .r8), 3⟩
abbrev i366 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := addr 8}), 4⟩
abbrev i370 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := addr 8}) (.reg .r8), 4⟩
abbrev i374 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := addr 16}), 4⟩
abbrev i378 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := addr 16}) (.reg .r8), 4⟩
abbrev i382 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := addr 24}), 4⟩
abbrev i386 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := addr 24}) (.reg .r8), 4⟩
abbrev i390 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := addr 32}), 4⟩
abbrev i394 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := addr 32}) (.reg .r8), 4⟩
abbrev i398 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := addr 40}), 4⟩
abbrev i402 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := addr 40}) (.reg .r8), 4⟩
abbrev i406 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := addr 0}), 3⟩
abbrev i409 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := addr 48}) (.reg .r8), 4⟩
abbrev i413 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := addr 8}), 4⟩
abbrev i417 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := addr 56}) (.reg .r8), 4⟩
abbrev i421 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := 16}),4⟩
abbrev i425 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := addr 64}) (.reg .r8), 4⟩
abbrev i429 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := addr 24}), 4⟩
abbrev i433 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := addr 72}) (.reg .r8), 4⟩
abbrev i437 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := addr 80}) (.reg .rax), 4⟩
abbrev i441 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
abbrev i443 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := addr 88}) (.reg .rax), 4⟩
abbrev i447 : Instr := ⟨.mov .q (.reg .rdx) (.imm (addr (2^64-1))), 7⟩
abbrev i454 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := addr 96}) (.reg .rdx), 4⟩
abbrev i458 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := addr 104}) (.reg .rdx), 4⟩
abbrev i462 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := addr 112}) (.reg .rdx), 4⟩
abbrev i466 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := addr 120}) (.reg .rdx), 4⟩
abbrev i470 : Instr := ⟨.ret,1⟩
abbrev i471 : Instr := ⟨.mov .d (.reg .rax) (.imm 1),5⟩
abbrev i476 : Instr := ⟨.ret,1⟩

def program (pr : Profile) : List (Nat × Instr × List UInt8) :=
  [(0,i0 pr,([0x4c, 0x8b, 0x87, 0x30, (match pr with | .mainPhase => 0x1 | .mainAltair => 0x1 | .mainBellatrix => 0x1 | .mainElectra => 0x1 | .mainGloas => 0x1 | .miniPhase => 0x11 | .miniAltair => 0x11 | .miniBellatrix => 0x11 | .miniElectra => 0x11 | .miniGloas => 0x11), (match pr with | .mainPhase => 0x8 | .mainAltair => 0x8 | .mainBellatrix => 0x8 | .mainElectra => 0x8 | .mainGloas => 0x8 | .miniPhase => 0x0 | .miniAltair => 0x0 | .miniBellatrix => 0x0 | .miniElectra => 0x0 | .miniGloas => 0x0), 0x0] : List UInt8)),
   (7,i7,([0x4c, 0x89, 0xc0] : List UInt8)),
   (10,i10 pr,([0x48, 0xc1, 0xe8, (match pr with | .mainPhase => 0x28 | .mainAltair => 0x28 | .mainBellatrix => 0x28 | .mainElectra => 0x28 | .mainGloas => 0x3f | .miniPhase => 0x28 | .miniAltair => 0x28 | .miniBellatrix => 0x28 | .miniElectra => 0x28 | .miniGloas => 0x3f)] : List UInt8)),
   (14,i14,([0x48, 0x85, 0xc0] : List UInt8)),
   (17,i17,([0xf, 0x85, 0xc0, 0x1, 0x0, 0x0] : List UInt8)),
   (23,i23 pr,([0x48, 0x8b, 0x87, 0x38, (match pr with | .mainPhase => 0x1 | .mainAltair => 0x1 | .mainBellatrix => 0x1 | .mainElectra => 0x1 | .mainGloas => 0x1 | .miniPhase => 0x11 | .miniAltair => 0x11 | .miniBellatrix => 0x11 | .miniElectra => 0x11 | .miniGloas => 0x11), (match pr with | .mainPhase => 0x8 | .mainAltair => 0x8 | .mainBellatrix => 0x8 | .mainElectra => 0x8 | .mainGloas => 0x8 | .miniPhase => 0x0 | .miniAltair => 0x0 | .miniBellatrix => 0x0 | .miniElectra => 0x0 | .miniGloas => 0x0), 0x0] : List UInt8)),
   (30,i30 pr,([0x48, 0x2b, 0x87, 0x28, (match pr with | .mainPhase => 0x1 | .mainAltair => 0x1 | .mainBellatrix => 0x1 | .mainElectra => 0x1 | .mainGloas => 0x1 | .miniPhase => 0x11 | .miniAltair => 0x11 | .miniBellatrix => 0x11 | .miniElectra => 0x11 | .miniGloas => 0x11), (match pr with | .mainPhase => 0x8 | .mainAltair => 0x8 | .mainBellatrix => 0x8 | .mainElectra => 0x8 | .mainGloas => 0x8 | .miniPhase => 0x0 | .miniAltair => 0x0 | .miniBellatrix => 0x0 | .miniElectra => 0x0 | .miniGloas => 0x0), 0x0] : List UInt8)),
   (37,i37,([0x48, 0xc1, 0xe8, 0x7] : List UInt8)),
   (41,i41,([0x49, 0x39, 0xc0] : List UInt8)),
   (44,i44,([0xf, 0x83, 0xa5, 0x1, 0x0, 0x0] : List UInt8)),
   (50,i50 pr,([0x48, 0x8b, 0x87, 0x48, (match pr with | .mainPhase => 0x1 | .mainAltair => 0x1 | .mainBellatrix => 0x1 | .mainElectra => 0x1 | .mainGloas => 0x1 | .miniPhase => 0x1b | .miniAltair => 0x1b | .miniBellatrix => 0x1b | .miniElectra => 0x1b | .miniGloas => 0x1b), (match pr with | .mainPhase => 0x29 | .mainAltair => 0x29 | .mainBellatrix => 0x29 | .mainElectra => 0x29 | .mainGloas => 0x29 | .miniPhase => 0x0 | .miniAltair => 0x0 | .miniBellatrix => 0x0 | .miniElectra => 0x0 | .miniGloas => 0x0), 0x0] : List UInt8)),
   (57,i57 pr,([0x48, 0x2b, 0x87, 0x38, (match pr with | .mainPhase => 0x1 | .mainAltair => 0x1 | .mainBellatrix => 0x1 | .mainElectra => 0x1 | .mainGloas => 0x1 | .miniPhase => 0x11 | .miniAltair => 0x11 | .miniBellatrix => 0x11 | .miniElectra => 0x11 | .miniGloas => 0x11), (match pr with | .mainPhase => 0x8 | .mainAltair => 0x8 | .mainBellatrix => 0x8 | .mainElectra => 0x8 | .mainGloas => 0x8 | .miniPhase => 0x0 | .miniAltair => 0x0 | .miniBellatrix => 0x0 | .miniElectra => 0x0 | .miniGloas => 0x0), 0x0] : List UInt8)),
   (64,i64,([0x48, 0xc1, 0xe8, 0x3] : List UInt8)),
   (68,i68,([0x49, 0x39, 0xc0] : List UInt8)),
   (71,i71,([0xf, 0x83, 0x8a, 0x1, 0x0, 0x0] : List UInt8)),
   (77,i77,([0x4d, 0x89, 0xc1] : List UInt8)),
   (80,i80,([0x49, 0x83, 0xc1, 0x1] : List UInt8)),
   (84,i84 pr,([0xb8, (match pr with | .mainPhase => 0x0 | .mainAltair => 0x1 | .mainBellatrix => 0x1 | .mainElectra => 0x1 | .mainGloas => 0x1 | .miniPhase => 0x0 | .miniAltair => 0x1 | .miniBellatrix => 0x1 | .miniElectra => 0x1 | .miniGloas => 0x1), 0x0, 0x0, 0x0] : List UInt8)),
   (89,i89,([0x48, 0x85, 0xc0] : List UInt8)),
   (92,i92,([0xf, 0x84, 0x98, 0x0, 0x0, 0x0] : List UInt8)),
   (98,i98 pr,([0x48, 0x8b, 0x87, 0x58, (match pr with | .mainPhase => 0x1 | .mainAltair => 0x1 | .mainBellatrix => 0x1 | .mainElectra => 0x1 | .mainGloas => 0x1 | .miniPhase => 0x1b | .miniAltair => 0x1b | .miniBellatrix => 0x1b | .miniElectra => 0x1b | .miniGloas => 0x1b), (match pr with | .mainPhase => 0x29 | .mainAltair => 0x29 | .mainBellatrix => 0x29 | .mainElectra => 0x29 | .mainGloas => 0x29 | .miniPhase => 0x0 | .miniAltair => 0x0 | .miniBellatrix => 0x0 | .miniElectra => 0x0 | .miniGloas => 0x0), 0x0] : List UInt8)),
   (105,i105 pr,([0x48, 0x2b, 0x87, 0x48, (match pr with | .mainPhase => 0x1 | .mainAltair => 0x1 | .mainBellatrix => 0x1 | .mainElectra => 0x1 | .mainGloas => 0x1 | .miniPhase => 0x1b | .miniAltair => 0x1b | .miniBellatrix => 0x1b | .miniElectra => 0x1b | .miniGloas => 0x1b), (match pr with | .mainPhase => 0x29 | .mainAltair => 0x29 | .mainBellatrix => 0x29 | .mainElectra => 0x29 | .mainGloas => 0x29 | .miniPhase => 0x0 | .miniAltair => 0x0 | .miniBellatrix => 0x0 | .miniElectra => 0x0 | .miniGloas => 0x0), 0x0] : List UInt8)),
   (112,i112,([0x49, 0x39, 0xc0] : List UInt8)),
   (115,i115,([0xf, 0x83, 0x5e, 0x1, 0x0, 0x0] : List UInt8)),
   (121,i121 pr,([0x48, 0x8b, 0x87, 0xe8, (match pr with | .mainPhase => 0x1 | .mainAltair => 0x1 | .mainBellatrix => 0x1 | .mainElectra => 0x1 | .mainGloas => 0x1 | .miniPhase => 0x1b | .miniAltair => 0x1b | .miniBellatrix => 0x1b | .miniElectra => 0x1b | .miniGloas => 0x1b), (match pr with | .mainPhase => 0x29 | .mainAltair => 0x29 | .mainBellatrix => 0x29 | .mainElectra => 0x29 | .mainGloas => 0x29 | .miniPhase => 0x0 | .miniAltair => 0x0 | .miniBellatrix => 0x0 | .miniElectra => 0x0 | .miniGloas => 0x0), 0x0] : List UInt8)),
   (128,i128 pr,([0x48, 0x2b, 0x87, 0x58, (match pr with | .mainPhase => 0x1 | .mainAltair => 0x1 | .mainBellatrix => 0x1 | .mainElectra => 0x1 | .mainGloas => 0x1 | .miniPhase => 0x1b | .miniAltair => 0x1b | .miniBellatrix => 0x1b | .miniElectra => 0x1b | .miniGloas => 0x1b), (match pr with | .mainPhase => 0x29 | .mainAltair => 0x29 | .mainBellatrix => 0x29 | .mainElectra => 0x29 | .mainGloas => 0x29 | .miniPhase => 0x0 | .miniAltair => 0x0 | .miniBellatrix => 0x0 | .miniElectra => 0x0 | .miniGloas => 0x0), 0x0] : List UInt8)),
   (135,i135,([0x49, 0x39, 0xc0] : List UInt8)),
   (138,i138,([0xf, 0x83, 0x47, 0x1, 0x0, 0x0] : List UInt8)),
   (144,i144 pr,([0xb8, (match pr with | .mainPhase => 0x0 | .mainAltair => 0x0 | .mainBellatrix => 0x58 | .mainElectra => 0x58 | .mainGloas => 0x88 | .miniPhase => 0x0 | .miniAltair => 0x0 | .miniBellatrix => 0x58 | .miniElectra => 0x58 | .miniGloas => 0x88), (match pr with | .mainPhase => 0x0 | .mainAltair => 0x0 | .mainBellatrix => 0xc2 | .mainElectra => 0xc2 | .mainGloas => 0xc2 | .miniPhase => 0x0 | .miniAltair => 0x0 | .miniBellatrix => 0x28 | .miniElectra => 0x28 | .miniGloas => 0x28), (match pr with | .mainPhase => 0x0 | .mainAltair => 0x0 | .mainBellatrix => 0x29 | .mainElectra => 0x29 | .mainGloas => 0x29 | .miniPhase => 0x0 | .miniAltair => 0x0 | .miniBellatrix => 0x0 | .miniElectra => 0x0 | .miniGloas => 0x0), 0x0] : List UInt8)),
   (149,i149,([0x48, 0x1, 0xf8] : List UInt8)),
   (152,i152,([0x48, 0x8b, 0x0] : List UInt8)),
   (155,i155 pr,([0x48, 0x2b, 0x87, 0xe8, (match pr with | .mainPhase => 0x1 | .mainAltair => 0x1 | .mainBellatrix => 0x1 | .mainElectra => 0x1 | .mainGloas => 0x1 | .miniPhase => 0x1b | .miniAltair => 0x1b | .miniBellatrix => 0x1b | .miniElectra => 0x1b | .miniGloas => 0x1b), (match pr with | .mainPhase => 0x29 | .mainAltair => 0x29 | .mainBellatrix => 0x29 | .mainElectra => 0x29 | .mainGloas => 0x29 | .miniPhase => 0x0 | .miniAltair => 0x0 | .miniBellatrix => 0x0 | .miniElectra => 0x0 | .miniGloas => 0x0), 0x0] : List UInt8)),
   (162,i162,([0x48, 0xc1, 0xe8, 0x3] : List UInt8)),
   (166,i166,([0x49, 0x39, 0xc0] : List UInt8)),
   (169,i169,([0xf, 0x83, 0x28, 0x1, 0x0, 0x0] : List UInt8)),
   (175,i175,([0x31, 0xc0] : List UInt8)),
   (177,i177 pr,([0x4c, 0x8b, 0x97, 0x48, (match pr with | .mainPhase => 0x1 | .mainAltair => 0x1 | .mainBellatrix => 0x1 | .mainElectra => 0x1 | .mainGloas => 0x1 | .miniPhase => 0x1b | .miniAltair => 0x1b | .miniBellatrix => 0x1b | .miniElectra => 0x1b | .miniGloas => 0x1b), (match pr with | .mainPhase => 0x29 | .mainAltair => 0x29 | .mainBellatrix => 0x29 | .mainElectra => 0x29 | .mainGloas => 0x29 | .miniPhase => 0x0 | .miniAltair => 0x0 | .miniBellatrix => 0x0 | .miniElectra => 0x0 | .miniGloas => 0x0), 0x0] : List UInt8)),
   (184,i184,([0x49, 0x1, 0xfa] : List UInt8)),
   (187,i187,([0x4d, 0x1, 0xc2] : List UInt8)),
   (190,i190,([0x41, 0x88, 0x2] : List UInt8)),
   (193,i193 pr,([0x4c, 0x89, 0x8f, 0x50, (match pr with | .mainPhase => 0x1 | .mainAltair => 0x1 | .mainBellatrix => 0x1 | .mainElectra => 0x1 | .mainGloas => 0x1 | .miniPhase => 0x1b | .miniAltair => 0x1b | .miniBellatrix => 0x1b | .miniElectra => 0x1b | .miniGloas => 0x1b), (match pr with | .mainPhase => 0x29 | .mainAltair => 0x29 | .mainBellatrix => 0x29 | .mainElectra => 0x29 | .mainGloas => 0x29 | .miniPhase => 0x0 | .miniAltair => 0x0 | .miniBellatrix => 0x0 | .miniElectra => 0x0 | .miniGloas => 0x0), 0x0] : List UInt8)),
   (200,i200 pr,([0x4c, 0x8b, 0x97, 0x58, (match pr with | .mainPhase => 0x1 | .mainAltair => 0x1 | .mainBellatrix => 0x1 | .mainElectra => 0x1 | .mainGloas => 0x1 | .miniPhase => 0x1b | .miniAltair => 0x1b | .miniBellatrix => 0x1b | .miniElectra => 0x1b | .miniGloas => 0x1b), (match pr with | .mainPhase => 0x29 | .mainAltair => 0x29 | .mainBellatrix => 0x29 | .mainElectra => 0x29 | .mainGloas => 0x29 | .miniPhase => 0x0 | .miniAltair => 0x0 | .miniBellatrix => 0x0 | .miniElectra => 0x0 | .miniGloas => 0x0), 0x0] : List UInt8)),
   (207,i207,([0x49, 0x1, 0xfa] : List UInt8)),
   (210,i210,([0x4d, 0x1, 0xc2] : List UInt8)),
   (213,i213,([0x41, 0x88, 0x2] : List UInt8)),
   (216,i216 pr,([0x4c, 0x89, 0x8f, 0x60, (match pr with | .mainPhase => 0x1 | .mainAltair => 0x1 | .mainBellatrix => 0x1 | .mainElectra => 0x1 | .mainGloas => 0x1 | .miniPhase => 0x1b | .miniAltair => 0x1b | .miniBellatrix => 0x1b | .miniElectra => 0x1b | .miniGloas => 0x1b), (match pr with | .mainPhase => 0x29 | .mainAltair => 0x29 | .mainBellatrix => 0x29 | .mainElectra => 0x29 | .mainGloas => 0x29 | .miniPhase => 0x0 | .miniAltair => 0x0 | .miniBellatrix => 0x0 | .miniElectra => 0x0 | .miniGloas => 0x0), 0x0] : List UInt8)),
   (223,i223,([0x4d, 0x89, 0xc2] : List UInt8)),
   (226,i226,([0x49, 0xc1, 0xe2, 0x3] : List UInt8)),
   (230,i230 pr,([0x4c, 0x3, 0x97, 0xe8, (match pr with | .mainPhase => 0x1 | .mainAltair => 0x1 | .mainBellatrix => 0x1 | .mainElectra => 0x1 | .mainGloas => 0x1 | .miniPhase => 0x1b | .miniAltair => 0x1b | .miniBellatrix => 0x1b | .miniElectra => 0x1b | .miniGloas => 0x1b), (match pr with | .mainPhase => 0x29 | .mainAltair => 0x29 | .mainBellatrix => 0x29 | .mainElectra => 0x29 | .mainGloas => 0x29 | .miniPhase => 0x0 | .miniAltair => 0x0 | .miniBellatrix => 0x0 | .miniElectra => 0x0 | .miniGloas => 0x0), 0x0] : List UInt8)),
   (237,i237,([0x49, 0x1, 0xfa] : List UInt8)),
   (240,i240,([0x49, 0x89, 0x2] : List UInt8)),
   (243,i243 pr,([0x4c, 0x89, 0x8f, 0xf0, (match pr with | .mainPhase => 0x1 | .mainAltair => 0x1 | .mainBellatrix => 0x1 | .mainElectra => 0x1 | .mainGloas => 0x1 | .miniPhase => 0x1b | .miniAltair => 0x1b | .miniBellatrix => 0x1b | .miniElectra => 0x1b | .miniGloas => 0x1b), (match pr with | .mainPhase => 0x29 | .mainAltair => 0x29 | .mainBellatrix => 0x29 | .mainElectra => 0x29 | .mainGloas => 0x29 | .miniPhase => 0x0 | .miniAltair => 0x0 | .miniBellatrix => 0x0 | .miniElectra => 0x0 | .miniGloas => 0x0), 0x0] : List UInt8)),
   (250,i250,([0x4d, 0x89, 0xc2] : List UInt8)),
   (253,i253,([0x49, 0xc1, 0xe2, 0x3] : List UInt8)),
   (257,i257 pr,([0x4c, 0x3, 0x97, 0x38, (match pr with | .mainPhase => 0x1 | .mainAltair => 0x1 | .mainBellatrix => 0x1 | .mainElectra => 0x1 | .mainGloas => 0x1 | .miniPhase => 0x11 | .miniAltair => 0x11 | .miniBellatrix => 0x11 | .miniElectra => 0x11 | .miniGloas => 0x11), (match pr with | .mainPhase => 0x8 | .mainAltair => 0x8 | .mainBellatrix => 0x8 | .mainElectra => 0x8 | .mainGloas => 0x8 | .miniPhase => 0x0 | .miniAltair => 0x0 | .miniBellatrix => 0x0 | .miniElectra => 0x0 | .miniGloas => 0x0), 0x0] : List UInt8)),
   (264,i264,([0x49, 0x1, 0xfa] : List UInt8)),
   (267,i267,([0x48, 0x8b, 0x1] : List UInt8)),
   (270,i270,([0x49, 0x89, 0x2] : List UInt8)),
   (273,i273 pr,([0x4c, 0x89, 0x8f, 0x40, (match pr with | .mainPhase => 0x1 | .mainAltair => 0x1 | .mainBellatrix => 0x1 | .mainElectra => 0x1 | .mainGloas => 0x1 | .miniPhase => 0x11 | .miniAltair => 0x11 | .miniBellatrix => 0x11 | .miniElectra => 0x11 | .miniGloas => 0x11), (match pr with | .mainPhase => 0x8 | .mainAltair => 0x8 | .mainBellatrix => 0x8 | .mainElectra => 0x8 | .mainGloas => 0x8 | .miniPhase => 0x0 | .miniAltair => 0x0 | .miniBellatrix => 0x0 | .miniElectra => 0x0 | .miniGloas => 0x0), 0x0] : List UInt8)),
   (280,i280,([0x49, 0xc1, 0xe0, 0x7] : List UInt8)),
   (284,i284 pr,([0x4c, 0x3, 0x87, 0x28, (match pr with | .mainPhase => 0x1 | .mainAltair => 0x1 | .mainBellatrix => 0x1 | .mainElectra => 0x1 | .mainGloas => 0x1 | .miniPhase => 0x11 | .miniAltair => 0x11 | .miniBellatrix => 0x11 | .miniElectra => 0x11 | .miniGloas => 0x11), (match pr with | .mainPhase => 0x8 | .mainAltair => 0x8 | .mainBellatrix => 0x8 | .mainElectra => 0x8 | .mainGloas => 0x8 | .miniPhase => 0x0 | .miniAltair => 0x0 | .miniBellatrix => 0x0 | .miniElectra => 0x0 | .miniGloas => 0x0), 0x0] : List UInt8)),
   (291,i291,([0x49, 0x1, 0xf8] : List UInt8)),
   (294,i294 pr,([0x4c, 0x89, 0x8f, 0x30, (match pr with | .mainPhase => 0x1 | .mainAltair => 0x1 | .mainBellatrix => 0x1 | .mainElectra => 0x1 | .mainGloas => 0x1 | .miniPhase => 0x11 | .miniAltair => 0x11 | .miniBellatrix => 0x11 | .miniElectra => 0x11 | .miniGloas => 0x11), (match pr with | .mainPhase => 0x8 | .mainAltair => 0x8 | .mainBellatrix => 0x8 | .mainElectra => 0x8 | .mainGloas => 0x8 | .miniPhase => 0x0 | .miniAltair => 0x0 | .miniBellatrix => 0x0 | .miniElectra => 0x0 | .miniGloas => 0x0), 0x0] : List UInt8)),
   (301,i301,([0x48, 0x89, 0xf7] : List UInt8)),
   (304,i304,([0x48, 0x89, 0xd6] : List UInt8)),
   (307,i307,([0x48, 0x89, 0xca] : List UInt8)),
   (310,i310,([0x4c, 0x89, 0xc1] : List UInt8)),
   (313,i313,([0x48, 0x8b, 0x2] : List UInt8)),
   (316,i316,([0x31, 0xd2] : List UInt8)),
   (318,i318,([0x41, 0xb8, 0x0, 0xca, 0x9a, 0x3b] : List UInt8)),
   (324,i324,([0x49, 0xf7, 0xf0] : List UInt8)),
   (327,i327,([0x41, 0xb9, 0x20, 0x0, 0x0, 0x0] : List UInt8)),
   (333,i333 pr,([0x41, 0xba, (match pr with | .mainPhase => 0x20 | .mainAltair => 0x20 | .mainBellatrix => 0x20 | .mainElectra => 0x0 | .mainGloas => 0x0 | .miniPhase => 0x20 | .miniAltair => 0x20 | .miniBellatrix => 0x20 | .miniElectra => 0x0 | .miniGloas => 0x0), (match pr with | .mainPhase => 0x0 | .mainAltair => 0x0 | .mainBellatrix => 0x0 | .mainElectra => 0x8 | .mainGloas => 0x8 | .miniPhase => 0x0 | .miniAltair => 0x0 | .miniBellatrix => 0x0 | .miniElectra => 0x8 | .miniGloas => 0x8), 0x0, 0x0] : List UInt8)),
   (339,i339,([0x80, 0x3e, 0x2] : List UInt8)),
   (342,i342,([0x4d, 0xf, 0x44, 0xca] : List UInt8)),
   (346,i346,([0x4c, 0x39, 0xc8] : List UInt8)),
   (349,i349,([0x49, 0xf, 0x43, 0xc1] : List UInt8)),
   (353,i353,([0x48, 0x69, 0xc0, 0x0, 0xca, 0x9a, 0x3b] : List UInt8)),
   (360,i360,([0x4c, 0x8b, 0x7] : List UInt8)),
   (363,i363,([0x4c, 0x89, 0x1] : List UInt8)),
   (366,i366,([0x4c, 0x8b, 0x47, 0x8] : List UInt8)),
   (370,i370,([0x4c, 0x89, 0x41, 0x8] : List UInt8)),
   (374,i374,([0x4c, 0x8b, 0x47, 0x10] : List UInt8)),
   (378,i378,([0x4c, 0x89, 0x41, 0x10] : List UInt8)),
   (382,i382,([0x4c, 0x8b, 0x47, 0x18] : List UInt8)),
   (386,i386,([0x4c, 0x89, 0x41, 0x18] : List UInt8)),
   (390,i390,([0x4c, 0x8b, 0x47, 0x20] : List UInt8)),
   (394,i394,([0x4c, 0x89, 0x41, 0x20] : List UInt8)),
   (398,i398,([0x4c, 0x8b, 0x47, 0x28] : List UInt8)),
   (402,i402,([0x4c, 0x89, 0x41, 0x28] : List UInt8)),
   (406,i406,([0x4c, 0x8b, 0x6] : List UInt8)),
   (409,i409,([0x4c, 0x89, 0x41, 0x30] : List UInt8)),
   (413,i413,([0x4c, 0x8b, 0x46, 0x8] : List UInt8)),
   (417,i417,([0x4c, 0x89, 0x41, 0x38] : List UInt8)),
   (421,i421,([0x4c, 0x8b, 0x46, 0x10] : List UInt8)),
   (425,i425,([0x4c, 0x89, 0x41, 0x40] : List UInt8)),
   (429,i429,([0x4c, 0x8b, 0x46, 0x18] : List UInt8)),
   (433,i433,([0x4c, 0x89, 0x41, 0x48] : List UInt8)),
   (437,i437,([0x48, 0x89, 0x41, 0x50] : List UInt8)),
   (441,i441,([0x31, 0xc0] : List UInt8)),
   (443,i443,([0x48, 0x89, 0x41, 0x58] : List UInt8)),
   (447,i447,([0x48, 0xc7, 0xc2, 0xff, 0xff, 0xff, 0xff] : List UInt8)),
   (454,i454,([0x48, 0x89, 0x51, 0x60] : List UInt8)),
   (458,i458,([0x48, 0x89, 0x51, 0x68] : List UInt8)),
   (462,i462,([0x48, 0x89, 0x51, 0x70] : List UInt8)),
   (466,i466,([0x48, 0x89, 0x51, 0x78] : List UInt8)),
   (470,i470,([0xc3] : List UInt8)),
   (471,i471,([0xb8, 0x1, 0x0, 0x0, 0x0] : List UInt8)),
   (476,i476,([0xc3] : List UInt8))]

theorem encodingMatches (pr : Profile) :
    (program pr).flatMap (·.2.2) = (imageBytes pr).data.toList := by
  cases pr <;> decide
def instrAt (pr : Profile) (offset : Nat) : Option Instr :=
  ((program pr).find? (·.1 == offset)).map (·.2.1)
theorem bodySize (pr : Profile) : (imageBytes pr).size = 477 := by
  cases pr <;> decide


end Lantern.Proofs.X86_64.AddValidatorToRegistry
