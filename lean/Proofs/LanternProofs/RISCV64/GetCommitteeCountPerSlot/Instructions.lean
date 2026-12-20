import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Calls


noncomputable section
namespace Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)


abbrev mulOp : mul_op := {result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed}

abbrev i0 : instruction := .Make_instruction_C (.C_ADDI16SP 43)
abbrev i2 : instruction := .Make_instruction_C (.C_SDSP (30,.Regidx 1))
abbrev i4 : instruction := .Make_instruction_C (.C_SDSP (31,.Regidx 9))
abbrev i6 : instruction := .Make_instruction_C (.C_SDSP (32,.Regidx 18))
abbrev i8 : instruction := .Make_instruction_C (.C_SDSP (33,.Regidx 19))
abbrev i10 : instruction := .Make_instruction_C (.C_SDSP (34,.Regidx 20))
abbrev i12 : instruction := .Make_instruction_C (.C_SDSP (35,.Regidx 21))
abbrev i14 : instruction := .Make_instruction_C (.C_SDSP (36,.Regidx 22))
abbrev i16 : instruction := .Make_instruction_C (.C_SDSP (37,.Regidx 23))
abbrev i18 : instruction := .Make_instruction_C (.C_SDSP (38,.Regidx 24))
abbrev i20 : instruction := .Make_instruction_C (.C_SDSP (39,.Regidx 25))
abbrev i22 : instruction := .Make_instruction_C (.C_SDSP (40,.Regidx 26))
abbrev i24 : instruction := .Make_instruction_C (.C_MV (.Regidx 9,.Regidx 10))
abbrev i26 : instruction := .Make_instruction_C (.C_MV (.Regidx 18,.Regidx 11))
abbrev i28 : instruction := .Make_instruction_C (.C_MV (.Regidx 22,.Regidx 12))
abbrev i30 : instruction := .Make_instruction_C (.C_MV (.Regidx 19,.Regidx 13))
abbrev i32 : instruction := .Make_instruction_C (.C_MV (.Regidx 20,.Regidx 14))
abbrev i34 (pr : Preset) : instruction := (if pr = .mainnet then high 17 128 else .Make_instruction_C (.C_LUI (1,.Regidx 17)))
abbrev i38 : instruction := addi 17 17 304
abbrev i42 : instruction := .Make_instruction_C (.C_ADD (.Regidx 17,.Regidx 9))
abbrev i44 : instruction := readAt 5 17 0
abbrev i48 : instruction := .Make_instruction_C (.C_SLLI (3,.Regidx 5))
abbrev i50 : instruction := .Make_instruction_C (.C_ADDI (24,.Regidx 5))
abbrev i52 : instruction := .Make_instruction_C (.C_LI (1,.Regidx 6))
abbrev i54 : instruction := .Make_instruction_M (.MUL (.Regidx 6,.Regidx 5,.Regidx 5,mulOp))
abbrev i58 : instruction := high 6 256
abbrev i62 : instruction := .Make_instruction_C (.C_ADD (.Regidx 5,.Regidx 6))
abbrev i64 : instruction := readAt 6 19 0
abbrev i68 (pr : Preset) : instruction := (if pr = .mainnet then br 6 5 (386) .BLTU else br 6 5 (382) .BLTU)
abbrev i72 : instruction := br 22 0 (252) .BEQ
abbrev i76 : instruction := .Make_instruction_C (.C_MV (.Regidx 10,.Regidx 9))
abbrev i78 : instruction := .Make_instruction_C (.C_MV (.Regidx 11,.Regidx 18))
abbrev i80 : instruction := .Make_instruction_C (.C_MV (.Regidx 12,.Regidx 2))
abbrev i82 : instruction := .Make_instruction_C (.C_LI (1,.Regidx 5))
abbrev i84 : instruction := .Make_instruction_S (.STORE (32,.Regidx 5,.Regidx 12,4))
abbrev i88 : instruction := .Make_instruction_C (.C_MV (.Regidx 13,.Regidx 12))
abbrev i90 : instruction := addi 12 12 32
abbrev i102 : instruction := .Make_instruction_C (.C_BNEZ (111,.Cregidx 2))
abbrev i104 : instruction := .Make_instruction_C (.C_MV (.Regidx 10,.Regidx 9))
abbrev i106 : instruction := .Make_instruction_C (.C_MV (.Regidx 11,.Regidx 18))
abbrev i108 : instruction := .Make_instruction_C (.C_MV (.Regidx 12,.Regidx 2))
abbrev i118 : instruction := .Make_instruction_C (.C_BNEZ (103,.Cregidx 2))
abbrev i120 : instruction := .Make_instruction_C (.C_MV (.Regidx 10,.Regidx 22))
abbrev i122 : instruction := readAt 11 18 0
abbrev i126 : instruction := .Make_instruction_C (.C_MV (.Regidx 12,.Regidx 2))
abbrev i128 : instruction := addi 5 2 96
abbrev i132 : instruction := .Make_instruction_C (.C_LI (1,.Regidx 6))
abbrev i134 : instruction := sd 6 5 0
abbrev i138 : instruction := sd 11 5 8
abbrev i142 : instruction := .Make_instruction_C (.C_LI (4,.Regidx 6))
abbrev i144 : instruction := sd 6 5 16
abbrev i148 : instruction := readAt 6 12 0
abbrev i152 : instruction := sd 6 5 24
abbrev i156 : instruction := readAt 6 12 8
abbrev i160 : instruction := sd 6 5 32
abbrev i164 : instruction := readAt 6 12 16
abbrev i168 : instruction := sd 6 5 40
abbrev i172 : instruction := readAt 6 12 24
abbrev i176 : instruction := sd 6 5 48
abbrev i180 : instruction := readAt 6 12 32
abbrev i184 : instruction := sd 6 5 56
abbrev i188 : instruction := readAt 6 12 40
abbrev i192 : instruction := sd 6 5 64
abbrev i196 : instruction := readAt 6 12 48
abbrev i200 : instruction := sd 6 5 72
abbrev i204 : instruction := readAt 6 12 56
abbrev i208 : instruction := sd 6 5 80
abbrev i212 : instruction := readAt 6 12 64
abbrev i216 : instruction := sd 6 5 88
abbrev i220 : instruction := readAt 6 12 72
abbrev i224 : instruction := sd 6 5 96
abbrev i228 : instruction := readAt 6 12 80
abbrev i232 : instruction := sd 6 5 104
abbrev i236 : instruction := readAt 6 12 88
abbrev i240 : instruction := sd 6 5 112
abbrev i244 : instruction := readAt 6 10 8
abbrev i248 : instruction := .Make_instruction_C (.C_SLLI (3,.Regidx 6))
abbrev i250 : instruction := addi 6 6 152
abbrev i254 : instruction := sd 6 5 120
abbrev i258 : instruction := .Make_instruction_C (.C_ADDI (24,.Regidx 10))
abbrev i260 : instruction := sd 10 5 136
abbrev i264 : instruction := .Make_instruction_C (.C_MV (.Regidx 11,.Regidx 5))
abbrev i266 : instruction := addi 12 5 128
abbrev i278 : instruction := addi 5 2 96
abbrev i282 : instruction := readAt 6 5 120
abbrev i286 : instruction := readAt 7 5 128
abbrev i290 : instruction := readAt 28 5 136
abbrev i294 : instruction := .Make_instruction_M (.MUL (.Regidx 7,.Regidx 6,.Regidx 6,mulOp))
abbrev i298 : instruction := alu 10 28 6 .ADD
abbrev i302 : instruction := .Make_instruction_C (.C_ADDI (1,.Regidx 7))
abbrev i304 : instruction := alu 7 0 7 .SLTU
abbrev i308 : instruction := alu 7 0 7 .SUB
abbrev i312 : instruction := alu 10 10 7 .AND
abbrev i316 : instruction := .Make_instruction_C (.C_BEQZ (4,.Cregidx 2))
abbrev i318 : instruction := readAt 5 10 16
abbrev i322 (pr : Preset) : instruction := (if pr = .mainnet then .Make_instruction_C (.C_J (40)) else .Make_instruction_C (.C_J (39)))
abbrev i324 (pr : Preset) : instruction := (if pr = .mainnet then high 17 128 else .Make_instruction_C (.C_LUI (1,.Regidx 17)))
abbrev i328 : instruction := addi 17 17 304
abbrev i332 : instruction := .Make_instruction_C (.C_ADD (.Regidx 17,.Regidx 9))
abbrev i334 : instruction := readAt 15 17 0
abbrev i338 : instruction := .Make_instruction_C (.C_LI (1,.Regidx 5))
abbrev i340 (pr : Preset) : instruction := (if pr = .mainnet then .Make_instruction_C (.C_LUI (2,.Regidx 6)) else addi 6 0 64)
abbrev i342 (pr : Preset) : instruction := (if pr = .mainnet then br 15 6 (80) .BLTU else br 15 6 (76) .BLTU)
abbrev i346 (pr : Preset) : instruction := (if pr = .mainnet then high 17 128 else .Make_instruction_C (.C_LUI (1,.Regidx 17)))
abbrev i350 : instruction := addi 17 17 296
abbrev i354 : instruction := .Make_instruction_C (.C_ADD (.Regidx 17,.Regidx 9))
abbrev i356 : instruction := readAt 14 17 0
abbrev i360 : instruction := .Make_instruction_C (.C_ADD (.Regidx 14,.Regidx 9))
abbrev i362 : instruction := readAt 13 18 0
abbrev i366 : instruction := .Make_instruction_C (.C_LI (0,.Regidx 5))
abbrev i368 (pr : Preset) : instruction := (if pr = .mainnet then high 28 64 else addi 28 0 128)
abbrev i372 : instruction := readAt 6 14 104
abbrev i376 : instruction := readAt 7 14 112
abbrev i380 : instruction := br 13 6 (14) .BLTU
abbrev i384 : instruction := br 13 7 (10) .BGEU
abbrev i388 : instruction := .Make_instruction_C (.C_ADDI (1,.Regidx 5))
abbrev i390 : instruction := br 5 28 (12) .BGEU
abbrev i394 : instruction := addi 14 14 128
abbrev i398 : instruction := .Make_instruction_C (.C_ADDI (63,.Regidx 15))
abbrev i400 : instruction := .Make_instruction_C (.C_BNEZ (242,.Cregidx 7))
abbrev i402 (pr : Preset) : instruction := (if pr = .mainnet then shift 5 5 12 .SRLI else shift 5 5 5 .SRLI)
abbrev i406 (pr : Preset) : instruction := (if pr = .mainnet then addi 6 0 64 else .Make_instruction_C (.C_LI (4,.Regidx 6)))
abbrev i410 : instruction := br 5 6 (6) .BLTU
abbrev i414 : instruction := .Make_instruction_C (.C_MV (.Regidx 5,.Regidx 6))
abbrev i416 : instruction := br 5 0 (6) .BNE
abbrev i420 : instruction := .Make_instruction_C (.C_LI (1,.Regidx 5))
abbrev i422 : instruction := sd 5 20 0
abbrev i426 : instruction := .Make_instruction_C (.C_LI (0,.Regidx 10))
abbrev i428 : instruction := .Make_instruction_C (.C_LDSP (30,.Regidx 1))
abbrev i430 : instruction := .Make_instruction_C (.C_LDSP (31,.Regidx 9))
abbrev i432 : instruction := .Make_instruction_C (.C_LDSP (32,.Regidx 18))
abbrev i434 : instruction := .Make_instruction_C (.C_LDSP (33,.Regidx 19))
abbrev i436 : instruction := .Make_instruction_C (.C_LDSP (34,.Regidx 20))
abbrev i438 : instruction := .Make_instruction_C (.C_LDSP (35,.Regidx 21))
abbrev i440 : instruction := .Make_instruction_C (.C_LDSP (36,.Regidx 22))
abbrev i442 : instruction := .Make_instruction_C (.C_LDSP (37,.Regidx 23))
abbrev i444 : instruction := .Make_instruction_C (.C_LDSP (38,.Regidx 24))
abbrev i446 : instruction := .Make_instruction_C (.C_LDSP (39,.Regidx 25))
abbrev i448 : instruction := .Make_instruction_C (.C_LDSP (40,.Regidx 26))
abbrev i450 : instruction := .Make_instruction_C (.C_ADDI16SP 21)
abbrev i452 : instruction := returnInst
abbrev i454 : instruction := .Make_instruction_C (.C_LI (1,.Regidx 10))
abbrev i456 : instruction := .Make_instruction_C (.C_LDSP (30,.Regidx 1))
abbrev i458 : instruction := .Make_instruction_C (.C_LDSP (31,.Regidx 9))
abbrev i460 : instruction := .Make_instruction_C (.C_LDSP (32,.Regidx 18))
abbrev i462 : instruction := .Make_instruction_C (.C_LDSP (33,.Regidx 19))
abbrev i464 : instruction := .Make_instruction_C (.C_LDSP (34,.Regidx 20))
abbrev i466 : instruction := .Make_instruction_C (.C_LDSP (35,.Regidx 21))
abbrev i468 : instruction := .Make_instruction_C (.C_LDSP (36,.Regidx 22))
abbrev i470 : instruction := .Make_instruction_C (.C_LDSP (37,.Regidx 23))
abbrev i472 : instruction := .Make_instruction_C (.C_LDSP (38,.Regidx 24))
abbrev i474 : instruction := .Make_instruction_C (.C_LDSP (39,.Regidx 25))
abbrev i476 : instruction := .Make_instruction_C (.C_LDSP (40,.Regidx 26))
abbrev i478 : instruction := .Make_instruction_C (.C_ADDI16SP 21)
abbrev i480 : instruction := returnInst

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
