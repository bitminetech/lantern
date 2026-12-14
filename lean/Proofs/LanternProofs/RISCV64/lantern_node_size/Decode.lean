import LanternProofs.RISCV64.lantern_node_size.Execution

namespace Lantern.Proofs.RISCV64.lantern_node_size

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64 Lantern.Models.RISCV64.lantern_node_size
open Lantern.Reference Lantern.Reference.NodeSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

abbrev half (offset : Nat) := halfAt linkedByte offset
abbrev word (offset : Nat) := wordAt linkedByte offset

abbrev Dec16 (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode_compressed (half o)).run m = .ok i m

abbrev Dec32 (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode (word o)).run m = .ok i m

private theorem runM (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  rw [currentlyEnabled.eq_def]
  have hm : _get_Misa_M 0x800000000014112d#64 = 1#1 := by decide
  simp [hartSupports, run_andM, run_map, run_readRegister m b.misa, hm] <;> rfl


local macro "decode_full " m:ident b:ident o:term " from " v:term : tactic =>
  `(tactic|
    (have h : word $o = $v := by decide
     rw [Dec32, h]
     change (encdec_backwards _).run $m = _
     unfold encdec_backwards
     simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
       run_pause_ok, run_zicfilp_off $m ($b).bare, bne_regidx, zreg,
       Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
       encdec_iop_backwards] <;> rfl))

local macro "decode_half " m:ident b:ident o:term " from " v:term : tactic =>
  `(tactic|
    (have h : half $o = $v := by decide
     rw [Dec16, h]
     unfold ext_decode_compressed encdec_compressed_backwards
     simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp,
       zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
       BitVec.extractLsb, encdec_creg_backwards, run_zca_ok $m ($b).bare]))

local macro "decode_mul " m:ident b:ident o:term " from " v:term " subop " f:term " as " op:term : tactic =>
  `(tactic|
    (have h : word $o = $v := by decide
     rw [Dec32, h]
     have hb : BitVec.extractLsb' 12 (14 - 12 + 1) $v = $f := by decide
     have hop : (encdec_mul_op_backwards $f).run $m = .ok $op $m := rfl
     unfold ext_decode encdec_backwards multiply
     simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_orM, hb, hop,
       run_encdec_reg_ok, run_pause_ok, run_zicfilp_off $m ($b).bare, runM $m $b,
       Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
     rfl))

theorem decode0 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 0 (loadRoom 5 40) := by
  decode_full m b 0 from 0x02853283#32

theorem decode4 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 4 (shift 6 5 32 .SRLI) := by
  decode_full m b 4 from 0x0202d313#32

theorem decode8 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 8 (br 6 0 530 .BNE) := by
  decode_full m b 8 from 0x20031963#32

theorem decode12 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 12 (imm 5 5 95 .ADDI) := by
  decode_full m b 12 from 0x05f28293#32

theorem decode16 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 16 (imm 6 5 (-8) .ANDI) := by
  decode_full m b 16 from 0xff82f313#32

theorem decode20 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 20 (loadRoom 5 32) := by
  decode_full m b 20 from 0x02053283#32

theorem decode24 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 24 (multiply 7 5 6 mulhuOp) := by
  decode_mul m b 24 from 0x0262b3b3#32 subop 3#3 as mulhuOp

theorem decode28 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 28 (br 7 0 510 .BNE) := by
  decode_full m b 28 from 0x1e039f63#32

theorem decode32 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 32 (multiply 28 5 6 mulOp) := by
  decode_mul m b 32 from 0x02628e33#32 subop 0#3 as mulOp

theorem decode36 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 36 (loadRoom 5 144) := by
  decode_full m b 36 from 0x09053283#32

theorem decode40 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 40 (shift 6 5 32 .SRLI) := by
  decode_full m b 40 from 0x0202d313#32

theorem decode44 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 44 (br 6 0 494 .BNE) := by
  decode_full m b 44 from 0x1e031763#32

theorem decode48 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 48 (imm 5 5 39 .ADDI) := by
  decode_full m b 48 from 0x02728293#32

theorem decode52 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 52 (imm 6 5 (-8) .ANDI) := by
  decode_full m b 52 from 0xff82f313#32

theorem decode56 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 56 (loadRoom 5 136) := by
  decode_full m b 56 from 0x08853283#32

theorem decode60 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 60 (multiply 7 5 6 mulhuOp) := by
  decode_mul m b 60 from 0x0262b3b3#32 subop 3#3 as mulhuOp

theorem decode64 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 64 (br 7 0 474 .BNE) := by
  decode_full m b 64 from 0x1c039d63#32

theorem decode68 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 68 (multiply 5 5 6 mulOp) := by
  decode_mul m b 68 from 0x026282b3#32 subop 0#3 as mulOp

theorem decode72 (m : SailMachine) (b : ScalarBoard m) : Dec16 m 72 (cAdd 5 28) := by
  decode_half m b 72 from 0x92f2#16

theorem decode74 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 74 (br 5 28 464 .BLTU) := by
  decode_full m b 74 from 0x1dc2e863#32

theorem decode78 (m : SailMachine) (b : ScalarBoard m) : Dec16 m 78 (cMv 28 5) := by
  decode_half m b 78 from 0x8e16#16

theorem decode80 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 80 (loadRoom 5 0) := by
  decode_full m b 80 from 0x00053283#32

theorem decode84 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 84 (imm 6 0 248 .ADDI) := by
  decode_full m b 84 from 0x0f800313#32

theorem decode88 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 88 (multiply 7 5 6 mulhuOp) := by
  decode_mul m b 88 from 0x0262b3b3#32 subop 3#3 as mulhuOp

theorem decode92 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 92 (br 7 0 446 .BNE) := by
  decode_full m b 92 from 0x1a039f63#32

theorem decode96 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 96 (multiply 5 5 6 mulOp) := by
  decode_mul m b 96 from 0x026282b3#32 subop 0#3 as mulOp

theorem decode100 (m : SailMachine) (b : ScalarBoard m) : Dec16 m 100 (cAdd 5 28) := by
  decode_half m b 100 from 0x92f2#16

theorem decode102 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 102 (br 5 28 436 .BLTU) := by
  decode_full m b 102 from 0x1bc2ea63#32

theorem decode106 (m : SailMachine) (b : ScalarBoard m) : Dec16 m 106 (cMv 28 5) := by
  decode_half m b 106 from 0x8e16#16

theorem decode108 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 108 (loadRoom 5 8) := by
  decode_full m b 108 from 0x00853283#32

theorem decode112 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 112 (imm 6 0 48 .ADDI) := by
  decode_full m b 112 from 0x03000313#32

theorem decode116 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 116 (multiply 7 5 6 mulhuOp) := by
  decode_mul m b 116 from 0x0262b3b3#32 subop 3#3 as mulhuOp

theorem decode120 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 120 (br 7 0 418 .BNE) := by
  decode_full m b 120 from 0x1a039163#32

theorem decode124 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 124 (multiply 5 5 6 mulOp) := by
  decode_mul m b 124 from 0x026282b3#32 subop 0#3 as mulOp

theorem decode128 (m : SailMachine) (b : ScalarBoard m) : Dec16 m 128 (cAdd 5 28) := by
  decode_half m b 128 from 0x92f2#16

theorem decode130 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 130 (br 5 28 408 .BLTU) := by
  decode_full m b 130 from 0x19c2ec63#32

theorem decode134 (m : SailMachine) (b : ScalarBoard m) : Dec16 m 134 (cMv 28 5) := by
  decode_half m b 134 from 0x8e16#16

theorem decode136 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 136 (loadRoom 5 16) := by
  decode_full m b 136 from 0x01053283#32

theorem decode140 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 140 (imm 6 0 96 .ADDI) := by
  decode_full m b 140 from 0x06000313#32

theorem decode144 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 144 (multiply 7 5 6 mulhuOp) := by
  decode_mul m b 144 from 0x0262b3b3#32 subop 3#3 as mulhuOp

theorem decode148 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 148 (br 7 0 390 .BNE) := by
  decode_full m b 148 from 0x18039363#32

theorem decode152 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 152 (multiply 5 5 6 mulOp) := by
  decode_mul m b 152 from 0x026282b3#32 subop 0#3 as mulOp

theorem decode156 (m : SailMachine) (b : ScalarBoard m) : Dec16 m 156 (cAdd 5 28) := by
  decode_half m b 156 from 0x92f2#16

theorem decode158 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 158 (br 5 28 380 .BLTU) := by
  decode_full m b 158 from 0x17c2ee63#32

theorem decode162 (m : SailMachine) (b : ScalarBoard m) : Dec16 m 162 (cMv 28 5) := by
  decode_half m b 162 from 0x8e16#16

theorem decode164 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 164 (loadRoom 5 24) := by
  decode_full m b 164 from 0x01853283#32

theorem decode168 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 168 (imm 6 0 240 .ADDI) := by
  decode_full m b 168 from 0x0f000313#32

theorem decode172 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 172 (multiply 7 5 6 mulhuOp) := by
  decode_mul m b 172 from 0x0262b3b3#32 subop 3#3 as mulhuOp

theorem decode176 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 176 (br 7 0 362 .BNE) := by
  decode_full m b 176 from 0x16039563#32

theorem decode180 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 180 (multiply 5 5 6 mulOp) := by
  decode_mul m b 180 from 0x026282b3#32 subop 0#3 as mulOp

theorem decode184 (m : SailMachine) (b : ScalarBoard m) : Dec16 m 184 (cAdd 5 28) := by
  decode_half m b 184 from 0x92f2#16

theorem decode186 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 186 (br 5 28 352 .BLTU) := by
  decode_full m b 186 from 0x17c2e063#32

theorem decode190 (m : SailMachine) (b : ScalarBoard m) : Dec16 m 190 (cMv 28 5) := by
  decode_half m b 190 from 0x8e16#16

theorem decode192 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 192 (loadRoom 5 56) := by
  decode_full m b 192 from 0x03853283#32

theorem decode196 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 196 (imm 6 0 96 .ADDI) := by
  decode_full m b 196 from 0x06000313#32

theorem decode200 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 200 (multiply 7 5 6 mulhuOp) := by
  decode_mul m b 200 from 0x0262b3b3#32 subop 3#3 as mulhuOp

theorem decode204 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 204 (br 7 0 334 .BNE) := by
  decode_full m b 204 from 0x14039763#32

theorem decode208 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 208 (multiply 5 5 6 mulOp) := by
  decode_mul m b 208 from 0x026282b3#32 subop 0#3 as mulOp

theorem decode212 (m : SailMachine) (b : ScalarBoard m) : Dec16 m 212 (cAdd 5 28) := by
  decode_half m b 212 from 0x92f2#16

theorem decode214 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 214 (br 5 28 324 .BLTU) := by
  decode_full m b 214 from 0x15c2e263#32

theorem decode218 (m : SailMachine) (b : ScalarBoard m) : Dec16 m 218 (cMv 28 5) := by
  decode_half m b 218 from 0x8e16#16

theorem decode220 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 220 (loadRoom 5 64) := by
  decode_full m b 220 from 0x04053283#32

theorem decode224 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 224 (imm 6 0 72 .ADDI) := by
  decode_full m b 224 from 0x04800313#32

theorem decode228 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 228 (multiply 7 5 6 mulhuOp) := by
  decode_mul m b 228 from 0x0262b3b3#32 subop 3#3 as mulhuOp

theorem decode232 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 232 (br 7 0 306 .BNE) := by
  decode_full m b 232 from 0x12039963#32

theorem decode236 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 236 (multiply 5 5 6 mulOp) := by
  decode_mul m b 236 from 0x026282b3#32 subop 0#3 as mulOp

theorem decode240 (m : SailMachine) (b : ScalarBoard m) : Dec16 m 240 (cAdd 5 28) := by
  decode_half m b 240 from 0x92f2#16

theorem decode242 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 242 (br 5 28 296 .BLTU) := by
  decode_full m b 242 from 0x13c2e463#32

theorem decode246 (m : SailMachine) (b : ScalarBoard m) : Dec16 m 246 (cMv 28 5) := by
  decode_half m b 246 from 0x8e16#16

theorem decode248 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 248 (loadRoom 5 96) := by
  decode_full m b 248 from 0x06053283#32

theorem decode252 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 252 (imm 6 0 720 .ADDI) := by
  decode_full m b 252 from 0x2d000313#32

theorem decode256 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 256 (multiply 7 5 6 mulhuOp) := by
  decode_mul m b 256 from 0x0262b3b3#32 subop 3#3 as mulhuOp

theorem decode260 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 260 (br 7 0 278 .BNE) := by
  decode_full m b 260 from 0x10039b63#32

theorem decode264 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 264 (multiply 5 5 6 mulOp) := by
  decode_mul m b 264 from 0x026282b3#32 subop 0#3 as mulOp

theorem decode268 (m : SailMachine) (b : ScalarBoard m) : Dec16 m 268 (cAdd 5 28) := by
  decode_half m b 268 from 0x92f2#16

theorem decode270 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 270 (br 5 28 268 .BLTU) := by
  decode_full m b 270 from 0x11c2e663#32

theorem decode274 (m : SailMachine) (b : ScalarBoard m) : Dec16 m 274 (cMv 28 5) := by
  decode_half m b 274 from 0x8e16#16

theorem decode276 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 276 (loadRoom 5 104) := by
  decode_full m b 276 from 0x06853283#32

theorem decode280 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 280 (imm 6 0 96 .ADDI) := by
  decode_full m b 280 from 0x06000313#32

theorem decode284 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 284 (multiply 7 5 6 mulhuOp) := by
  decode_mul m b 284 from 0x0262b3b3#32 subop 3#3 as mulhuOp

theorem decode288 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 288 (br 7 0 250 .BNE) := by
  decode_full m b 288 from 0x0e039d63#32

theorem decode292 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 292 (multiply 5 5 6 mulOp) := by
  decode_mul m b 292 from 0x026282b3#32 subop 0#3 as mulOp

theorem decode296 (m : SailMachine) (b : ScalarBoard m) : Dec16 m 296 (cAdd 5 28) := by
  decode_half m b 296 from 0x92f2#16

theorem decode298 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 298 (br 5 28 240 .BLTU) := by
  decode_full m b 298 from 0x0fc2e863#32

theorem decode302 (m : SailMachine) (b : ScalarBoard m) : Dec16 m 302 (cMv 28 5) := by
  decode_half m b 302 from 0x8e16#16

theorem decode304 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 304 (loadRoom 5 112) := by
  decode_full m b 304 from 0x07053283#32

theorem decode308 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 308 (imm 6 0 136 .ADDI) := by
  decode_full m b 308 from 0x08800313#32

theorem decode312 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 312 (multiply 7 5 6 mulhuOp) := by
  decode_mul m b 312 from 0x0262b3b3#32 subop 3#3 as mulhuOp

theorem decode316 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 316 (br 7 0 222 .BNE) := by
  decode_full m b 316 from 0x0c039f63#32

theorem decode320 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 320 (multiply 5 5 6 mulOp) := by
  decode_mul m b 320 from 0x026282b3#32 subop 0#3 as mulOp

theorem decode324 (m : SailMachine) (b : ScalarBoard m) : Dec16 m 324 (cAdd 5 28) := by
  decode_half m b 324 from 0x92f2#16

theorem decode326 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 326 (br 5 28 212 .BLTU) := by
  decode_full m b 326 from 0x0dc2ea63#32

theorem decode330 (m : SailMachine) (b : ScalarBoard m) : Dec16 m 330 (cMv 28 5) := by
  decode_half m b 330 from 0x8e16#16

theorem decode332 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 332 (loadRoom 5 120) := by
  decode_full m b 332 from 0x07853283#32

theorem decode336 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 336 (imm 6 0 88 .ADDI) := by
  decode_full m b 336 from 0x05800313#32

theorem decode340 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 340 (multiply 7 5 6 mulhuOp) := by
  decode_mul m b 340 from 0x0262b3b3#32 subop 3#3 as mulhuOp

theorem decode344 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 344 (br 7 0 194 .BNE) := by
  decode_full m b 344 from 0x0c039163#32

theorem decode348 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 348 (multiply 5 5 6 mulOp) := by
  decode_mul m b 348 from 0x026282b3#32 subop 0#3 as mulOp

theorem decode352 (m : SailMachine) (b : ScalarBoard m) : Dec16 m 352 (cAdd 5 28) := by
  decode_half m b 352 from 0x92f2#16

theorem decode354 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 354 (br 5 28 184 .BLTU) := by
  decode_full m b 354 from 0x0bc2ec63#32

theorem decode358 (m : SailMachine) (b : ScalarBoard m) : Dec16 m 358 (cMv 28 5) := by
  decode_half m b 358 from 0x8e16#16

theorem decode360 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 360 (loadRoom 5 128) := by
  decode_full m b 360 from 0x08053283#32

theorem decode364 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 364 (imm 6 0 280 .ADDI) := by
  decode_full m b 364 from 0x11800313#32

theorem decode368 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 368 (multiply 7 5 6 mulhuOp) := by
  decode_mul m b 368 from 0x0262b3b3#32 subop 3#3 as mulhuOp

theorem decode372 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 372 (br 7 0 166 .BNE) := by
  decode_full m b 372 from 0x0a039363#32

theorem decode376 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 376 (multiply 5 5 6 mulOp) := by
  decode_mul m b 376 from 0x026282b3#32 subop 0#3 as mulOp

theorem decode380 (m : SailMachine) (b : ScalarBoard m) : Dec16 m 380 (cAdd 5 28) := by
  decode_half m b 380 from 0x92f2#16

theorem decode382 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 382 (br 5 28 156 .BLTU) := by
  decode_full m b 382 from 0x09c2ee63#32

theorem decode386 (m : SailMachine) (b : ScalarBoard m) : Dec16 m 386 (cMv 28 5) := by
  decode_half m b 386 from 0x8e16#16

theorem decode388 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 388 (loadRoom 5 48) := by
  decode_full m b 388 from 0x03053283#32

theorem decode392 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 392 (imm 6 5 31 .ADDI) := by
  decode_full m b 392 from 0x01f28313#32

theorem decode396 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 396 (br 6 5 142 .BLTU) := by
  decode_full m b 396 from 0x08536763#32

theorem decode400 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 400 (imm 6 6 (-8) .ANDI) := by
  decode_full m b 400 from 0xff837313#32

theorem decode404 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 404 (alu 5 28 6 .ADD) := by
  decode_full m b 404 from 0x006e02b3#32

theorem decode408 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 408 (br 5 28 130 .BLTU) := by
  decode_full m b 408 from 0x09c2e163#32

theorem decode412 (m : SailMachine) (b : ScalarBoard m) : Dec16 m 412 (cMv 28 5) := by
  decode_half m b 412 from 0x8e16#16

theorem decode414 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 414 (loadRoom 5 72) := by
  decode_full m b 414 from 0x04853283#32

theorem decode418 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 418 (imm 6 5 31 .ADDI) := by
  decode_full m b 418 from 0x01f28313#32

theorem decode422 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 422 (br 6 5 116 .BLTU) := by
  decode_full m b 422 from 0x06536a63#32

theorem decode426 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 426 (imm 6 6 (-8) .ANDI) := by
  decode_full m b 426 from 0xff837313#32

theorem decode430 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 430 (alu 5 28 6 .ADD) := by
  decode_full m b 430 from 0x006e02b3#32

theorem decode434 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 434 (br 5 28 104 .BLTU) := by
  decode_full m b 434 from 0x07c2e463#32

theorem decode438 (m : SailMachine) (b : ScalarBoard m) : Dec16 m 438 (cMv 28 5) := by
  decode_half m b 438 from 0x8e16#16

theorem decode440 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 440 (loadRoom 5 88) := by
  decode_full m b 440 from 0x05853283#32

theorem decode444 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 444 (br 5 0 94 .BEQ) := by
  decode_full m b 444 from 0x04028f63#32

theorem decode448 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 448 (imm 6 5 (-1) .ADDI) := by
  decode_full m b 448 from 0xfff28313#32

theorem decode452 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 452 (alu 6 6 5 .AND) := by
  decode_full m b 452 from 0x00537333#32

theorem decode456 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 456 (br 6 0 82 .BNE) := by
  decode_full m b 456 from 0x04031963#32

theorem decode460 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 460 (shift 6 5 61 .SRLI) := by
  decode_full m b 460 from 0x03d2d313#32

theorem decode464 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 464 (br 6 0 74 .BNE) := by
  decode_full m b 464 from 0x04031563#32

theorem decode468 (m : SailMachine) (b : ScalarBoard m) : Dec16 m 468 (cSll 5 3) := by
  decode_half m b 468 from 0x028e#16

theorem decode470 (m : SailMachine) (b : ScalarBoard m) : Dec16 m 470 (cAdd 5 28) := by
  decode_half m b 470 from 0x92f2#16

theorem decode472 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 472 (br 5 28 66 .BLTU) := by
  decode_full m b 472 from 0x05c2e163#32

theorem decode476 (m : SailMachine) (b : ScalarBoard m) : Dec16 m 476 (cMv 28 5) := by
  decode_half m b 476 from 0x8e16#16

theorem decode478 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 478 (loadRoom 5 80) := by
  decode_full m b 478 from 0x05053283#32

theorem decode482 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 482 (imm 6 0 104 .ADDI) := by
  decode_full m b 482 from 0x06800313#32

theorem decode486 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 486 (multiply 7 5 6 mulhuOp) := by
  decode_mul m b 486 from 0x0262b3b3#32 subop 3#3 as mulhuOp

theorem decode490 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 490 (br 7 0 48 .BNE) := by
  decode_full m b 490 from 0x02039863#32

theorem decode494 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 494 (multiply 5 5 6 mulOp) := by
  decode_mul m b 494 from 0x026282b3#32 subop 0#3 as mulOp

theorem decode498 (m : SailMachine) (b : ScalarBoard m) : Dec16 m 498 (cAdd 5 28) := by
  decode_half m b 498 from 0x92f2#16

theorem decode500 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 500 (br 5 28 38 .BLTU) := by
  decode_full m b 500 from 0x03c2e363#32

theorem decode504 (m : SailMachine) (b : ScalarBoard m) : Dec16 m 504 (cMv 28 5) := by
  decode_half m b 504 from 0x8e16#16

theorem decode506 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 506 (imm 5 28 64 .ADDI) := by
  decode_full m b 506 from 0x040e0293#32

theorem decode510 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 510 (br 5 28 28 .BLTU) := by
  decode_full m b 510 from 0x01c2ee63#32

theorem decode514 (m : SailMachine) (b : ScalarBoard m) : Dec16 m 514 (cMv 28 5) := by
  decode_half m b 514 from 0x8e16#16

theorem decode516 (m : SailMachine) (b : ScalarBoard m) : Dec16 m 516 (cLui 6 2) := by
  decode_half m b 516 from 0x6309#16

theorem decode518 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 518 (imm 6 6 (-1920) .ADDI) := by
  decode_full m b 518 from 0x88030313#32

theorem decode522 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 522 (alu 5 28 6 .ADD) := by
  decode_full m b 522 from 0x006e02b3#32

theorem decode526 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 526 (br 5 28 12 .BLTU) := by
  decode_full m b 526 from 0x01c2e663#32

theorem decode530 (m : SailMachine) (b : ScalarBoard m) : Dec32 m 530 (storeSize) := by
  decode_full m b 530 from 0x0055b023#32

theorem decode534 (m : SailMachine) (b : ScalarBoard m) : Dec16 m 534 (cLi 10 0) := by
  decode_half m b 534 from 0x4501#16

theorem decode536 (m : SailMachine) (b : ScalarBoard m) : Dec16 m 536 (returnInst) := by
  decode_half m b 536 from 0x8082#16

theorem decode538 (m : SailMachine) (b : ScalarBoard m) : Dec16 m 538 (cLi 10 4) := by
  decode_half m b 538 from 0x4511#16

theorem decode540 (m : SailMachine) (b : ScalarBoard m) : Dec16 m 540 (returnInst) := by
  decode_half m b 540 from 0x8082#16

end Lantern.Proofs.RISCV64.lantern_node_size
