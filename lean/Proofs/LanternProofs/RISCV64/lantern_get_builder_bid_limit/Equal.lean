import LanternProofs.RISCV64.lantern_sha256_short.Equal
import LanternReference.GetBuilderBidLimit
import LanternModels.RISCV64.lantern_get_builder_bid_limitImage
import LanternProofs.RISCV64.lantern_get_pending_balance_to_withdraw_for_builder.Equal

/-!
The Gloas builder bid-limit wrapper executes the linked pending-balance helper.
The proof checks the signed call, all scalar return paths, the declared memory
and register guarantees, and ordered observations of each real Sail run.
-/

namespace Lantern.RISCV64.lantern_get_builder_bid_limit

open Lantern.Models Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_get_builder_bid_limit
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 100000
open Lantern.Reference (Memory Within)

abbrev objectBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

def callOffset (_ : Preset) : Nat := 0x10

def overflowOffset : Preset → Nat
  | .mainnet => 0x6a
  | .minimal => 0x66

def joinOffset : Preset → Nat
  | .mainnet => 0x56
  | .minimal => 0x52

/-- The two positive local branch relocations in the Gloas caller. -/
def localRelocations (p : Preset) : List (Nat × Nat × Bool) :=
  [(0x18, overflowOffset p, true), (joinOffset p - 6, joinOffset p, false)]

def rawWord (b : ByteArray) (off width : Nat) : Nat :=
  ((List.range width).map fun i => (b[off + i]?.getD 0).toNat <<< (i * 8)).foldl (· ||| ·) 0

/-- B-type immediate bits, without touching the funct3, operand or opcode bits. -/
def branchBits (imm : Nat) : Nat :=
  ((imm >>> 12) &&& 1) <<< 31 ||| ((imm >>> 5) &&& 0x3f) <<< 25 |||
  ((imm >>> 1) &&& 0xf) <<< 8 ||| ((imm >>> 11) &&& 1) <<< 7

/-- CB-format immediate bits for C.BNEZ. -/
def compressedBranchBits (imm : Nat) : Nat :=
  ((imm >>> 8) &&& 1) <<< 12 ||| ((imm >>> 3) &&& 3) <<< 10 |||
  ((imm >>> 6) &&& 3) <<< 5 ||| ((imm >>> 1) &&& 3) <<< 3 ||| ((imm >>> 5) &&& 1) <<< 2

def localWord (p : Preset) (site target : Nat) (compressed : Bool) : Nat :=
  if compressed then
    (rawWord (objectBytes p) site 2 &&& 0xe383) ||| compressedBranchBits (target - site)
  else
    (rawWord (objectBytes p) site 4 &&& 0x01fff07f) ||| branchBits (target - site)

structure Placement where
  caller : Addr
  callee : Addr
  upperImmediate : BitVec 20
  lowerImmediate : BitVec 12

/-- The paired signed immediates add up to the aligned callee symbol, whose low
bit JALR clears during execution. -/
def Placement.CallReach (l : Placement) (p : Preset) : Prop :=
  l.caller + BitVec.ofNat 64 (callOffset p) + (l.upperImmediate ++ 0#12).signExtend 64 +
    l.lowerImmediate.signExtend 64 = l.callee

def fetchBytes (p : Preset) : Nat := (objectBytes p).size + 2

def Placement.Valid (l : Placement) (p : Preset) : Prop :=
  RAMWindow l.caller (fetchBytes p) ∧ RAMWindow l.callee (lantern_get_pending_balance_to_withdraw_for_builder.fetchTextBytes p) ∧
  l.caller.toNat % 4 = 0 ∧ l.callee.toNat % 4 = 0 ∧
  (l.callee.toNat + lantern_get_pending_balance_to_withdraw_for_builder.fetchTextBytes p ≤ l.caller.toNat ∨
    l.caller.toNat + fetchBytes p ≤ l.callee.toNat) ∧ l.CallReach p

/-- Patch only the AUIPC/JALR relocation and internal conditional branches. -/
def linkedByte (p : Preset) (hi : BitVec 20) (lo : BitVec 12) (i : Nat) : BitVec 8 :=
  let site := callOffset p
  if site ≤ i && i < site + 4 then
    (hi ++ 0x097#12).extractLsb' (8 * (i - site)) 8
  else if site + 4 ≤ i && i < site + 8 then
    (lo ++ 0x080e7#20).extractLsb' (8 * (i - site - 4)) 8
  else
    match (localRelocations p).find? (fun (start, _, isCompressed) =>
      start ≤ i && i < start + (if isCompressed then 2 else 4)) with
    | some (start, target, isCompressed) =>
        BitVec.ofNat 8 (localWord p start target isCompressed >>> (8 * (i - start)))
    | none => BitVec.ofNat 8 ((objectBytes p)[i]?.getD 0).toNat

/-- The final fetch can include a halfword following the body's symbol extent.
Its loaded value is unconstrained and is not part of a reachable instruction. -/
def CallerCodePlaced (l : Placement) (p : Preset) (mem : Memory) : Prop :=
  ∀ i < (objectBytes p).size, mem (l.caller + BitVec.ofNat 64 i) =
    linkedByte p l.upperImmediate l.lowerImmediate i

namespace Ins

abbrev c (i : instruction_C) : instruction := .Make_instruction_C i
abbrev sdsp (imm : BitVec 6) (src : Reg) : instruction := c (.C_SDSP (imm, .Regidx src))
abbrev ldsp (imm : BitVec 6) (dst : Reg) : instruction := c (.C_LDSP (imm, .Regidx dst))
abbrev cadd (dst src : Reg) : instruction := c (.C_ADD (.Regidx dst, .Regidx src))
abbrev li (imm : BitVec 6) (dst : Reg) : instruction := c (.C_LI (imm, .Regidx dst))

abbrev ld (imm : BitVec 12) (base dst : Reg) : instruction :=
  .Make_instruction_L (.LOAD (imm, .Regidx base, .Regidx dst, false, 8))
abbrev sd (imm : BitVec 12) (base src : Reg) : instruction :=
  .Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 8))
abbrev lui (imm : BitVec 20) (dst : Reg) : instruction :=
  .Make_instruction_U (.UTYPE (imm, .Regidx dst, .LUI))
abbrev addi (imm : BitVec 12) (src dst : Reg) : instruction :=
  .Make_instruction_I (.ITYPE (imm, .Regidx src, .Regidx dst, .ADDI))
abbrev aluR (op : rop) (x y dst : Reg) : instruction :=
  .Make_instruction_R (.RTYPE (.Regidx y, .Regidx x, .Regidx dst, op))
abbrev mulOp : mul_op := { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }
abbrev mul : instruction := .Make_instruction_M (.MUL (.Regidx 28#5, .Regidx 6#5, .Regidx 6#5, mulOp))
abbrev divu : instruction := .Make_instruction_D (.DIV (.Regidx 28#5, .Regidx 29#5, .Regidx 11#5, true))
abbrev bge : instruction := .Make_instruction_B (.BTYPE (6#13, .Regidx 28#5, .Regidx 7#5, .BGEU))

abbrev clui : instruction := .Make_instruction_C (.C_LUI (3#6, .Regidx 17#5))

abbrev load (imm : BitVec 12) (base dst : Reg) : instruction :=
  .Make_instruction_L (.LOAD (imm, .Regidx base, .Regidx dst, false, 8))
abbrev store (imm : BitVec 12) (base src : Reg) : instruction :=
  .Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 8))
abbrev aluI (op : iop) (imm : BitVec 12) (src dst : Reg) : instruction :=
  .Make_instruction_I (.ITYPE (imm, .Regidx src, .Regidx dst, op))
abbrev mulRegs (x y dst : Reg) : instruction := .Make_instruction_M (.MUL (.Regidx y, .Regidx x, .Regidx dst, mulOp))
abbrev branch (op : bop) (imm : BitVec 13) (x y : Reg) : instruction :=
  .Make_instruction_B (.BTYPE (imm, .Regidx y, .Regidx x, op))
abbrev cbnez (imm : BitVec 8) : instruction := .Make_instruction_C (.C_BNEZ (imm, .Cregidx 2#3))

abbrev mv (dst src : Reg) : instruction := c (.C_MV (.Regidx dst, .Regidx src))


end Ins

open Ins

inductive Encoding
  | half (raw : BitVec 16) (ins : instruction)
  | word (raw : BitVec 32) (ins : instruction)

def Encoding.width : Encoding → Nat
  | .half .. => 2
  | .word .. => 4

def Encoding.ins : Encoding → instruction
  | .half _ i | .word _ i => i

def Encoding.Decodes (e : Encoding) (m : SailMachine) : Prop :=
  match e with
  | .half w i => (ext_decode_compressed w).run m = .ok i m
  | .word w i => (ext_decode w).run m = .ok i m

abbrev linkedHalf (l : Placement) (p : Preset) (off : Nat) : BitVec 16 :=
  (linkedByte p l.upperImmediate l.lowerImmediate (off + 1)).append
    (linkedByte p l.upperImmediate l.lowerImmediate off)

abbrev linkedWord (l : Placement) (p : Preset) (off : Nat) : BitVec 32 :=
  (((linkedByte p l.upperImmediate l.lowerImmediate (off + 3)).append
    (linkedByte p l.upperImmediate l.lowerImmediate (off + 2))).append
    (linkedByte p l.upperImmediate l.lowerImmediate (off + 1))).append
    (linkedByte p l.upperImmediate l.lowerImmediate off)

def Encoding.bytes (e : Encoding) (l : Placement) (p : Preset) (off : Nat) : Prop :=
  match e with
  | .half raw _ => linkedHalf l p off = raw
  | .word raw _ => linkedWord l p off = raw ∧ linkedHalf l p off = raw.extractLsb' 0 16

def Encoding.hasWidth (e : Encoding) : Prop :=
  match e with
  | .half raw _ => isRVC raw = true
  | .word raw _ => isRVC (raw.extractLsb' 0 16) = false

structure Encoding.At (e : Encoding) (p : Preset) (off : Nat) : Prop where
  even : off % 2 = 0
  fits : off + e.width ≤ (objectBytes p).size
  width : e.hasWidth
  bytes : ∀ l, e.bytes l p off
  decode : ∀ m, ScalarBoard m → e.Decodes m

inductive Site
  | allocate
  | saveReturn
  | saveState
  | saveOut
  | loadIndex
  | saveIndex
  | indexArgument
  | outArgument
  | callStatus
  | restoreState
  | restoreIndex
  | countUpper
  | countLower
  | countAddress
  | countLoad
  | partUpper
  | partLower
  | partAddress
  | partLoad
  | buildersAddress
  | stride
  | indexOffset
  | builderAddress
  | balance
  | pending
  | subtract
  | saturation
  | floorZero
  | unitUpper
  | unitLower
  | divide
  | restoreOut
  | writeOut
  | success
  | restoreReturn
  | deallocate
  | returned
  deriving DecidableEq

def Site.offset : Preset → Site → Nat
  | _, .allocate => 0x00
  | _, .saveReturn => 0x02
  | _, .saveState => 0x04
  | _, .saveOut => 0x06
  | _, .loadIndex => 0x08
  | _, .saveIndex => 0x0a
  | _, .indexArgument => 0x0c
  | _, .outArgument => 0x0e
  | _, .callStatus => 0x18
  | _, .restoreState => 0x1a
  | _, .restoreIndex => 0x1c
  | _, .countUpper => 0x1e
  | .mainnet, .countLower => 0x22
  | .minimal, .countLower => 0x20
  | .mainnet, .countAddress => 0x26
  | .minimal, .countAddress => 0x24
  | .mainnet, .countLoad => 0x28
  | .minimal, .countLoad => 0x26
  | .mainnet, .partUpper => 0x2c
  | .minimal, .partUpper => 0x2a
  | .mainnet, .partLower => 0x30
  | .minimal, .partLower => 0x2c
  | .mainnet, .partAddress => 0x34
  | .minimal, .partAddress => 0x30
  | .mainnet, .partLoad => 0x36
  | .minimal, .partLoad => 0x32
  | .mainnet, .buildersAddress => 0x3a
  | .minimal, .buildersAddress => 0x36
  | .mainnet, .stride => 0x3c
  | .minimal, .stride => 0x38
  | .mainnet, .indexOffset => 0x40
  | .minimal, .indexOffset => 0x3c
  | .mainnet, .builderAddress => 0x44
  | .minimal, .builderAddress => 0x40
  | .mainnet, .balance => 0x46
  | .minimal, .balance => 0x42
  | .mainnet, .pending => 0x4a
  | .minimal, .pending => 0x46
  | .mainnet, .subtract => 0x4c
  | .minimal, .subtract => 0x48
  | .mainnet, .saturation => 0x50
  | .minimal, .saturation => 0x4c
  | .mainnet, .floorZero => 0x54
  | .minimal, .floorZero => 0x50
  | .mainnet, .unitUpper => 0x56
  | .minimal, .unitUpper => 0x52
  | .mainnet, .unitLower => 0x5a
  | .minimal, .unitLower => 0x56
  | .mainnet, .divide => 0x5e
  | .minimal, .divide => 0x5a
  | .mainnet, .restoreOut => 0x62
  | .minimal, .restoreOut => 0x5e
  | .mainnet, .writeOut => 0x64
  | .minimal, .writeOut => 0x60
  | .mainnet, .success => 0x68
  | .minimal, .success => 0x64
  | .mainnet, .restoreReturn => 0x6a
  | .minimal, .restoreReturn => 0x66
  | .mainnet, .deallocate => 0x6c
  | .minimal, .deallocate => 0x68
  | .mainnet, .returned => 0x6e
  | .minimal, .returned => 0x6a

def Site.encoding : Preset → Site → Encoding
  | _, .allocate => .half 0x7179#16 (c (.C_ADDI16SP 61#6))
  | _, .saveReturn => .half 0xf006#16 (sdsp 4#6 1#5)
  | _, .saveState => .half 0xe82a#16 (sdsp 2#6 10#5)
  | _, .saveOut => .half 0xec32#16 (sdsp 3#6 12#5)
  | _, .loadIndex => .half 0x618c#16 (c (.C_LD (0#5, .Cregidx 3#3, .Cregidx 3#3)))
  | _, .saveIndex => .half 0xe02e#16 (sdsp 0#6 11#5)
  | _, .indexArgument => .half 0x858a#16 (c (.C_MV (.Regidx 11#5, .Regidx 2#5)))
  | _, .outArgument => .half 0x30#16 (c (.C_ADDI4SPN (.Cregidx 4#3, 2#8)))
  | .mainnet, .callStatus => .half 0xe929#16 (c (.C_BNEZ (0x29#8, .Cregidx 2#3)))
  | .minimal, .callStatus => .half 0xe539#16 (c (.C_BNEZ (0x27#8, .Cregidx 2#3)))
  | _, .restoreState => .half 0x62c2#16 (ldsp 2#6 5#5)
  | _, .restoreIndex => .half 0x6302#16 (ldsp 0#6 6#5)
  | .mainnet, .countUpper => .word 0x29c8b7#32 (lui 0x29c#20 17#5)
  | .minimal, .countUpper => .half 0x688d#16 (c (.C_LUI (3#6, .Regidx 17#5)))
  | .mainnet, .countLower => .word 0x50088893#32 (addi 0x500#12 17#5 17#5)
  | .minimal, .countLower => .word 0x98088893#32 (addi 0x980#12 17#5 17#5)
  | _, .countAddress => .half 0x9896#16 (cadd 17#5 5#5)
  | _, .countLoad => .word 0x8be03#32 (ld 0#12 17#5 28#5)
  | .mainnet, .partUpper => .word 0x29c8b7#32 (lui 0x29c#20 17#5)
  | .minimal, .partUpper => .half 0x688d#16 (c (.C_LUI (3#6, .Regidx 17#5)))
  | .mainnet, .partLower => .word 0x4f888893#32 (addi 0x4f8#12 17#5 17#5)
  | .minimal, .partLower => .word 0x97888893#32 (addi 0x978#12 17#5 17#5)
  | _, .partAddress => .half 0x9896#16 (cadd 17#5 5#5)
  | _, .partLoad => .word 0x8b383#32 (ld 0#12 17#5 7#5)
  | _, .buildersAddress => .half 0x9396#16 (cadd 7#5 5#5)
  | _, .stride => .word 0x6000e13#32 (addi 96#12 0#5 28#5)
  | _, .indexOffset => .word 0x3c30333#32 (mul)
  | _, .builderAddress => .half 0x939a#16 (cadd 7#5 6#5)
  | _, .balance => .word 0x483b383#32 (ld 0x48#12 7#5 7#5)
  | _, .pending => .half 0x6e22#16 (ldsp 1#6 28#5)
  | _, .subtract => .word 0x41c38eb3#32 (aluR .SUB 7#5 28#5 29#5)
  | _, .saturation => .word 0x1c3f363#32 (bge)
  | _, .floorZero => .half 0x4e81#16 (li 0#6 29#5)
  | _, .unitUpper => .word 0x3b9ade37#32 (lui 0x3b9ad#20 28#5)
  | _, .unitLower => .word 0xa00e0e13#32 (addi 0xa00#12 28#5 28#5)
  | _, .divide => .word 0x3ced5b3#32 (divu)
  | _, .restoreOut => .half 0x62e2#16 (ldsp 3#6 5#5)
  | _, .writeOut => .word 0xb2b023#32 (sd 0#12 5#5 11#5)
  | _, .success => .half 0x4501#16 (li 0#6 10#5)
  | _, .restoreReturn => .half 0x7082#16 (ldsp 4#6 1#5)
  | _, .deallocate => .half 0x6145#16 (c (.C_ADDI16SP 3#6))
  | _, .returned => .half 0x8082#16 (c (.C_JR (.Regidx 1#5)))

private theorem runM (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  rw [currentlyEnabled.eq_def]
  simp [hartSupports, run_andM, run_map, run_readRegister m b.misa]
  rfl

private theorem registerNotZero (n : Reg) : ((.Regidx n : regidx) != zreg) = (n != 0#5) := rfl
private theorem registerNotSp (n : Reg) : ((.Regidx n : regidx) != sp) = (n != 2#5) := rfl

set_option maxHeartbeats 3500000 in
private theorem encodeFits (p : Preset) (site : Site) :
    site.offset p % 2 = 0 ∧ site.offset p + (site.encoding p).width ≤ (objectBytes p).size ∧
    (site.encoding p).hasWidth := by
  cases p <;> cases site
  all_goals
    simp only [Site.encoding, Site.offset, Encoding.width, Encoding.hasWidth]
    decide +kernel

set_option maxHeartbeats 3500000 in
private theorem encodeBytes (p : Preset) (site : Site) (l : Placement) :
    (site.encoding p).bytes l p (site.offset p) := by
  cases p <;> cases site
  all_goals
    simp (disch := decide) only [Site.encoding, Site.offset, Encoding.bytes, linkedHalf,
      linkedWord, linkedByte, callOffset, ite_eq_right]
    decide +kernel

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
private theorem decode_7179 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.half 0x7179#16 (c (.C_ADDI16SP 61#6))).Decodes m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
private theorem decode_f006 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.half 0xf006#16 (sdsp 4#6 1#5)).Decodes m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
private theorem decode_e82a (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.half 0xe82a#16 (sdsp 2#6 10#5)).Decodes m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
private theorem decode_ec32 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.half 0xec32#16 (sdsp 3#6 12#5)).Decodes m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
private theorem decode_618c (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.half 0x618c#16 (c (.C_LD (0#5, .Cregidx 3#3, .Cregidx 3#3)))).Decodes m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
private theorem decode_e02e (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.half 0xe02e#16 (sdsp 0#6 11#5)).Decodes m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
private theorem decode_858a (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.half 0x858a#16 (c (.C_MV (.Regidx 11#5, .Regidx 2#5)))).Decodes m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
private theorem decode_30 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.half 0x30#16 (c (.C_ADDI4SPN (.Cregidx 4#3, 2#8)))).Decodes m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
private theorem decode_e929 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.half 0xe929#16 (c (.C_BNEZ (0x29#8, .Cregidx 2#3)))).Decodes m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
private theorem decode_e539 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.half 0xe539#16 (c (.C_BNEZ (0x27#8, .Cregidx 2#3)))).Decodes m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
private theorem decode_62c2 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.half 0x62c2#16 (ldsp 2#6 5#5)).Decodes m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
private theorem decode_6302 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.half 0x6302#16 (ldsp 0#6 6#5)).Decodes m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
private theorem decode_29c8b7 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.word 0x29c8b7#32 (lui 0x29c#20 17#5)).Decodes m := by
  change (ext_decode _).run m = _
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
private theorem decode_688d (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.half 0x688d#16 (c (.C_LUI (3#6, .Regidx 17#5)))).Decodes m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
private theorem decode_50088893 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.word 0x50088893#32 (addi 0x500#12 17#5 17#5)).Decodes m := by
  change (ext_decode _).run m = _
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
private theorem decode_98088893 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.word 0x98088893#32 (addi 0x980#12 17#5 17#5)).Decodes m := by
  change (ext_decode _).run m = _
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
private theorem decode_9896 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.half 0x9896#16 (cadd 17#5 5#5)).Decodes m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
private theorem decode_8be03 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.word 0x8be03#32 (ld 0#12 17#5 28#5)).Decodes m := by
  change (ext_decode _).run m = _
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
private theorem decode_4f888893 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.word 0x4f888893#32 (addi 0x4f8#12 17#5 17#5)).Decodes m := by
  change (ext_decode _).run m = _
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
private theorem decode_97888893 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.word 0x97888893#32 (addi 0x978#12 17#5 17#5)).Decodes m := by
  change (ext_decode _).run m = _
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
private theorem decode_8b383 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.word 0x8b383#32 (ld 0#12 17#5 7#5)).Decodes m := by
  change (ext_decode _).run m = _
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
private theorem decode_9396 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.half 0x9396#16 (cadd 7#5 5#5)).Decodes m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
private theorem decode_6000e13 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.word 0x6000e13#32 (addi 96#12 0#5 28#5)).Decodes m := by
  change (ext_decode _).run m = _
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
private theorem decode_3c30333 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.word 0x3c30333#32 (mul)).Decodes m := by
  change (ext_decode _).run m = _
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rw [show BitVec.extractLsb' 12 (14 - 12 + 1) (0x03c30333#32 : BitVec 32) = 0#3 from by decide]
  rw [show encdec_mul_op_backwards (0#3 : BitVec 3) = pure Ins.mulOp from rfl]
  simp only [run_pure, run_orM, runM m b, ite_true]
  rfl

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
private theorem decode_939a (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.half 0x939a#16 (cadd 7#5 6#5)).Decodes m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
private theorem decode_483b383 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.word 0x483b383#32 (ld 0x48#12 7#5 7#5)).Decodes m := by
  change (ext_decode _).run m = _
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
private theorem decode_6e22 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.half 0x6e22#16 (ldsp 1#6 28#5)).Decodes m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
private theorem decode_41c38eb3 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.word 0x41c38eb3#32 (aluR .SUB 7#5 28#5 29#5)).Decodes m := by
  change (ext_decode _).run m = _
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
private theorem decode_1c3f363 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.word 0x1c3f363#32 (bge)).Decodes m := by
  change (ext_decode _).run m = _
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
private theorem decode_4e81 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.half 0x4e81#16 (li 0#6 29#5)).Decodes m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
private theorem decode_3b9ade37 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.word 0x3b9ade37#32 (lui 0x3b9ad#20 28#5)).Decodes m := by
  change (ext_decode _).run m = _
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
private theorem decode_a00e0e13 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.word 0xa00e0e13#32 (addi 0xa00#12 28#5 28#5)).Decodes m := by
  change (ext_decode _).run m = _
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
private theorem decode_3ced5b3 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.word 0x3ced5b3#32 (divu)).Decodes m := by
  change (ext_decode _).run m = _
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  simp only [run_pure, run_orM, runM m b, ite_true]
  rfl

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
private theorem decode_62e2 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.half 0x62e2#16 (ldsp 3#6 5#5)).Decodes m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
private theorem decode_b2b023 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.word 0xb2b023#32 (sd 0#12 5#5 11#5)).Decodes m := by
  change (ext_decode _).run m = _
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
private theorem decode_4501 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.half 0x4501#16 (li 0#6 10#5)).Decodes m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
private theorem decode_7082 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.half 0x7082#16 (ldsp 4#6 1#5)).Decodes m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
private theorem decode_6145 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.half 0x6145#16 (c (.C_ADDI16SP 3#6))).Decodes m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
private theorem decode_8082 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.half 0x8082#16 (c (.C_JR (.Regidx 1#5)))).Decodes m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
private theorem encodeDecodes (p : Preset) (site : Site) (m : SailMachine) (b : ScalarBoard m) :
    (site.encoding p).Decodes m := by
  cases p <;> cases site <;> simp only [Site.encoding,
    decode_7179 m b, decode_f006 m b, decode_e82a m b, decode_ec32 m b,
    decode_618c m b, decode_e02e m b, decode_858a m b, decode_30 m b,
    decode_e929 m b, decode_e539 m b, decode_62c2 m b, decode_6302 m b,
    decode_29c8b7 m b, decode_688d m b, decode_50088893 m b, decode_98088893 m b,
    decode_9896 m b, decode_8be03 m b, decode_4f888893 m b, decode_97888893 m b,
    decode_8b383 m b, decode_9396 m b, decode_6000e13 m b, decode_3c30333 m b,
    decode_939a m b, decode_483b383 m b, decode_6e22 m b, decode_41c38eb3 m b,
    decode_1c3f363 m b, decode_4e81 m b, decode_3b9ade37 m b, decode_a00e0e13 m b,
    decode_3ced5b3 m b, decode_62e2 m b, decode_b2b023 m b, decode_4501 m b,
    decode_7082 m b, decode_6145 m b, decode_8082 m b]

theorem Site.checked (p : Preset) (site : Site) : (site.encoding p).At p (site.offset p) :=
  ⟨(encodeFits p site).1, (encodeFits p site).2.1, (encodeFits p site).2.2,
    encodeBytes p site, encodeDecodes p site⟩


def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_ADDI16SP off) =>
      cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + (off +++ 0#4).signExtend 64)
  | .Make_instruction_C (.C_ADDI4SPN (.Cregidx rd, imm)) =>
      cpuPut (cpuAdvance s 2) (rd.zeroExtend 5 + 8#5) (s.reg 2#5 + (imm +++ 0#2).zeroExtend 64)
  | .Make_instruction_C (.C_SDSP (off, .Regidx r)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + (off +++ 0#3).zeroExtend 64) (s.reg r) }
  | .Make_instruction_C (.C_LDSP (off, .Regidx r)) =>
      cpuPut (cpuAdvance s 2) r (read64Mem s.mem (s.reg 2#5 + (off +++ 0#3).zeroExtend 64))
  | .Make_instruction_C (.C_LD (off, .Cregidx rs, .Cregidx rd)) =>
      cpuPut (cpuAdvance s 2) (rd.zeroExtend 5 + 8#5)
        (read64Mem s.mem (s.reg (rs.zeroExtend 5 + 8#5) + (off +++ 0#3).zeroExtend 64))
  | .Make_instruction_C (.C_MV (.Regidx dst, .Regidx src)) =>
      cpuPut (cpuAdvance s 2) dst (s.reg src)
  | .Make_instruction_U (.UTYPE (hi, .Regidx rd, .AUIPC)) =>
      cpuPut (cpuAdvance s 4) rd (s.pc + (hi +++ 0#12).signExtend 64)
  | .Make_instruction_J (.JALR (lo, .Regidx x, .Regidx rd)) =>
      { cpuPut s rd (cpuAdvance s 4).pc with pc := Sail.BitVec.update (s.reg x + lo.signExtend 64) 0 0#1 }
  | .Make_instruction_C (.C_JR (.Regidx src)) =>
      { s with pc := s.reg src &&& ~~~(1 : Addr) }
  | .Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)) =>
      cpuPut (cpuAdvance s 4) rd ((imm +++ 0#12).signExtend 64)
  | .Make_instruction_C (.C_LUI (3#6, .Regidx 17#5)) =>
      cpuPut (cpuAdvance s 2) 17#5 0x3000#64
  | .Make_instruction_S (.STORE (imm12, .Regidx rs2, .Regidx rs1, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg rs1 + imm12.signExtend 64) (s.reg rs2) }
  | .Make_instruction_I (.ITYPE (imm12, .Regidx rs1, .Regidx rd, .ADDI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + imm12.signExtend 64)
  | .Make_instruction_I (.ITYPE (imm12, .Regidx rs1, .Regidx rd, .XORI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 ^^^ imm12.signExtend 64)
  | .Make_instruction_C (.C_ADD (.Regidx rsd, .Regidx rs2)) =>
      cpuPut (cpuAdvance s 2) rsd (s.reg rsd + s.reg rs2)
  | .Make_instruction_L (.LOAD (imm12, .Regidx rs1, .Regidx rd, false, 8)) =>
      cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg rs1 + imm12.signExtend 64))
  | .Make_instruction_C (.C_LI (imm6, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (imm6.signExtend 64)
  | .Make_instruction_B (.BTYPE (imm13, .Regidx rs2, .Regidx rs1, .BGEU)) =>
      { s with pc := if (s.reg rs2).toNat ≤ (s.reg rs1).toNat then s.pc + imm13.signExtend 64 else (cpuAdvance s 4).pc }
  | .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .ADD)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + s.reg rs2)
  | .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .SUB)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 - s.reg rs2)
  | .Make_instruction_M (.MUL (.Regidx rs2, .Regidx rs1, .Regidx rd,
      { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed })) =>
      cpuPut (cpuAdvance s 4) rd (BitVec.ofNat 64 (((s.reg rs1).toNat * (s.reg rs2).toNat) % 2 ^ 64))
  | .Make_instruction_C (.C_BNEZ (imm8, .Cregidx cr)) =>
      { s with pc := if s.reg (8#5 + cr.zeroExtend 5) ≠ 0#64
          then s.pc + (imm8 +++ 0#1).signExtend 64 else (cpuAdvance s 2).pc }
  | .Make_instruction_D (.DIV (.Regidx rhs, .Regidx lhs, .Regidx dst, true)) =>
      cpuPut (cpuAdvance s 4) dst (BitVec.ofNat 64 ((s.reg lhs).toNat / (s.reg rhs).toNat))
  | _ => s

private theorem retireKeepsSystem {readable : Addr → Nat → Bool} {m m' mid : SailMachine} {s : CPU}
    {n : Nat} {i : instruction} {target : Addr} (h : StateAgrees readable m s)
    (he : (executeSupported i).run (setNextPC m (cpuAdvance s n).pc) =
      .ok (.Retire_Success ()) mid)
    (hn : mid.regs.get? .nextPC = some target)
    (hr : (retireScalar n i).run m = .ok true m')
    (hs : SystemRegistersAgree m mid) : SystemRegistersAgree m m' := by
  have hfinal : (retireScalar n i).run m = .ok true (setPC mid target) := by
    simp only [retireScalar, run_bind, run_get_arch_pc m s h.regs, run_set_next_pc, ← cpuAdvance_pc,
      he, run_pure]
    rw [run_tick_pc mid target hn]
  rw [hr] at hfinal
  have hm := (EStateM.Result.ok.inj hfinal).2
  exact hm.symm ▸ hs.trans (SystemRegistersAgree.setPC mid target)

private theorem retireExpandedKeepsSystem {readable : Addr → Nat → Bool} {m m' mid : SailMachine}
    {s : CPU} {n : Nat} {i expanded : instruction} {target : Addr} (h : StateAgrees readable m s)
    (hx : (executeSupported i).run (setNextPC m (cpuAdvance s n).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s n).pc))
    (he : (executeSupported expanded).run (setNextPC m (cpuAdvance s n).pc) =
      .ok (.Retire_Success ()) mid)
    (hn : mid.regs.get? .nextPC = some target)
    (hr : (retireScalar n i).run m = .ok true m')
    (hs : SystemRegistersAgree m mid) : SystemRegistersAgree m m' := by
  have hfinal : (retireScalar n i).run m = .ok true (setPC mid target) := by
    simp only [retireScalar, run_bind, run_get_arch_pc m s h.regs, run_set_next_pc, ← cpuAdvance_pc,
      hx, he, run_pure]
    rw [run_tick_pc mid target hn]
  rw [hr] at hfinal
  have hm := (EStateM.Result.ok.inj hfinal).2
  exact hm.symm ▸ hs.trans (SystemRegistersAgree.setPC mid target)

private theorem retireGprKeepsSystem {readable : Addr → Nat → Bool} {m m' : SailMachine}
    {s : CPU} {n : Nat} {i : instruction} {dst : Reg} {value : Addr} (h : StateAgrees readable m s)
    (he : (executeSupported i).run (setNextPC m (cpuAdvance s n).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s n).pc) dst value))
    (hr : (retireScalar n i).run m = .ok true m') : SystemRegistersAgree m m' :=
  retireKeepsSystem h he (by rw [lookup_writeGpr_nextPC, lookup_setNextPC]) hr
    ((SystemRegistersAgree.setNextPC m _).trans (SystemRegistersAgree.writeGpr _ dst value))

private theorem retireExpandedGprKeepsSystem {readable : Addr → Nat → Bool} {m m' : SailMachine}
    {s : CPU} {n : Nat} {i expanded : instruction} {dst : Reg} {value : Addr}
    (h : StateAgrees readable m s)
    (hx : (executeSupported i).run (setNextPC m (cpuAdvance s n).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s n).pc))
    (he : (executeSupported expanded).run (setNextPC m (cpuAdvance s n).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s n).pc) dst value))
    (hr : (retireScalar n i).run m = .ok true m') : SystemRegistersAgree m m' :=
  retireExpandedKeepsSystem h hx he (by rw [lookup_writeGpr_nextPC, lookup_setNextPC]) hr
    ((SystemRegistersAgree.setNextPC m _).trans (SystemRegistersAgree.writeGpr _ dst value))

private theorem retireGpr (m : SailMachine) (s : CPU) (agree : StateAgrees ramWindowPred m s)
    (board : ScalarBoard m) (n : Nat) (i : instruction) (dst : Reg) (value : Addr)
    (he : (executeSupported i).run (setNextPC m (cpuAdvance s n).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s n).pc) dst value)) :
    ∃ m', (retireScalar n i).run m = .ok true m' ∧ ScalarBoard m' ∧
      StateAgrees ramWindowPred m' (cpuPut (cpuAdvance s n) dst value) ∧ SystemRegistersAgree m m' := by
  obtain ⟨m', hr, hb, ha⟩ := retire_gpr m s agree board n i dst value he
  exact ⟨m', hr, hb, ha, retireGprKeepsSystem agree he hr⟩

private theorem retireExpandedGpr (m : SailMachine) (s : CPU) (agree : StateAgrees ramWindowPred m s)
    (board : ScalarBoard m) (n : Nat) (i expanded : instruction) (dst : Reg) (value : Addr)
    (hx : (executeSupported i).run (setNextPC m (cpuAdvance s n).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s n).pc))
    (he : (executeSupported expanded).run (setNextPC m (cpuAdvance s n).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s n).pc) dst value)) :
    ∃ m', (retireScalar n i).run m = .ok true m' ∧ ScalarBoard m' ∧
      StateAgrees ramWindowPred m' (cpuPut (cpuAdvance s n) dst value) ∧ SystemRegistersAgree m m' := by
  obtain ⟨m', hr, hb, ha⟩ := retire_gpr_expanded m s agree board n i expanded dst value hx he
  exact ⟨m', hr, hb, ha, retireExpandedGprKeepsSystem agree hx he hr⟩


open Lantern.RISCV64.lantern_sha256_short (decode_AUIPC decode_JALR retire_jalr)

private abbrev auipc (hi : BitVec 20) : instruction :=
  .Make_instruction_U (.UTYPE (hi, .Regidx 1#5, .AUIPC))

private abbrev jalr (lo : BitVec 12) : instruction :=
  .Make_instruction_J (.JALR (lo, .Regidx 1#5, .Regidx 1#5))

private theorem wordFromBytes (w : BitVec 32) :
    (((w.extractLsb' 24 8).append (w.extractLsb' 16 8)).append
      (w.extractLsb' 8 8)).append (w.extractLsb' 0 8) = w := by
  have h24 : (w.extractLsb' 24 8).append (w.extractLsb' 16 8) = w.extractLsb' 16 16 :=
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 24 = 16 + 8)
  have h16 : (w.extractLsb' 16 16).append (w.extractLsb' 8 8) = w.extractLsb' 8 24 :=
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 16 = 8 + 8)
  have h8 : (w.extractLsb' 8 24).append (w.extractLsb' 0 8) = w.extractLsb' 0 32 :=
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 8 = 0 + 8)
  rw [h24, h16, h8, BitVec.extractLsb'_eq_self]

private theorem fullWidth {n k : Nat} (hi : BitVec n) (lo : BitVec k)
    (hk : 2 ≤ k) (hop : lo.extractLsb' 0 2 = 3#2) :
    isRVC (((hi ++ lo).extractLsb' 8 8) ++ ((hi ++ lo).extractLsb' 0 8)) = false := by
  have hbits : (((hi ++ lo).extractLsb' 8 8) ++ ((hi ++ lo).extractLsb' 0 8)).extractLsb' 0 2 = 3#2 := by
    rw [BitVec.extractLsb'_append_eq_of_add_le (by decide : 0 + 2 ≤ 8),
      BitVec.extractLsb'_extractLsb'_of_le (by decide : 0 + 2 ≤ 8),
      BitVec.extractLsb'_append_eq_of_add_le hk, hop]
  dsimp only [isRVC, Functions.not, Sail.BitVec.extractLsb, BitVec.extractLsb]
  change (!(BitVec.extractLsb' 0 2 _ == 3#2)) = false
  rw [hbits]
  rfl

private theorem readAuipc (l : Placement) (p : Preset) (s : CPU)
    (hload : CallerCodePlaced l p s.mem) :
    readValue s.mem (l.caller + BitVec.ofNat 64 (callOffset p)) 4 =
        l.upperImmediate ++ 0x097#12 ∧
      isRVC (readValue s.mem (l.caller + BitVec.ofNat 64 (callOffset p)) 2) = false := by
  constructor
  · have hsz : (callOffset p) + 3 < (objectBytes p).size := by cases p <;> decide
    rw [readValue_code_4 s l.caller _ _ _ hsz hload]
    cases p <;> exact wordFromBytes (l.upperImmediate ++ 0x097#12)
  · have hsz : (callOffset p) + 1 < (objectBytes p).size := by cases p <;> decide
    rw [readValue_code_2 s l.caller _ _ _ hsz hload]
    cases p <;> exact fullWidth l.upperImmediate 0x097#12 (by decide) (by decide)

private theorem readJalr (l : Placement) (p : Preset) (s : CPU)
    (hload : CallerCodePlaced l p s.mem) :
    readValue s.mem (l.caller + BitVec.ofNat 64 (callOffset p + 4)) 4 =
        l.lowerImmediate ++ 0x080e7#20 ∧
      isRVC (readValue s.mem (l.caller + BitVec.ofNat 64 (callOffset p + 4)) 2) = false := by
  constructor
  · have hsz : (callOffset p + 4) + 3 < (objectBytes p).size := by cases p <;> decide
    rw [readValue_code_4 s l.caller _ _ _ hsz hload]
    cases p <;> exact wordFromBytes (l.lowerImmediate ++ 0x080e7#20)
  · have hsz : (callOffset p + 4) + 1 < (objectBytes p).size := by cases p <;> decide
    rw [readValue_code_2 s l.caller _ _ _ hsz hload]
    cases p <;> exact fullWidth l.lowerImmediate 0x080e7#20 (by decide) (by decide)

theorem step32At {l : Placement} {p : Preset} {m m' : SailMachine} {s : CPU}
    (hp : l.Valid p) (hb : ScalarBoard m) (ha : StateAgrees ramWindowPred m s)
    (off : Nat) (hpc : s.pc = l.caller + BitVec.ofNat 64 off)
    (hoff : off + 4 ≤ fetchBytes p) (heven : off % 2 = 0)
    (word : BitVec 32) (i : instruction) (hword : readValue s.mem s.pc 4 = word)
    (hbase : isRVC (readValue s.mem s.pc 2) = false)
    (hdec : (ext_decode word).run m = .ok i m)
    (hret : (retireScalar 4 i).run m = .ok true m') : stepScalar.run m = .ok (some i) m' := by
  have hwin := hp.1.offset (k := off) (size := 4) hoff
  have hfit := hp.1.2
  have hmod2 : s.pc.toNat % 2 = 0 := by
    have hbase4 := hp.2.2.1
    rw [hpc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show l.caller.toNat + off < 2 ^ 64 by omega)]
    omega
  refine stepScalar_base m m' s ha hb hmod2 (hpc ▸ hwin)
    (fun _ => by rw [hpc]; exact canReadSpan_of_ramWindow _ _ hwin) ?_ ?_
    word hword hbase i hdec hret
  · intro _
    rw [hpc]
    exact canReadSpan_of_ramWindow _ _ (hp.1.offset (k := off) (size := 2) (by omega))
  · intro _
    rw [hpc, BitVec.add_assoc, show (2#64 : Addr) = BitVec.ofNat 64 2 from rfl,
      ← BitVec.ofNat_add]
    exact canReadSpan_of_ramWindow _ _ (hp.1.offset (k := off + 2) (size := 2) (by omega))

private theorem updateZeroOfEven (v : Addr) (h : v.toNat % 2 = 0) :
    Sail.BitVec.update v 0 0#1 = v := by
  have hz : v[0] = false := by rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [h]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  by_cases he : i = 0
  · subst he; simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', hz]
  · have hm : (18446744073709551614#64 : BitVec 64)[i] = true := by revert hi he; revert i; decide
    simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', hm]

private theorem runLinkedJalr (m : SailMachine) (s : CPU) (h : RegistersAgree m s)
    (board : ScalarBoard m) (imm : BitVec 12) (x d : Reg) (link : Addr)
    (hlink : m.regs.get? .nextPC = some link)
    (even : (s.reg x + imm.signExtend 64).toNat % 2 = 0) :
    (executeSupported (.Make_instruction_J (.JALR (imm, .Regidx x, .Regidx d)))).run m =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (s.reg x + imm.signExtend 64)) d link) := by
  let dest := s.reg x + imm.signExtend 64
  have hz : dest[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat]
    exact Nat.mod_two_eq_zero_iff_testBit_zero.mp even
  have hJump := run_jump_to m dest board.bare (congrArg BitVec.ofBool hz)
  have hcf := run_zicfilp_off m board.bare
  have hElp : (update_elp_state (.Regidx x)).run m = .ok () m := by simp [update_elp_state, hcf]
  change (execute_JALR imm (.Regidx x) (.Regidx d)).run m = _
  unfold execute_JALR
  simp [run_map, hElp, get_next_pc, sign_extend, Sail.BitVec.signExtend,
    run_readGpr _ _ h, run_readRegister _ hlink, updateZeroOfEven _ even, hJump, run_writeGpr, dest]

/-- At the loaded call site, the next two Sail retirements land at the linked
callee and write the caller's actual return PC. Neither instruction uses data memory. -/
theorem linked_call {l : Placement} {p : Preset} {m : SailMachine} {s : CPU}
    (hp : l.Valid p) (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hload : CallerCodePlaced l p s.mem)
    (hpc : s.pc = l.caller + BitVec.ofNat 64 (callOffset p)) :
    ∃ m₁ m₂, let s₁ := cpuStep s (auipc l.upperImmediate)
              let s₂ := cpuStep s₁ (jalr l.lowerImmediate)
      stepScalar.run m = .ok (some (auipc l.upperImmediate)) m₁ ∧
      StateAgrees ramWindowPred m₁ s₁ ∧
      stepScalar.run m₁ = .ok (some (jalr l.lowerImmediate)) m₂ ∧
      ScalarBoard m₂ ∧ StateAgrees ramWindowPred m₂ s₂ ∧
      s₂.pc = l.callee ∧ s₂.reg 1#5 = l.caller + BitVec.ofNat 64 (callOffset p + 8) ∧
      s₂.mem = s.mem ∧ (∀ r ≠ 1#5, s₂.reg r = s.reg r) ∧ SystemRegistersAgree m m₂ := by
  let s₁ := cpuStep s (auipc l.upperImmediate)
  let s₂ := cpuStep s₁ (jalr l.lowerImmediate)
  have exec₁ := run_UTYPE_AUIPC (setNextPC m (cpuAdvance s 4).pc) s (agree.regs.next _) 1#5 l.upperImmediate
  obtain ⟨m₁, hret₁, hb₁, ha₁, hsys₁⟩ := retireGpr m s agree board 4 (auipc l.upperImmediate) 1#5 _ exec₁
  change StateAgrees ramWindowPred m₁ s₁ at ha₁
  have ⟨hw₁, hw₁Base⟩ := readAuipc l p s hload
  have step₁ := step32At hp board agree _ hpc (by cases p <;> decide) (by cases p <;> decide)
    _ _ (hpc ▸ hw₁) (hpc ▸ hw₁Base) (decode_AUIPC m board l.upperImmediate) hret₁
  have hpc₁ : s₁.pc = l.caller + BitVec.ofNat 64 (callOffset p + 4) := by
    simp only [s₁, cpuStep, cpuPut_pc, cpuAdvance_pc, hpc, BitVec.ofNat_add, BitVec.add_assoc]
  have hmem₁ : s₁.mem = s.mem := by simp only [s₁, cpuStep, cpuPut_mem, cpuAdvance_mem]
  have htarget : s₁.reg 1#5 + l.lowerImmediate.signExtend 64 = l.callee := by
    have hreach := hp.2.2.2.2.2
    unfold Placement.CallReach at hreach
    simpa only [s₁, cpuStep, cpuPut_reg, show (1#5 : Reg) ≠ 0 by decide,
      ↓reduceIte, hpc] using hreach
  have heven : (s₁.reg 1#5 + l.lowerImmediate.signExtend 64).toNat % 2 = 0 := by
    have h4 := hp.2.2.2.1
    rw [htarget]; omega
  obtain ⟨m₂, hret₂, hb₂, ha₂⟩ := retire_jalr m₁ s₁ ha₁ hb₁ l.lowerImmediate 1#5 1#5 heven
  have ⟨hw₂, hw₂Base⟩ := readJalr l p s₁ (by rw [hmem₁]; exact hload)
  have step₂ := step32At hp hb₁ ha₁ _ hpc₁ (by cases p <;> decide) (by cases p <;> decide)
    _ _ (hpc₁ ▸ hw₂) (hpc₁ ▸ hw₂Base) (decode_JALR m₁ hb₁ l.lowerImmediate) hret₂
  let link := (cpuAdvance s₁ 4).pc
  let next := setNextPC m₁ link
  let dest := s₁.reg 1#5 + l.lowerImmediate.signExtend 64
  let redirected := setNextPC next dest
  let written := writeGpr redirected 1#5 link
  have hsys₂ : SystemRegistersAgree m₁ m₂ :=
    retireKeepsSystem ha₁
      (runLinkedJalr next s₁ (ha₁.regs.next link) (hb₁.of_system (SystemRegistersAgree.setNextPC m₁ link))
        l.lowerImmediate 1#5 1#5 link (lookup_setNextPC m₁ link) heven)
      (show written.regs.get? .nextPC = some dest by rw [lookup_writeGpr_nextPC, lookup_setNextPC])
      hret₂ (((SystemRegistersAgree.setNextPC m₁ link).trans
        (SystemRegistersAgree.setNextPC next dest)).trans
        (SystemRegistersAgree.writeGpr redirected 1#5 link))
  have hu := updateZeroOfEven _ heven
  refine ⟨m₁, m₂, step₁, ha₁, step₂, hb₂, ?_, ?_, ?_, ?_, ?_, hsys₁.trans hsys₂⟩
  · change StateAgrees ramWindowPred m₂
      { cpuPut s₁ 1#5 (cpuAdvance s₁ 4).pc with
        pc := Sail.BitVec.update (s₁.reg 1#5 + l.lowerImmediate.signExtend 64) 0 0#1 }
    rw [hu]
    exact ha₂
  · change Sail.BitVec.update (s₁.reg 1#5 + l.lowerImmediate.signExtend 64) 0 0#1 = l.callee
    exact hu.trans htarget
  · change (cpuPut s₁ 1#5 (cpuAdvance s₁ 4).pc).reg 1#5 = _
    simp only [cpuPut_reg, show (1#5 : Reg) ≠ 0 by decide, ↓reduceIte, cpuAdvance_pc, hpc₁]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
  · change (cpuPut s₁ 1#5 (cpuAdvance s₁ 4).pc).mem = _
    rw [cpuPut_mem, hmem₁]
  · intro r hr
    change (cpuPut s₁ 1#5 (cpuAdvance s₁ 4).pc).reg r = _
    by_cases hz : r = (0 : Reg)
    · subst r; rfl
    · simp only [cpuPut_reg, hz, hr, ↓reduceIte, s₁, cpuStep, cpuAdvance_reg]

abbrev loadSlot (off : BitVec 6) (r : Reg) : instruction :=
  .Make_instruction_C (.C_LDSP (off, .Regidx r))

abbrev saveSlot (off : BitVec 6) (r : Reg) : instruction :=
  .Make_instruction_C (.C_SDSP (off, .Regidx r))

abbrev adjustFrame (off : BitVec 6) : instruction :=
  .Make_instruction_C (.C_ADDI16SP off)

private theorem readCompressed {l : Placement} {p : Preset} {s : CPU}
    (hp : l.Valid p) (hload : CallerCodePlaced l p s.mem) (off : Nat)
    (hpc : s.pc = l.caller + BitVec.ofNat 64 off) (heven : off % 2 = 0)
    (hwithin : off + 2 ≤ (objectBytes p).size)
    (hw : BitVec 16) (hword : (linkedByte p l.upperImmediate l.lowerImmediate (off + 1)).append
      (linkedByte p l.upperImmediate l.lowerImmediate off) = hw) :
    s.pc.toNat % 2 = 0 ∧ RAMWindow s.pc 2 ∧ RAMWindow s.pc 4 ∧
    readValue s.mem s.pc 2 = hw := by
  have hfetch : off + 4 ≤ fetchBytes p := by unfold fetchBytes; omega
  have hsize : l.caller.toNat + fetchBytes p ≤ 0x100000000 := hp.1.2
  have hbase := hp.2.2.1
  have hoff : off < 2 ^ 64 := by omega
  have hsum : l.caller.toNat + off < 2 ^ 64 := by omega
  rw [hpc]
  refine ⟨?_, hp.1.offset (by omega), hp.1.offset hfetch, ?_⟩
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff, Nat.mod_eq_of_lt hsum]
    omega
  · rw [readValue_code_2 s l.caller _ _ off (by omega) hload, hword]

theorem stepCompressed {l : Placement} {p : Preset} {m m' : SailMachine} {s : CPU}
    (hp : l.Valid p) (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hload : CallerCodePlaced l p s.mem) (off : Nat)
    (hpc : s.pc = l.caller + BitVec.ofNat 64 off) (heven : off % 2 = 0)
    (hwithin : off + 2 ≤ (objectBytes p).size) (hw : BitVec 16)
    (hword : (linkedByte p l.upperImmediate l.lowerImmediate (off + 1)).append
      (linkedByte p l.upperImmediate l.lowerImmediate off) = hw)
    (hc : isRVC hw = true) (i : instruction) (hdec : (ext_decode_compressed hw).run m = .ok i m)
    (hret : (retireScalar 2 i).run m = .ok true m') : stepScalar.run m = .ok (some i) m' := by
  obtain ⟨hal, hr2, hr4, hread⟩ := readCompressed hp hload off hpc heven hwithin hw hword
  exact stepScalar_rvc m m' s agree board hal hr2 (fun _ => hr4)
    (fun _ => canReadSpan_of_ramWindow _ _ hr2) (fun _ => canReadSpan_of_ramWindow _ _ hr4)
    hw hread hc i hdec hret

private theorem stackImm (imm : BitVec 6) :
    ((0#3 : BitVec 3) +++ (imm +++ 0#3)).signExtend 64 = (imm +++ 0#3).zeroExtend 64 := by
  revert imm
  decide +kernel

private theorem zeroExtendSlot (x : BitVec 9) : (zero_extend x : BitVec 12) = 0#3 +++ x := by
  revert x
  decide +kernel

private theorem spReg : sp = .Regidx 2#5 := rfl

/-- Retire a compressed load from the ABI frame, preserving the CPU view of all RAM. -/
theorem retireLoadSlot (m : SailMachine) (s : CPU) (board : ScalarBoard m)
    (agree : StateAgrees ramWindowPred m s) (off : BitVec 6) (r : Reg)
    (hwin : RAMWindow (s.reg 2#5 + (off +++ 0#3).zeroExtend 64) 8)
    (hal : (s.reg 2#5 + (off +++ 0#3).zeroExtend 64).toNat % 8 = 0) :
    ∃ m', (retireScalar 2 (loadSlot off r)).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s (loadSlot off r)) ∧ SystemRegistersAgree m m' := by
  let imm := 0#3 +++ (off +++ 0#3)
  let i := instruction.Make_instruction_L (.LOAD (imm, .Regidx 2#5, .Regidx r, false, 8))
  let next := setNextPC m (cpuAdvance s 2).pc
  have heq : imm.signExtend 64 = (off +++ 0#3).zeroExtend 64 := stackImm off
  have hexpand : (executeSupported (loadSlot off r)).run next = .ok (.ExecuteAs i) next := by
    simp only [executeSupported, executeScalar, spReg, zeroExtendSlot, i, imm]
    rfl
  have hwin' : RAMWindow (s.reg 2#5 + imm.signExtend 64) 8 := heq.symm ▸ hwin
  have hal' : (s.reg 2#5 + imm.signExtend 64).toNat % 8 = 0 := heq.symm ▸ hal
  have hret := execute_LOAD8_RAM next s 2#5 r imm
    (board.of_system (SystemRegistersAgree.setNextPC m _)) (agree.regs.next _)
    (agree.ram.of_mem_eq rfl) hwin' hal' (canReadSpan_of_ramWindow _ _ hwin')
  obtain ⟨m', h, hb, ha, hsys⟩ := retireExpandedGpr m s agree board 2 (loadSlot off r) i r _ hexpand hret
  refine ⟨m', h, hb, ?_, hsys⟩
  simpa only [cpuStep, loadSlot, heq] using ha

/-- Retire a compressed store to the ABI frame, preserving every other byte. -/
theorem retireSaveSlot (m : SailMachine) (s : CPU) (board : ScalarBoard m)
    (agree : StateAgrees ramWindowPred m s) (off : BitVec 6) (r : Reg)
    (hwin : RAMWindow (s.reg 2#5 + (off +++ 0#3).zeroExtend 64) 8)
    (hal : (s.reg 2#5 + (off +++ 0#3).zeroExtend 64).toNat % 8 = 0) :
    ∃ m', (retireScalar 2 (saveSlot off r)).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s (saveSlot off r)) ∧ SystemRegistersAgree m m' := by
  let imm := 0#3 +++ (off +++ 0#3)
  let i := instruction.Make_instruction_S (.STORE (imm, .Regidx r, .Regidx 2#5, 8))
  let pc := (cpuAdvance s 2).pc
  let next := setNextPC m pc
  have heq : imm.signExtend 64 = (off +++ 0#3).zeroExtend 64 := stackImm off
  have hexpand : (executeSupported (saveSlot off r)).run next = .ok (.ExecuteAs i) next := by
    simp only [executeSupported, executeScalar, spReg, zeroExtendSlot, i, imm]
    rfl
  have hwin' : RAMWindow (s.reg 2#5 + imm.signExtend 64) 8 := heq.symm ▸ hwin
  have hal' : (s.reg 2#5 + imm.signExtend 64).toNat % 8 = 0 := heq.symm ▸ hal
  have hb := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have hregs := agree.regs.next pc
  obtain ⟨written, hexec, hr, hram⟩ := execute_STORE8_RAM next s r 2#5 imm hb hregs
    (agree.ram.of_mem_eq rfl) hwin' hal'
  have hsys : SystemRegistersAgree m (setPC written pc) := by
    apply (SystemRegistersAgree.setNextPC m pc).trans
    intro reg hreg
    exact (SystemRegistersAgree.setPC written pc reg hreg).trans (congrArg (fun rs => rs.get? reg) hr)
  refine ⟨setPC written pc, ?_, board.of_system hsys, ?_, hsys⟩
  · have hexec' : (executeSupported i).run next = .ok (.Retire_Success ()) written := hexec
    dsimp only [next, pc] at hexec' hexpand
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc,
      hexpand, hexec', run_pure]
    rw [run_tick_pc _ (cpuAdvance s 2).pc (by rw [hr]; exact lookup_setNextPC m _)]
  · refine ⟨⟨((RegistersAgree.of_regs_eq hregs hr).setPC pc).pc,
      ((RegistersAgree.of_regs_eq hregs hr).setPC pc).gprs⟩, ?_⟩
    change RAMAgrees ramWindowPred (store64Mem s.mem (s.reg 2#5 + imm.signExtend 64) (s.reg r)) written at hram
    rw [heq] at hram
    exact hram.of_mem_eq (after := setPC written pc) rfl

/-- Retire either signed stack-pointer adjustment used by the caller. -/
theorem retireAdjustFrame (m : SailMachine) (s : CPU) (board : ScalarBoard m)
    (agree : StateAgrees ramWindowPred m s) (off : BitVec 6) :
    ∃ m', (retireScalar 2 (adjustFrame off)).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s (adjustFrame off)) ∧ SystemRegistersAgree m m' := by
  let imm := ((off +++ 0#4).signExtend 12)
  let i := instruction.Make_instruction_I (.ITYPE (imm, .Regidx 2#5, .Regidx 2#5, .ADDI))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported (adjustFrame off)).run next = .ok (.ExecuteAs i) next := by
    simp only [executeSupported, executeScalar, spReg, i, imm, sign_extend,
      Sail.BitVec.signExtend]
    rfl
  have heq : ∀ x : BitVec 6, ((x +++ 0#4).signExtend 12).signExtend 64 = (x +++ 0#4).signExtend 64 := by
    decide +kernel
  obtain ⟨m', hr, hb, ha, hsys⟩ := retireExpandedGpr m s agree board 2 (adjustFrame off) i 2#5 _ hexpand
    (exec_ITYPE next s (agree.regs.next _) imm 2#5 2#5 .ADDI)
  exact ⟨m', hr, hb, by simpa only [cpuStep, adjustFrame, imm, heq] using ha, hsys⟩



/-- Read and decode the actual bytes of each statically placed reachable scalar instruction. -/
theorem stepEncoding {l : Placement} {p : Preset} {off : Nat}
    {encoding : Encoding} {m m' : SailMachine} {s : CPU}
    (hp : l.Valid p) (hb : ScalarBoard m) (ha : StateAgrees ramWindowPred m s)
    (hload : CallerCodePlaced l p s.mem) (hpc : s.pc = l.caller + BitVec.ofNat 64 off)
    (hat : encoding.At p off)
    (hexec : (retireScalar encoding.width encoding.ins).run m = .ok true m') :
    stepScalar.run m = .ok (some encoding.ins) m' := by
  cases encoding with
  | half raw i =>
    exact stepCompressed hp hb ha hload off hpc hat.even hat.fits raw (hat.bytes l)
      hat.width i (hat.decode m hb) hexec
  | word raw i =>
    have hfit : off + 4 ≤ (objectBytes p).size := hat.fits
    have hw4 : readValue s.mem s.pc 4 = raw := by
      rw [hpc, readValue_code_4 s l.caller _ _ off (by omega) hload]
      exact (hat.bytes l).1
    have hw2 : isRVC (readValue s.mem s.pc 2) = false := by
      rw [hpc, readValue_code_2 s l.caller _ _ off (by omega) hload]
      change isRVC (linkedHalf l p off) = false
      rw [(hat.bytes l).2]
      exact hat.width
    exact step32At hp hb ha off hpc (by unfold fetchBytes; omega) hat.even raw i hw4 hw2 (hat.decode m hb) hexec

private theorem branchKeepsSystem {m m' : SailMachine} {s : CPU} {n : Nat} {i : instruction}
    (h : StateAgrees ramWindowPred m s) (taken : Bool) (target : Addr)
    (he : (executeSupported i).run (setNextPC m (cpuAdvance s n).pc) =
      .ok (.Retire_Success ()) (if taken then setNextPC (setNextPC m (cpuAdvance s n).pc) target
        else setNextPC m (cpuAdvance s n).pc))
    (hr : (retireScalar n i).run m = .ok true m') : SystemRegistersAgree m m' := by
  cases taken
  · exact retireKeepsSystem h he (lookup_setNextPC _ _) hr (SystemRegistersAgree.setNextPC _ _)
  · exact retireKeepsSystem h he (lookup_setNextPC _ _) hr
      ((SystemRegistersAgree.setNextPC _ _).trans (SystemRegistersAgree.setNextPC _ _))

private theorem expandedBranchKeepsSystem {m m' : SailMachine} {s : CPU} {n : Nat} {i expanded : instruction}
    (h : StateAgrees ramWindowPred m s) (taken : Bool) (target : Addr)
    (hx : (executeSupported i).run (setNextPC m (cpuAdvance s n).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s n).pc))
    (he : (executeSupported expanded).run (setNextPC m (cpuAdvance s n).pc) =
      .ok (.Retire_Success ()) (if taken then setNextPC (setNextPC m (cpuAdvance s n).pc) target
        else setNextPC m (cpuAdvance s n).pc))
    (hr : (retireScalar n i).run m = .ok true m') : SystemRegistersAgree m m' := by
  cases taken
  · exact retireExpandedKeepsSystem h hx he (lookup_setNextPC _ _) hr (SystemRegistersAgree.setNextPC _ _)
  · exact retireExpandedKeepsSystem h hx he (lookup_setNextPC _ _) hr
      ((SystemRegistersAgree.setNextPC _ _).trans (SystemRegistersAgree.setNextPC _ _))

private theorem retireBranch (m : SailMachine) (s : CPU) (agree : StateAgrees ramWindowPred m s)
    (board : ScalarBoard m) (n : Nat) (i : instruction) (taken : Bool) (target : Addr)
    (he : (executeSupported i).run (setNextPC m (cpuAdvance s n).pc) =
      .ok (.Retire_Success ()) (if taken then setNextPC (setNextPC m (cpuAdvance s n).pc) target
        else setNextPC m (cpuAdvance s n).pc)) :
    ∃ m', (retireScalar n i).run m = .ok true m' ∧ ScalarBoard m' ∧
      StateAgrees ramWindowPred m' { s with pc := if taken then target else (cpuAdvance s n).pc } ∧
      SystemRegistersAgree m m' := by
  obtain ⟨m', hr, hb, ha⟩ := retire_branch m s agree board n i taken target he
  exact ⟨m', hr, hb, ha, branchKeepsSystem agree taken target he hr⟩

private theorem retireExpandedBranch (m : SailMachine) (s : CPU) (agree : StateAgrees ramWindowPred m s)
    (board : ScalarBoard m) (n : Nat) (i expanded : instruction) (taken : Bool) (target : Addr)
    (hx : (executeSupported i).run (setNextPC m (cpuAdvance s n).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s n).pc))
    (he : (executeSupported expanded).run (setNextPC m (cpuAdvance s n).pc) =
      .ok (.Retire_Success ()) (if taken then setNextPC (setNextPC m (cpuAdvance s n).pc) target
        else setNextPC m (cpuAdvance s n).pc)) :
    ∃ m', (retireScalar n i).run m = .ok true m' ∧ ScalarBoard m' ∧
      StateAgrees ramWindowPred m' { s with pc := if taken then target else (cpuAdvance s n).pc } ∧
      SystemRegistersAgree m m' := by
  obtain ⟨m', hr, hb, ha⟩ := retire_branch_expanded m s agree board n i expanded taken target hx he
  exact ⟨m', hr, hb, ha, expandedBranchKeepsSystem agree taken target hx he hr⟩

def Retires (n : Nat) (i : instruction) (m : SailMachine) (s : CPU) : Prop :=
  ∃ m', (retireScalar n i).run m = .ok true m' ∧ ScalarBoard m' ∧
    StateAgrees ramWindowPred m' (cpuStep s i) ∧ SystemRegistersAgree m m'

theorem retireMove (m : SailMachine) (s : CPU)
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s) (dst src : Reg) :
    Retires 2 (Ins.mv dst src) m s := by
  let next := setNextPC m (cpuAdvance s 2).pc
  let i := Ins.aluR .ADD 0#5 src dst
  have hexpand : (executeSupported (Ins.mv dst src)).run next = .ok (.ExecuteAs i) next := rfl
  have hexec : (executeSupported i).run next = .ok (.Retire_Success ()) (writeGpr next dst (s.reg src)) := by
    have h := exec_RTYPE next s (agree.regs.next _) src 0#5 dst .ADD
    simpa only [show s.reg 0#5 = 0#64 from rfl, BitVec.zero_add] using h
  exact retireExpandedGpr m s agree board 2 (Ins.mv dst src) i dst _ hexpand hexec

theorem retireCadd (m : SailMachine) (s : CPU)
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s) (dst src : Reg) :
    Retires 2 (Ins.cadd dst src) m s := by
  let next := setNextPC m (cpuAdvance s 2).pc
  let i := Ins.aluR .ADD dst src dst
  have hexpand : (executeSupported (Ins.cadd dst src)).run next = .ok (.ExecuteAs i) next := rfl
  exact retireExpandedGpr m s agree board 2 (Ins.cadd dst src) i dst _ hexpand
    (exec_RTYPE next s (agree.regs.next _) src dst dst .ADD)

private theorem extendsLi (imm : BitVec 6) : (imm.signExtend 12).signExtend 64 = imm.signExtend 64 := by
  revert imm
  decide +kernel

theorem retireLi (m : SailMachine) (s : CPU)
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s) (imm : BitVec 6) (dst : Reg) :
    Retires 2 (Ins.li imm dst) m s := by
  let next := setNextPC m (cpuAdvance s 2).pc
  let i := Ins.aluI .ADDI (imm.signExtend 12) 0#5 dst
  have hexpand : (executeSupported (Ins.li imm dst)).run next = .ok (.ExecuteAs i) next := rfl
  have hexec : (executeSupported i).run next =
      .ok (.Retire_Success ()) (writeGpr next dst (imm.signExtend 64)) := by
    have h := exec_ITYPE next s (agree.regs.next _) (imm.signExtend 12) 0#5 dst .ADDI
    simpa only [extendsLi, show s.reg 0#5 = 0#64 from rfl, BitVec.zero_add] using h
  exact retireExpandedGpr m s agree board 2 (Ins.li imm dst) i dst _ hexpand hexec

private theorem execLui (m : SailMachine) (imm : BitVec 20) (dst : Reg) :
    (executeSupported (Ins.lui imm dst)).run m =
      .ok (.Retire_Success ()) (writeGpr m dst ((imm +++ 0#12).signExtend 64)) := by
  simp [executeSupported, executeScalar, execute_UTYPE, sign_extend, Sail.BitVec.signExtend,
    RETIRE_SUCCESS, run_map, run_writeGpr]

theorem retireLui (m : SailMachine) (s : CPU)
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s) (imm : BitVec 20) (dst : Reg) :
    Retires 4 (Ins.lui imm dst) m s :=
  retireGpr m s agree board 4 (Ins.lui imm dst) dst _ (execLui _ imm dst)

theorem retireClui (m : SailMachine) (s : CPU)
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s) :
    Retires 2 Ins.clui m s := by
  let next := setNextPC m (cpuAdvance s 2).pc
  let i := Ins.lui 3#20 17#5
  have hexpand : (executeSupported Ins.clui).run next = .ok (.ExecuteAs i) next := rfl
  exact retireExpandedGpr m s agree board 2 Ins.clui i 17#5 0x3000#64 hexpand (execLui next 3#20 17#5)

theorem retireAddi (m : SailMachine) (s : CPU)
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s) (imm : BitVec 12) (src dst : Reg) :
    Retires 4 (Ins.aluI .ADDI imm src dst) m s :=
  retireGpr m s agree board 4 (Ins.aluI .ADDI imm src dst) dst _
    (exec_ITYPE _ s (agree.regs.next _) imm src dst .ADDI)

theorem retireSub (m : SailMachine) (s : CPU)
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s) (x y dst : Reg) :
    Retires 4 (Ins.aluR .SUB x y dst) m s :=
  retireGpr m s agree board 4 (Ins.aluR .SUB x y dst) dst _
    (exec_RTYPE _ s (agree.regs.next _) y x dst .SUB)

private theorem toInt_emod_64 (x : BitVec 64) : x.toInt % (2 ^ 64 : Int) = (x.toNat : Int) % (2 ^ 64 : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  split
  · rfl
  · simp

private theorem mult_signed_low (x y : BitVec 64) :
    mult_to_bits_half (l := 64) .Signed .Signed x y .Low =
      BitVec.ofNat 64 ((x.toNat * y.toNat) % 2 ^ 64) := by
  unfold mult_to_bits_half to_bits_truncate Sail.get_slice_int Sail.BitVec.extractLsb BitVec.extractLsb
  dsimp only
  apply BitVec.eq_of_toNat_eq
  have hn1 : (0 + (2 * ((64 : Nat) : Int)).toNat + 1) = 129 := rfl
  have hn2 : (2 * ((64 : Nat) : Int)).toNat = 128 := rfl
  have hn3 : ((((64 : Nat) : Int) - 1).toNat - 0 + 1) = 64 := rfl
  rw [hn1, hn2, hn3]
  rw [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat,
    Nat.shiftRight_zero, Nat.shiftRight_zero, BitVec.toNat_ofInt]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 128)]
  rw [BitVec.toNat_ofNat, Nat.mod_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  have hnonneg : 0 ≤ x.toInt * y.toInt % (2 ^ 129 : Int) :=
    Int.emod_nonneg _ (by decide)
  have hz : (x.toInt * y.toInt % (2 ^ 129 : Int)) % (2 ^ 64 : Int) =
      ((x.toNat * y.toNat : Nat) : Int) % (2 ^ 64 : Int) := by
    rw [Int.emod_emod_of_dvd _ (by decide : (2 ^ 64 : Int) ∣ 2 ^ 129),
      Int.mul_emod, toInt_emod_64 x, toInt_emod_64 y, ← Int.mul_emod, ← Int.natCast_mul]
  have hlhs : (((x.toInt * y.toInt % (2 ^ 129 : Int)).toNat % 2 ^ 64 : Nat) : Int) =
      (x.toInt * y.toInt % (2 ^ 129 : Int)) % (2 ^ 64 : Int) := by
    rw [Int.natCast_emod, Int.toNat_of_nonneg hnonneg]; rfl
  have hrhs : (((x.toNat * y.toNat) % 2 ^ 64 : Nat) : Int) =
      ((x.toNat * y.toNat : Nat) : Int) % (2 ^ 64 : Int) := by
    rw [Int.natCast_emod]; rfl
  exact Int.ofNat.inj (hlhs.trans (hz.trans hrhs.symm))

theorem retireMul (m : SailMachine) (s : CPU)
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s) (x y dst : Reg) :
    Retires 4 (Ins.mulRegs x y dst) m s := by
  let next := setNextPC m (cpuAdvance s 4).pc
  let value := BitVec.ofNat 64 (((s.reg x).toNat * (s.reg y).toNat) % 2 ^ 64)
  have hexec : (executeSupported (Ins.mulRegs x y dst)).run next =
      .ok (.Retire_Success ()) (writeGpr next dst value) := by
    change (execute_MUL (.Regidx y) (.Regidx x) (.Regidx dst) Ins.mulOp).run next = _
    unfold execute_MUL
    simp [run_map, run_readGpr next s (agree.regs.next _), run_writeGpr, Functions.xlen,
      RETIRE_SUCCESS, mult_signed_low, value]
  exact retireGpr m s agree board 4 (Ins.mulRegs x y dst) dst value hexec

theorem retireLoad (m : SailMachine) (s : CPU)
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s) (imm : BitVec 12) (base dst : Reg)
    (hwin : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (hal : (s.reg base + imm.signExtend 64).toNat % 8 = 0) :
    Retires 4 (Ins.load imm base dst) m s := by
  let pc := (cpuAdvance s 4).pc
  let next := setNextPC m pc
  exact retireGpr m s agree board 4 (Ins.load imm base dst) dst _
    (execute_LOAD8_RAM next s base dst imm (board.of_system (SystemRegistersAgree.setNextPC m pc))
      (agree.regs.next pc) (agree.ram.of_mem_eq rfl) hwin hal (canReadSpan_of_ramWindow _ _ hwin))

theorem retireStore (m : SailMachine) (s : CPU)
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s) (imm : BitVec 12) (base src : Reg)
    (hwin : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (hal : (s.reg base + imm.signExtend 64).toNat % 8 = 0) :
    Retires 4 (Ins.store imm base src) m s :=
  by
    let pc := (cpuAdvance s 4).pc
    let next := setNextPC m pc
    have hb := board.of_system (SystemRegistersAgree.setNextPC m pc)
    obtain ⟨written, hexec, hregs, _⟩ := execute_STORE8_RAM next s src base imm hb
      (agree.regs.next pc) (agree.ram.of_mem_eq rfl) hwin hal
    obtain ⟨mf, hr, hbf, haf⟩ := retire_store_8 m s agree board src base imm hwin hal
    exact ⟨mf, hr, hbf, haf, retireKeepsSystem agree hexec (by rw [hregs, lookup_setNextPC]) hr
      ((SystemRegistersAgree.setNextPC m pc).trans (fun r _ => congrArg (fun regs => regs.get? r) hregs))⟩

theorem retireBgeu (m : SailMachine) (s : CPU)
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s) (imm : BitVec 13) (x y : Reg)
    (himm : (imm.signExtend 64).toNat % 2 = 0) (hpc : s.pc.toNat % 2 = 0) :
    Retires 4 (Ins.branch .BGEU imm x y) m s := by
  let pc := (cpuAdvance s 4).pc
  let next := setNextPC m pc
  obtain ⟨m', hr, hb, ha, hsys⟩ := retireBranch m s agree board 4 (Ins.branch .BGEU imm x y)
    (decide ((s.reg y).toNat ≤ (s.reg x).toNat)) (s.pc + imm.signExtend 64)
    (by simpa only [decide_eq_true_eq] using
      run_BTYPE_BGEU next s (agree.regs.next pc) (board.of_system (SystemRegistersAgree.setNextPC m pc)) x y imm himm hpc)
  exact ⟨m', hr, hb, by simpa only [decide_eq_true_eq, Ins.branch, cpuStep] using ha, hsys⟩

private theorem extendCb (imm : BitVec 8) :
    ((imm +++ 0#1).signExtend 13).signExtend 64 = (imm +++ 0#1).signExtend 64 := by
  revert imm
  decide +kernel

theorem retireCbnez (m : SailMachine) (s : CPU)
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s) (imm : BitVec 8)
    (himm : ((imm +++ 0#1).signExtend 64).toNat % 2 = 0) (hpc : s.pc.toNat % 2 = 0) :
    Retires 2 (Ins.cbnez imm) m s := by
  let pc := (cpuAdvance s 2).pc
  let next := setNextPC m pc
  let wide := (imm +++ 0#1).signExtend 13
  let i := Ins.branch .BNE wide 10#5 0#5
  have hexpand : (executeSupported (Ins.cbnez imm)).run next = .ok (.ExecuteAs i) next := by
    have hc : creg2reg_idx (.Cregidx 2#3) = .Regidx 10#5 := rfl
    simp [executeSupported, executeScalar, hc, zreg, sign_extend, Sail.BitVec.signExtend, i, wide,
      show (zero_extend 0#2 : BitVec 5) = 0#5 from rfl]
  obtain ⟨m', hr, hb, ha, hsys⟩ := retireExpandedBranch m s agree board 2 (Ins.cbnez imm) i
    (decide (s.reg 10#5 ≠ 0#64)) (s.pc + (imm +++ 0#1).signExtend 64) hexpand (by
      have h := board.of_system (SystemRegistersAgree.setNextPC m pc)
      have hi : (wide.signExtend 64).toNat % 2 = 0 := by simpa only [wide, extendCb] using himm
      simpa only [decide_eq_true_eq, wide, extendCb, show s.reg 0#5 = 0#64 from rfl] using
        run_BTYPE_BNE next s (agree.regs.next pc) h 10#5 0#5 wide hi hpc)
  exact ⟨m', hr, hb, by simpa only [decide_eq_true_eq, Ins.cbnez, cpuStep,
    show 8#5 + (2#3).zeroExtend 5 = 10#5 from rfl] using ha, hsys⟩


theorem retireIndexLoad (m : SailMachine) (s : CPU) (board : ScalarBoard m)
    (agree : StateAgrees ramWindowPred m s) (hwin : RAMWindow (s.reg 11#5) 8)
    (hal : (s.reg 11#5).toNat % 8 = 0) :
    Retires 2 (Ins.c (.C_LD (0#5, .Cregidx 3#3, .Cregidx 3#3))) m s := by
  let expanded := Ins.load 0#12 11#5 11#5
  let pc := (cpuAdvance s 2).pc
  let next := setNextPC m pc
  have hexpand : (executeSupported (Ins.c (.C_LD (0#5, .Cregidx 3#3, .Cregidx 3#3)))).run next =
      .ok (.ExecuteAs expanded) next := by
    simp [expanded, executeSupported, executeScalar, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend]
  have hz : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  have hwin' : RAMWindow (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64) 8 := by simpa [hz] using hwin
  have hal' : (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by simpa [hz] using hal
  have he := execute_LOAD8_RAM next s 11#5 11#5 0#12
    (board.of_system (SystemRegistersAgree.setNextPC m pc)) (agree.regs.next pc)
    (agree.ram.of_mem_eq rfl) hwin' hal' (canReadSpan_of_ramWindow _ _ hwin')
  have hexec : (executeSupported expanded).run next =
      .ok (.Retire_Success ()) (writeGpr next 11#5 (read64Mem s.mem (s.reg 11#5))) := by
    simpa [expanded, hz] using he
  have haddr : (s.reg ((3#3 : BitVec 3).zeroExtend 5 + 8#5) +
      (0#5 +++ 0#3 : BitVec 8).zeroExtend 64) = s.reg 11#5 := by
    simp only [show (3#3 : BitVec 3).zeroExtend 5 + 8#5 = 11#5 from rfl,
      show (0#5 +++ 0#3 : BitVec 8).zeroExtend 64 = 0#64 from rfl, BitVec.add_zero]
  unfold Retires
  simp only [cpuStep, Ins.c, haddr]
  exact retireExpandedGpr m s agree board 2 _ expanded 11#5 _ hexpand hexec

theorem retireOutAddress (m : SailMachine) (s : CPU) (board : ScalarBoard m)
    (agree : StateAgrees ramWindowPred m s) :
    Retires 2 (Ins.c (.C_ADDI4SPN (.Cregidx 4#3, 2#8))) m s := by
  let i := Ins.addi 8#12 2#5 12#5
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported (Ins.c (.C_ADDI4SPN (.Cregidx 4#3, 2#8)))).run next =
      .ok (.ExecuteAs i) next := rfl
  exact retireExpandedGpr m s agree board 2 _ i 12#5 _ hexpand
    (exec_ITYPE next s (agree.regs.next _) 8#12 2#5 12#5 .ADDI)

private theorem exec_DIVU (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (hdiv0 : s.reg rs2 = 1000000000#64) :
    let v : Addr := BitVec.ofNat 64 ((s.reg rs1).toNat / 1000000000)
    (executeSupported (.Make_instruction_D (.DIV (.Regidx rs2, .Regidx rs1, .Regidx rd, true)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd v) := by
  have h6 : Sail.BitVec.toNatInt (1000000000#64 : Addr) = (1000000000 : Int) := rfl
  have hnat : Sail.BitVec.toNatInt (s.reg rs1) = Int.ofNat (s.reg rs1).toNat := rfl
  have hk : (s.reg rs1).toNat / 1000000000 < 2 ^ 64 := by have := (s.reg rs1).isLt; omega
  have htrunc : to_bits_truncate (l := 64) (((s.reg rs1).toNat : Int) / 1000000000) =
      BitVec.ofNat 64 ((s.reg rs1).toNat / 1000000000) := by
    apply BitVec.eq_of_toNat_eq
    have hdiv_int : (((s.reg rs1).toNat : Int) / 1000000000) = (((s.reg rs1).toNat / 1000000000 : Nat) : Int) := by omega
    rw [hdiv_int]
    simp only [to_bits_truncate, Sail.get_slice_int, BitVec.extractLsb', BitVec.toNat_ofNat,
      Nat.shiftRight_zero, BitVec.toNat_ofInt]
    have hmod65 : (((s.reg rs1).toNat / 1000000000 : Nat) : Int) % ((2 ^ (0 + 64 + 1) : Nat) : Int) =
        (((s.reg rs1).toNat / 1000000000 : Nat) : Int) := by
      change (((s.reg rs1).toNat / 1000000000 : Nat) : Int) % (2 ^ 65 : Int) = _; omega
    rw [hmod65, Int.toNat_natCast]
  simp [executeSupported, executeScalar, execute_DIV, run_map, run_readGpr m s hagree,
    run_writeGpr, hdiv0, h6, hnat, Functions.not, htrunc, RETIRE_SUCCESS]


theorem retireDivide (m : SailMachine) (s : CPU) (board : ScalarBoard m)
    (agree : StateAgrees ramWindowPred m s) (unit : s.reg 28#5 = 1000000000#64) :
    Retires 4 Ins.divu m s := by
  simpa only [Retires, cpuStep, Ins.divu, unit, show (1000000000#64 : BitVec 64).toNat = 1000000000 from rfl] using
    retireGpr m s agree board 4 Ins.divu 11#5 _ (exec_DIVU _ s (agree.regs.next _) 28#5 29#5 11#5 unit)

private theorem returnMask (a : Addr) (heven : a.toNat % 2 = 0) :
    a &&& ~~~(1 : Addr) = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not]
  by_cases hi0 : i = 0
  · subst hi0
    have h0 : a[0] = false := by
      simpa [BitVec.getElem_eq_testBit_toNat] using Nat.mod_two_eq_zero_iff_testBit_zero.mp heven
    simp [h0]
  · simp [hi0, hi]

/-- Retire the final compressed return to the saved link register. -/
theorem retireFrameReturn (m : SailMachine) (s : CPU) (board : ScalarBoard m)
    (agree : StateAgrees ramWindowPred m s) (heven : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', (retireScalar 2 (Ins.c (.C_JR (.Regidx 1#5)))).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s (Ins.c (.C_JR (.Regidx 1#5)))) ∧ SystemRegistersAgree m m' := by
  let fall := (cpuAdvance s 2).pc
  let next := setNextPC m fall
  let expanded := instruction.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))
  have hexpand : (executeSupported (Ins.c (.C_JR (.Regidx 1#5)))).run next = .ok (.ExecuteAs expanded) next := rfl
  have hexec := run_JALR_zero next s (agree.regs.next fall)
    (board.of_system (SystemRegistersAgree.setNextPC m fall)) 1#5 0#5 fall (lookup_setNextPC m fall) heven
  obtain ⟨m', hret, hb, ha⟩ :=
    retire_jump_expanded m s agree board 2 (Ins.c (.C_JR (.Regidx 1#5))) expanded (s.reg 1#5) hexpand hexec
  have hcpu : cpuStep s (Ins.c (.C_JR (.Regidx 1#5))) = { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) } := rfl
  rw [hcpu, returnMask _ heven]
  exact ⟨m', hret, hb, ha, retireExpandedKeepsSystem agree hexpand hexec (lookup_setNextPC _ _) hret
    ((SystemRegistersAgree.setNextPC m fall).trans (SystemRegistersAgree.setNextPC next _))⟩


open Lantern.Reference (addr Fits)

private def wordRAM (a : Addr) : Prop := RAMWindow a 8 ∧ a.toNat % 8 = 0

private def slotAddr (s : CPU) (slot : BitVec 6) : Addr :=
  s.reg 2#5 + (slot +++ 0#3).zeroExtend 64

private def dataReady (s : CPU) : instruction → Prop
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 3#3)) => wordRAM (s.reg 11#5)
  | .Make_instruction_C (.C_LDSP (off, _)) | .Make_instruction_C (.C_SDSP (off, _)) => wordRAM (slotAddr s off)
  | .Make_instruction_L (.LOAD (off, .Regidx base, _, false, 8))
  | .Make_instruction_S (.STORE (off, _, .Regidx base, 8)) => wordRAM (s.reg base + off.signExtend 64)
  | .Make_instruction_D (.DIV (.Regidx 28#5, .Regidx 29#5, .Regidx 11#5, true)) => s.reg 28#5 = 1000000000#64
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) => (s.reg 1#5).toNat % 2 = 0
  | _ => True

private def siteAccesses (s : CPU) : instruction → List DataAccess
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 3#3)) => [⟨false, s.reg 11#5, 8⟩]
  | .Make_instruction_C (.C_LDSP (off, _)) => [⟨false, slotAddr s off, 8⟩]
  | .Make_instruction_C (.C_SDSP (off, _)) => [⟨true, slotAddr s off, 8⟩]
  | .Make_instruction_L (.LOAD (off, .Regidx base, _, false, 8)) => [⟨false, s.reg base + off.signExtend 64, 8⟩]
  | .Make_instruction_S (.STORE (off, _, .Regidx base, 8)) => [⟨true, s.reg base + off.signExtend 64, 8⟩]
  | _ => []

private def siteEvent (s : CPU) (i : instruction) : Event :=
  ⟨s.pc, s.reg 2#5, siteAccesses s i, none⟩

private theorem siteRetires (p : Preset) (x : Site) (m : SailMachine) (s : CPU)
    (board : ScalarBoard m) (view : StateAgrees ramWindowPred m s)
    (even : s.pc.toNat % 2 = 0) (ready : dataReady s (x.encoding p).ins) :
    Retires (x.encoding p).width (x.encoding p).ins m s := by
  cases x with
  | allocate => exact retireAdjustFrame m s board view 61#6
  | saveReturn => exact retireSaveSlot m s board view _ _ ready.1 ready.2
  | saveState => exact retireSaveSlot m s board view _ _ ready.1 ready.2
  | saveOut => exact retireSaveSlot m s board view _ _ ready.1 ready.2
  | loadIndex => exact retireIndexLoad m s board view ready.1 ready.2
  | saveIndex => exact retireSaveSlot m s board view _ _ ready.1 ready.2
  | indexArgument => exact retireMove m s board view _ _
  | outArgument => exact retireOutAddress m s board view
  | callStatus => cases p <;> exact retireCbnez m s board view _ (by decide) even
  | restoreState => exact retireLoadSlot m s board view _ _ ready.1 ready.2
  | restoreIndex => exact retireLoadSlot m s board view _ _ ready.1 ready.2
  | countUpper => cases p; exact retireLui m s board view _ _; exact retireClui m s board view
  | countLower => cases p <;> exact retireAddi m s board view _ _ _
  | countAddress => exact retireCadd m s board view _ _
  | countLoad => exact retireLoad m s board view _ _ _ ready.1 ready.2
  | partUpper => cases p; exact retireLui m s board view _ _; exact retireClui m s board view
  | partLower => cases p <;> exact retireAddi m s board view _ _ _
  | partAddress => exact retireCadd m s board view _ _
  | partLoad => exact retireLoad m s board view _ _ _ ready.1 ready.2
  | buildersAddress => exact retireCadd m s board view _ _
  | stride => exact retireAddi m s board view _ _ _
  | indexOffset => exact retireMul m s board view _ _ _
  | builderAddress => exact retireCadd m s board view _ _
  | balance => exact retireLoad m s board view _ _ _ ready.1 ready.2
  | pending => exact retireLoadSlot m s board view _ _ ready.1 ready.2
  | subtract => exact retireSub m s board view _ _ _
  | saturation => exact retireBgeu m s board view _ _ _ (by decide) even
  | floorZero => exact retireLi m s board view _ _
  | unitUpper => exact retireLui m s board view _ _
  | unitLower => exact retireAddi m s board view _ _ _
  | divide => exact retireDivide m s board view ready
  | restoreOut => exact retireLoadSlot m s board view _ _ ready.1 ready.2
  | writeOut => exact retireStore m s board view _ _ _ ready.1 ready.2
  | success => exact retireLi m s board view _ _
  | restoreReturn => exact retireLoadSlot m s board view _ _ ready.1 ready.2
  | deallocate => exact retireAdjustFrame m s board view 3#6
  | returned => exact retireFrameReturn m s board view ready

private theorem stepSite {l : Placement} {p : Preset} (x : Site) (m : SailMachine) (s : CPU)
    (place : l.Valid p) (board : ScalarBoard m) (view : StateAgrees ramWindowPred m s)
    (loaded : CallerCodePlaced l p s.mem) (pc : s.pc = l.caller + addr (x.offset p))
    (ready : dataReady s (x.encoding p).ins) :
    ∃ mf, stepScalar.run m = .ok (some (x.encoding p).ins) mf ∧
      ScalarBoard mf ∧ StateAgrees ramWindowPred mf (cpuStep s (x.encoding p).ins) ∧
      SystemRegistersAgree m mf := by
  have encoding := Site.checked p x
  have even : s.pc.toNat % 2 = 0 := by
    have below := place.1.2
    have align := place.2.2.1
    have hsz := encoding.fits
    have hev := encoding.even
    unfold fetchBytes at below
    have offFits : x.offset p < 2 ^ 64 := by omega
    have sumFits : l.caller.toNat + x.offset p < 2 ^ 64 := by omega
    rw [pc]
    unfold addr
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt offFits, Nat.mod_eq_of_lt sumFits]
    omega
  obtain ⟨mf, retired, finalBoard, finalView, system⟩ := siteRetires p x m s board view even ready
  exact ⟨mf, stepEncoding place board view loaded pc encoding retired, finalBoard, finalView, system⟩

private def afterBlock (p : Preset) (s : CPU) : List Site → CPU
  | [] => s
  | x :: xs => afterBlock p (cpuStep s (x.encoding p).ins) xs

private def blockTrace (p : Preset) (s : CPU) : List Site → List Event
  | [] => []
  | x :: xs => siteEvent s (x.encoding p).ins :: blockTrace p (cpuStep s (x.encoding p).ins) xs

private def blockReady (l : Placement) (p : Preset) (s : CPU) : List Site → Prop
  | [] => True
  | x :: xs => s.pc = l.caller + addr (x.offset p) ∧ CallerCodePlaced l p s.mem ∧
      dataReady s (x.encoding p).ins ∧ blockReady l p (cpuStep s (x.encoding p).ins) xs

/-- A list of actual scalar retirements over the linked evaluator. -/
private inductive BlockRun (p : Preset) : List Site → SailMachine → CPU → SailMachine → CPU → Prop
  | nil : BlockRun p [] m s m s
  | cons {x xs m m' m₁ s f} :
      stepScalar.run m = .ok (some (x.encoding p).ins) m₁ →
      StateAgrees ramWindowPred m₁ (cpuStep s (x.encoding p).ins) →
      BlockRun p xs m₁ (cpuStep s (x.encoding p).ins) m' f →
      BlockRun p (x :: xs) m s m' f

private theorem BlockRun.unique {p : Preset} {xs : List Site} {m mf mg : SailMachine} {s f g : CPU}
    (left : BlockRun p xs m s mf f) (right : BlockRun p xs m s mg g) : mf = mg ∧ f = g := by
  induction left generalizing mg g with
  | nil => cases right; exact ⟨rfl, rfl⟩
  | cons step _ _ ih =>
    cases right with
    | cons other _ rest => rw [step] at other; cases other; exact ih rest

private theorem runBlock {l : Placement} {p : Preset} (xs : List Site) (m : SailMachine) (s : CPU)
    (place : l.Valid p) (board : ScalarBoard m) (view : StateAgrees ramWindowPred m s)
    (ready : blockReady l p s xs) :
    ∃ mf, BlockRun p xs m s mf (afterBlock p s xs) ∧ ScalarBoard mf ∧
      StateAgrees ramWindowPred mf (afterBlock p s xs) ∧ SystemRegistersAgree m mf := by
  induction xs generalizing m s with
  | nil => exact ⟨m, .nil, board, view, .refl m⟩
  | cons x xs ih =>
    obtain ⟨pc, loaded, here, rest⟩ := ready
    obtain ⟨m₁, first, b₁, a₁, sys₁⟩ := stepSite x m s place board view loaded pc here
    obtain ⟨mf, remaining, bf, af, sysf⟩ := ih m₁ _ b₁ a₁ rest
    exact ⟨mf, .cons first a₁ remaining, bf, af, sys₁.trans sysf⟩

private theorem blockTrace_pcs {l : Placement} {p : Preset} (xs : List Site) (s : CPU)
    (ready : blockReady l p s xs) :
    (blockTrace p s xs).map Event.pc = xs.map (fun x => l.caller + addr (x.offset p)) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    change s.pc :: (blockTrace p (cpuStep s (x.encoding p).ins) xs).map Event.pc = _
    rw [ready.1, ih _ ready.2.2.2]
    rfl

private theorem blockTrace_length (p : Preset) (s : CPU) (xs : List Site) :
    (blockTrace p s xs).length = xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons _ xs ih => simp only [blockTrace, List.length_cons, ih]


open Lantern.Reference (u64At)
open Lantern.Reference.GetBuilderBidLimit

abbrev ABISpec := Lantern.Reference.GetBuilderBidLimit.ABI.spec
abbrev ABIEntry := Lantern.Reference.GetBuilderBidLimit.ABI.Entry

private def prefixSites : List Site :=
  [.allocate, .saveReturn, .saveState, .saveOut, .loadIndex, .saveIndex, .indexArgument, .outArgument]

private def frameBase (s : CPU) : Addr := s.reg 2#5 + (61#6 +++ 0#4 : BitVec 10).signExtend 64

private theorem frameBaseEq (s : CPU) : frameBase s = s.reg 2#5 - 48#64 := by
  unfold frameBase
  have h : (61#6 +++ 0#4 : BitVec 10).signExtend 64 = -48#64 := rfl
  rw [h]
  exact (BitVec.sub_eq_add_neg _ _).symm

private theorem frameBaseNat (s : CPU) (lo : 48 ≤ (s.reg 2#5).toNat) :
    (frameBase s).toNat = (s.reg 2#5).toNat - 48 := by
  rw [frameBaseEq]
  rw [BitVec.toNat_sub_of_le (by exact lo)]
  rfl

private theorem frameSaveFits {s : CPU} (ram : RAMWindow (frameBase s) 48) {n : Nat} (hn : n + 8 ≤ 48) :
    Fits ((frameBase s).toNat + n) 8 := by
  unfold Fits
  have upper := ram.noWrap
  omega

private theorem saveAddr (s : CPU) (n : Nat) : frameBase s + addr n = addr ((frameBase s).toNat + n) := by
  unfold addr
  rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem frameSlotRam {s : CPU} (ram : RAMWindow (frameBase s) 48) (aligned : (frameBase s).toNat % 16 = 0)
    {n : Nat} (hn : n + 8 ≤ 48) (evenWord : n % 8 = 0) : wordRAM (frameBase s + addr n) := by
  refine ⟨ram.offset hn, ?_⟩
  have limit := ram.noWrap
  have fits : (frameBase s).toNat + n < 2 ^ 64 := by omega
  rw [saveAddr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  omega

private theorem frameStoreOutside {s : CPU} (ram : RAMWindow (frameBase s) 48) {n : Nat} (hn : n + 8 ≤ 48)
    (mem : Memory) (v : Addr) (q : Addr) (outside : ¬Within (frameBase s).toNat 48 q) :
    store64Mem mem (frameBase s + addr n) v q = mem q := by
  rw [saveAddr]
  apply store64Mem_outside _ _ _ (frameSaveFits ram hn)
  unfold Within at *
  omega

private theorem readWordAgree {m n : Memory} {base : Nat} (fit : Fits base 8)
    (h : ∀ q, Within base 8 q → n q = m q) : u64At n base = u64At m base := by
  rw [← read64Mem_eq_u64At _ _ fit, ← read64Mem_eq_u64At _ _ fit]
  congr 1
  have heq (j : Nat) (hj : j < 8) :
      n (addr base + BitVec.ofNat 64 j) = m (addr base + BitVec.ofNat 64 j) := by
    apply h
    simpa only [Nat.add_zero] using addr_within_sub fit (off := 0) (by omega) hj
  have h0 := heq 0 (by decide)
  rw [BitVec.add_zero] at h0
  simp only [read64Mem, h0, heq 1 (by decide), heq 2 (by decide), heq 3 (by decide),
    heq 4 (by decide), heq 5 (by decide), heq 6 (by decide), heq 7 (by decide)]

private theorem wordRAM_of_bytes {base : Nat} (fit : Fits base 8) (aligned : base % 8 = 0)
    (permission : ∀ q, Within base 8 q → RAMWindow q 1) : wordRAM (addr base) := by
  have hlo := permission (addr base + 0#64) (by exact addr_within_sub fit (off := 0) (by omega) (j := 0) (by decide))
  have hhi := permission (addr base + 7#64) (by exact addr_within_sub fit (off := 0) (by omega) (j := 7) (by decide))
  unfold Fits at fit
  rw [BitVec.add_zero] at hlo
  rw [← BitVec.ofNat_add] at hhi
  unfold wordRAM RAMWindow at *
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hlo ⊢
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hhi
  omega

private def savedBeforeIndex (s : CPU) : Memory :=
  store64Mem (store64Mem (store64Mem s.mem (frameBase s + 32#64) (s.reg 1#5))
    (frameBase s + 16#64) (s.reg 10#5)) (frameBase s + 24#64) (s.reg 12#5)

private def savedFrame (s : CPU) : Memory :=
  store64Mem (savedBeforeIndex s) (frameBase s) (read64Mem (savedBeforeIndex s) (s.reg 11#5))

private theorem savedBeforeIndexOutside {s : CPU} (ram : RAMWindow (frameBase s) 48) (q : Addr)
    (outside : ¬Within (frameBase s).toNat 48 q) : savedBeforeIndex s q = s.mem q := by
  unfold savedBeforeIndex
  rw [frameStoreOutside ram (n := 24) (by decide) _ _ q outside,
    frameStoreOutside ram (n := 16) (by decide) _ _ q outside,
    frameStoreOutside ram (n := 32) (by decide) _ _ q outside]

private theorem savedFrameOutside {s : CPU} (ram : RAMWindow (frameBase s) 48) (q : Addr)
    (outside : ¬Within (frameBase s).toNat 48 q) : savedFrame s q = s.mem q := by
  unfold savedFrame
  have keep := frameStoreOutside ram (n := 0) (by decide) (savedBeforeIndex s)
    (read64Mem (savedBeforeIndex s) (s.reg 11#5)) q outside
  rw [show addr 0 = 0#64 from rfl, BitVec.add_zero] at keep
  exact keep.trans (savedBeforeIndexOutside ram q outside)

private theorem callerByteIn {l : Placement} {p : Preset} (valid : l.Valid p) {i : Nat}
    (hi : i < (objectBytes p).size) : Within l.caller.toNat (fetchBytes p) (l.caller + addr i) := by
  have bound := valid.1.noWrap
  unfold fetchBytes at bound ⊢
  unfold Within addr
  have below : i < 2 ^ 64 := by omega
  have inside : l.caller.toNat + i < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt below, Nat.mod_eq_of_lt inside]
  omega

private theorem codeKeep {l : Placement} {p : Preset} {s : CPU} {m : Memory} (valid : l.Valid p)
    (initial : CallerCodePlaced l p s.mem)
    (changeOnlyFrame : ∀ q, ¬Within (frameBase s).toNat 48 q → m q = s.mem q)
    (apart : ∀ q, Within l.caller.toNat (fetchBytes p) q → ¬Within (frameBase s).toNat 48 q) :
    CallerCodePlaced l p m := by
  intro i hi
  exact (changeOnlyFrame _ (apart _ (callerByteIn valid hi))).trans (initial i hi)

private theorem rawReg (s : CPU) (pc : Addr) (mem : Memory) (r : Reg) :
    (⟨pc, s.regs, mem⟩ : CPU).reg r = s.reg r := rfl

private theorem rawRegs (s : CPU) (pc : Addr) (mem : Memory) :
    (⟨pc, s.regs, mem⟩ : CPU).regs = s.regs := rfl

private theorem SlotZero : (0#6 +++ 0#3 : BitVec 9).zeroExtend 64 = 0#64 := rfl
private theorem SlotTwo : (2#6 +++ 0#3 : BitVec 9).zeroExtend 64 = 16#64 := rfl
private theorem SlotThree : (3#6 +++ 0#3 : BitVec 9).zeroExtend 64 = 24#64 := rfl
private theorem SlotFour : (4#6 +++ 0#3 : BitVec 9).zeroExtend 64 = 32#64 := rfl
private theorem indexReg : (3#3).zeroExtend 5 + 8#5 = 11#5 := rfl
private theorem outputReg : (4#3).zeroExtend 5 + 8#5 = 12#5 := rfl
private theorem indexZero : (0#5 +++ 0#3 : BitVec 8).zeroExtend 64 = 0#64 := rfl
private theorem outputOffset : (2#8 +++ 0#2 : BitVec 10).zeroExtend 64 = 8#64 := rfl

private theorem frameAdj (s : CPU) : s.reg 2#5 + (61#6 +++ 0#4 : BitVec 10).signExtend 64 = frameBase s := rfl

macro "simpPrefix" : tactic =>
  `(tactic| simp (config := {decide := true, failIfUnchanged := false}) only
    [afterBlock, prefixSites, Site.encoding, Encoding.ins, Site.offset, Ins.c, Ins.sdsp,
    cpuStep, addr, cpuPut_pc, cpuAdvance_pc, cpuPut_mem, cpuAdvance_mem, cpuPut_reg, cpuAdvance_reg,
    dataReady, slotAddr, rawReg, rawRegs, SlotZero, SlotTwo, SlotThree, SlotFour, indexReg, outputReg,
    indexZero, outputOffset, ↓reduceIte, BitVec.add_zero, frameAdj])

private theorem prefixState (p : Preset) (s : CPU) :
    let f := afterBlock p s prefixSites
    f.pc = s.pc + 16#64 ∧ f.mem = savedFrame s ∧ f.reg 2#5 = frameBase s ∧ f.reg 10#5 = s.reg 10#5 ∧
    f.reg 11#5 = frameBase s ∧ f.reg 12#5 = frameBase s + 8#64 ∧
    (∀ r, r ≠ 2#5 → r ≠ 11#5 → r ≠ 12#5 → f.reg r = s.reg r) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simpPrefix
  · simp only [BitVec.add_assoc]; rfl
  · change savedFrame s = savedFrame s
    rfl
  · intro r hsp hidx hout
    by_cases hz : r = 0
    · subst r; rfl
    · simp only [hz, hsp, hidx, hout, ↓reduceIte]

private theorem prefixReady {l : Placement} {p : Preset} {s : CPU} (valid : l.Valid p)
    (loaded : CallerCodePlaced l p s.mem) (pc : s.pc = l.caller)
    (ram : RAMWindow (frameBase s) 48) (aligned : (frameBase s).toNat % 16 = 0)
    (idxRAM : wordRAM (s.reg 11#5))
    (apart : ∀ q, Within l.caller.toNat (fetchBytes p) q → ¬Within (frameBase s).toNat 48 q) :
    blockReady l p s prefixSites := by
  let m₁ := store64Mem s.mem (frameBase s + 32#64) (s.reg 1#5)
  let m₂ := store64Mem m₁ (frameBase s + 16#64) (s.reg 10#5)
  let m₃ := savedBeforeIndex s
  let m₄ := savedFrame s
  have c₁ : CallerCodePlaced l p m₁ := codeKeep valid loaded
    (frameStoreOutside ram (n := 32) (by decide) _ _) apart
  have c₂ : CallerCodePlaced l p m₂ := codeKeep valid loaded (fun q hq => by
    change store64Mem m₁ (frameBase s + addr 16) (s.reg 10#5) q = _
    rw [frameStoreOutside ram (n := 16) (by decide) _ _ q hq]
    exact frameStoreOutside ram (n := 32) (by decide) _ _ q hq) apart
  have c₃ : CallerCodePlaced l p m₃ := codeKeep valid loaded (savedBeforeIndexOutside ram) apart
  have c₄ : CallerCodePlaced l p m₄ := codeKeep valid loaded (savedFrameOutside ram) apart
  have r₀ : wordRAM (frameBase s) := by
    simpa only [show addr 0 = 0#64 from rfl, BitVec.add_zero] using frameSlotRam ram aligned (n := 0) (by decide) (by decide)
  have r₁ := frameSlotRam ram aligned (n := 32) (by decide) (by decide)
  have r₂ := frameSlotRam ram aligned (n := 16) (by decide) (by decide)
  have r₃ := frameSlotRam ram aligned (n := 24) (by decide) (by decide)
  simp only [prefixSites, blockReady]
  refine ⟨?_, ?_, trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
    simpPrefix
  · simpa only [BitVec.add_zero] using pc
  · exact loaded
  · simp only [pc]
  · exact loaded
  · exact r₁
  · simp only [pc, BitVec.add_assoc]; rfl
  · exact c₁
  · exact r₂
  · simp only [pc, BitVec.add_assoc]; rfl
  · exact c₂
  · exact r₃
  · simp only [pc, BitVec.add_assoc]; rfl
  · exact c₃
  · exact idxRAM
  · simp only [pc, BitVec.add_assoc]; rfl
  · exact c₃
  · exact r₀
  · simp only [pc, BitVec.add_assoc]; rfl
  · exact c₄
  · simp only [pc, BitVec.add_assoc]; rfl
  · exact c₄


open Lantern.Reference (Apart)

private theorem frameByte {s : CPU} (r : RAMWindow (frameBase s) 48) {n : Nat} (hn : n + 8 ≤ 48)
    {q : Addr} (here : Within ((frameBase s).toNat + n) 8 q) :
    Within (frameBase s).toNat 48 q ∧ RAMWindow q 1 := by
  unfold Within at here ⊢
  exact ⟨⟨by omega, by omega⟩, ⟨by have := r.1; omega, by have := r.2; omega⟩⟩

private theorem readSlotPreserved {s : CPU} (ram : RAMWindow (frameBase s) 48)
    {n k : Nat} (hn : n + 8 ≤ 48) (hk : k + 8 ≤ 48) (apart : n + 8 ≤ k ∨ k + 8 ≤ n)
    (v : Addr) (mem : Memory) :
    read64Mem (store64Mem mem (frameBase s + addr k) v) (frameBase s + addr n) =
      read64Mem mem (frameBase s + addr n) := by
  rw [saveAddr s k, saveAddr s n, read64Mem_eq_ofNat_u64At _ _ (frameSaveFits ram hn),
    read64Mem_eq_ofNat_u64At _ _ (frameSaveFits ram hn)]
  apply congrArg (BitVec.ofNat 64)
  exact readWordAgree (frameSaveFits ram hn) (fun q hq =>
    store64Mem_outside _ _ _ (frameSaveFits ram hk) q (by unfold Within at hq ⊢; omega))

private theorem readSlotWritten {s : CPU} (ram : RAMWindow (frameBase s) 48)
    {n : Nat} (hn : n + 8 ≤ 48) (v : Addr) (mem : Memory) :
    read64Mem (store64Mem mem (frameBase s + addr n) v) (frameBase s + addr n) = v := by
  rw [saveAddr, read64Mem_eq_ofNat_u64At _ _ (frameSaveFits ram hn),
    u64At_store64Mem _ _ _ (frameSaveFits ram hn), BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem readOutsideFrame {s : CPU} (ram : RAMWindow (frameBase s) 48)
    {base : Nat} (fit : Fits base 8) (apart : ∀ q, Within base 8 q → ¬Within (frameBase s).toNat 48 q) :
    read64Mem (savedBeforeIndex s) (addr base) = read64Mem s.mem (addr base) := by
  rw [read64Mem_eq_ofNat_u64At _ _ fit, read64Mem_eq_ofNat_u64At _ _ fit]
  exact congrArg (BitVec.ofNat 64) (readWordAgree fit (fun q hq => savedBeforeIndexOutside ram q (apart q hq)))

private theorem readSavedFrame {s : CPU} (ram : RAMWindow (frameBase s) 48) :
    read64Mem (savedFrame s) (frameBase s) = read64Mem (savedBeforeIndex s) (s.reg 11#5) ∧
    read64Mem (savedFrame s) (frameBase s + 16#64) = s.reg 10#5 ∧
    read64Mem (savedFrame s) (frameBase s + 24#64) = s.reg 12#5 ∧
    read64Mem (savedFrame s) (frameBase s + 32#64) = s.reg 1#5 := by
  let word := read64Mem (savedBeforeIndex s) (s.reg 11#5)
  have z : frameBase s + addr 0 = frameBase s := BitVec.add_zero _
  have dest : savedFrame s = store64Mem (savedBeforeIndex s) (frameBase s + addr 0) word := by
    rw [z]; rfl
  rw [dest]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [z] using readSlotWritten ram (n := 0) (by decide) word (savedBeforeIndex s)
  · rw [readSlotPreserved ram (n := 16) (k := 0) (by decide) (by decide) (by decide)]
    unfold savedBeforeIndex
    rw [readSlotPreserved ram (n := 16) (k := 24) (by decide) (by decide) (by decide),
      readSlotWritten ram (n := 16) (by decide)]
  · rw [readSlotPreserved ram (n := 24) (k := 0) (by decide) (by decide) (by decide)]
    unfold savedBeforeIndex
    exact readSlotWritten ram (n := 24) (by decide) _ _
  · rw [readSlotPreserved ram (n := 32) (k := 0) (by decide) (by decide) (by decide)]
    unfold savedBeforeIndex
    rw [readSlotPreserved ram (n := 32) (k := 24) (by decide) (by decide) (by decide),
      readSlotPreserved ram (n := 32) (k := 16) (by decide) (by decide) (by decide),
      readSlotWritten ram (n := 32) (by decide)]

private theorem frameRAM {s : CPU}
    (bounds : 0x80000000 + 48 ≤ (s.reg 2#5).toNat ∧ (s.reg 2#5).toNat ≤ 0x100000000) :
    RAMWindow (frameBase s) 48 := by
  unfold RAMWindow
  rw [frameBaseNat s (by omega)]
  omega

private theorem frameAligned {s : CPU} (lo : 48 ≤ (s.reg 2#5).toNat)
    (spAligned : (s.reg 2#5).toNat % 16 = 0) : (frameBase s).toNat % 16 = 0 := by
  rw [frameBaseNat s lo]
  omega

private theorem calleeCodeKeep {l : Placement} {p : Preset} {s : CPU}
    (loaded : lantern_get_pending_balance_to_withdraw_for_builder.CodePlaced p l.callee s.mem)
    (ram : RAMWindow (frameBase s) 48)
    (apart : ∀ q, Within l.callee.toNat (lantern_get_pending_balance_to_withdraw_for_builder.fetchTextBytes p) q →
        ¬Within (frameBase s).toNat 48 q) :
    lantern_get_pending_balance_to_withdraw_for_builder.CodePlaced p l.callee (savedFrame s) := by
  refine ⟨loaded.1, loaded.2.1, fun i hi => ?_⟩
  rw [savedFrameOutside ram _ (apart _ ?_)]
  · exact loaded.2.2 i hi
  · have r := loaded.1.2
    have sz := lantern_get_pending_balance_to_withdraw_for_builder.fetchTextBytes p
    change Within l.callee.toNat
      (lantern_get_pending_balance_to_withdraw_for_builder.presetTextBytes p + 2) (l.callee + addr i)
    change l.callee.toNat +
      (lantern_get_pending_balance_to_withdraw_for_builder.presetTextBytes p + 2) ≤ 0x100000000 at r
    unfold Within addr
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : l.callee.toNat + i < 2 ^ 64)]
    omega


open Lantern.RISCV64.lantern_get_pending_balance_to_withdraw_for_builder
  (fetchTextBytes CodePlaced SailWalk VariantMatch)
open Lantern.RISCV64.lantern_get_pending_balance_to_withdraw_for_builder
  renaming machine → pendingMachine, spec → pendingSpec, argsList → pendingArgsList

private def leafEnv (l : Placement) (p : Preset) (m : SailMachine) (s : CPU) : Env where
  sail := m
  cpu := s
  base := l.callee
  textBytes := fetchTextBytes p
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees ramWindowPred m s
  board := ScalarBoard m ∧ ∀ q, ramWindowPred q 1 = true → RAMWindow q 1
  placed := CodePlaced p l.callee s.mem
  imageRead := ∀ q, Within l.callee.toNat (fetchTextBytes p) q → ramWindowPred q 1 = true
  canRead := ramWindowPred
  canWrite := ramWindowPred
  execRun := SailWalk ramWindowPred

private theorem leafVariant (l : Placement) (p : Preset) (m : SailMachine) (s : CPU) :
    VariantMatch (leafEnv l p m s) p := by
  cases p
  · exact ⟨⟨none, .mainnet, some .gloas, 0⟩, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨⟨none, .minimal, some .gloas, 1⟩, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem withinRAM {b q : Addr} {n : Nat} (ram : RAMWindow b n)
    (h : Within b.toNat n q) : RAMWindow q 1 :=
  ⟨Nat.le_trans ram.1 h.1, by have := ram.2; have := h.2; omega⟩

private def leafArgs (a : Lantern.Reference.GetBuilderBidLimit.Args) (s : CPU) : Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.ABI.Args :=
  Lantern.Reference.GetBuilderBidLimit.ABI.pendingArgs a (frameBase s).toNat ((frameBase s).toNat + 8)

private theorem leafAdmitted (l : Placement) (a : Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.ABI.Args)
    (mem : Memory) (mc : SailMachine) (sc : CPU)
    (hp : l.Valid a.preset) (hb : ScalarBoard mc) (ha : StateAgrees ramWindowPred mc sc)
    (hpc : sc.pc = l.callee) (hret : sc.reg 1#5 = l.caller + addr (callOffset a.preset + 8))
    (hmem : sc.mem = mem) (hcode : CodePlaced a.preset l.callee mem)
    (hstate : sc.reg 10#5 = addr a.state) (hidx : sc.reg 11#5 = addr a.builderIndex)
    (htmp : sc.reg 12#5 = addr a.out) (hsp : (sc.reg 2#5).toNat % 16 = 0)
    (hwin : RAMWindow (sc.reg 2#5) 0) (hentry : Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.ABI.Entry mem a)
    (hread : ∀ q, pendingSpec.readable mem a.toArgs q → RAMWindow q 1)
    (hwrite : ∀ q, pendingSpec.writable mem a.toArgs q → RAMWindow q 1 ∧
      ¬Within l.callee.toNat (fetchTextBytes a.preset) q)
    (wholeState : ∀ q, Within a.state a.stateBytes q → RAMWindow q 1) :
    lantern_get_pending_balance_to_withdraw_for_builder.ABI.machine.admissible (leafEnv l a.preset mc sc) mem a := by
  obtain ⟨v, member, preset, image⟩ := leafVariant l a.preset mc sc
  have adm : Admissible (pendingArgsList a.toArgs) 0 (pendingSpec.readable mem a.toArgs)
      (pendingSpec.writable mem a.toArgs) (leafEnv l a.preset mc sc) mem := by
    refine
      { board := ⟨hb, fun q hq => of_decide_eq_true hq⟩
        view := ha
        placed := by change CodePlaced a.preset l.callee sc.mem; rw [hmem]; exact hcode
        imageRead := fun q hq => decide_eq_true (withinRAM hp.2.1 hq)
        memory := fun q => congrFun hmem q
        pc := by simp only [leafEnv, hpc, BitVec.add_zero]
        argCount := by change 3 ≤ 8; decide
        argRegs := ?_
        argFit := ?_
        spAligned := hsp
        stackBound := rfl
        stackRAM := hwin
        raEven := ?_
        stackApart := fun q hq => False.elim (by
          change (sc.reg 2#5).toNat - 0 ≤ q.toNat ∧ q.toNat < (sc.reg 2#5).toNat at hq
          omega)
        dataApart := fun q hq => (hwrite q hq).2
        stackPerm := fun q hq => False.elim (by
          change (sc.reg 2#5).toNat - 0 ≤ q.toNat ∧ q.toNat < (sc.reg 2#5).toNat at hq
          omega)
        readPerm := fun q hq => decide_eq_true (hread q hq)
        writePerm := fun q hq => ⟨decide_eq_true (hwrite q hq).1, decide_eq_true (hwrite q hq).1⟩ }
    · intro i hi
      have hi3 : i < 3 := hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · exact hstate
      · exact hidx
      · exact htmp
    · intro x hx
      change x ∈ [a.state, a.builderIndex, a.out] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      have hstate := hentry.footprint.2.1
      have hindex := hentry.indexFits
      have hout := hentry.outFits
      have hfixed : 0 < Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes a.preset := by
        cases a.preset <;> decide
      unfold Fits at hstate hindex hout
      rcases hx with rfl | rfl | rfl <;> omega
    · have hbase := hp.2.2.1
      have hfit := hp.1.2
      have heven : (callOffset a.preset + 8) % 2 = 0 := by cases a.preset <;> decide
      have hsmall : callOffset a.preset + 8 < 128 := by cases a.preset <;> decide
      have hmod : (callOffset a.preset + 8) % 2 ^ 64 = callOffset a.preset + 8 :=
        Nat.mod_eq_of_lt (Nat.lt_trans hsmall (by decide))
      have hsum : l.caller.toNat + (callOffset a.preset + 8) < 2 ^ 64 := by omega
      change (sc.reg 1#5).toNat % 2 = 0
      rw [hret, BitVec.toNat_add, BitVec.toNat_ofNat, hmod, Nat.mod_eq_of_lt hsum]
      omega
  refine ⟨⟨⟨⟨v, member, image⟩, adm⟩, ⟨v, member, preset, image⟩⟩, ?_⟩
  intro q hq
  refine ⟨decide_eq_true (wholeState q hq), ?_⟩
  intro h
  change (sc.reg 2#5).toNat - 0 ≤ q.toNat ∧ q.toNat < (sc.reg 2#5).toNat at h
  omega

private theorem leafView {m mf : SailMachine} {s f : CPU} {evs : List Event}
    (walk : SailWalk ramWindowPred m s mf f evs) : StateAgrees ramWindowPred mf f := by
  induction walk with
  | last _ _ _ h => exact h
  | step _ _ _ _ _ ih => exact ih

private theorem leafCalls {m mf : SailMachine} {s f : CPU} {evs : List Event}
    (walk : SailWalk ramWindowPred m s mf f evs) : ∀ ev ∈ evs, ev.target = none := by
  induction walk with
  | last _ _ _ _ =>
    intro ev h
    have eq := List.mem_singleton.mp h
    rw [eq]
  | step _ _ _ _ _ ih =>
    intro ev h
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · exact ih ev h



private def lookupCountSites : List Site :=
  [.restoreState, .restoreIndex, .countUpper, .countLower, .countAddress, .countLoad]

private def lookupPartSites : List Site :=
  [.partUpper, .partLower, .partAddress, .partLoad]

private def lookupBalanceSites : List Site :=
  [.buildersAddress, .stride, .indexOffset, .builderAddress, .balance, .pending, .subtract, .saturation]

private def finishSites (underflow : Bool) : List Site :=
  (if underflow then [.floorZero] else []) ++
    [.unitUpper, .unitLower, .divide, .restoreOut, .writeOut, .success]

private def returnSites : List Site := [.restoreReturn, .deallocate, .returned]

private theorem zeroCPU (s : CPU) : s.reg 0#5 = 0#64 := rfl
private theorem imm16 : (3#6 +++ 0#4 : BitVec 10).signExtend 64 = 48#64 := rfl
private theorem pendingSlot : (1#6 +++ 0#3 : BitVec 9).zeroExtend 64 = 8#64 := rfl
private theorem callStatusReg : 8#5 + (2#3).zeroExtend 5 = 10#5 := rfl
private theorem imm0 : (0#12).signExtend 64 = 0#64 := rfl
private theorem imm72 : (0x48#12).signExtend 64 = 72#64 := rfl
private theorem imm96 : (96#12).signExtend 64 = 96#64 := rfl
private theorem divRest : ((0x3b9ad#20 +++ 0#12 : BitVec 32).signExtend 64 +
    (0xa00#12).signExtend 64) = 1000000000#64 := rfl

private theorem rawPc (s : CPU) (pc : Addr) (mem : Memory) :
    (⟨pc, s.regs, mem⟩ : CPU).pc = pc := rfl

private theorem rawMem (s : CPU) (pc : Addr) (mem : Memory) :
    (⟨pc, s.regs, mem⟩ : CPU).mem = mem := rfl

macro "simpTail" : tactic =>
  `(tactic| simp (config := {decide := true, failIfUnchanged := false}) only
    [afterBlock, blockReady, lookupCountSites, lookupPartSites, lookupBalanceSites, finishSites, returnSites,
     Site.encoding, Encoding.ins, Site.offset, Ins.c, Ins.ldsp, Ins.ld, Ins.sd, Ins.lui, Ins.addi, Ins.cadd,
     Ins.li, Ins.aluR, Ins.mul, Ins.bge, Ins.divu,
     cpuStep, cpuPut_pc, cpuAdvance_pc, cpuPut_mem, cpuAdvance_mem, cpuPut_reg, cpuAdvance_reg,
     dataReady, slotAddr, rawReg, rawPc, rawMem, zeroCPU,
     SlotZero, SlotTwo, SlotThree, SlotFour, imm16, pendingSlot, callStatusReg, imm0, imm72, imm96, divRest,
     ↓reduceIte, BitVec.add_zero, BitVec.zero_add, List.cons_append, List.nil_append])

private theorem addSitePC {n : Nat} (l : Placement) (off : Nat) :
    l.caller + BitVec.ofNat 64 off + BitVec.ofNat 64 n = l.caller + BitVec.ofNat 64 (off + n) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]

private theorem stackDeallocate (s : CPU) : frameBase s + 48#64 = s.reg 2#5 := by
  rw [frameBaseEq, BitVec.sub_add_cancel]

private theorem cbnezState (p : Preset) (l : Placement) (s : CPU)
    (pc : s.pc = l.caller + 24#64) :
    let t := cpuStep s ((Site.callStatus).encoding p).ins
    t.pc = l.caller + addr (if s.reg 10#5 = 0#64 then Site.restoreState.offset p else Site.restoreReturn.offset p) ∧
    t.mem = s.mem ∧ (∀ r, t.reg r = s.reg r) := by
  cases p <;> by_cases h : s.reg 10#5 = 0#64 <;>
    simpTail <;> simp (config := {failIfUnchanged := false}) only
      [pc, h, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte, BitVec.add_assoc] <;>
    trivial

private theorem countWordDeclared {m : Memory} {a : Lantern.Reference.GetBuilderBidLimit.Args}
    (h : ABIEntry m a) :
    Fits (a.state + buildersCountOffset a.preset) 8 ∧
    (a.state + buildersCountOffset a.preset) % 8 = 0 ∧
    (∀ q, Within (a.state + buildersCountOffset a.preset) 8 q → Within a.state a.stateBytes q) := by
  have hfit := h.stateFits
  have hlo := h.buildersAfterFixed
  have hmi := h.buildersInside
  have hhi := h.withdrawalsInside
  have hend := h.logicalInside
  have hal := h.stateAligned
  have hlim := buildersCountOffset_add8_le a.preset
  have hfixed := Lantern.Reference.GetBuilderBidLimit.ABI.accessedPrefix_le_fixed a.preset
  unfold Fits at hfit ⊢
  refine ⟨by omega, ?_, fun q hq => ?_⟩
  · cases a.preset <;> simp only [buildersCountOffset, buildersOffset] <;> omega
  · unfold Within at hq ⊢
    omega

private theorem partWordDeclared {m : Memory} {a : Lantern.Reference.GetBuilderBidLimit.Args}
    (h : ABIEntry m a) :
    Fits (a.state + buildersOffset a.preset) 8 ∧
    (a.state + buildersOffset a.preset) % 8 = 0 ∧
    (∀ q, Within (a.state + buildersOffset a.preset) 8 q → Within a.state a.stateBytes q) := by
  have hfit := h.stateFits
  have hal := h.stateAligned
  obtain ⟨endFits, _, endWithin⟩ := countWordDeclared h
  have hlim := buildersCountOffset_add8_le a.preset
  have ht := h.buildersAfterFixed
  have hw := h.withdrawalsInside
  have hb := h.buildersInside
  have he := h.logicalInside
  have hfixed := Lantern.Reference.GetBuilderBidLimit.ABI.accessedPrefix_le_fixed a.preset
  unfold Fits buildersCountOffset at endFits
  unfold Fits
  refine ⟨by omega, ?_, fun q hq => ?_⟩
  · cases a.preset <;> simp only [buildersOffset] <;> omega
  · unfold Within at hq ⊢
    unfold buildersCountOffset at hlim
    omega

private theorem balanceWordDeclared {m : Memory} {a : Lantern.Reference.GetBuilderBidLimit.Args}
    (h : ABIEntry m a) :
    Fits (builderAddr m a a.builderIndex + builderBalanceOffset) 8 ∧
    (builderAddr m a a.builderIndex + builderBalanceOffset) % 8 = 0 ∧
    (∀ q, Within (builderAddr m a a.builderIndex + builderBalanceOffset) 8 q → Within a.state a.stateBytes q) := by
  have hs := h.stateFits
  have hals := h.stateAligned
  have halp := h.buildersAligned
  have hout := h.buildersInside
  have hw := h.withdrawalsInside
  have hend := h.logicalInside
  have hii := Nat.mul_le_mul_left builderMemBytes (Nat.succ_le_iff.mpr h.indexValid)
  rw [Nat.mul_succ] at hii
  unfold builderMemBytes at hii
  unfold builderAddr builderBalanceOffset Fits at *
  simp only [builderMemBytes] at *
  refine ⟨by omega, by omega, fun q hq => ?_⟩
  unfold Within at hq ⊢
  omega



private theorem stateSameBytes {m n : Memory} {base span : Nat} (fit : Fits base span)
    (same : ∀ q, Within base span q → n q = m q) : Lantern.Reference.SameBytes m n base span := by
  intro j hj
  apply same
  unfold Within addr
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at fit; omega)]
  omega

private theorem frameSameState {s : CPU} {a : Lantern.Reference.GetBuilderBidLimit.Args}
    (h : ABIEntry s.mem a) (ram : RAMWindow (frameBase s) 48)
    (apart : ∀ q, Within a.state a.stateBytes q → ¬Within (frameBase s).toNat 48 q) :
    Lantern.Reference.SameBytes s.mem (savedFrame s) a.state a.stateBytes :=
  stateSameBytes h.stateFits (fun q hq => savedFrameOutside ram q (apart q hq))

private theorem stateWordSame {s : CPU} {a : Lantern.Reference.GetBuilderBidLimit.Args}
    (ram : RAMWindow (frameBase s) 48)
    (apart : ∀ q, Within a.state a.stateBytes q → ¬Within (frameBase s).toNat 48 q)
    {b : Nat} (fit : Fits b 8) (part : ∀ q, Within b 8 q → Within a.state a.stateBytes q) :
    u64At (savedFrame s) b = u64At s.mem b :=
  readWordAgree fit (fun q hq => savedFrameOutside ram q (apart q (part q hq)))

private theorem frameIndexValue {s : CPU} {a : Lantern.Reference.GetBuilderBidLimit.Args}
    (h : ABIEntry s.mem a) (ram : RAMWindow (frameBase s) 48)
    (index : s.reg 11#5 = addr a.builderIndexPtr)
    (apart : ∀ q, Within a.builderIndexPtr 8 q → ¬Within (frameBase s).toNat 48 q) :
    u64At (savedFrame s) (frameBase s).toNat = a.builderIndex := by
  have saved := (readSavedFrame ram).1
  rw [index, readOutsideFrame ram h.indexFits apart, read64Mem_eq_ofNat_u64At _ _ h.indexFits, ← h.indexValue] at saved
  have fa : frameBase s = addr (frameBase s).toNat := by unfold addr; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have fits := frameSaveFits ram (n := 0) (by decide)
  rw [Nat.add_zero] at fits
  conv at saved => lhs; rw [fa]
  rw [read64Mem_eq_ofNat_u64At _ _ fits] at saved
  have n := congrArg BitVec.toNat saved
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Lantern.Reference.GetBuilderBidLimit.u64At_lt _ _),
    Nat.mod_eq_of_lt (h.indexValue ▸ Lantern.Reference.GetBuilderBidLimit.u64At_lt s.mem a.builderIndexPtr)] at n
  exact n

private theorem transportLeafEntry {m n : Memory} {a : Lantern.Reference.GetBuilderBidLimit.Args}
    {idx out : Nat} (h : ABIEntry m a)
    (part : Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.partOffset n
      (Lantern.Reference.GetBuilderBidLimit.toPendingArgs a idx out) = withdrawalsPartOffset m a)
    (count : Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.partCount n
      (Lantern.Reference.GetBuilderBidLimit.toPendingArgs a idx out) = withdrawalsCount m a)
    (indexAligned : idx % 8 = 0) (indexFits : Fits idx 8)
    (outAligned : out % 8 = 0) (outFits : Fits out 8)
    (outState : Apart out 8 a.state a.stateBytes) (outIndex : Apart out 8 idx 8) :
    Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.ABI.Entry n
      (Lantern.Reference.GetBuilderBidLimit.ABI.pendingArgs a idx out) := by
  refine ⟨h.stateAligned, h.stateFits, ?_, ?_, ?_, indexAligned, indexFits, outAligned, outFits, outState, outIndex⟩
  · exact part.symm ▸ h.withdrawalsAligned
  · have hb := h.buildersAfterFixed
    have ho := h.buildersInside
    have bb : Lantern.Reference.GetBuilderBidLimit.ABI.fixedStateBytes a.preset ≤ withdrawalsPartOffset m a := by omega
    exact part.symm ▸ bb
  · have hb := h.withdrawalsInside
    have ho := h.logicalInside
    have bb : withdrawalsPartOffset m a + withdrawalMemBytes * withdrawalsCount m a ≤ a.stateBytes := by omega
    exact part.symm ▸ count.symm ▸ bb

private theorem leafPartOffset {s : CPU} {a : Lantern.Reference.GetBuilderBidLimit.Args}
    (h : ABIEntry s.mem a) (ram : RAMWindow (frameBase s) 48)
    (stateApart : ∀ q, Within a.state a.stateBytes q → ¬Within (frameBase s).toNat 48 q) :
     Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.partOffset (savedFrame s) (leafArgs a s).toArgs =
      withdrawalsPartOffset s.mem a := by
    have wfit := h.footprint.2.1
    have fixed := Lantern.Reference.GetBuilderBidLimit.ABI.accessedPrefix_le_fixed a.preset
    have off := h.buildersAfterFixed
    have ext := h.buildersInside
    have wl := h.withdrawalsInside
    have log := h.logicalInside
    change u64At (savedFrame s) (a.state + builderPendingWithdrawalsOffset a.preset) =
      u64At s.mem (a.state + builderPendingWithdrawalsOffset a.preset)
    apply stateWordSame ram stateApart
    · have bound : builderPendingWithdrawalsOffset a.preset + 8 ≤ beaconStateMinBytes a.preset := by
        cases a.preset <;> decide
      unfold Fits at wfit ⊢
      omega
    · intro q hq
      have bound : builderPendingWithdrawalsOffset a.preset + 8 ≤ beaconStateMinBytes a.preset := by cases a.preset <;> decide
      unfold Within at hq ⊢
      omega

private theorem leafCountEq {s : CPU} {a : Lantern.Reference.GetBuilderBidLimit.Args}
    (h : ABIEntry s.mem a) (ram : RAMWindow (frameBase s) 48)
    (stateApart : ∀ q, Within a.state a.stateBytes q → ¬Within (frameBase s).toNat 48 q) :
     Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.partCount (savedFrame s) (leafArgs a s).toArgs =
      withdrawalsCount s.mem a := by
    have wfit := h.footprint.2.1
    have fixed := Lantern.Reference.GetBuilderBidLimit.ABI.accessedPrefix_le_fixed a.preset
    have off := h.buildersAfterFixed
    have ext := h.buildersInside
    have wl := h.withdrawalsInside
    have log := h.logicalInside
    change u64At (savedFrame s) (a.state + builderPendingWithdrawalsCountOffset a.preset) =
      u64At s.mem (a.state + builderPendingWithdrawalsCountOffset a.preset)
    apply stateWordSame ram stateApart
    · exact wfit
    · intro q hq
      have bound : builderPendingWithdrawalsCountOffset a.preset + 8 ≤ beaconStateMinBytes a.preset := by cases a.preset <;> decide
      unfold Within at hq ⊢
      omega

private theorem leafFootprint {s : CPU} {a : Lantern.Reference.GetBuilderBidLimit.Args}
    (h : ABIEntry s.mem a) (ram : RAMWindow (frameBase s) 48) (aligned : (frameBase s).toNat % 16 = 0)
    (stateApart : ∀ q, Within a.state a.stateBytes q → ¬Within (frameBase s).toNat 48 q)
    (outApart : Apart ((frameBase s).toNat + 8) 8 a.state a.stateBytes) :
    Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.ABI.Entry (savedFrame s) (leafArgs a s) := by
  have a8 : (frameBase s).toNat % 8 = 0 := by
    rw [← Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16), aligned]
  have o8 : ((frameBase s).toNat + 8) % 8 = 0 := by rw [Nat.add_mod, a8]
  have limit : (frameBase s).toNat + 8 ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.add_le_add_left (by decide : 8 ≤ 48) _) (Nat.le_trans ram.2 (by decide))
  have span : Fits ((frameBase s).toNat + 8) 8 := frameSaveFits ram (n := 8) (by decide)
  have apart : Apart ((frameBase s).toNat + 8) 8 (frameBase s).toNat 8 := Or.inr (Nat.le_refl _)
  exact @transportLeafEntry s.mem (savedFrame s) a (frameBase s).toNat ((frameBase s).toNat + 8)
    h (leafPartOffset h ram stateApart) (leafCountEq h ram stateApart) a8 limit o8 span outApart apart

private theorem leafOutcome {s : CPU} {a : Lantern.Reference.GetBuilderBidLimit.Args}
    (h : ABIEntry s.mem a)
    (frameState : Lantern.Reference.SameBytes s.mem (savedFrame s) a.state a.stateBytes)
    (index : u64At (savedFrame s) (frameBase s).toNat = a.builderIndex) :
    Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome (savedFrame s) (leafArgs a s).toArgs =
      pendingOutcome s.mem a := by
  apply Lantern.Reference.GetBuilderBidLimit.twoPhaseOutcome_congr
  · intro j hj
    have heap := h.buildersAfterFixed
    have middle := h.buildersInside
    have used := h.withdrawalsInside
    have total := h.logicalInside
    have bound := Lantern.Reference.GetBuilderBidLimit.ABI.accessedPrefix_le_fixed a.preset
    exact frameState j (by omega)
  · intro j hj
    have used := h.withdrawalsInside
    have total := h.logicalInside
    simpa only [Nat.add_assoc] using frameState (withdrawalsPartOffset s.mem a + j) (by omega)
  · exact index


open Lean Meta Elab Tactic in
elab "splitTopAnd" : tactic => do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  unless target.isAppOfArity ``And 2 do
    throwError "the goal is not a syntactic conjunction"
  evalTactic (← `(tactic| apply And.intro))

open Lean Meta Elab Tactic in
elab "exactHypothesis" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  for hypothesis in ← getLCtx do
    if !hypothesis.isImplementationDetail && (← instantiateMVars hypothesis.type).eqv target then
      goal.assign hypothesis.toExpr
      replaceMainGoal []
      return
  throwError "no syntactically matching hypothesis"

set_option maxHeartbeats 2000000 in
private theorem countBlock {l : Placement} {p : Preset} {t : CPU}
    (pc : t.pc = l.caller + addr (Site.restoreState.offset p))
    (code : CallerCodePlaced l p t.mem)
    (stackState : read64Mem t.mem (t.reg 2#5 + 16#64) = addr state)
    (stackIndex : read64Mem t.mem (t.reg 2#5) = addr index)
    (slotState : wordRAM (t.reg 2#5 + 16#64)) (slotIndex : wordRAM (t.reg 2#5))
    (countRAM : wordRAM (addr (state + buildersCountOffset p))) :
    let f := afterBlock p t lookupCountSites
    blockReady l p t lookupCountSites ∧
    f.pc = l.caller + addr (Site.partUpper.offset p) ∧ f.mem = t.mem ∧
    f.reg 5#5 = addr state ∧ f.reg 6#5 = addr index ∧
    (∀ r, r ≠ 5#5 → r ≠ 6#5 → r ≠ 17#5 → r ≠ 28#5 → f.reg r = t.reg r) := by
  cases p <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simpTail
  all_goals simp (config := {failIfUnchanged := false}) only [pc, addr, stackState, stackIndex]
  all_goals try
    (intro r h5 h6 h17 h28
     by_cases hz : r = 0
     · subst r; rfl
     · simp only [hz, h5, h6, h17, h28, ↓reduceIte])
  all_goals simp (config := {failIfUnchanged := false}) only [Site.offset, BitVec.add_assoc]
  all_goals repeat' splitTopAnd
  all_goals try exactHypothesis
  all_goals try exact True.intro
  all_goals try rfl
  · have eq : (668#20 +++ 0#12 : BitVec 32).signExtend 64 +
        ((1280#12).signExtend 64 + addr state) = addr (state + buildersCountOffset .mainnet) := by
      rw [← BitVec.add_assoc, BitVec.add_comm, show addr (state + buildersCountOffset .mainnet) =
        addr state + 0x29c500#64 by unfold addr; rw [BitVec.ofNat_add]; rfl]
      rfl
    rw [eq]; exact countRAM
  · have eq : 12288#64 + ((2432#12).signExtend 64 + addr state) =
        addr (state + buildersCountOffset .minimal) := by
      rw [← BitVec.add_assoc, BitVec.add_comm, show addr (state + buildersCountOffset .minimal) =
        addr state + 0x2980#64 by unfold addr; rw [BitVec.ofNat_add]; rfl]
      rfl
    rw [eq]; exact countRAM


set_option maxHeartbeats 2000000 in
private theorem partBlock {l : Placement} {p : Preset} {t : CPU}
    {a : Lantern.Reference.GetBuilderBidLimit.Args}
    (pc : t.pc = l.caller + addr (Site.partUpper.offset p))
    (code : CallerCodePlaced l p t.mem)
    (state : t.reg 5#5 = addr a.state)
    (partRAM : wordRAM (addr (a.state + buildersOffset p)))
    (partVal : read64Mem t.mem (addr (a.state + buildersOffset p)) = addr part) :
    let f := afterBlock p t lookupPartSites
    blockReady l p t lookupPartSites ∧
    f.pc = l.caller + addr (Site.buildersAddress.offset p) ∧ f.mem = t.mem ∧ f.reg 7#5 = addr part ∧
    (∀ r, r ≠ 7#5 → r ≠ 17#5 → f.reg r = t.reg r) := by
  cases p <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals simpTail
  all_goals try (simp (config := {failIfUnchanged := false}) only [pc, Site.offset, BitVec.add_assoc]; rfl)
  all_goals try
    (intro r h7 h17
     by_cases hz : r = 0
     · subst r; rfl
     · simp only [hz, h7, h17, ↓reduceIte])
  all_goals simp (config := {failIfUnchanged := false}) only [pc, Site.offset, BitVec.add_assoc, state]
  all_goals repeat' splitTopAnd
  all_goals try exactHypothesis
  all_goals try exact True.intro
  all_goals try rfl
  · have eq : (668#20 +++ 0#12 : BitVec 32).signExtend 64 +
        ((1272#12).signExtend 64 + addr a.state) = addr (a.state + buildersOffset .mainnet) := by
      rw [← BitVec.add_assoc, BitVec.add_comm, show addr (a.state + buildersOffset .mainnet) =
        addr a.state + 0x29c4f8#64 by unfold addr; rw [BitVec.ofNat_add]; rfl]
      rfl
    rw [eq]; exact partRAM
  · have eq : (668#20 +++ 0#12 : BitVec 32).signExtend 64 +
        ((1272#12).signExtend 64 + addr a.state) = addr (a.state + buildersOffset .mainnet) := by
      rw [← BitVec.add_assoc, BitVec.add_comm, show addr (a.state + buildersOffset .mainnet) =
        addr a.state + 0x29c4f8#64 by unfold addr; rw [BitVec.ofNat_add]; rfl]
      rfl
    rw [eq]; exact partVal
  · have eq : 12288#64 + ((2424#12).signExtend 64 + addr a.state) =
        addr (a.state + buildersOffset .minimal) := by
      rw [← BitVec.add_assoc, BitVec.add_comm, show addr (a.state + buildersOffset .minimal) =
        addr a.state + 0x2978#64 by unfold addr; rw [BitVec.ofNat_add]; rfl]
      rfl
    rw [eq]; exact partRAM
  · have eq : 12288#64 + ((2424#12).signExtend 64 + addr a.state) =
        addr (a.state + buildersOffset .minimal) := by
      rw [← BitVec.add_assoc, BitVec.add_comm, show addr (a.state + buildersOffset .minimal) =
        addr a.state + 0x2978#64 by unfold addr; rw [BitVec.ofNat_add]; rfl]
      rfl
    rw [eq]; exact partVal


set_option maxHeartbeats 1500000 in
private theorem balanceBlock {l : Placement} {p : Preset} {t : CPU}
    (pc : t.pc = l.caller + addr (Site.buildersAddress.offset p))
    (code : CallerCodePlaced l p t.mem)
    (hs : t.reg 5#5 = addr state) (hi : t.reg 6#5 = addr index) (hp : t.reg 7#5 = addr part)
    (indexFits : index < 2 ^ 64)
    (balRAM : wordRAM (addr (state + part + 96 * index + 72)))
    (pendRAM : wordRAM (t.reg 2#5 + 8#64))
    (balVal : read64Mem t.mem (addr (state + part + 96 * index + 72)) = addr balance)
    (pendVal : read64Mem t.mem (t.reg 2#5 + 8#64) = addr pending)
    (balanceFits : balance < 2 ^ 64) (pendingFits : pending < 2 ^ 64) :
    let f := afterBlock p t lookupBalanceSites
    blockReady l p t lookupBalanceSites ∧
    f.pc = l.caller + addr (if balance < pending then Site.floorZero.offset p else Site.unitUpper.offset p) ∧
    f.mem = t.mem ∧
    (balance ≥ pending → f.reg 29#5 = addr (balance - pending)) ∧
    (∀ r, r ≠ 6#5 → r ≠ 7#5 → r ≠ 28#5 → r ≠ 29#5 → f.reg r = t.reg r) := by
  have idx : (addr index).toNat = index := by
    exact Nat.mod_eq_of_lt indexFits
  have bal : (addr balance).toNat = balance := Nat.mod_eq_of_lt balanceFits
  have pend : (addr pending).toNat = pending := Nat.mod_eq_of_lt pendingFits
  have scale : BitVec.ofNat 64 ((index * 96) % 2 ^ 64) = addr (96 * index) := by
    apply BitVec.eq_of_toNat_eq
    simp [addr, BitVec.toNat_ofNat, Nat.mul_comm]
  have dest : addr part + addr state + addr (96 * index) + 72#64 =
      addr (state + part + 96 * index + 72) := by
    unfold addr
    simp only [BitVec.ofNat_add]
    rw [BitVec.add_comm (BitVec.ofNat 64 state) (BitVec.ofNat 64 part)]
  have subtract (hge : pending ≤ balance) :
      addr balance - addr pending = addr (balance - pending) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by exact BitVec.le_def.mpr (by omega : (addr pending).toNat ≤ (addr balance).toNat))]
    rw [bal, pend]
    exact (Nat.mod_eq_of_lt (by omega : balance - pending < 2 ^ 64)).symm
  cases p <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals simpTail
  all_goals try
    (intro r h6 h7 h28 h29
     by_cases hz : r = 0
     · subst r; rfl
     · simp only [hz, h6, h7, h28, h29, ↓reduceIte])
  all_goals simp (config := {failIfUnchanged := false}) only [hi, hp, hs, idx, show (96#64 : Addr).toNat = 96 from rfl, scale, dest, balVal, pendVal, bal, pend]
  all_goals try exact subtract
  all_goals simp (config := {failIfUnchanged := false}) only [pc, Site.offset, BitVec.add_assoc]
  all_goals repeat' first | assumption | rfl | exact True.intro | apply And.intro

  all_goals
    by_cases hlt : balance < pending
    · have hnot : ¬pending ≤ balance := by omega
      simp only [hlt, hnot, ↓reduceIte, ]
      rfl
    · have hle : pending ≤ balance := by omega
      simp only [hlt, hle, ↓reduceIte, ]
      rfl

private theorem endBlock {l : Placement} {p : Preset} {t : CPU} (u : Bool)
    (pc : t.pc = l.caller + addr (if u then Site.floorZero.offset p else Site.unitUpper.offset p))
    (code : CallerCodePlaced l p t.mem)
    (word : u = false → t.reg 29#5 = addr remainder) (bound : remainder < 2 ^ 64)
    (dst : read64Mem t.mem (t.reg 2#5 + 24#64) = addr out)
    (saveRAM : wordRAM (t.reg 2#5 + 24#64)) (outRAM : wordRAM (addr out))
    (changedCode : ∀ v, CallerCodePlaced l p (store64Mem t.mem (addr out) v)) :
    let f := afterBlock p t (finishSites u)
    blockReady l p t (finishSites u) ∧
    f.pc = l.caller + addr (Site.restoreReturn.offset p) ∧
    f.mem = store64Mem t.mem (addr out) (addr (if u then 0 else remainder / 1000000000)) ∧
    f.reg 10#5 = 0#64 ∧
    (∀ r, r ≠ 5#5 → r ≠ 10#5 → r ≠ 11#5 → r ≠ 28#5 → r ≠ 29#5 → f.reg r = t.reg r) := by
  have normal : (addr remainder).toNat = remainder := Nat.mod_eq_of_lt bound
  cases p <;> cases u <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals simpTail
  all_goals try
    (intro r h5 h10 h11 h28 h29
     by_cases hz : r = 0
     · subst r; rfl
     · simp only [hz, h5, h10, h11, h28, h29, ↓reduceIte])
  all_goals try
    (have hw := word rfl
     simp (config := {failIfUnchanged := false}) only [hw, normal])
  all_goals simp (config := {failIfUnchanged := false}) only [pc, Site.offset, dst, BitVec.add_assoc,
    Bool.false_eq_true, ↓reduceIte]
  all_goals try rfl
  all_goals repeat' first | exact code | exact saveRAM | exact outRAM | exact changedCode _ | trivial | apply And.intro

private theorem returnBlock {l : Placement} {p : Preset} {s t : CPU}
    (pc : t.pc = l.caller + addr (Site.restoreReturn.offset p))
    (code : CallerCodePlaced l p t.mem)
    (stack : t.reg 2#5 = frameBase s)
    (saved : read64Mem t.mem (frameBase s + 32#64) = s.reg 1#5)
    (ram : wordRAM (frameBase s + 32#64))
    (even : (s.reg 1#5).toNat % 2 = 0) :
    let f := afterBlock p t returnSites
    blockReady l p t returnSites ∧
    f.pc = s.reg 1#5 ∧ f.mem = t.mem ∧ f.reg 1#5 = s.reg 1#5 ∧ f.reg 2#5 = s.reg 2#5 ∧
    (∀ r, r ≠ 1#5 → r ≠ 2#5 → f.reg r = t.reg r) := by
  have mask : s.reg 1#5 &&& ~~~(1 : Addr) = s.reg 1#5 := by
    have hz : (s.reg 1#5)[0] = false := by
      rw [BitVec.getElem_eq_testBit_toNat]
      exact Nat.mod_two_eq_zero_iff_testBit_zero.mp even
    apply BitVec.eq_of_getElem_eq
    intro i h
    by_cases hi : i = 0
    · subst i; simp [hz]
    · have k : (18446744073709551614#64 : BitVec 64)[i] = true := by revert h hi; revert i; decide
      change (s.reg 1#5 &&& 18446744073709551614#64)[i] = _
      simp only [BitVec.getElem_and, k, Bool.and_true]
  cases p <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simpTail
  all_goals try
    (intro r h1 h2
     by_cases hz : r = 0
     · subst r; rfl
     · simp only [hz, h1, h2, ↓reduceIte])
  all_goals simp (config := {failIfUnchanged := false}) only [pc, stack, saved, stackDeallocate, mask, BitVec.add_assoc]
  all_goals simp (config := {failIfUnchanged := false}) only [Site.offset]
  all_goals repeat' first | assumption | rfl | exact True.intro | apply And.intro


private def leafCallState (l : Placement) (s : CPU) : CPU :=
  cpuStep (cpuStep s (auipc l.upperImmediate)) (jalr l.lowerImmediate)

private def callEvents (l : Placement) (s : CPU) : List Event :=
  let next := cpuStep s (auipc l.upperImmediate)
  [⟨s.pc, s.reg 2#5, [], none⟩, ⟨next.pc, next.reg 2#5, [], some l.callee⟩]

private def tailBeforeSaturation : List Site := lookupCountSites ++ lookupPartSites ++ lookupBalanceSites

private def tailSites (l : Placement) (p : Preset) (s : CPU) : List Site :=
  let afterStatus := cpuStep s ((Site.callStatus).encoding p).ins
  if s.reg 10#5 = 0#64 then
    let b := afterBlock p afterStatus tailBeforeSaturation
    .callStatus :: (tailBeforeSaturation ++
      finishSites (b.pc == l.caller + addr (Site.floorZero.offset p)) ++ returnSites)
  else .callStatus :: returnSites

/-- One run consists of ordinary caller retirements, the two encoded linked
call retirements, the genuine pending helper Sail walk, and the selected return path. -/
private inductive LinkedWalk (l : Placement) (p : Preset) :
    SailMachine → CPU → SailMachine → CPU → List Event → Prop where
  | body {m mp mu mc ml mf : SailMachine} {s sc f : CPU} {leaf : List Event} :
      BlockRun p prefixSites m s mp (afterBlock p s prefixSites) →
      stepScalar.run mp = .ok (some (auipc l.upperImmediate)) mu →
      stepScalar.run mu = .ok (some (jalr l.lowerImmediate)) mc →
      SailWalk ramWindowPred mc (leafCallState l (afterBlock p s prefixSites)) ml sc leaf →
      BlockRun p (tailSites l p sc) ml sc mf f →
      LinkedWalk l p m s mf f
        (blockTrace p s prefixSites ++ callEvents l (afterBlock p s prefixSites) ++ leaf ++ blockTrace p sc (tailSites l p sc))

private theorem LinkedWalk.unique {l : Placement} {p : Preset} {m f g : SailMachine}
    {s fc gc : CPU} {evs trace : List Event}
    (left : LinkedWalk l p m s f fc evs) (right : LinkedWalk l p m s g gc trace) :
    f = g ∧ fc = gc ∧ evs = trace := by
  cases left with
  | body pref au jr leaf tail =>
    cases right with
    | body pref' au' jr' leaf' tail' =>
      obtain ⟨rfl, _⟩ := BlockRun.unique pref pref'
      rw [au] at au'; cases au'
      rw [jr] at jr'; cases jr'
      obtain ⟨rfl, rfl, rfl⟩ := GenericSailWalk.unique leaf leaf'
      obtain ⟨rfl, rfl⟩ := BlockRun.unique tail tail'
      exact ⟨rfl, rfl, rfl⟩

private theorem afterBlock_append (p : Preset) (s : CPU) (xs ys : List Site) :
    afterBlock p s (xs ++ ys) = afterBlock p (afterBlock p s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih _

private theorem blockReady_append (l : Placement) (p : Preset) (s : CPU) (xs ys : List Site)
    (left : blockReady l p s xs) (right : blockReady l p (afterBlock p s xs) ys) :
    blockReady l p s (xs ++ ys) := by
  induction xs generalizing s with
  | nil => exact right
  | cons x xs ih =>
    exact ⟨left.1, left.2.1, left.2.2.1, ih _ left.2.2.2 right⟩

private theorem blockTrace_append (p : Preset) (s : CPU) (xs ys : List Site) :
    blockTrace p s (xs ++ ys) = blockTrace p s xs ++ blockTrace p (afterBlock p s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, blockTrace, afterBlock, ih]

private def linkedName (l : Placement) (pc : Addr) : String :=
  if pc = l.callee then "lantern_get_pending_balance_to_withdraw_for_builder" else ""

private def callerEnv (l : Placement) (p : Preset) (m : SailMachine) (s : CPU) : Env where
  sail := m
  cpu := s
  base := l.caller
  textBytes := fetchBytes p
  entryOffset := 0
  bound := 48
  calleeName := linkedName l
  view := StateAgrees ramWindowPred m s
  board := ScalarBoard m
  placed := CallerCodePlaced l p s.mem ∧ CodePlaced p l.callee s.mem
  imageRead := ∀ q, Within l.caller.toNat (fetchBytes p) q → ramWindowPred q 1 = true
  canRead := ramWindowPred
  canWrite := ramWindowPred
  execRun := LinkedWalk l p

def machine : Lantern.Contract.Machine Lantern.Reference.GetBuilderBidLimit.Args where
  Env := Env
  Final := Final
  admissible e m a := ∃ l, e = callerEnv l a.preset e.sail e.cpu ∧ l.Valid a.preset ∧
    Admissible (Lantern.Reference.GetBuilderBidLimit.argsList a) 48
      (ABISpec.readable m a) (ABISpec.writable m a) e m ∧
    (∀ q, Lantern.Proofs.RISCV64.Contract.stack e q → ¬Within l.callee.toNat (fetchTextBytes a.preset) q) ∧
    (∀ q, ABISpec.writable m a q → ¬Within l.callee.toNat (fetchTextBytes a.preset) q)
  stack := Lantern.Proofs.RISCV64.Contract.stack
  exec := Exec
  returned e f := Returned e f ∧ SystemRegistersAgree e.sail f.sail
  samePublic e f := SamePublic e f ∧ e.calleeName = f.calleeName

def stepBound (m : Memory) (a : Lantern.Reference.GetBuilderBidLimit.Args) : Nat :=
  100 + lantern_get_pending_balance_to_withdraw_for_builder.stepBound m
    (Lantern.Reference.GetBuilderBidLimit.toPendingArgs a a.builderIndexPtr a.out)



private theorem savedFrameStack (l : Placement) (p : Preset) (m : SailMachine) (s : CPU)
    (lo : 48 ≤ (s.reg 2#5).toNat) (q : Addr) :
    Lantern.Proofs.RISCV64.Contract.stack (callerEnv l p m s) q ↔ Within (frameBase s).toNat 48 q := by
  change ((s.reg 2#5).toNat - 48 ≤ q.toNat ∧ q.toNat < (s.reg 2#5).toNat) ↔ _
  rw [frameBaseNat s lo]
  unfold Within
  omega

private theorem apartOfPoints {b n k span : Nat} (fit : Fits b n)
    (nPos : 0 < n) (spanPos : 0 < span)
    (separate : ∀ q, Within b n q → ¬Within k span q) : Apart b n k span := by
  by_contra common
  unfold Apart at common
  let lower := max b k
  have lt₁ : lower < b + n := by dsimp [lower]; omega
  have lt₂ : lower < k + span := by dsimp [lower]; omega
  have hnat : (addr lower).toNat = lower := by
    unfold addr Fits at *
    exact Nat.mod_eq_of_lt (by omega)
  apply separate (addr lower)
  · unfold Within; rw [hnat]; dsimp [lower]; omega
  · unfold Within; rw [hnat]; dsimp [lower]; omega

private theorem leafPartCount {s : CPU} {a : Lantern.Reference.GetBuilderBidLimit.Args}
    (h : ABIEntry s.mem a) (ram : RAMWindow (frameBase s) 48)
    (outside : ∀ q, Within a.state a.stateBytes q → ¬Within (frameBase s).toNat 48 q) :
    Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.partCount (savedFrame s) (leafArgs a s).toArgs =
      withdrawalsCount s.mem a := by
  apply stateWordSame ram outside h.footprint.2.1
  intro q hq
  have fixed := Lantern.Reference.GetBuilderBidLimit.ABI.accessedPrefix_le_fixed a.preset
  have b := h.buildersAfterFixed
  have c := h.buildersInside
  have w := h.withdrawalsInside
  have logical := h.logicalInside
  have bound : builderPendingWithdrawalsCountOffset a.preset + 8 ≤ beaconStateMinBytes a.preset := by
    cases a.preset <;> decide
  have form : a.state ≤ q.toNat ∧ q.toNat < a.state + builderPendingWithdrawalsCountOffset a.preset + 8 := by
    exact ⟨Nat.le_trans (Nat.le_add_right _ _) hq.1, hq.2⟩
  unfold Within
  omega

private theorem boundedLeaf {s : CPU} {a : Lantern.Reference.GetBuilderBidLimit.Args}
    (h : ABIEntry s.mem a) (ram : RAMWindow (frameBase s) 48)
    (outside : ∀ q, Within a.state a.stateBytes q → ¬Within (frameBase s).toNat 48 q) :
    lantern_get_pending_balance_to_withdraw_for_builder.ABI.stepBound (savedFrame s) (leafArgs a s) + 100 =
      stepBound s.mem a := by
  unfold lantern_get_pending_balance_to_withdraw_for_builder.ABI.stepBound
    lantern_get_pending_balance_to_withdraw_for_builder.stepBound stepBound
  rw [leafPartCount h ram outside]
  change 19 + 10 * withdrawalsCount s.mem a + 9 * paymentsCount a.preset + 100 =
    100 + (19 + 10 * withdrawalsCount s.mem a + 9 * paymentsCount a.preset)
  omega

private theorem frameByteApart {s : CPU} {a : Lantern.Reference.GetBuilderBidLimit.Args}
    (h : ABIEntry s.mem a) (ram : RAMWindow (frameBase s) 48)
    (outside : ∀ q, Within a.state a.stateBytes q → ¬Within (frameBase s).toNat 48 q) :
    Apart ((frameBase s).toNat + 8) 8 a.state a.stateBytes := by
  have positive : 0 < a.stateBytes := by
    have hfixed : 0 < Lantern.Reference.GetBuilderBidLimit.ABI.fixedStateBytes a.preset := by cases a.preset <;> decide
    have ha := h.buildersAfterFixed
    have hb := h.buildersInside
    have hc := h.withdrawalsInside
    have hd := h.logicalInside
    omega
  apply apartOfPoints (frameSaveFits ram (n := 8) (by decide)) (by decide) positive
  intro q hq hs
  exact outside q hs (frameByte ram (n := 8) (by decide) hq).1

private structure CallContext
    (l : Placement) (a : Lantern.Reference.GetBuilderBidLimit.Args) (m : SailMachine) (s : CPU) where
  frameRam : RAMWindow (frameBase s) 48
  stateRam : ∀ q, Within a.state a.stateBytes q → RAMWindow q 1
  stateSeparate : ∀ q, Within a.state a.stateBytes q → ¬Within (frameBase s).toNat 48 q
  indexSeparate : ∀ q, Within a.builderIndexPtr 8 q → ¬Within (frameBase s).toNat 48 q
  outSeparate : ∀ q, Within a.out 8 q → ¬Within (frameBase s).toNat 48 q
  stateReg : s.reg 10#5 = addr a.state
  indexReg : s.reg 11#5 = addr a.builderIndexPtr
  outReg : s.reg 12#5 = addr a.out
  aligned : (frameBase s).toNat % 16 = 0
  returnEven : (s.reg 1#5).toNat % 2 = 0
  frameCaller : ∀ q, Within l.caller.toNat (fetchBytes a.preset) q → ¬Within (frameBase s).toNat 48 q
  frameCallee : ∀ q, Within l.callee.toNat (fetchTextBytes a.preset) q → ¬Within (frameBase s).toNat 48 q
  outCaller : ∀ q, Within a.out 8 q → ¬Within l.caller.toNat (fetchBytes a.preset) q
  writeRam : ∀ q, Within a.out 8 q → RAMWindow q 1
  loaded : CallerCodePlaced l a.preset s.mem
  leafLoaded : CodePlaced a.preset l.callee s.mem
  prefixReady : blockReady l a.preset s prefixSites
  stateBytes : Lantern.Reference.SameBytes s.mem (savedFrame s) a.state a.stateBytes
  leafEntry : Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.ABI.Entry (savedFrame s) (leafArgs a s)
  indexValue : u64At (savedFrame s) (frameBase s).toNat = a.builderIndex

private theorem callContext {l : Placement} {a : Lantern.Reference.GetBuilderBidLimit.Args} {m : SailMachine} {s : CPU}
    (entry : ABIEntry s.mem a) (valid : l.Valid a.preset)
    (adm : Admissible (Lantern.Reference.GetBuilderBidLimit.argsList a) 48
      (ABISpec.readable s.mem a) (ABISpec.writable s.mem a) (callerEnv l a.preset m s) s.mem)
    (separate : ∀ q, Lantern.Proofs.RISCV64.Contract.stack (callerEnv l a.preset m s) q → ¬Within l.callee.toNat (fetchTextBytes a.preset) q) :
    CallContext l a m s := by
  have before : 48 ≤ (s.reg 2#5).toNat := by have := adm.stackRAM.1; exact Nat.le_trans (by decide) this
  have region q := savedFrameStack l a.preset m s before q
  have ram := frameRAM adm.stackRAM
  have aligned := frameAligned before adm.spAligned
  have sx q (hq : Within a.state a.stateBytes q) (hs : Within (frameBase s).toNat 48 q) :=
    (adm.stackApart q ((region q).mpr hs)).2.1 (Or.inl hq)
  have ix q (hq : Within a.builderIndexPtr 8 q) (hs : Within (frameBase s).toNat 48 q) :=
    (adm.stackApart q ((region q).mpr hs)).2.1 (Or.inr hq)
  have ox q (hq : Within a.out 8 q) (hs : Within (frameBase s).toNat 48 q) :=
    (adm.stackApart q ((region q).mpr hs)).2.2 hq
  have cx q (hq : Within l.caller.toNat (fetchBytes a.preset) q) (hs : Within (frameBase s).toNat 48 q) :=
    (adm.stackApart q ((region q).mpr hs)).1 hq
  have px q (hq : Within l.callee.toNat (fetchTextBytes a.preset) q) (hs : Within (frameBase s).toNat 48 q) :=
    separate q ((region q).mpr hs) hq
  have state : s.reg 10#5 = addr a.state := adm.argRegs 0 (by change 0 < 3; decide)
  have idx : s.reg 11#5 = addr a.builderIndexPtr := adm.argRegs 1 (by change 1 < 3; decide)
  have out : s.reg 12#5 = addr a.out := adm.argRegs 2 (by change 2 < 3; decide)
  have indexRam : wordRAM (s.reg 11#5) := idx ▸ wordRAM_of_bytes entry.indexFits entry.indexAligned
    (fun q hq => of_decide_eq_true (adm.readPerm q (Or.inr hq)))
  have pc : s.pc = l.caller := by simpa only [callerEnv, BitVec.add_zero] using adm.pc
  exact ⟨ram, fun q hq => of_decide_eq_true (adm.readPerm q (Or.inl hq)), sx, ix, ox,
    state, idx, out, aligned, adm.raEven, cx, px, fun q hq => adm.dataApart q hq,
    fun q hq => of_decide_eq_true (adm.writePerm q hq).1, adm.placed.1, adm.placed.2,
    prefixReady valid adm.placed.1 pc ram aligned indexRam cx, frameSameState entry ram sx,
    leafFootprint entry ram aligned sx (frameByteApart entry ram sx), frameIndexValue entry ram idx ix⟩


private theorem leafFrameOutside {s f : CPU} {a : Lantern.Reference.GetBuilderBidLimit.Args}
    (ram : RAMWindow (frameBase s) 48)
    (after : ∀ q, ¬Within (leafArgs a s).out 8 q → f.mem q = savedFrame s q) :
    ∀ q, ¬Within (frameBase s).toNat 48 q → f.mem q = s.mem q := by
  intro q hq
  have safe : ¬Within (leafArgs a s).out 8 q :=
    fun ho => hq (frameByte ram (n := 8) (by decide) ho).1
  rw [after q safe, savedFrameOutside ram q hq]

private theorem leafSlotKeep {s : CPU} {mem : Memory} (ram : RAMWindow (frameBase s) 48)
    (after : ∀ q, ¬Within ((frameBase s).toNat + 8) 8 q → mem q = savedFrame s q)
    {n : Nat} (hn : n + 8 ≤ 48) (apart : n + 8 ≤ 8 ∨ 16 ≤ n) :
    read64Mem mem (frameBase s + addr n) = read64Mem (savedFrame s) (frameBase s + addr n) := by
  rw [saveAddr, read64Mem_eq_ofNat_u64At _ _ (frameSaveFits ram hn),
    read64Mem_eq_ofNat_u64At _ _ (frameSaveFits ram hn)]
  apply congrArg (BitVec.ofNat 64)
  apply readWordAgree (frameSaveFits ram hn)
  intro q hq
  exact after q (by
    unfold Within at hq ⊢
    omega)

private theorem frameIndexWord {s : CPU} {a : Lantern.Reference.GetBuilderBidLimit.Args}
    (entry : ABIEntry s.mem a) (ram : RAMWindow (frameBase s) 48)
    (index : s.reg 11#5 = addr a.builderIndexPtr)
    (apart : ∀ q, Within a.builderIndexPtr 8 q → ¬Within (frameBase s).toNat 48 q) :
    read64Mem (savedFrame s) (frameBase s) = addr a.builderIndex := by
  calc
    _ = read64Mem (savedBeforeIndex s) (s.reg 11#5) := (readSavedFrame ram).1
    _ = read64Mem (savedBeforeIndex s) (addr a.builderIndexPtr) := congrArg _ index
    _ = read64Mem s.mem (addr a.builderIndexPtr) := readOutsideFrame ram entry.indexFits apart
    _ = addr (u64At s.mem a.builderIndexPtr) := read64Mem_eq_ofNat_u64At _ _ entry.indexFits
    _ = addr a.builderIndex := congrArg addr entry.indexValue.symm

private theorem leafSlots {s f : CPU} {a : Lantern.Reference.GetBuilderBidLimit.Args}
    (ram : RAMWindow (frameBase s) 48)
    (after : ∀ q, ¬Within ((frameBase s).toNat + 8) 8 q → f.mem q = savedFrame s q)
    (index : read64Mem (savedFrame s) (frameBase s) = addr a.builderIndex) :
    read64Mem f.mem (frameBase s) = addr a.builderIndex ∧
    read64Mem f.mem (frameBase s + 16#64) = s.reg 10#5 ∧
    read64Mem f.mem (frameBase s + 24#64) = s.reg 12#5 ∧
    read64Mem f.mem (frameBase s + 32#64) = s.reg 1#5 := by
  have iz := leafSlotKeep ram after (n := 0) (by decide) (by decide)
  have z : frameBase s + addr 0 = frameBase s := BitVec.add_zero _
  rw [z] at iz
  have i : read64Mem f.mem (frameBase s) = addr a.builderIndex := iz.trans index
  have orig := readSavedFrame ram
  have st := leafSlotKeep ram after (n := 16) (by decide) (by decide)
  have o := leafSlotKeep ram after (n := 24) (by decide) (by decide)
  have r := leafSlotKeep ram after (n := 32) (by decide) (by decide)
  exact ⟨i, st.trans orig.2.1, o.trans orig.2.2.1, r.trans orig.2.2.2⟩

private theorem leafSaved {l : Placement} {p : Preset} {s sc t : CPU} {m f : SailMachine}
    (entry : Returned (leafEnv l p m sc) ⟨f, t⟩)
    (setup : ∀ r, r ≠ 1#5 → r ≠ 2#5 → r ≠ 11#5 → r ≠ 12#5 → sc.reg r = s.reg r)
    (stack : sc.reg 2#5 = frameBase s) :
    t.reg 2#5 = frameBase s ∧
    (∀ r ∈ lp64dPreservedRegs, r ≠ 1 → r ≠ 2 → t.reg (BitVec.ofNat 5 r) = s.reg (BitVec.ofNat 5 r)) := by
  constructor
  · exact (entry.2 2 (by decide)).trans stack
  · intro r hr h1 h2
    have fit : r < 32 := by
      simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    have h11 : r ≠ 11 := by
      intro h; subst r; exact (by decide : 11 ∉ lp64dPreservedRegs) hr
    have h12 : r ≠ 12 := by
      intro h; subst r; exact (by decide : 12 ∉ lp64dPreservedRegs) hr
    have ne (n : Nat) (hn : n < 32) (h : r ≠ n) : (BitVec.ofNat 5 r) ≠ BitVec.ofNat 5 n := by
      intro eq
      apply h
      have e := congrArg BitVec.toNat eq
      simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit, Nat.mod_eq_of_lt hn] using e
    exact (entry.2 r hr).trans (setup _ (ne 1 (by decide) h1) (ne 2 (by decide) h2)
      (ne 11 (by decide) h11) (ne 12 (by decide) h12))

private structure LeafResult (l : Placement) (a : Lantern.Reference.GetBuilderBidLimit.Args) (m : SailMachine)
    (s : CPU) (lf : SailMachine) (t : CPU) (events : List Event) where
  prefixSail : SailMachine
  auipcSail : SailMachine
  entrySail : SailMachine
  prefixRun : BlockRun a.preset prefixSites m s prefixSail (afterBlock a.preset s prefixSites)
  auipcStep : stepScalar.run prefixSail = .ok (some (auipc l.upperImmediate)) auipcSail
  jalrStep : stepScalar.run auipcSail = .ok (some (jalr l.lowerImmediate)) entrySail
  admission : lantern_get_pending_balance_to_withdraw_for_builder.ABI.machine.admissible
    (leafEnv l a.preset entrySail (leafCallState l (afterBlock a.preset s prefixSites)))
    (savedFrame s) (leafArgs a s)
  walk : SailWalk ramWindowPred entrySail (leafCallState l (afterBlock a.preset s prefixSites)) lf t events
  frame : SystemRegistersAgree m lf
  board : ScalarBoard lf
  view : StateAgrees ramWindowPred lf t
  kept : ∀ q, ¬Within (frameBase s).toNat 48 q → t.mem q = s.mem q
  returnPC : t.pc = l.caller + 24#64
  stack : t.reg 2#5 = frameBase s
  registers : ∀ r ∈ lp64dPreservedRegs, r ≠ 1 → r ≠ 2 →
    t.reg (BitVec.ofNat 5 r) = s.reg (BitVec.ofNat 5 r)
  stackState : read64Mem t.mem (frameBase s + 16#64) = s.reg 10#5
  stackIndex : read64Mem t.mem (frameBase s) = addr a.builderIndex
  stackOut : read64Mem t.mem (frameBase s + 24#64) = s.reg 12#5
  stackReturn : read64Mem t.mem (frameBase s + 32#64) = s.reg 1#5
  result : match pendingOutcome s.mem a with
    | some k => (t.reg 10#5).toNat = 0 ∧ k < 2 ^ 64 ∧
        read64Mem t.mem (frameBase s + 8#64) = addr k
    | none => (t.reg 10#5).toNat = Lantern.Reference.Status.INVALID_OVERFLOW
  leafSteps : events.length ≤ lantern_get_pending_balance_to_withdraw_for_builder.ABI.stepBound (savedFrame s) (leafArgs a s)
  leafDepth : (project (leafEnv l a.preset entrySail (leafCallState l (afterBlock a.preset s prefixSites))) t events).stack = 0



private structure LeafEntry (l : Placement) (a : Lantern.Reference.GetBuilderBidLimit.Args)
    (m : SailMachine) (s : CPU) where
  prefixSail : SailMachine
  auipcSail : SailMachine
  entrySail : SailMachine
  prefixRun : BlockRun a.preset prefixSites m s prefixSail (afterBlock a.preset s prefixSites)
  auipcStep : stepScalar.run prefixSail = .ok (some (auipc l.upperImmediate)) auipcSail
  jalrStep : stepScalar.run auipcSail = .ok (some (jalr l.lowerImmediate)) entrySail
  admission : lantern_get_pending_balance_to_withdraw_for_builder.ABI.machine.admissible
    (leafEnv l a.preset entrySail (leafCallState l (afterBlock a.preset s prefixSites)))
    (savedFrame s) (leafArgs a s)
  frame : SystemRegistersAgree m entrySail
  board : ScalarBoard entrySail
  returnPC : (leafCallState l (afterBlock a.preset s prefixSites)).reg 1#5 = l.caller + 24#64
  stack : (leafCallState l (afterBlock a.preset s prefixSites)).reg 2#5 = frameBase s
  other : ∀ r, r ≠ 1#5 → r ≠ 2#5 → r ≠ 11#5 → r ≠ 12#5 →
    (leafCallState l (afterBlock a.preset s prefixSites)).reg r = s.reg r

private theorem ramDropFrame {base : Addr} (r : RAMWindow base 48) : RAMWindow base 0 :=
  ⟨r.1, Nat.le_trans (Nat.add_le_add_left (Nat.zero_le 48) base.toNat) r.2⟩

private theorem leafCallIndex {p : Preset} (l : Placement) (s : CPU)
    (rest : (leafCallState l (afterBlock p s prefixSites)).reg 11#5 =
      (afterBlock p s prefixSites).reg 11#5)
    (a : Lantern.Reference.GetBuilderBidLimit.Args) :
    (leafCallState l (afterBlock p s prefixSites)).reg 11#5 = addr (leafArgs a s).builderIndex := by
  change _ = addr (frameBase s).toNat
  rw [rest, (prefixState p s).2.2.2.2.1]
  unfold addr
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem leafCallOut {p : Preset} (l : Placement) (s : CPU)
    (rest : (leafCallState l (afterBlock p s prefixSites)).reg 12#5 =
      (afterBlock p s prefixSites).reg 12#5)
    (a : Lantern.Reference.GetBuilderBidLimit.Args) :
    (leafCallState l (afterBlock p s prefixSites)).reg 12#5 = addr (leafArgs a s).out := by
  change _ = addr ((frameBase s).toNat + 8)
  rw [rest, (prefixState p s).2.2.2.2.2.1]
  exact saveAddr s 8

private theorem leafCallRead {l : Placement} {a : Lantern.Reference.GetBuilderBidLimit.Args}
    {m : SailMachine} {s : CPU} (c : CallContext l a m s) :
    ∀ q, pendingSpec.readable (savedFrame s) (leafArgs a s).toArgs q → RAMWindow q 1 := by
  intro q hq
  have h : Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.readable
      (savedFrame s) (leafArgs a s).toArgs q := hq
  have z := Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.ABI.readable_of_access c.leafEntry h
  rcases z with hst | hi
  · have hs : Within a.state a.stateBytes q := hst
    exact c.stateRam q hs
  · have hi' : Within (frameBase s).toNat 8 q := hi
    have r : RAMWindow (frameBase s) 8 :=
      ⟨c.frameRam.1, Nat.le_trans (Nat.add_le_add_left (by decide : 8 ≤ 48) _) c.frameRam.2⟩
    exact withinRAM r hi'

private theorem leafCallWrite {l : Placement} {a : Lantern.Reference.GetBuilderBidLimit.Args}
    {m : SailMachine} {s : CPU} (c : CallContext l a m s) :
    ∀ q, pendingSpec.writable (savedFrame s) (leafArgs a s).toArgs q →
      RAMWindow q 1 ∧ ¬Within l.callee.toNat (fetchTextBytes a.preset) q := by
  intro q hq
  have hf := frameByte c.frameRam (n := 8) (by decide) hq
  exact ⟨hf.2, fun hc => c.frameCallee q hc hf.1⟩

set_option maxHeartbeats 2200000 in
private theorem enterLeaf {l : Placement} {a : Lantern.Reference.GetBuilderBidLimit.Args}
    {m : SailMachine} {s : CPU} (valid : l.Valid a.preset)
    (c : CallContext l a m s) (board : ScalarBoard m) (view : StateAgrees ramWindowPred m s)
    (pc : s.pc = l.caller) :
    Nonempty (LeafEntry l a m s) := by
  let p := a.preset
  let before := afterBlock p s prefixSites
  obtain ⟨mp, preRun, bp, vp, sysp⟩ := runBlock prefixSites m s valid board view c.prefixReady
  have pref := prefixState p s
  change before.pc = _ ∧ before.mem = _ ∧ _ at pref
  have callPc : before.pc = l.caller + addr (callOffset p) := by rw [pref.1, pc]; rfl
  have callCode : CallerCodePlaced l p before.mem := by
    rw [pref.2.1]
    exact codeKeep valid c.loaded (savedFrameOutside c.frameRam) c.frameCaller
  obtain ⟨mu, mc, ar, _, jr, bc, vc, pc' , ra', mem', rest, sysc⟩ :=
    linked_call valid bp vp callCode callPc
  let sc := leafCallState l before
  let e := leafEnv l p mc sc
  let la := leafArgs a s
  have msc : sc.mem = savedFrame s := mem'.trans pref.2.1
  have sp : sc.reg 2#5 = frameBase s := (rest 2#5 (by decide)).trans pref.2.2.1
  have st : sc.reg 10#5 = addr a.state :=
    (rest 10#5 (by decide)).trans (pref.2.2.2.1.trans c.stateReg)
  have si : sc.reg 11#5 = addr la.builderIndex := leafCallIndex l s (rest 11#5 (by decide)) a
  have so : sc.reg 12#5 = addr la.out := leafCallOut l s (rest 12#5 (by decide)) a
  have hp : l.Valid la.preset := valid
  have align : (sc.reg 2#5).toNat % 16 = 0 := (congrArg (fun r : Addr => r.toNat % 16) sp).trans c.aligned
  have window : RAMWindow (sc.reg 2#5) 0 := sp.symm ▸ ramDropFrame c.frameRam
  have code : CodePlaced la.preset l.callee (savedFrame s) :=
    calleeCodeKeep c.leafLoaded c.frameRam c.frameCallee
  have ha : lantern_get_pending_balance_to_withdraw_for_builder.ABI.machine.admissible e (savedFrame s) la :=
    leafAdmitted l la (savedFrame s) mc sc hp bc vc pc' ra' msc code st si so align window
      c.leafEntry (leafCallRead c) (leafCallWrite c) c.stateRam
  exact ⟨{
    prefixSail := mp
    auipcSail := mu
    entrySail := mc
    prefixRun := preRun
    auipcStep := ar
    jalrStep := jr
    admission := ha
    frame := sysp.trans sysc
    board := bc
    returnPC := ra'
    stack := sp
    other := fun r h1 h2 h11 h12 => (rest r h1).trans (pref.2.2.2.2.2.2 r h2 h11 h12)
  }⟩

private def LeafOutcome (outcome : Option Nat) (status : Nat) (after : Memory) (out : Nat) : Prop :=
  match outcome with
  | some k => status = 0 ∧ k < 2 ^ 64 ∧ u64At after out = k
  | none => status = Lantern.Reference.Status.INVALID_OVERFLOW

private theorem checkedLeafOutcome
    (mem : Memory) (args : Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.ABI.Args)
    (status : Nat) (after : Memory)
    (h : Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.result mem args.toArgs status after)
    (outcome : Option Nat)
    (he : Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome mem args.toArgs = outcome) :
    LeafOutcome outcome status after args.out := by
  have hc := (Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.result_eq_twoPhaseOutcome mem args.toArgs status after).mp h
  rw [he] at hc
  cases outcome with
  | none => exact hc.1
  | some x => exact ⟨hc.1, hc.2.1, hc.2.2⟩

set_option maxHeartbeats 2000000 in
private theorem runLeaf {l : Placement} {a : Lantern.Reference.GetBuilderBidLimit.Args}
    {m : SailMachine} {s : CPU} (entry : ABIEntry s.mem a) (valid : l.Valid a.preset)
    (c : CallContext l a m s) (board : ScalarBoard m) (view : StateAgrees ramWindowPred m s)
    (pc : s.pc = l.caller) :
    ∃ lf t evs, Nonempty (LeafResult l a m s lf t evs) := by
  obtain ⟨w⟩ := enterLeaf valid c board view pc
  let sc := leafCallState l (afterBlock a.preset s prefixSites)
  let e := leafEnv l a.preset w.entrySail sc
  let la := leafArgs a s
  have ha := w.admission
  obtain ⟨⟨final, _, evs, walk, rfl⟩, correctness⟩ :=
    lantern_get_pending_balance_to_withdraw_for_builder.ABI.equal e (savedFrame s) la c.leafEntry ha
  have execution : Exec e final (project e final.cpu evs) := ⟨evs, walk, rfl⟩
  obtain ⟨g, GPR, SYS⟩ := correctness final _ execution
  have noStack (q : Addr) : ¬ Lantern.Proofs.RISCV64.Contract.stack e q := by
    change ¬((sc.reg 2#5).toNat - 0 ≤ q.toNat ∧ q.toNat < (sc.reg 2#5).toNat)
    omega
  have keep q (outside : ¬Within la.out 8 q) :=
    g.unchanged q outside id (noStack q)
  have slots := leafSlots (a := a) (f := final.cpu) c.frameRam keep (frameIndexWord entry c.frameRam c.indexReg c.indexSeparate)
  let status := (final.cpu.reg 10#5).toNat
  have resultLeaf : Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.result
      (savedFrame s) la.toArgs status final.cpu.mem := g.result.1
  have symbolic := checkedLeafOutcome (savedFrame s) la status final.cpu.mem resultLeaf
    (pendingOutcome s.mem a) (leafOutcome entry c.stateBytes c.indexValue)
  have result : match pendingOutcome s.mem a with
      | some k => (final.cpu.reg 10#5).toNat = 0 ∧ k < 2 ^ 64 ∧
          read64Mem final.cpu.mem (frameBase s + 8#64) = addr k
      | none => (final.cpu.reg 10#5).toNat = Lantern.Reference.Status.INVALID_OVERFLOW := by
    match h : pendingOutcome s.mem a with
    | none =>
      simp only [h, LeafOutcome] at symbolic
      exact symbolic
    | some k =>
      simp only [h, LeafOutcome] at symbolic
      refine ⟨symbolic.1, symbolic.2.1, ?_⟩
      rw [saveAddr s 8]
      have fit : Fits ((frameBase s).toNat + 8) 8 := c.leafEntry.outFits
      calc
        _ = addr (u64At final.cpu.mem ((frameBase s).toNat + 8)) :=
          read64Mem_eq_ofNat_u64At final.cpu.mem ((frameBase s).toNat + 8) fit
        _ = addr k := congrArg addr symbolic.2.2
  obtain ⟨stk, protectedRegs⟩ := leafSaved GPR w.other w.stack
  have ret : final.cpu.pc = l.caller + 24#64 := GPR.1.trans w.returnPC
  exact ⟨final.sail, final.cpu, evs, ⟨{
    prefixSail := w.prefixSail
    auipcSail := w.auipcSail
    entrySail := w.entrySail
    prefixRun := w.prefixRun
    auipcStep := w.auipcStep
    jalrStep := w.jalrStep
    admission := ha
    walk := walk
    frame := w.frame.trans SYS
    board := w.board.of_system SYS
    view := leafView walk
    kept := leafFrameOutside c.frameRam keep
    returnPC := ret
    stack := stk
    registers := protectedRegs
    stackState := slots.2.1
    stackIndex := slots.1
    stackOut := slots.2.2.1
    stackReturn := slots.2.2.2
    result := result
    leafSteps := g.steps
    leafDepth := Nat.eq_zero_of_le_zero g.stack
  }⟩⟩


private theorem operandValue {s t : CPU} {base : Nat} (fit : Fits base 8)
    (same : ∀ q, Within base 8 q → t.mem q = s.mem q) :
    read64Mem t.mem (addr base) = addr (u64At s.mem base) := by
  rw [read64Mem_eq_ofNat_u64At _ _ fit, readWordAgree fit same]

private theorem outputPreservesCode {l : Placement} {p : Preset} {t : CPU}
    (valid : l.Valid p) (loaded : CallerCodePlaced l p t.mem) (fit : Fits out 8)
    (outside : ∀ q, Within out 8 q → ¬Within l.caller.toNat (fetchBytes p) q)
    (v : Addr) : CallerCodePlaced l p (store64Mem t.mem (addr out) v) := by
  intro i hi
  have inCode := callerByteIn valid hi
  rw [store64Mem_outside _ _ _ fit _ (fun ho => outside _ ho inCode)]
  exact loaded i hi

private theorem outputPreservesStackWord {t s : CPU} (ram : RAMWindow (frameBase s) 48)
    (fits : Fits out 8) (separate : ∀ q, Within out 8 q → ¬Within (frameBase s).toNat 48 q)
    (v : Addr) :
    read64Mem (store64Mem t.mem (addr out) v) (frameBase s + 32#64) =
      read64Mem t.mem (frameBase s + 32#64) := by
  rw [saveAddr s 32, read64Mem_eq_ofNat_u64At _ _ (frameSaveFits ram (n := 32) (by decide)),
    read64Mem_eq_ofNat_u64At _ _ (frameSaveFits ram (n := 32) (by decide))]
  apply congrArg (BitVec.ofNat 64)
  exact readWordAgree (frameSaveFits ram (n := 32) (by decide)) (fun q hq =>
    store64Mem_outside _ _ _ fits q (fun ho => separate q ho (frameByte ram (n := 32) (by decide) hq).1))

private theorem keptVolatile (r : Nat) (hr : r ∈ lp64dPreservedRegs) :
    (BitVec.ofNat 5 r) ≠ 5#5 ∧ (BitVec.ofNat 5 r) ≠ 6#5 ∧ (BitVec.ofNat 5 r) ≠ 7#5 ∧
    (BitVec.ofNat 5 r) ≠ 10#5 ∧ (BitVec.ofNat 5 r) ≠ 11#5 ∧ (BitVec.ofNat 5 r) ≠ 17#5 ∧
    (BitVec.ofNat 5 r) ≠ 28#5 ∧ (BitVec.ofNat 5 r) ≠ 29#5 := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst r <;> decide

private theorem returnedWith {l : Placement} {p : Preset} {m mf lf : SailMachine} {s t f : CPU}
    {a : Lantern.Reference.GetBuilderBidLimit.Args} {evs : List Event}
    (leaf : LeafResult l a m s lf t evs) (pc : f.pc = s.reg 1#5) (sp : f.reg 2#5 = s.reg 2#5)
    (stay : ∀ r ∈ lp64dPreservedRegs, r ≠ 1 → r ≠ 2 →
      f.reg (BitVec.ofNat 5 r) = t.reg (BitVec.ofNat 5 r)) :
    Returned (callerEnv l p m s) ⟨mf, f⟩ := by
  refine ⟨pc, fun r hr => ?_⟩
  by_cases h2 : r = 2
  · subst r; exact sp
  · have h1 : r ≠ 1 := by intro eq; subst r; exact (by decide : 1 ∉ lp64dPreservedRegs) hr
    exact (stay r hr h1 h2).trans (leaf.registers r hr h1 h2)

private theorem rvFrameRegs {p : Preset} {t : CPU}
    (h : ∀ r ≠ 1#5, r ≠ 2#5 → (afterBlock p t returnSites).reg r = t.reg r)
    (r : Nat) (hr : r ∈ lp64dPreservedRegs) (h1 : r ≠ 1) (h2 : r ≠ 2) :
    (afterBlock p t returnSites).reg (BitVec.ofNat 5 r) = t.reg (BitVec.ofNat 5 r) := by
  have fit : r < 32 := by simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr; omega
  have dif (n : Nat) (hn : n < 32) (hne : r ≠ n) : BitVec.ofNat 5 r ≠ BitVec.ofNat 5 n := by
    intro eq
    apply hne
    have h' := congrArg BitVec.toNat eq
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit, Nat.mod_eq_of_lt hn] using h'
  exact h _ (dif 1 (by decide) h1) (dif 2 (by decide) h2)


private def plainAccess (write : Bool) (n : Nat) : DataAccess := ⟨write, addr n, 8⟩
private def slotAccess (write : Bool) (s : CPU) (n : Nat) : DataAccess :=
  ⟨write, frameBase s + addr n, 8⟩

private def prefixAccesses (s : CPU) (a : Lantern.Reference.GetBuilderBidLimit.Args) : List DataAccess :=
  [slotAccess true s 32, slotAccess true s 16, slotAccess true s 24,
    plainAccess false a.builderIndexPtr, slotAccess true s 0]

private def tailAccesses (s : CPU) (a : Lantern.Reference.GetBuilderBidLimit.Args) : List DataAccess :=
  (match pendingOutcome s.mem a with
   | none => []
   | some _ => [slotAccess false s 16, slotAccess false s 0,
      plainAccess false (a.state + buildersCountOffset a.preset),
      plainAccess false (a.state + buildersOffset a.preset),
      plainAccess false (builderAddr s.mem a a.builderIndex + builderBalanceOffset),
      slotAccess false s 8, slotAccess false s 24, plainAccess true a.out])
  ++ [slotAccess false s 32]

private theorem prefixAccesses_eq (p : Preset) (s : CPU) (a : Lantern.Reference.GetBuilderBidLimit.Args)
    (idx : s.reg 11#5 = addr a.builderIndexPtr) :
    (blockTrace p s prefixSites).flatMap Event.accesses = prefixAccesses s a := by
  simp only [prefixAccesses, plainAccess, slotAccess]
  simpPrefix
  simp only [blockTrace, List.flatMap_cons, List.flatMap_nil, List.nil_append, List.cons_append,
    siteEvent, siteAccesses, slotAddr, Site.encoding, Encoding.ins, Ins.c, Ins.sdsp]
  simpPrefix
  rw [idx]

private theorem noBlockCalls (p : Preset) (s : CPU) (sites : List Site) :
    ∀ ev ∈ blockTrace p s sites, ev.target = none := by
  induction sites generalizing s with
  | nil => simp [blockTrace]
  | cons x xs ih =>
    intro ev h
    rcases List.mem_cons.mp h with rfl | rest
    · rfl
    · exact ih _ ev rest

private theorem noTargetsNoCalls (e : Env) (events : List Event)
    (none : ∀ ev ∈ events, ev.target = Option.none) : calls e events = [] := by
  induction events with
  | nil => rfl
  | cons y ys ih =>
    simp only [calls, List.filterMap_cons, none _ (.head _), Option.map_none]
    apply ih
    intro ev h
    exact none ev (.tail _ h)

private theorem bytesOfAccess {da : DataAccess} {base : Nat} (fit : Fits base 8)
    (address : da.address = addr base) (bytes : da.bytes = 8)
    {q : Addr} (mem : q ∈ da.addresses) : Within base 8 q := by
  unfold DataAccess.addresses at mem
  rw [address, bytes] at mem
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp mem
  exact addr_within_sub fit (off := 0) (by omega) (List.mem_range.mp hj)

private theorem slotBytes {s : CPU} {n : Nat} {q : Addr}
    (r : RAMWindow (frameBase s) 48) (hn : n + 8 ≤ 48)
    (h : q ∈ (slotAccess flag s n).addresses) : Within (frameBase s).toNat 48 q := by
  have b := bytesOfAccess (frameSaveFits r hn) (saveAddr _ _) rfl h
  exact (frameByte r hn b).1

private theorem plainBytes {q : Addr} {base : Nat} (fit : Fits base 8)
    (h : q ∈ (plainAccess mode base).addresses) : Within base 8 q :=
  bytesOfAccess fit rfl rfl h

private theorem tailSitesLength (l : Placement) (p : Preset) (s : CPU) :
    (tailSites l p s).length ≤ 90 := by
  unfold tailSites
  split
  · unfold finishSites tailBeforeSaturation lookupCountSites lookupPartSites lookupBalanceSites returnSites
    simp only [List.length_cons, List.length_append, List.length_nil]
    split <;> decide
  · decide


private def expectedSites (s : CPU) (a : Lantern.Reference.GetBuilderBidLimit.Args) : List Site :=
  .callStatus :: (match pendingOutcome s.mem a with
    | none => returnSites
    | some k => tailBeforeSaturation ++ finishSites (decide (builderBalance s.mem a < k)) ++ returnSites)

private theorem countBlockAccesses (p : Preset) (s t : CPU) (state : Nat)
    (sp : t.reg 2#5 = frameBase s)
    (saved : read64Mem t.mem (frameBase s + 16#64) = addr state) :
    (blockTrace p t lookupCountSites).flatMap Event.accesses =
      [slotAccess false s 16, slotAccess false s 0, plainAccess false (state + buildersCountOffset p)] := by
  cases p <;>
    simp only [lookupCountSites, blockTrace, siteEvent, siteAccesses, List.flatMap_cons,
      List.flatMap_nil, plainAccess, slotAccess]
  all_goals
    simp (config := {decide := true}) only [Site.encoding, Encoding.ins, Ins.c, Ins.ldsp, Ins.ld,
      Ins.lui, Ins.addi, Ins.cadd, List.cons_append, List.nil_append, slotAddr,
      cpuStep, cpuPut_reg, cpuAdvance_reg, cpuPut_mem, cpuAdvance_mem, SlotZero, SlotTwo, imm0,
      sp, saved, BitVec.add_zero, BitVec.add_assoc, ↓reduceIte]
  · have h : (668#20 +++ 0#12 : BitVec 32).signExtend 64 +
        ((1280#12).signExtend 64 + addr state) = addr (state + buildersCountOffset .mainnet) := by
      rw [← BitVec.add_assoc, BitVec.add_comm, show addr (state + buildersCountOffset .mainnet) =
        addr state + 0x29c500#64 by unfold addr; rw [BitVec.ofNat_add]; rfl]
      rfl
    rw [h]
  · have h : 12288#64 + ((2432#12).signExtend 64 + addr state) =
        addr (state + buildersCountOffset .minimal) := by
      rw [← BitVec.add_assoc, BitVec.add_comm, show addr (state + buildersCountOffset .minimal) =
        addr state + 0x2980#64 by unfold addr; rw [BitVec.ofNat_add]; rfl]
      rfl
    rw [h]


private theorem partBlockAccesses (p : Preset) (t : CPU) (state : Nat)
    (reg : t.reg 5#5 = addr state) :
    (blockTrace p t lookupPartSites).flatMap Event.accesses =
      [plainAccess false (state + buildersOffset p)] := by
  cases p <;>
    simp only [lookupPartSites, blockTrace, siteEvent, siteAccesses, List.flatMap_cons,
      List.flatMap_nil, plainAccess]
  all_goals
    simp (config := {decide := true}) only [Site.encoding, Encoding.ins, Ins.c, Ins.ld, Ins.lui, Ins.addi,
      Ins.cadd, List.cons_append, List.nil_append, cpuStep, cpuPut_reg, cpuAdvance_reg,
      imm0, reg, BitVec.add_zero, BitVec.add_assoc, ↓reduceIte]
  · have h : (668#20 +++ 0#12 : BitVec 32).signExtend 64 +
        ((1272#12).signExtend 64 + addr state) = addr (state + buildersOffset .mainnet) := by
      rw [← BitVec.add_assoc, BitVec.add_comm, show addr (state + buildersOffset .mainnet) =
        addr state + 0x29c4f8#64 by unfold addr; rw [BitVec.ofNat_add]; rfl]
      rfl
    rw [h]
  · have h : 12288#64 + ((2424#12).signExtend 64 + addr state) =
        addr (state + buildersOffset .minimal) := by
      rw [← BitVec.add_assoc, BitVec.add_comm, show addr (state + buildersOffset .minimal) =
        addr state + 0x2978#64 by unfold addr; rw [BitVec.ofNat_add]; rfl]
      rfl
    rw [h]


private theorem balanceBlockAccesses (p : Preset) (s t : CPU)
    (state part index : Nat) (st : t.reg 5#5 = addr state)
    (pt : t.reg 7#5 = addr part) (ix : t.reg 6#5 = addr index) (fit : index < 2 ^ 64)
    (sp : t.reg 2#5 = frameBase s) :
    (blockTrace p t lookupBalanceSites).flatMap Event.accesses =
      [plainAccess false (state + part + 96 * index + 72), slotAccess false s 8] := by
  have idx : (addr index).toNat = index := Nat.mod_eq_of_lt fit
  have scale : BitVec.ofNat 64 ((index * 96) % 2 ^ 64) = addr (96 * index) := by
    apply BitVec.eq_of_toNat_eq
    simp [addr, BitVec.toNat_ofNat, Nat.mul_comm]
  have dest : addr part + addr state + addr (96 * index) + 72#64 =
      addr (state + part + 96 * index + 72) := by
    unfold addr
    simp only [BitVec.ofNat_add]
    rw [BitVec.add_comm (BitVec.ofNat 64 state) (BitVec.ofNat 64 part)]
  simp only [lookupBalanceSites, blockTrace, siteEvent, siteAccesses, List.flatMap_cons,
    List.flatMap_nil, List.cons_append, List.nil_append, plainAccess, slotAccess, Site.encoding, Encoding.ins,
    Ins.cadd, Ins.addi, Ins.mul, Ins.ld, Ins.ldsp, Ins.aluR, Ins.bge, Ins.c]
  simp (config := {decide := true}) only [slotAddr, cpuStep, cpuPut_reg, cpuAdvance_reg,
    zeroCPU, st, pt, ix, idx, imm96, imm72, sp, pendingSlot, show (96#64 : Addr).toNat = 96 from rfl,
    scale, dest, BitVec.zero_add, ↓reduceIte]

private theorem finishBlockAccesses (p : Preset) (u : Bool) (s t : CPU) (out : Nat)
    (sp : t.reg 2#5 = frameBase s)
    (saved : read64Mem t.mem (frameBase s + 24#64) = addr out) :
    (blockTrace p t (finishSites u)).flatMap Event.accesses =
      [slotAccess false s 24, plainAccess true out] := by
  cases u <;>
    simp only [finishSites, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append,
      blockTrace, siteEvent, siteAccesses, List.flatMap_cons, List.flatMap_nil, List.nil_append,
      plainAccess, slotAccess, Site.encoding, Encoding.ins, Ins.c, Ins.ldsp, Ins.sd, Ins.li,
      Ins.lui, Ins.addi, Ins.divu]
  all_goals
    simp (config := {decide := true}) only [slotAddr, cpuStep, cpuPut_reg, cpuAdvance_reg,
      cpuPut_mem, cpuAdvance_mem, SlotThree, imm0, sp, saved, BitVec.add_zero, ↓reduceIte]

private theorem returnBlockAccesses (p : Preset) (s t : CPU)
    (sp : t.reg 2#5 = frameBase s) :
    (blockTrace p t returnSites).flatMap Event.accesses = [slotAccess false s 32] := by
  simp only [returnSites, blockTrace, siteEvent, siteAccesses, List.flatMap_cons, List.flatMap_nil,
    List.nil_append, slotAccess, Site.encoding, Encoding.ins, Ins.c, Ins.ldsp, slotAddr, sp, SlotFour]
  rfl

private structure TailResult {l : Placement} {a : Lantern.Reference.GetBuilderBidLimit.Args}
    (m : SailMachine) (s t f : CPU) : Prop where
  ready : blockReady l a.preset t (tailSites l a.preset t)
  sites : tailSites l a.preset t = expectedSites s a
  accesses : (blockTrace a.preset t (tailSites l a.preset t)).flatMap Event.accesses = tailAccesses s a
  returned : ∀ mf, Returned (callerEnv l a.preset m s) ⟨mf, f⟩
  status : (f.reg 10#5).toNat = expectedStatus s.mem a
  memory : f.mem = match expectedResult s.mem a with
    | .error _ => t.mem
    | .ok value => store64Mem t.mem (addr a.out) (addr value)


private theorem callStatusAccesses (p : Preset) (t : CPU) (xs : List Site) :
    (blockTrace p t (.callStatus :: xs)).flatMap Event.accesses =
      (blockTrace p (cpuStep t ((Site.callStatus).encoding p).ins) xs).flatMap Event.accesses := by
  cases p <;> rfl

private theorem afterStatusBlock (p : Preset) (t : CPU) (xs : List Site) :
    afterBlock p t (.callStatus :: xs) =
      afterBlock p (cpuStep t ((Site.callStatus).encoding p).ins) xs := rfl

private theorem tailFinalOf (p : Preset) (t b d : CPU) (total pre mid : List Site)
    (sites : total = .callStatus :: (pre ++ mid ++ returnSites))
    (eqPre : afterBlock p (cpuStep t ((Site.callStatus).encoding p).ins) pre = b)
    (eqMid : afterBlock p b mid = d) :
    afterBlock p t total = afterBlock p d returnSites := by
  rw [sites, afterStatusBlock, afterBlock_append, afterBlock_append, eqPre, eqMid]

private theorem splitTailAccesses (p : Preset) (t x y z b d : CPU) (mid : List Site)
    (eqX : x = cpuStep t ((Site.callStatus).encoding p).ins)
    (eqY : y = afterBlock p x lookupCountSites)
    (eqZ : z = afterBlock p y lookupPartSites)
    (eqB : b = afterBlock p z lookupBalanceSites)
    (eqD : d = afterBlock p b mid) :
    (blockTrace p t (.callStatus :: (tailBeforeSaturation ++ mid ++ returnSites))).flatMap Event.accesses =
      (blockTrace p x lookupCountSites).flatMap Event.accesses ++
      (blockTrace p y lookupPartSites).flatMap Event.accesses ++
      (blockTrace p z lookupBalanceSites).flatMap Event.accesses ++
      (blockTrace p b mid).flatMap Event.accesses ++
      (blockTrace p d returnSites).flatMap Event.accesses := by
  have e₁ : afterBlock p x (lookupCountSites ++ lookupPartSites) = z := by
    rw [afterBlock_append, ← eqY, ← eqZ]
  have e₂ : afterBlock p x tailBeforeSaturation = b := by
    rw [tailBeforeSaturation, afterBlock_append, e₁, ← eqB]
  rw [callStatusAccesses, ← eqX, blockTrace_append p x (tailBeforeSaturation ++ mid) returnSites,
    blockTrace_append p x tailBeforeSaturation mid, afterBlock_append p x tailBeforeSaturation mid,
    e₂, ← eqD]
  rw [tailBeforeSaturation, blockTrace_append p x (lookupCountSites ++ lookupPartSites) lookupBalanceSites,
    blockTrace_append p x lookupCountSites lookupPartSites, e₁, ← eqY]
  simp only [List.flatMap_append]

private theorem unitFloorDistinct (p : Preset) :
    addr (Site.unitUpper.offset p) ≠ addr (Site.floorZero.offset p) := by
  cases p <;> decide


private theorem addBaseInj {x a b : Addr} (h : x + a = x + b) : a = b := by
  have v := congrArg (fun i => i - x) h
  simpa only [BitVec.add_comm x, BitVec.add_sub_cancel] using v

set_option maxHeartbeats 4000000 in
private theorem tailReady {l : Placement} {a : Lantern.Reference.GetBuilderBidLimit.Args}
    {m lf : SailMachine} {s t : CPU} {evs : List Event}
    (entry : ABIEntry s.mem a) (valid : l.Valid a.preset)
    (c : CallContext l a m s) (leaf : LeafResult l a m s lf t evs) :
    @TailResult l a m s t (afterBlock a.preset t (tailSites l a.preset t)) := by
  let p := a.preset
  let x := cpuStep t ((Site.callStatus).encoding p).ins
  have branch := cbnezState p l t leaf.returnPC
  change x.pc = _ ∧ x.mem = _ ∧ _ at branch
  have text : CallerCodePlaced l p t.mem :=
    codeKeep valid c.loaded leaf.kept c.frameCaller
  have statusReady (xs : List Site) (r : blockReady l p x xs) :
      blockReady l p t (.callStatus :: xs) :=
    ⟨leaf.returnPC, text, by cases p <;> trivial, r⟩
  have xText : CallerCodePlaced l p x.mem := branch.2.1.symm ▸ text
  have slot {n : Nat} (hn : n + 8 ≤ 48) (even : n % 8 = 0) :
      wordRAM (frameBase s + addr n) := frameSlotRam c.frameRam c.aligned hn even
  have zslot : wordRAM (frameBase s) := by
    simpa only [show addr 0 = 0#64 from rfl, BitVec.add_zero] using (slot (n := 0) (by decide) (by decide))
  have xStack : x.reg 2#5 = frameBase s := (branch.2.2 _).trans leaf.stack
  have result := leaf.result
  cases hp : pendingOutcome s.mem a with
  | none =>
    rw [hp] at result
    have nz : t.reg 10#5 ≠ 0#64 := by
      intro h
      rw [h] at result
      have hcode : Lantern.Reference.Status.INVALID_OVERFLOW ≠ 0 := by decide
      exact hcode result.symm
    have xp : x.pc = l.caller + addr (Site.restoreReturn.offset p) := by simpa only [nz, ↓reduceIte] using branch.1
    have saved : read64Mem x.mem (frameBase s + 32#64) = s.reg 1#5 := branch.2.1.symm ▸ leaf.stackReturn
    have r := returnBlock xp xText xStack saved (slot (n := 32) (by decide) (by decide)) c.returnEven
    have tail : tailSites l p t = .callStatus :: returnSites := by simp only [tailSites, nz, ↓reduceIte]
    change @TailResult l a m s t (afterBlock p t (tailSites l p t))
    rw [tail]
    change @TailResult l a m s t (afterBlock p x returnSites)
    refine ⟨tail ▸ statusReady returnSites r.1, ?_, ?_, fun mf => ?_, ?_, ?_⟩
    · rw [tail, expectedSites, hp]
    · rw [tail, tailAccesses, hp, callStatusAccesses]
      exact returnBlockAccesses p s x xStack
    · apply returnedWith leaf r.2.1 r.2.2.2.2.1
      intro reg hreg h1 h2
      exact (rvFrameRegs r.2.2.2.2.2 reg hreg h1 h2).trans (branch.2.2 _)
    · rw [r.2.2.2.2.2 10#5 (by decide) (by decide), branch.2.2, result]
      simp only [expectedStatus, expectedResult, hp]
    · rw [r.2.2.1, branch.2.1, expectedResult, hp]
  | some pending =>
    rw [hp] at result
    have zero : t.reg 10#5 = 0#64 := BitVec.eq_of_toNat_eq result.1
    have xp : x.pc = l.caller + addr (Site.restoreState.offset p) := by simpa only [zero, ↓reduceIte] using branch.1
    obtain ⟨fitCnt, alignCnt, withinCnt⟩ := countWordDeclared entry
    obtain ⟨fitPart, alignPart, withinPart⟩ := partWordDeclared entry
    obtain ⟨fitBal, alignBal, withinBal⟩ := balanceWordDeclared entry
    have countRam := wordRAM_of_bytes fitCnt alignCnt (fun q hq => c.stateRam q (withinCnt q hq))
    have partRam := wordRAM_of_bytes fitPart alignPart (fun q hq => c.stateRam q (withinPart q hq))
    have balRam := wordRAM_of_bytes fitBal alignBal (fun q hq => c.stateRam q (withinBal q hq))
    have cap : a.builderIndex < 2 ^ 64 :=
      Nat.lt_trans entry.indexValid (Lantern.Reference.GetBuilderBidLimit.buildersCount_lt s.mem a)
    have xRead {b : Nat} (fit : Fits b 8) (inside : ∀ q, Within b 8 q → Within a.state a.stateBytes q) :
        read64Mem x.mem (addr b) = addr (u64At s.mem b) := by
      apply operandValue fit
      intro q hq
      exact (congrFun branch.2.1 q).trans (leaf.kept q (c.stateSeparate q (inside q hq)))
    have cnt := countBlock xp xText
      (by rw [xStack, branch.2.1, leaf.stackState, c.stateReg])
      (by rw [xStack, branch.2.1, leaf.stackIndex])
      (by rw [xStack]; exact slot (n := 16) (by decide) (by decide))
      (by rw [xStack]; exact zslot) countRam
    let y := afterBlock p x lookupCountSites
    have h₁ : y.mem = x.mem := cnt.2.2.1
    have gprs₁ := cnt.2.2.2.2.2
    have part := partBlock (a := a) cnt.2.1 (h₁.symm ▸ xText) cnt.2.2.2.1 partRam
      (by rw [h₁]; exact xRead fitPart withinPart)
    let z := afterBlock p y lookupPartSites
    have h₂ : z.mem = x.mem := part.2.2.1.trans h₁
    have gprs₂ := part.2.2.2.2
    have stackZ : z.reg 2#5 = frameBase s :=
      (gprs₂ 2#5 (by decide) (by decide)).trans ((gprs₁ 2#5 (by decide) (by decide) (by decide) (by decide)).trans xStack)
    have bp : read64Mem z.mem (z.reg 2#5 + 8#64) = addr pending := by
      rw [stackZ, h₂, branch.2.1]
      exact result.2.2
    have bRead : read64Mem z.mem (addr (a.state + buildersPartOffset s.mem a + 96 * a.builderIndex + 72)) =
        addr (builderBalance s.mem a) := by
      rw [h₂]
      exact xRead fitBal withinBal
    have bal := balanceBlock part.2.1 (h₂.symm ▸ xText)
      ((gprs₂ 5#5 (by decide) (by decide)).trans cnt.2.2.2.1)
      ((gprs₂ 6#5 (by decide) (by decide)).trans cnt.2.2.2.2.1)
      part.2.2.2.1 cap balRam (by rw [stackZ]; exact slot (n := 8) (by decide) (by decide))
      bRead bp (Lantern.Reference.GetBuilderBidLimit.builderBalance_lt _ _) result.2.1
    let b := afterBlock p z lookupBalanceSites
    have h₃ : b.mem = x.mem := bal.2.2.1.trans h₂
    have gprs₃ := bal.2.2.2.2
    have spB : b.reg 2#5 = frameBase s := (gprs₃ 2#5 (by decide) (by decide) (by decide) (by decide)).trans stackZ
    let u := decide (builderBalance s.mem a < pending)
    let remn := builderBalance s.mem a - pending
    have up : (b.pc == l.caller + addr (Site.floorZero.offset p)) = u := by
      have bpc : b.pc = _ := bal.2.1
      by_cases hh : builderBalance s.mem a < pending
      · simp only [u, hh, decide_true, bpc, ↓reduceIte, beq_self_eq_true]
      · simp only [u, hh, decide_false, bpc, ↓reduceIte]
        apply beq_eq_false_iff_ne.mpr
        intro eq
        exact unitFloorDistinct p (addBaseInj eq)
    have addrOut := wordRAM_of_bytes entry.outFits entry.outAligned c.writeRam
    have brpc : b.pc = l.caller + addr (if u then Site.floorZero.offset p else Site.unitUpper.offset p) := by
      simpa only [u, decide_eq_true_eq] using bal.2.1
    have fin := endBlock u brpc (h₃.symm ▸ xText)
      (fun he => bal.2.2.2.1 (by
        have hn := of_decide_eq_false he
        omega))
      (by dsimp [remn]; have := Lantern.Reference.GetBuilderBidLimit.builderBalance_lt s.mem a; omega)
      (by rw [spB, h₃, branch.2.1, leaf.stackOut, c.outReg])
      (by rw [spB]; exact slot (n := 24) (by decide) (by decide)) addrOut
      (outputPreservesCode valid (h₃.symm ▸ xText) entry.outFits c.outCaller)
    let d := afterBlock p b (finishSites u)
    let value := (builderBalance s.mem a - pending) / 1000000000
    have val : (if u then 0 else remn / 1000000000) = value := by
      by_cases hlt : builderBalance s.mem a < pending
      · have hzero : remn = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
        change (if u then 0 else remn / 1000000000) = remn / 1000000000
        simp only [u, hlt, decide_true, ↓reduceIte, hzero, Nat.zero_div]
      · simp [u, hlt, value, remn]
    have h₄ : d.mem = store64Mem t.mem (addr a.out) (addr value) := by
      rw [fin.2.2.1, val, h₃, branch.2.1]
    have gprs₄ := fin.2.2.2.2
    have rsp : d.reg 2#5 = frameBase s := (gprs₄ 2#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans spB
    have rout := returnBlock fin.2.1 (h₄ ▸ outputPreservesCode valid text entry.outFits c.outCaller _)
      rsp (by rw [h₄, outputPreservesStackWord c.frameRam entry.outFits c.outSeparate, leaf.stackReturn])
      (slot (n := 32) (by decide) (by decide)) c.returnEven
    have before := blockReady_append l p x lookupCountSites (lookupPartSites ++ lookupBalanceSites) cnt.1
      (blockReady_append l p y lookupPartSites lookupBalanceSites part.1 bal.1)
    have beforeState : afterBlock p x tailBeforeSaturation = b := by
      rw [tailBeforeSaturation, afterBlock_append, afterBlock_append]
    have sites : tailSites l p t =
        .callStatus :: (tailBeforeSaturation ++ finishSites u ++ returnSites) := by
      unfold tailSites
      simp only [zero, ↓reduceIte]
      change Site.callStatus :: (tailBeforeSaturation ++ finishSites
        ((afterBlock p x tailBeforeSaturation).pc == _) ++ returnSites) = _
      rw [beforeState, up]
    have rdy : blockReady l p t (tailSites l p t) := by
      rw [sites, List.append_assoc]
      apply statusReady
      exact blockReady_append l p x tailBeforeSaturation _ before
        (beforeState ▸ blockReady_append l p b (finishSites u) returnSites fin.1 rout.1)
    change @TailResult l a m s t (afterBlock p t (tailSites l p t))
    have fEq : afterBlock p t (tailSites l p t) = afterBlock p d returnSites :=
      tailFinalOf p t b d (tailSites l p t) tailBeforeSaturation (finishSites u) sites beforeState rfl
    apply Eq.mpr (congrArg (@TailResult l a m s t) fEq)
    refine ⟨rdy, ?_, ?_, fun mf => ?_, ?_, ?_⟩
    · rw [sites, expectedSites, hp]
    · rw [sites, tailAccesses, hp]
      rw [splitTailAccesses p t x y z b d (finishSites u) rfl rfl rfl rfl rfl]
      rw [countBlockAccesses p s x a.state xStack (by rw [branch.2.1, leaf.stackState, c.stateReg]),
        partBlockAccesses p y a.state cnt.2.2.2.1,
        balanceBlockAccesses p s z a.state (buildersPartOffset s.mem a) a.builderIndex
          ((gprs₂ 5#5 (by decide) (by decide)).trans cnt.2.2.2.1)
          part.2.2.2.1 ((gprs₂ 6#5 (by decide) (by decide)).trans cnt.2.2.2.2.1) cap stackZ,
        finishBlockAccesses p u s b a.out spB (by rw [h₃, branch.2.1, leaf.stackOut, c.outReg]),
        returnBlockAccesses p s d rsp]
      rfl
    · apply returnedWith leaf rout.2.1 rout.2.2.2.2.1
      intro r hr h1 h2
      obtain ⟨h5, h6, h7, h10, h11, h17, h28, h29⟩ := keptVolatile r hr
      exact (rvFrameRegs rout.2.2.2.2.2 r hr h1 h2).trans
        ((gprs₄ _ h5 h10 h11 h28 h29).trans ((gprs₃ _ h6 h7 h28 h29).trans
          ((gprs₂ _ h7 h17).trans ((gprs₁ _ h5 h6 h17 h28).trans (branch.2.2 _)))))
    · rw [rout.2.2.2.2.2 10#5 (by decide) (by decide), fin.2.2.2.1]
      simp only [expectedStatus, expectedResult, hp]; rfl
    · rw [rout.2.2.1, h₄, expectedResult, hp]
      rfl


private theorem concreteStepBound {l : Placement} {a : Lantern.Reference.GetBuilderBidLimit.Args}
    {m lf : SailMachine} {s t : CPU} {evs : List Event}
    (entry : ABIEntry s.mem a) (c : CallContext l a m s) (leaf : LeafResult l a m s lf t evs) :
    (blockTrace a.preset s prefixSites ++ callEvents l (afterBlock a.preset s prefixSites) ++ evs ++
         blockTrace a.preset t (tailSites l a.preset t)).length ≤ stepBound s.mem a := by
  simp only [List.length_append, blockTrace_length]
  have pre : prefixSites.length = 8 := rfl
  have calls : (callEvents l (afterBlock a.preset s prefixSites)).length = 2 := rfl
  have htail := tailSitesLength l a.preset t
  have hleaf := leaf.leafSteps
  have eq := boundedLeaf entry c.frameRam c.stateSeparate
  omega

private theorem externalResult {l : Placement} {a : Lantern.Reference.GetBuilderBidLimit.Args}
    {m lf : SailMachine} {s t f : CPU} {evs : List Event}
    (entry : ABIEntry s.mem a) (c : CallContext l a m s) (leaf : LeafResult l a m s lf t evs)
    (tail : @TailResult l a m s t f) :
    ABISpec.result s.mem a (f.reg 10#5).toNat f.mem ∧
    (∀ q, ¬Within a.out 8 q → ¬Within (frameBase s).toNat 48 q → f.mem q = s.mem q) := by
  have ext q (qo : ¬Within a.out 8 q) (qs : ¬Within (frameBase s).toNat 48 q) : f.mem q = s.mem q := by
    rw [tail.memory]
    cases expectedResult s.mem a with
    | error _ => exact leaf.kept q qs
    | ok value =>
      change store64Mem t.mem (addr a.out) (addr value) q = s.mem q
      exact (store64Mem_outside t.mem a.out (addr value) entry.outFits q qo).trans (leaf.kept q qs)
  refine ⟨⟨?_, ?_, ?_⟩, ext⟩
  · rw [tail.status]
    cases hp : pendingOutcome s.mem a with
    | none =>
      simp only [expectedResult, expectedStatus, hp]
      refine ⟨True.intro, ?_⟩
      apply stateSameBytes entry.outFits
      intro q hq
      rw [tail.memory, expectedResult, hp]
      exact leaf.kept q (c.outSeparate q hq)
    | some pending =>
      simp only [expectedResult, expectedStatus, hp]
      refine ⟨True.intro, ?_⟩
      have val := Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.div_le_self (builderBalance s.mem a - pending) ethToGwei) (Nat.sub_le _ _))
        (Lantern.Reference.GetBuilderBidLimit.builderBalance_lt s.mem a)
      rw [tail.memory, expectedResult, hp]
      change u64At (store64Mem t.mem (addr a.out) (addr ((builderBalance s.mem a - pending) / ethToGwei)))
        a.out = (builderBalance s.mem a - pending) / ethToGwei
      rw [u64At_store64Mem _ _ _ entry.outFits, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt val]
  · apply stateSameBytes entry.stateFits
    intro q hq
    exact ext q (entry.readable_apart (Or.inl hq)) (c.stateSeparate q hq)
  · apply stateSameBytes entry.indexFits
    intro q hq
    exact ext q (entry.readable_apart (Or.inr hq)) (c.indexSeparate q hq)

private theorem assembleWalk {l : Placement} {a : Lantern.Reference.GetBuilderBidLimit.Args}
    {m lf : SailMachine} {s t : CPU} {evs : List Event}
    (valid : l.Valid a.preset) (leaf : LeafResult l a m s lf t evs)
    (tail : @TailResult l a m s t (afterBlock a.preset t (tailSites l a.preset t))) :
    ∃ f, LinkedWalk l a.preset m s f.sail f.cpu
      (blockTrace a.preset s prefixSites ++ callEvents l (afterBlock a.preset s prefixSites) ++ evs ++
        blockTrace a.preset t (tailSites l a.preset t)) ∧
      (Returned (callerEnv l a.preset m s) f ∧ SystemRegistersAgree m f.sail) ∧
      f.cpu = afterBlock a.preset t (tailSites l a.preset t) := by
  obtain ⟨mf, tailRun, _, _, preserves⟩ := runBlock (tailSites l a.preset t) lf t valid leaf.board leaf.view tail.ready
  exact ⟨⟨mf, _⟩, .body leaf.prefixRun leaf.auipcStep leaf.jalrStep leaf.walk tailRun,
    ⟨tail.returned mf, leaf.frame.trans preserves⟩, rfl⟩



private theorem updateSpOnly (p : Preset) (s : CPU) (x : Site)
    (a : x ≠ .allocate) (d : x ≠ .deallocate) :
    (cpuStep s (x.encoding p).ins).reg 2#5 = s.reg 2#5 := by
  cases p <;> cases x <;> first | contradiction | rfl

private theorem constantBlockSp (p : Preset) (s : CPU) (xs : List Site)
    (noAlloc : .allocate ∉ xs) (noDealloc : .deallocate ∉ xs) :
    (afterBlock p s xs).reg 2#5 = s.reg 2#5 ∧
    ∀ e ∈ blockTrace p s xs, e.sp = s.reg 2#5 := by
  induction xs generalizing s with
  | nil => exact ⟨rfl, by simp [blockTrace]⟩
  | cons h tail ih =>
    let t := cpuStep s (h.encoding p).ins
    have hs : t.reg 2#5 = s.reg 2#5 := updateSpOnly p s h
      (fun he => noAlloc (he ▸ List.Mem.head _)) (fun he => noDealloc (he ▸ List.Mem.head _))
    obtain ⟨hf, he⟩ := ih t (fun ha => noAlloc (.tail _ ha)) (fun hd => noDealloc (.tail _ hd))
    exact ⟨hf.trans hs, fun e ev => by
      rcases List.mem_cons.mp ev with rfl | h
      · rfl
      · exact (he e h).trans hs⟩

private theorem prefixSp (p : Preset) (s : CPU) :
    ∀ e ∈ blockTrace p s prefixSites, e.sp = s.reg 2#5 ∨ e.sp = frameBase s := by
  intro ev h
  rcases List.mem_cons.mp h with rfl | h
  · exact Or.inl rfl
  · exact Or.inr ((constantBlockSp p (cpuStep s ((Site.allocate).encoding p).ins)
      [.saveReturn, .saveState, .saveOut, .loadIndex, .saveIndex, .indexArgument, .outArgument]
      (by decide) (by decide)).2 ev h)

private theorem callKeepsSp (l : Placement) (pre : CPU) :
    (leafCallState l pre).reg 2#5 = pre.reg 2#5 := rfl

private theorem callEventSp (l : Placement) (pre : CPU) :
    ∀ e ∈ callEvents l pre, e.sp = pre.reg 2#5 := by
  intro e he
  simp only [callEvents, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> rfl

private theorem callSp (l : Placement) (a : Lantern.Reference.GetBuilderBidLimit.Args) (s : CPU) :
    (leafCallState l (afterBlock a.preset s prefixSites)).reg 2#5 = frameBase s ∧
    ∀ e ∈ callEvents l (afterBlock a.preset s prefixSites), e.sp = frameBase s := by
  have sp := (prefixState a.preset s).2.2.1
  exact ⟨(callKeepsSp l _).trans sp, fun e he => (callEventSp l _ e he).trans sp⟩

private theorem stackUse_le_of {e : Env} {evs : List Event} {n : Nat}
    (h : ∀ ev ∈ evs, (e.cpu.reg 2#5 - ev.sp).toNat ≤ n) :
    stackUse e evs ≤ n := by
  have general (acc : Nat) (hacc : acc ≤ n) :
      (evs.map fun ev => (e.cpu.reg 2#5 - ev.sp).toNat).foldl max acc ≤ n := by
    induction evs generalizing acc with
    | nil => exact hacc
    | cons ev evs ih =>
      apply ih (fun x hx => h x (.tail _ hx))
      exact Nat.max_le.mpr ⟨hacc, h ev (.head _)⟩
  exact general 0 (Nat.zero_le _)

private theorem eventStackBound {e : Env} {evs : List Event}
    (hzero : stackUse e evs = 0) :
    ∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 := by
  intro ev hmem
  have accum : ∀ xs : List Nat, ∀ acc, acc ≤ xs.foldl max acc := by
    intro xs
    induction xs with
    | nil => intro acc; exact Nat.le_refl acc
    | cons x xs ih =>
      intro acc
      exact Nat.le_trans (Nat.le_max_left acc x) (ih (max acc x))
  have maxle : ∀ xs : List Nat, ∀ acc n, n ∈ xs → n ≤ xs.foldl max acc := by
    intro xs
    induction xs with
    | nil => intro _ _ h; contradiction
    | cons x xs ih =>
      intro acc n h
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_trans (Nat.le_max_right acc n) (accum xs (max acc n))
      · exact ih _ _ h
  have member : (e.cpu.reg 2#5 - ev.sp).toNat ∈ evs.map (fun item => (e.cpu.reg 2#5 - item.sp).toNat) :=
    List.mem_map.mpr ⟨ev, hmem, rfl⟩
  have he := maxle _ 0 _ member
  change (e.cpu.reg 2#5 - ev.sp).toNat ≤ stackUse e evs at he
  rw [hzero] at he
  have z : e.cpu.reg 2#5 - ev.sp = 0#64 := BitVec.eq_of_toNat_eq (Nat.eq_zero_of_le_zero he)
  have add := BitVec.sub_add_cancel (e.cpu.reg 2#5) ev.sp
  rw [z, BitVec.zero_add] at add
  exact add

private theorem preReturnSites (u : Bool) : .allocate ∉ (.callStatus :: (tailBeforeSaturation ++ finishSites u)) ∧
    .deallocate ∉ (.callStatus :: (tailBeforeSaturation ++ finishSites u)) := by
  cases u <;> decide

private theorem tailSp {l : Placement} {a : Lantern.Reference.GetBuilderBidLimit.Args}
    {m lf : SailMachine} {s t : CPU} {evs : List Event}
    (leaf : LeafResult l a m s lf t evs)
    (tail : @TailResult l a m s t (afterBlock a.preset t (tailSites l a.preset t))) :
    ∀ e ∈ blockTrace a.preset t (tailSites l a.preset t), e.sp = s.reg 2#5 ∨ e.sp = frameBase s := by
  have endSp (start : CPU) (sp : start.reg 2#5 = frameBase s) :
      ∀ e ∈ blockTrace a.preset start returnSites, e.sp = s.reg 2#5 ∨ e.sp = frameBase s := by
    have h := stackDeallocate s
    intro e ev
    simp only [returnSites, blockTrace, List.mem_cons, List.not_mem_nil, or_false] at ev
    rcases ev with rfl | rfl | rfl
    · exact Or.inr sp
    · exact Or.inr (by simpTail; exact sp)
    · exact Or.inl (by simp only [siteEvent]; simpTail; rw [sp, h])
  rw [tail.sites]
  unfold expectedSites
  cases h : pendingOutcome s.mem a with
  | none =>
    intro e he
    rcases List.mem_cons.mp he with rfl | h
    · exact Or.inr leaf.stack
    · apply endSp _ _ e h
      rw [(cbnezState _ _ _ leaf.returnPC).2.2]
      exact leaf.stack
  | some k =>
    let u := decide (builderBalance s.mem a < k)
    let pre : List Site := .callStatus :: (tailBeforeSaturation ++ finishSites u)
    change ∀ e ∈ blockTrace a.preset t (pre ++ returnSites), _
    rw [blockTrace_append]
    intro e he
    have prep := constantBlockSp a.preset t pre (preReturnSites u).1 (preReturnSites u).2
    rcases List.mem_append.mp he with h | h
    · exact Or.inr ((prep.2 e h).trans leaf.stack)
    · exact endSp _ (prep.1.trans leaf.stack) e h

private theorem fullDepth {l : Placement} {a : Lantern.Reference.GetBuilderBidLimit.Args}
    {m lf : SailMachine} {s t : CPU} {evs : List Event}
    (leaf : LeafResult l a m s lf t evs)
    (tail : @TailResult l a m s t (afterBlock a.preset t (tailSites l a.preset t))) :
    stackUse (callerEnv l a.preset m s) (blockTrace a.preset s prefixSites ++
      callEvents l (afterBlock a.preset s prefixSites) ++ evs ++
      blockTrace a.preset t (tailSites l a.preset t)) ≤ 48 := by
  have depth (ev : Event) (hs : ev.sp = s.reg 2#5 ∨ ev.sp = frameBase s) :
      (s.reg 2#5 - ev.sp).toNat ≤ 48 := by
    rcases hs with hs | hs
    · rw [hs, BitVec.sub_self]; decide
    · have dealloc := congrArg (fun v => v - frameBase s) (stackDeallocate s)
      rw [BitVec.add_comm (frameBase s), BitVec.add_sub_cancel] at dealloc
      rw [hs, ← dealloc]
      decide
  apply stackUse_le_of
  intro ev hev
  simp only [List.mem_append] at hev
  rcases hev with ((h | h) | h) | h
  · exact depth ev (prefixSp _ _ ev h)
  · exact depth ev (Or.inr ((callSp l a s).2 ev h))
  · exact depth ev (Or.inr ((eventStackBound leaf.leafDepth ev h).trans (callSp l a s).1))
  · exact depth ev (tailSp leaf tail ev h)



private def WrapperAccess (s : CPU) (a : Lantern.Reference.GetBuilderBidLimit.Args) (da : DataAccess) : Prop :=
  (da.write = false → ∀ q ∈ da.addresses, ABISpec.readable s.mem a q ∨ Within (frameBase s).toNat 48 q) ∧
  (da.write = true → ∀ q ∈ da.addresses, ABISpec.writable s.mem a q ∨ Within (frameBase s).toNat 48 q)

private theorem stackAccess (s : CPU) (a : Lantern.Reference.GetBuilderBidLimit.Args)
    (ram : RAMWindow (frameBase s) 48) {n : Nat} (hn : n + 8 ≤ 48) (w : Bool) :
    WrapperAccess s a (slotAccess w s n) :=
  ⟨fun _ _ qh => Or.inr (slotBytes ram hn qh), fun _ _ qh => Or.inr (slotBytes ram hn qh)⟩

private theorem stateAccess (s : CPU) (a : Lantern.Reference.GetBuilderBidLimit.Args)
    {base : Nat} (fit : Fits base 8)
    (part : ∀ q, Within base 8 q → ABISpec.readable s.mem a q) :
    WrapperAccess s a (plainAccess false base) :=
  ⟨fun _ q qh => Or.inl (part q (plainBytes fit qh)), fun impossible => by cases impossible⟩

private theorem outAccess (s : CPU) (a : Lantern.Reference.GetBuilderBidLimit.Args) (fit : Fits a.out 8) :
    WrapperAccess s a (plainAccess true a.out) :=
  ⟨fun impossible => False.elim (Bool.noConfusion impossible), fun _ _ qh => Or.inl (plainBytes fit qh)⟩

private theorem prefixPerms {s : CPU} {a : Lantern.Reference.GetBuilderBidLimit.Args}
    (entry : ABIEntry s.mem a) (ram : RAMWindow (frameBase s) 48) :
    ∀ da ∈ prefixAccesses s a, WrapperAccess s a da := by
  intro da hda
  simp only [prefixAccesses, List.mem_cons, List.not_mem_nil, or_false] at hda
  rcases hda with rfl | rfl | rfl | rfl | rfl
  · exact stackAccess s a ram (by decide) true
  · exact stackAccess s a ram (by decide) true
  · exact stackAccess s a ram (by decide) true
  · exact stateAccess s a entry.indexFits (fun _ h => Or.inr h)
  · exact stackAccess s a ram (by decide) true

private theorem tailPerms {s : CPU} {a : Lantern.Reference.GetBuilderBidLimit.Args}
    (entry : ABIEntry s.mem a) (ram : RAMWindow (frameBase s) 48) :
    ∀ da ∈ tailAccesses s a, WrapperAccess s a da := by
  intro da hda
  unfold tailAccesses at hda
  cases hp : pendingOutcome s.mem a with
  | none =>
    rw [hp, List.nil_append] at hda
    obtain rfl := List.mem_singleton.mp hda
    exact stackAccess s a ram (by decide) false
  | some _ =>
    simp only [hp, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hda
    rcases hda with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact stackAccess s a ram (by decide) false
    · exact stackAccess s a ram (by decide) false
    · have h := countWordDeclared entry
      exact stateAccess s a h.1 (fun q hq => Or.inl (h.2.2 q hq))
    · have h := partWordDeclared entry
      exact stateAccess s a h.1 (fun q hq => Or.inl (h.2.2 q hq))
    · have h := balanceWordDeclared entry
      exact stateAccess s a h.1 (fun q hq => Or.inl (h.2.2 q hq))
    · exact stackAccess s a ram (by decide) false
    · exact stackAccess s a ram (by decide) false
    · exact outAccess s a entry.outFits
    · exact stackAccess s a ram (by decide) false

private theorem pendingReadWithin {s : CPU} {a : Lantern.Reference.GetBuilderBidLimit.Args}
    (entry : Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.ABI.Entry (savedFrame s) (leafArgs a s))
    {q : Addr} (h : Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.readable (savedFrame s)
      (leafArgs a s).toArgs q) :
    ABISpec.readable s.mem a q ∨ Within (frameBase s).toNat 48 q := by
  have region := Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.ABI.readable_of_access entry h
  rcases region with st | idx
  · have src : Within a.state a.stateBytes q := st
    exact Or.inl (Or.inl src)
  · have src : Within (frameBase s).toNat 8 q := idx
    exact Or.inr ⟨src.1, Nat.lt_of_lt_of_le src.2 (Nat.add_le_add_left (by decide : 8 ≤ 48) _)⟩

private theorem pendingWriteWithin {s : CPU} {a : Lantern.Reference.GetBuilderBidLimit.Args}
    {q : Addr} (h : Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.writable
      (savedFrame s) (leafArgs a s).toArgs q) : Within (frameBase s).toNat 48 q := by
  have src : Within ((frameBase s).toNat + 8) 8 q := h
  exact ⟨Nat.le_trans (Nat.le_add_right _ _) src.1,
    Nat.lt_of_lt_of_le src.2 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (by decide : 8 + 8 ≤ 48) _)⟩

private theorem leafPerms {l : Placement} {a : Lantern.Reference.GetBuilderBidLimit.Args}
    {m lf : SailMachine} {s t : CPU} {evs : List Event}
    (c : CallContext l a m s) (leaf : LeafResult l a m s lf t evs) :
    ∀ da ∈ evs.flatMap Event.accesses, WrapperAccess s a da := by
  have raw := lantern_get_pending_balance_to_withdraw_for_builder.rawAccesses_permitted
    (leafEnv l a.preset leaf.entrySail (leafCallState l (afterBlock a.preset s prefixSites)))
    (savedFrame s) (leafArgs a s).toArgs c.leafEntry.footprint leaf.admission.1
    (f := ⟨lf, t⟩) leaf.walk
  intro da daMem
  obtain ⟨r, w⟩ := raw da daMem
  refine ⟨fun mode q qh => ?_, fun mode q qh => ?_⟩
  · exact pendingReadWithin c.leafEntry (r mode q qh)
  · exact Or.inr (pendingWriteWithin (s := s) (a := a) (w mode q qh))

private theorem callAccessNil (l : Placement) (s : CPU) :
    (callEvents l s).flatMap Event.accesses = [] := rfl

private theorem completePerms {l : Placement} {a : Lantern.Reference.GetBuilderBidLimit.Args}
    {m lf : SailMachine} {s t : CPU} {evs : List Event}
    (entry : ABIEntry s.mem a) (c : CallContext l a m s) (leaf : LeafResult l a m s lf t evs)
    (tail : @TailResult l a m s t (afterBlock a.preset t (tailSites l a.preset t))) :
    ∀ da ∈ (blockTrace a.preset s prefixSites ++ callEvents l (afterBlock a.preset s prefixSites) ++ evs ++
        blockTrace a.preset t (tailSites l a.preset t)).flatMap Event.accesses, WrapperAccess s a da := by
  intro da here
  simp only [List.flatMap_append, List.mem_append, callAccessNil, List.append_nil,
    prefixAccesses_eq _ _ _ c.indexReg, tail.accesses] at here
  rcases here with (pre | nested) | post
  · exact prefixPerms entry c.frameRam da pre
  · exact leafPerms c leaf da nested
  · exact tailPerms entry c.frameRam da post

private theorem projectAccess {e : Env} {evs : List Event} {q : Addr} {write : Bool}
    (here : q ∈ dataBytes e write evs) :
    ∃ da, da ∈ evs.flatMap Event.accesses ∧ da.write = write ∧ q ∈ da.addresses ∧
      ¬ Lantern.Proofs.RISCV64.Contract.stack e q := by
  simp only [dataBytes, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, List.mem_flatMap, beq_iff_eq] at here
  obtain ⟨⟨da, ⟨hd, eq⟩, hq⟩, hs, _⟩ := here
  exact ⟨da, List.mem_flatMap.mpr hd, eq, hq, hs⟩

private theorem oneLinkedCall (l : Placement) (p : Preset) (m : SailMachine) (s pre : CPU) :
    calls (callerEnv l p m s) (callEvents l pre) =
      ["lantern_get_pending_balance_to_withdraw_for_builder"] := by
  simp only [callEvents, calls, List.filterMap_cons, List.filterMap_nil, Option.map_none,
    Option.map_some, callerEnv, linkedName, ↓reduceIte]

private theorem completeCalls {l : Placement} {a : Lantern.Reference.GetBuilderBidLimit.Args}
    {m lf : SailMachine} {s t : CPU} {evs : List Event} (leaf : LeafResult l a m s lf t evs) :
    calls (callerEnv l a.preset m s)
      (blockTrace a.preset s prefixSites ++ callEvents l (afterBlock a.preset s prefixSites) ++ evs ++
        blockTrace a.preset t (tailSites l a.preset t)) =
      ["lantern_get_pending_balance_to_withdraw_for_builder"] := by
  let e := callerEnv l a.preset m s
  let pre := blockTrace a.preset s prefixSites
  let c := callEvents l (afterBlock a.preset s prefixSites)
  let post := blockTrace a.preset t (tailSites l a.preset t)
  change calls e (pre ++ c ++ evs ++ post) = _
  have hpre : calls e pre = [] := noTargetsNoCalls e pre (noBlockCalls _ _ _)
  have hcall : calls e c = ["lantern_get_pending_balance_to_withdraw_for_builder"] := oneLinkedCall _ _ _ _ _
  have hleaf : calls e evs = [] := noTargetsNoCalls e evs (leafCalls leaf.walk)
  have hpost : calls e post = [] := noTargetsNoCalls e post (noBlockCalls _ _ _)
  calc
    calls e (pre ++ c ++ evs ++ post) = calls e pre ++ calls e c ++ calls e evs ++ calls e post := by
      simp only [calls, List.filterMap_append]
    _ = _ := by rw [hpre, hcall, hleaf, hpost]; rfl


private theorem certifyRun {l : Placement} {a : Lantern.Reference.GetBuilderBidLimit.Args}
    {m : SailMachine} {s : CPU} (entry : ABIEntry s.mem a) (before : 48 ≤ (s.reg 2#5).toNat)
    (f : CPU) (events : List Event)
    (res : ABISpec.result s.mem a (f.reg 10#5).toNat f.mem)
    (keep : ∀ q, ¬Within a.out 8 q → ¬Within (frameBase s).toNat 48 q → f.mem q = s.mem q)
    (stateApart : ∀ q, Within a.state a.stateBytes q → ¬Within (frameBase s).toNat 48 q)
    (bounds : ∀ da ∈ events.flatMap Event.accesses, WrapperAccess s a da)
    (depth : stackUse (callerEnv l a.preset m s) events ≤ 48)
    (steps : events.length ≤ stepBound s.mem a)
    (callee : calls (callerEnv l a.preset m s) events = ["lantern_get_pending_balance_to_withdraw_for_builder"]) :
    ABISpec.Guarantees .riscv64 stepBound (Lantern.Proofs.RISCV64.Contract.stack (callerEnv l a.preset m s))
      s.mem a (project (callerEnv l a.preset m s) f events) := by
  let e := callerEnv l a.preset m s
  refine
    { result := res
      writes := ?_
      reads := ?_
      unchanged := ?_
      rollback := ?_
      noFailedEffects := fun _ => rfl
      calls := ?_
      stack := depth
      steps := steps
      effects := rfl }
  · intro q hq
    obtain ⟨da, hda, hw, hq, hs⟩ := projectAccess hq
    rcases (bounds da hda).2 hw q hq with right | stackRegion
    · exact Or.inl right
    · exact False.elim (hs ((savedFrameStack l a.preset m s before q).2 stackRegion))
  · intro q hq
    obtain ⟨da, hda, hw, hq, hs⟩ := projectAccess hq
    rcases (bounds da hda).1 hw q hq with right | stackRegion
    · exact Or.inl right
    · exact False.elim (hs ((savedFrameStack l a.preset m s before q).2 stackRegion))
  · intro q hw _ hs
    simpa only [project] using keep q hw (fun hpage => hs ((savedFrameStack l a.preset m s before q).2 hpage))
  · intro _ q hq
    simpa only [project] using keep q (entry.readable_apart (Or.inl hq)) (stateApart q hq)
  · intro name h
    change name ∈ calls e events at h
    rw [callee] at h
    exact h

set_option maxHeartbeats 2600000 in
private theorem completeRun {l : Placement} {a : Lantern.Reference.GetBuilderBidLimit.Args}
    {m : SailMachine} {s : CPU}
    (entry : ABIEntry s.mem a) (valid : l.Valid a.preset)
    (adm : Admissible (Lantern.Reference.GetBuilderBidLimit.argsList a) 48
      (ABISpec.readable s.mem a) (ABISpec.writable s.mem a) (callerEnv l a.preset m s) s.mem)
    (safe : ∀ q, Lantern.Proofs.RISCV64.Contract.stack (callerEnv l a.preset m s) q →
      ¬Within l.callee.toNat (fetchTextBytes a.preset) q) :
    ∃ f events, LinkedWalk l a.preset m s f.sail f.cpu events ∧
      ABISpec.Guarantees .riscv64 stepBound (Lantern.Proofs.RISCV64.Contract.stack (callerEnv l a.preset m s))
        s.mem a (project (callerEnv l a.preset m s) f.cpu events) ∧
      machine.returned (callerEnv l a.preset m s) f := by
  let e := callerEnv l a.preset m s
  have c := callContext entry valid adm safe
  have pc : s.pc = l.caller := by simpa only [callerEnv, BitVec.add_zero] using adm.pc
  have before : 48 ≤ (s.reg 2#5).toNat := by have := adm.stackRAM.1; exact Nat.le_trans (by decide) this
  obtain ⟨ml, tl, evs, ⟨leaf⟩⟩ := runLeaf entry valid c adm.board adm.view pc
  have tail := tailReady entry valid c leaf
  obtain ⟨f, walk, ret, fin⟩ := assembleWalk valid leaf tail
  obtain ⟨res, keep⟩ := externalResult entry c leaf tail
  let events := blockTrace a.preset s prefixSites ++ callEvents l (afterBlock a.preset s prefixSites) ++
    evs ++ blockTrace a.preset tl (tailSites l a.preset tl)
  have bounds := completePerms entry c leaf tail
  refine ⟨f, events, walk, ?_, ret⟩
  have resultActual : ABISpec.result s.mem a (f.cpu.reg 10#5).toNat f.cpu.mem := by
    rw [fin]
    exact res
  have keepActual q (ho : ¬Within a.out 8 q) (hs : ¬Within (frameBase s).toNat 48 q) : f.cpu.mem q = s.mem q := by
    rw [fin]
    exact keep q ho hs
  exact certifyRun entry before f.cpu events resultActual keepActual c.stateSeparate bounds
    (fullDepth leaf tail) (concreteStepBound entry c leaf) (completeCalls leaf)


theorem equal : ABISpec.Equal .riscv64 stepBound machine := by
  intro e mem a entry adm
  obtain ⟨l, eq, valid, admitted, safe, _⟩ := adm
  let m := e.sail
  let s := e.cpu
  have he : e = callerEnv l a.preset m s := eq
  rw [he] at admitted safe ⊢
  have hmem : s.mem = mem := funext admitted.memory
  subst mem
  obtain ⟨f, events, walk, good, ret⟩ := completeRun entry valid admitted safe
  refine ⟨⟨f, _, events, walk, rfl⟩, ?_⟩
  intro ff run r
  obtain ⟨trace, other, rfl⟩ := r
  obtain ⟨ms, cs, rfl⟩ := LinkedWalk.unique other walk
  cases ff
  cases f
  cases ms
  cases cs
  exact ⟨good, ret⟩

def controlExecution (e : machine.Env) (f : machine.Final) (pcs : List Addr) : Prop :=
  ∃ evs : List Event, e.execRun e.sail e.cpu f.sail f.cpu evs ∧ pcs = evs.map Event.pc




private theorem pendingAgreement {s₁ s₂ : CPU} {a : Lantern.Reference.GetBuilderBidLimit.Args}
    (inputs : Lantern.Reference.GetBuilderBidLimit.ABI.PublicInputsAgree s₁.mem s₂.mem a) :
    pendingOutcome s₁.mem a = pendingOutcome s₂.mem a := by
  have count : withdrawalsCount s₁.mem a = withdrawalsCount s₂.mem a := inputs.pending.count
  have sumW : ∀ rem i, i + rem ≤ withdrawalsCount s₁.mem a →
      pendingWithdrawalsSum s₁.mem a i rem = pendingWithdrawalsSum s₂.mem a i rem := by
    intro rem
    induction rem with
    | zero => intro _ _; rfl
    | succ rem ih =>
      intro i hi
      have bound : i < Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.partCount s₁.mem
          (toPendingArgs a a.builderIndexPtr a.out) := by
        change i < withdrawalsCount s₁.mem a
        omega
      have words := inputs.pending.withdrawals i bound
      change withdrawalBuilderIndex s₁.mem a i = withdrawalBuilderIndex s₂.mem a i ∧
        withdrawalAmount s₁.mem a i = withdrawalAmount s₂.mem a i at words
      simp only [pendingWithdrawalsSum, words.1, words.2, ih (i + 1) (by omega)]
  have sumP : ∀ rem i, i + rem ≤ paymentsCount a.preset →
      pendingPaymentsSum s₁.mem a i rem = pendingPaymentsSum s₂.mem a i rem := by
    intro rem
    induction rem with
    | zero => intro _ _; rfl
    | succ rem ih =>
      intro i hi
      have bound : i < Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.paymentsCount
          (toPendingArgs a a.builderIndexPtr a.out).preset := by
        change i < paymentsCount a.preset
        omega
      have words := inputs.pending.payments i bound
      change paymentBuilderIndex s₁.mem a i = paymentBuilderIndex s₂.mem a i ∧
        paymentAmount s₁.mem a i = paymentAmount s₂.mem a i at words
      simp only [pendingPaymentsSum, words.1, words.2, ih (i + 1) (by omega)]
  unfold pendingOutcome
  dsimp only
  rw [← count, sumW _ _ (by omega), sumP _ _ (by omega)]

private theorem read64Mem_extractLsb_byte (m : Lantern.Reference.Memory) (s : Nat) (hs : Fits s 8)
    (j : Nat) (hj : j < 8) :
    (read64Mem m (addr s)).extractLsb' (8 * j) 8 = m (addr (s + j)) := by
  have ha : ∀ k < 8, addr s + BitVec.ofNat 64 k = addr (s + k) := fun k hk =>
    addr_add_nat s k (by unfold Fits at hs; omega)
  simp only [read64Mem, ha 1 (by omega), ha 2 (by omega), ha 3 (by omega),
    ha 4 (by omega), ha 5 (by omega), ha 6 (by omega), ha 7 (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have happ : ∀ {n m} (x : BitVec n) (y : BitVec m), x.append y = x ++ y := fun _ _ => rfl
  simp only [BitVec.getLsbD_extractLsb', happ, BitVec.getLsbD_append]
  have hjc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  have hkc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hjc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp

private theorem u64ByteAt (m : Memory) (b : Nat) (fits : Fits b 8) (j : Nat) (hj : j < 8) :
    (addr (u64At m b)).extractLsb' (8 * j) 8 = m (addr (b + j)) := by
  have eq : read64Mem m (addr b) = addr (u64At m b) := read64Mem_eq_ofNat_u64At m b fits
  exact (congrArg (fun v : Addr => v.extractLsb' (8 * j) 8) eq.symm).trans
    (read64Mem_extractLsb_byte m b fits j hj)

private theorem indexByteOfWord (m : Memory) (b value : Nat) (fits : Fits b 8)
    (word : u64At m b = value) (j : Nat) (hj : j < 8) :
    m (addr (b + j)) = (addr value).extractLsb' (8 * j) 8 :=
  (u64ByteAt m b fits j hj).symm.trans (congrArg (fun v => (addr v).extractLsb' (8 * j) 8) word)

private theorem readableFrameKeep {l : Placement} {a : Lantern.Reference.GetBuilderBidLimit.Args}
    {m : SailMachine} {s : CPU} (c : CallContext l a m s) {q : Addr}
    (read : ABISpec.readable s.mem a q) : savedFrame s q = s.mem q :=
  savedFrameOutside c.frameRam q (read.elim (c.stateSeparate q) (c.indexSeparate q))

private theorem pendingByteKept {l₁ l₂ : Placement} {a : Lantern.Reference.GetBuilderBidLimit.Args}
    {m₁ m₂ : SailMachine} {s₁ s₂ : CPU}
    (entry : ABIEntry s₁.mem a) (c₁ : CallContext l₁ a m₁ s₁) (c₂ : CallContext l₂ a m₂ s₂)
    (agree : ∀ q, Lantern.Reference.GetBuilderBidLimit.ABI.PublicByte s₁.mem a q → s₁.mem q = s₂.mem q)
    {q : Addr} (tag : Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.ABI.PublicByte s₁.mem
      (toPendingArgs a a.builderIndexPtr a.out) q) :
    savedFrame s₁ q = savedFrame s₂ q := by
  have pub : Lantern.Reference.GetBuilderBidLimit.ABI.PublicByte s₁.mem a q := .pending tag
  have read : ABISpec.readable s₁.mem a q := entry.public_readable pub
  have read₂ : ABISpec.readable s₂.mem a q := read
  have h₁ := readableFrameKeep c₁ read
  have h₂ := readableFrameKeep c₂ read₂
  exact h₁.trans ((agree q pub).trans h₂.symm)

private theorem savedIndexBytesAgree {l₁ l₂ : Placement} {a : Lantern.Reference.GetBuilderBidLimit.Args}
    {m₁ m₂ : SailMachine} {s₁ s₂ : CPU}
    (c₁ : CallContext l₁ a m₁ s₁) (c₂ : CallContext l₂ a m₂ s₂)
    (frame : frameBase s₁ = frameBase s₂)
    {q : Addr} (hi : Within (frameBase s₁).toNat 8 q) :
    savedFrame s₁ q = savedFrame s₂ q := by
  let j := q.toNat - (frameBase s₁).toNat
  have hj : j < 8 := by dsimp [j]; unfold Within at hi; omega
  have hNat : (frameBase s₁).toNat + j = q.toNat := Nat.add_sub_of_le hi.1
  have aq : addr ((frameBase s₁).toNat + j) = q := by
    rw [hNat]
    unfold addr
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have aq₂ : addr ((frameBase s₂).toNat + j) = q := by rw [← frame]; exact aq
  have f₁ : Fits (frameBase s₁).toNat 8 := c₁.leafEntry.indexFits
  have f₂ : Fits (frameBase s₂).toNat 8 := c₂.leafEntry.indexFits
  have a₁ := indexByteOfWord (savedFrame s₁) (frameBase s₁).toNat a.builderIndex f₁ c₁.indexValue j hj
  have a₂ := indexByteOfWord (savedFrame s₂) (frameBase s₂).toNat a.builderIndex f₂ c₂.indexValue j hj
  exact (congrArg (savedFrame s₁) aq.symm).trans
    (a₁.trans (a₂.symm.trans (congrArg (savedFrame s₂) aq₂)))

private theorem transportPublicByte
    {m n : Memory} {left right : Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.Args}
    {q : Addr} (state : left.state = right.state) (preset : left.preset = right.preset)
    (part : Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.partOffset m left =
      Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.partOffset n right)
    (count : Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.partCount m left =
      Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.partCount n right)
    (pub : Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.ABI.PublicByte m left q) :
    Within left.builderIndex 8 q ∨
      Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.ABI.PublicByte n right q := by
  cases pub with
  | index hi => exact Or.inl hi
  | partRef hp =>
    right
    refine .partRef ?_
    rw [← state, ← preset]
    exact hp
  | @withdrawal i hi hp =>
    right
    refine .withdrawal (count ▸ hi) ?_
    unfold Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.withdrawalAddr at hp ⊢
    rw [← state, ← part]
    exact hp
  | @payment i hi hp =>
    right
    refine .payment (preset ▸ hi) ?_
    unfold Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.paymentAddr at hp ⊢
    rw [← state, ← preset]
    exact hp

private theorem pendingSameLayout (a : Lantern.Reference.GetBuilderBidLimit.Args)
    (i₁ o₁ i₂ o₂ : Nat) :
    (toPendingArgs a i₁ o₁).state = (toPendingArgs a i₂ o₂).state ∧
    (toPendingArgs a i₁ o₁).preset = (toPendingArgs a i₂ o₂).preset :=
  ⟨rfl, rfl⟩

private theorem leafInputPublic {l₁ l₂ : Placement} {a : Lantern.Reference.GetBuilderBidLimit.Args}
    {m₁ m₂ : SailMachine} {s₁ s₂ : CPU}
    (h₁ : ABIEntry s₁.mem a)
    (c₁ : CallContext l₁ a m₁ s₁) (c₂ : CallContext l₂ a m₂ s₂)
    (frame : frameBase s₁ = frameBase s₂)
    (agree : ∀ q, Lantern.Reference.GetBuilderBidLimit.ABI.PublicByte s₁.mem a q → s₁.mem q = s₂.mem q) :
    Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.ABI.PublicInputsAgree
      (savedFrame s₁) (savedFrame s₂) (leafArgs a s₁).toArgs := by
  let b := (leafArgs a s₁).toArgs
  let orig := toPendingArgs a a.builderIndexPtr a.out
  have layout := pendingSameLayout a (frameBase s₁).toNat ((frameBase s₁).toNat + 8) a.builderIndexPtr a.out
  have state : b.state = orig.state := layout.1
  have preset : b.preset = orig.preset := layout.2
  have part : Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.partOffset (savedFrame s₁) b =
      Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.partOffset s₁.mem orig :=
    leafPartOffset h₁ c₁.frameRam c₁.stateSeparate
  have count : Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.partCount (savedFrame s₁) b =
      Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.partCount s₁.mem orig :=
    leafCountEq h₁ c₁.frameRam c₁.stateSeparate
  have bytes (q : Addr)
      (hp : Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.ABI.PublicByte (savedFrame s₁) b q) :
      savedFrame s₁ q = savedFrame s₂ q := by
    rcases transportPublicByte state preset part count hp with idx | data
    · exact savedIndexBytesAgree c₁ c₂ frame idx
    · exact pendingByteKept h₁ c₁ c₂ agree data
  exact Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.ABI.publicInputsAgree
    c₁.leafEntry.footprint bytes

private theorem sharedCallee {l₁ l₂ : Placement} (h : linkedName l₁ = linkedName l₂) : l₁.callee = l₂.callee := by
  have eq := congrFun h l₁.callee
  unfold linkedName at eq
  by_contra! ne
  simp only [ne, ↓reduceIte] at eq
  contradiction

private theorem controlSegments {l₁ l₂ : Placement} {a : Lantern.Reference.GetBuilderBidLimit.Args}
    {m₁ m₂ : SailMachine} {s₁ s₂ t₁ t₂ : CPU} {evs₁ evs₂ : List Event}
    (ctx₁ : CallContext l₁ a m₁ s₁) (ctx₂ : CallContext l₂ a m₂ s₂)
    (tail₁ : @TailResult l₁ a m₁ s₁ t₁ (afterBlock a.preset t₁ (tailSites l₁ a.preset t₁)))
    (tail₂ : @TailResult l₂ a m₂ s₂ t₂ (afterBlock a.preset t₂ (tailSites l₂ a.preset t₂)))
    (base : l₁.caller = l₂.caller) (pc : s₁.pc = s₂.pc)
    (outcome : pendingOutcome s₁.mem a = pendingOutcome s₂.mem a)
    (balance : builderBalance s₁.mem a = builderBalance s₂.mem a)
    (leafPCs : evs₁.map Event.pc = evs₂.map Event.pc) :
    (blockTrace a.preset s₁ prefixSites ++ callEvents l₁ (afterBlock a.preset s₁ prefixSites) ++ evs₁ ++
      blockTrace a.preset t₁ (tailSites l₁ a.preset t₁)).map Event.pc =
    (blockTrace a.preset s₂ prefixSites ++ callEvents l₂ (afterBlock a.preset s₂ prefixSites) ++ evs₂ ++
      blockTrace a.preset t₂ (tailSites l₂ a.preset t₂)).map Event.pc := by
  have pre₁ := blockTrace_pcs _ _ ctx₁.prefixReady
  have pre₂ := blockTrace_pcs _ _ ctx₂.prefixReady
  have post₁ := blockTrace_pcs _ _ tail₁.ready
  have post₂ := blockTrace_pcs _ _ tail₂.ready
  simp only [List.map_append]
  rw [pre₁, pre₂, post₁, post₂]
  rw [tail₁.sites, tail₂.sites, leafPCs, base]
  simp only [expectedSites, outcome, balance]
  have pc₁ := (prefixState a.preset s₁).1
  have pc₂ := (prefixState a.preset s₂).1
  simp only [callEvents, List.map_cons, List.map_nil, cpuStep, cpuPut_pc, cpuAdvance_pc, pc₁, pc₂, pc]


set_option maxHeartbeats 2600000 in
private theorem rawTraceSegments {l₁ l₂ : Placement} {a : Lantern.Reference.GetBuilderBidLimit.Args}
    {m₁ m₂ lf₁ lf₂ : SailMachine} {s₁ s₂ t₁ t₂ : CPU} {evs₁ evs₂ : List Event}
    (h₁ : ABIEntry s₁.mem a)
    (ctx₁ : CallContext l₁ a m₁ s₁) (ctx₂ : CallContext l₂ a m₂ s₂)
    (leaf₁ : LeafResult l₁ a m₁ s₁ lf₁ t₁ evs₁) (leaf₂ : LeafResult l₂ a m₂ s₂ lf₂ t₂ evs₂)
    (tail₁ : @TailResult l₁ a m₁ s₁ t₁ (afterBlock a.preset t₁ (tailSites l₁ a.preset t₁)))
    (tail₂ : @TailResult l₂ a m₂ s₂ t₂ (afterBlock a.preset t₂ (tailSites l₂ a.preset t₂)))
    (same : machine.samePublic (callerEnv l₁ a.preset m₁ s₁) (callerEnv l₂ a.preset m₂ s₂))
    (agree : ∀ q, Lantern.Reference.GetBuilderBidLimit.ABI.PublicByte s₁.mem a q → s₁.mem q = s₂.mem q) :
    let obs₁ := blockTrace a.preset s₁ prefixSites ++ callEvents l₁ (afterBlock a.preset s₁ prefixSites) ++ evs₁ ++
      blockTrace a.preset t₁ (tailSites l₁ a.preset t₁)
    let obs₂ := blockTrace a.preset s₂ prefixSites ++ callEvents l₂ (afterBlock a.preset s₂ prefixSites) ++ evs₂ ++
      blockTrace a.preset t₂ (tailSites l₂ a.preset t₂)
    obs₁.map Event.pc = obs₂.map Event.pc ∧ obs₁.flatMap Event.accesses = obs₂.flatMap Event.accesses := by
  have pub := Lantern.Reference.GetBuilderBidLimit.ABI.publicInputsAgree h₁ agree
  have outcome := pendingAgreement pub
  have sp : s₁.reg 2#5 = s₂.reg 2#5 := same.1.2.2.2.2.2.2.1
  have frame : frameBase s₁ = frameBase s₂ := by unfold frameBase; rw [sp]
  have args : leafArgs a s₁ = leafArgs a s₂ := by unfold leafArgs; rw [frame]
  have callee := sharedCallee same.2
  let e₁ := leafEnv l₁ a.preset leaf₁.entrySail (leafCallState l₁ (afterBlock a.preset s₁ prefixSites))
  let e₂ := leafEnv l₂ a.preset leaf₂.entrySail (leafCallState l₂ (afterBlock a.preset s₂ prefixSites))
  have entry₂ : Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.ABI.Entry (savedFrame s₂) (leafArgs a s₁) := by
    rw [args]
    exact ctx₂.leafEntry
  have adm₂ : lantern_get_pending_balance_to_withdraw_for_builder.ABI.machine.admissible e₂ (savedFrame s₂) (leafArgs a s₁) := by
    rw [args]
    exact leaf₂.admission
  let la := leafArgs a s₁
  have input := leafInputPublic h₁ ctx₁ ctx₂ frame agree
  have pc := lantern_get_pending_balance_to_withdraw_for_builder.pcTrace_eq_of_base e₁ e₂ (savedFrame s₁) (savedFrame s₂)
    la.toArgs ctx₁.leafEntry.footprint entry₂.footprint leaf₁.admission.1 adm₂.1 callee input
    (f₁ := ⟨lf₁, t₁⟩) (f₂ := ⟨lf₂, t₂⟩) leaf₁.walk leaf₂.walk
  have raw := lantern_get_pending_balance_to_withdraw_for_builder.rawAccesses_eq e₁ e₂
    (savedFrame s₁) (savedFrame s₂) la.toArgs ctx₁.leafEntry.footprint entry₂.footprint leaf₁.admission.1 adm₂.1 input
    (f₁ := ⟨lf₁, t₁⟩) (f₂ := ⟨lf₂, t₂⟩) leaf₁.walk leaf₂.walk
  refine ⟨controlSegments ctx₁ ctx₂ tail₁ tail₂ same.1.1 same.1.2.2.2.2.1 outcome pub.balance pc, ?_⟩
  have balAddr : builderAddr s₁.mem a a.builderIndex + builderBalanceOffset =
      builderAddr s₂.mem a a.builderIndex + builderBalanceOffset := by unfold builderAddr; rw [pub.buildersOffset]
  simp only [List.flatMap_append, callAccessNil, List.append_nil, raw, prefixAccesses_eq _ _ _ ctx₁.indexReg,
    prefixAccesses_eq _ _ _ ctx₂.indexReg, prefixAccesses, tail₁.accesses, tail₂.accesses, tailAccesses,
    outcome, balAddr, slotAccess, frame]

private theorem realizedSegments {l : Placement} {a : Lantern.Reference.GetBuilderBidLimit.Args}
    {m mf : SailMachine} {s f : CPU} {evs : List Event}
    (h : ABIEntry s.mem a) (v : l.Valid a.preset)
    (adm : Admissible (Lantern.Reference.GetBuilderBidLimit.argsList a) 48
      (ABISpec.readable s.mem a) (ABISpec.writable s.mem a) (callerEnv l a.preset m s) s.mem)
    (safe : ∀ q, Lantern.Proofs.RISCV64.Contract.stack (callerEnv l a.preset m s) q →
      ¬Within l.callee.toNat (fetchTextBytes a.preset) q)
    (walk : LinkedWalk l a.preset m s mf f evs) :
    ∃ (ml : SailMachine) (t : CPU) (trace : List Event) (_ctx : CallContext l a m s)
      (_leaf : LeafResult l a m s ml t trace) (_tail : @TailResult l a m s t (afterBlock a.preset t (tailSites l a.preset t))),
      evs = blockTrace a.preset s prefixSites ++ callEvents l (afterBlock a.preset s prefixSites) ++ trace ++
        blockTrace a.preset t (tailSites l a.preset t) ∧
      calls (callerEnv l a.preset m s) evs = ["lantern_get_pending_balance_to_withdraw_for_builder"] := by
  have ctx := callContext h v adm safe
  have pc : s.pc = l.caller := by simpa only [callerEnv, BitVec.add_zero] using adm.pc
  obtain ⟨ml, t, trace, ⟨leaf⟩⟩ := runLeaf h v ctx adm.board adm.view pc
  have tail := tailReady h v ctx leaf
  obtain ⟨final, hw, _, _⟩ := assembleWalk v leaf tail
  obtain ⟨_, _, eq⟩ := LinkedWalk.unique walk hw
  refine ⟨ml, t, trace, ctx, leaf, tail, eq, ?_⟩
  rw [eq]
  exact completeCalls leaf

private theorem observations {e₁ e₂ : Env} {a : Lantern.Reference.GetBuilderBidLimit.Args} {m₁ m₂ : Memory}
    {f₁ f₂ : Final} {evs₁ evs₂ : List Event}
    (entry₁ : ABIEntry m₁ a) (entry₂ : ABIEntry m₂ a)
    (adm₁ : machine.admissible e₁ m₁ a) (adm₂ : machine.admissible e₂ m₂ a)
    (same : machine.samePublic e₁ e₂)
    (agree : ∀ q, ABISpec.readable m₁ a q → ¬ABISpec.secret m₁ a q → m₁ q = m₂ q)
    (first : e₁.execRun e₁.sail e₁.cpu f₁.sail f₁.cpu evs₁)
    (second : e₂.execRun e₂.sail e₂.cpu f₂.sail f₂.cpu evs₂) :
    evs₁.map Event.pc = evs₂.map Event.pc ∧ evs₁.flatMap Event.accesses = evs₂.flatMap Event.accesses ∧
      calls e₁ evs₁ = calls e₂ evs₂ := by
  obtain ⟨l₁, h₁, valid₁, good₁, safe₁, _⟩ := adm₁
  obtain ⟨l₂, h₂, valid₂, good₂, safe₂, _⟩ := adm₂
  let ms₁ := e₁.sail
  let cs₁ := e₁.cpu
  let ms₂ := e₂.sail
  let cs₂ := e₂.cpu
  have he₁ : e₁ = callerEnv l₁ a.preset ms₁ cs₁ := h₁
  have he₂ : e₂ = callerEnv l₂ a.preset ms₂ cs₂ := h₂
  rw [he₁, he₂] at same ⊢
  rw [he₁] at good₁ safe₁ first
  rw [he₂] at good₂ safe₂ second
  have hmem₁ : cs₁.mem = m₁ := funext good₁.memory
  have hmem₂ : cs₂.mem = m₂ := funext good₂.memory
  subst m₁ m₂
  obtain ⟨_, _, _, ctx₁, leaf₁, tail₁, tr₁, call₁⟩ := realizedSegments entry₁ valid₁ good₁ safe₁ first
  obtain ⟨_, _, _, ctx₂, leaf₂, tail₂, tr₂, call₂⟩ := realizedSegments entry₂ valid₂ good₂ safe₂ second
  have ha q (tag : Lantern.Reference.GetBuilderBidLimit.ABI.PublicByte cs₁.mem a q) :=
    agree q (entry₁.public_readable tag) (fun h => h tag)
  have tr := rawTraceSegments entry₁ ctx₁ ctx₂ leaf₁ leaf₂ tail₁ tail₂ same ha
  exact ⟨by rw [tr₁, tr₂]; exact tr.1, by rw [tr₁, tr₂]; exact tr.2, call₁.trans call₂.symm⟩

theorem controlTrace : Lantern.Reference.GetBuilderBidLimit.ABI.ControlTrace machine controlExecution := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ h₁ h₂ adm₁ adm₂ same agree
  rintro ⟨evs₁, walk₁, rfl⟩ ⟨evs₂, walk₂, rfl⟩
  exact (observations h₁ h₂ adm₁ adm₂ same agree walk₁ walk₂).1

theorem publicTrace : ABISpec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ h₁ h₂ adm₁ adm₂ same agree
  rintro ⟨evs₁, walk₁, rfl⟩ ⟨evs₂, walk₂, rfl⟩
  obtain ⟨pcs, raw, call⟩ := observations h₁ h₂ adm₁ adm₂ same agree walk₁ walk₂
  have himage (q : Addr) : image e₁ q = image e₂ q := by
    unfold image
    rw [same.1.1, same.1.2.1]
  have hstack (q : Addr) : Lantern.Proofs.RISCV64.Contract.stack e₁ q =
      Lantern.Proofs.RISCV64.Contract.stack e₂ q := by
    unfold Lantern.Proofs.RISCV64.Contract.stack
    rw [same.1.2.2.2.1, same.1.2.2.2.2.2.2.1]
  have bytes (write : Bool) : dataBytes e₁ write evs₁ = dataBytes e₂ write evs₂ := by
    unfold dataBytes
    rw [raw]
    apply List.filter_congr
    intro q _
    rw [decide_eq_decide.mpr (Iff.of_eq (hstack q)), decide_eq_decide.mpr (Iff.of_eq (himage q))]
  have lengths := congrArg List.length pcs
  exact ⟨bytes false, bytes true, call, rfl, by simpa only [project, List.length_map] using lengths⟩


private def wArgs : Lantern.Reference.GetBuilderBidLimit.Args :=
  { preset := .minimal, state := 0x80020000, builderIndex := 0,
    builderIndexPtr := 0x80030000, out := 0x80050000, stateBytes := 0x39a8 }

private def wPlace : Placement :=
  ⟨0x80001000#64, 0x80001000#64 + 0x1000#64, 1#20, 0xff0#12⟩

private def wRefMem (q : Addr) : BitVec 8 :=
  let i := q.toNat
  if 0x80001000 ≤ i ∧ i < 0x80001000 + (objectBytes .minimal).size then
    linkedByte .minimal wPlace.upperImmediate wPlace.lowerImmediate (i - 0x80001000)
  else if 0x80002000 ≤ i ∧ i < 0x80002000 + lantern_get_pending_balance_to_withdraw_for_builder.presetTextBytes .minimal then
    lantern_get_pending_balance_to_withdraw_for_builder.linkedByte .minimal (i - 0x80002000)
  else if i = wArgs.state then 0xa8#8
  else if i = wArgs.state + buildersOffset .minimal then 0x48#8
  else if i = wArgs.state + builderPendingWithdrawalsOffset .minimal then 0xa8#8
  else if i = wArgs.state + 1 ∨ i = wArgs.state + buildersOffset .minimal + 1 ∨
      i = wArgs.state + builderPendingWithdrawalsOffset .minimal + 1 then 0x39#8
  else if i = wArgs.state + buildersCountOffset .minimal then 1#8
  else 0#8

private def fillRam : Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => ∅
  | k + 1 =>
      (fillRam k).insert (0x80000000 + k) (wRefMem (addr (0x80000000 + k)))

private theorem fillRam_get (n q : Nat) (hlo : 0x80000000 ≤ q) (hhi : q < 0x80000000 + n) :
    (fillRam n).get? q = some (wRefMem (addr q)) := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [fillRam]
    change ((fillRam k).insert (0x80000000 + k) (wRefMem (addr (0x80000000 + k))))[q]? = _
    rw [Std.ExtHashMap.getElem?_insert]
    by_cases hq : 0x80000000 + k = q
    · simp [hq]
    · have hno : (0x80000000 + k == q) = false :=
        Bool.eq_false_iff.mpr (fun ht => hq (beq_iff_eq.mp ht))
      simp only [hno, Bool.false_eq_true, ite_false]
      exact ih (by omega)

attribute [irreducible] fillRam

private def wReg (r : Reg) : Addr :=
  if r = 1#5 then 0x80003000#64
  else if r = 2#5 then 0x80070000#64
  else if r = 10#5 then addr wArgs.state
  else if r = 11#5 then addr wArgs.builderIndexPtr
  else if r = 12#5 then addr wArgs.out
  else 0#64

private def wCpu : CPU := ⟨wPlace.caller, wReg, wRefMem⟩
@[irreducible] private def wSail : SailMachine := scalarStateInit wCpu.pc wCpu.reg (fillRam 0x80000000)
private def wEnv : Env := callerEnv wPlace .minimal wSail wCpu

private theorem wPlaceValid : wPlace.Valid .minimal := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  unfold Placement.CallReach
  decide +kernel

private theorem wCode : CallerCodePlaced wPlace .minimal wCpu.mem ∧ CodePlaced .minimal wPlace.callee wCpu.mem := by
  refine ⟨?_, wPlaceValid.2.1, wPlaceValid.2.2.2.1, ?_⟩
  · intro i hi
    change wRefMem (wPlace.caller + addr i) = _
    have size : (objectBytes .minimal).size = 108 := by decide
    rw [size] at hi
    have haddr : (wPlace.caller + addr i).toNat = 0x80001000 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]
      change (0x80001000 + i) % 2 ^ 64 = _
      exact Nat.mod_eq_of_lt (by omega)
    unfold wRefMem
    simp only [haddr, size, show 0x80001000 ≤ 0x80001000 + i by omega,
      show 0x80001000 + i < 0x80001000 + 108 by omega, and_self, ite_true, Nat.add_sub_cancel_left]
  · intro i hi
    change wRefMem (wPlace.callee + addr i) = _
    have size : lantern_get_pending_balance_to_withdraw_for_builder.presetTextBytes .minimal = 114 := by decide
    have callerSize : (objectBytes .minimal).size = 108 := by decide
    rw [size] at hi
    have haddr : (wPlace.callee + addr i).toNat = 0x80002000 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]
      change (0x80002000 + i) % 2 ^ 64 = _
      exact Nat.mod_eq_of_lt (by omega)
    unfold wRefMem
    simp only [haddr, callerSize, size, show ¬(0x80001000 ≤ 0x80002000 + i ∧ 0x80002000 + i < 0x80001000 + 108) by omega,
      show 0x80002000 ≤ 0x80002000 + i by omega, show 0x80002000 + i < 0x80002000 + 114 by omega,
      and_self, ite_true, ite_false, Nat.add_sub_cancel_left]

private theorem wEntry : ABIEntry wRefMem wArgs := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try simp only [Fits, Apart]) <;> decide +kernel

private theorem wCodeRead (q : Addr) (h : Within wPlace.caller.toNat (fetchBytes .minimal) q) :
    ramWindowPred q 1 = true :=
  decide_eq_true (withinRAM wPlaceValid.1 h)

private theorem wRead (q : Addr) (hq : ABISpec.readable wRefMem wArgs q) : RAMWindow q 1 := by
  change Within 0x80020000 0x39a8 q ∨ Within 0x80030000 8 q at hq
  rcases hq with h | h <;> unfold Within at h <;> exact ⟨by omega, by omega⟩

private theorem wWrite (q : Addr) (h : Within 0x80050000 8 q) : RAMWindow q 1 := by
  unfold Within at h
  exact ⟨by omega, by omega⟩

theorem nonVacuity : ∃ e m a, ABISpec.entry m a ∧ machine.admissible e m a := by
  refine ⟨wEnv, wRefMem, wArgs, wEntry, wPlace, rfl, wPlaceValid, ?_, ?_, ?_⟩
  · have board : ScalarBoard wSail := by rw [wSail]; exact scalarStateInit_board _ _ _
    refine ⟨board, ?_, wCode, wCodeRead, fun _ => rfl, rfl, by decide, ?_, ?_,
      by decide, rfl, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
    · change StateAgrees ramWindowPred wSail wCpu
      rw [wSail]
      refine ⟨scalarStateInit_regsAgree _ _, ?_⟩
      intro q hq
      have hr : RAMWindow q 1 := of_decide_eq_true hq
      change (fillRam 0x80000000).get? q.toNat = some (wRefMem q)
      have hg := fillRam_get 0x80000000 q.toNat hr.1 (by have := hr.2; omega)
      simpa only [addr, BitVec.ofNat_toNat, BitVec.setWidth_eq] using hg
    · intro i hi
      change i < 3 at hi
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> rfl
    · intro x hx
      change x ∈ [0x80020000, 0x80030000, 0x80050000] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> decide
    · intro q hq
      change 0x80070000 - 48 ≤ q.toNat ∧ q.toNat < 0x80070000 at hq
      have hint : fetchBytes .minimal = 110 := by decide
      refine ⟨?_, ?_, ?_⟩
      · change ¬Within 0x80001000 (fetchBytes .minimal) q
        rw [hint]; unfold Within; omega
      · change ¬(Within 0x80020000 0x39a8 q ∨ Within 0x80030000 8 q)
        unfold Within; omega
      · change ¬Within 0x80050000 8 q
        unfold Within; omega
    · intro q hq
      change Within 0x80050000 8 q at hq
      change ¬Within 0x80001000 (fetchBytes .minimal) q
      have hint : fetchBytes .minimal = 110 := by decide
      rw [hint]; unfold Within at hq ⊢; omega
    · intro q hq
      change 0x80070000 - 48 ≤ q.toNat ∧ q.toNat < 0x80070000 at hq
      have hr : RAMWindow q 1 := ⟨by omega, by omega⟩
      exact ⟨decide_eq_true hr, decide_eq_true hr⟩
    · intro q hq
      exact decide_eq_true (wRead q hq)
    · intro q hq
      have hr := wWrite q hq
      exact ⟨decide_eq_true hr, decide_eq_true hr⟩
  · intro q hq
    change 0x80070000 - 48 ≤ q.toNat ∧ q.toNat < 0x80070000 at hq
    change ¬Within 0x80002000 (fetchTextBytes .minimal) q
    have hint : fetchTextBytes .minimal = 116 := by decide
    rw [hint]; unfold Within; omega
  · intro q hq
    change Within 0x80050000 8 q at hq
    change ¬Within 0x80002000 (fetchTextBytes .minimal) q
    have hint : fetchTextBytes .minimal = 116 := by decide
    rw [hint]; unfold Within at hq ⊢; omega


end Lantern.RISCV64.lantern_get_builder_bid_limit
