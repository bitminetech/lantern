import LanternProofs.RISCV64.lantern_can_builder_cover_bid.Scalar

/-! Exact Sail decodes of the reachable scalar instructions around the linked
call and ABI frame. The two builder lookups share an instruction layout. -/

namespace Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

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

theorem stepEncoding {l : Placement} {p : Preset} {off : Nat} {e : Encoding} {m : SailMachine} {s : CPU}
    (hp : l.Valid p) (hb : ScalarBoard m) (ha : StateAgrees ramWindowPred m s)
    (hload : CallerCodePlaced l p s.mem) (hpc : s.pc = l.caller + BitVec.ofNat 64 off)
    (hat : e.At p off) (hexec : Retires e.width e.ins m s) :
    ∃ m', stepScalar.run m = .ok (some e.ins) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (CalleeTrace.cpuStep s e.ins) ∧ SystemRegistersAgree m m' := by
  obtain ⟨m', hr, hb', ha', hsys⟩ := hexec
  refine ⟨m', ?_, hb', ha', hsys⟩
  cases e with
  | half raw i =>
    exact stepCompressed hp hb ha hload off hpc hat.even hat.fits raw (hat.bytes l)
      hat.width i (hat.decode m hb) hr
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
    exact step32At hp hb ha off hpc (by unfold fetchBytes; omega) hat.even raw i hw4 hw2 (hat.decode m hb) hr

def lookupStart : Preset → Bool → Nat
  | _, false => 0x24
  | .mainnet, true => 0x66
  | .minimal, true => 0x62

/-- Each stage names a single emitted instruction. Lookup stages use the same
layout before and after the pending-balance call. -/
inductive Site
  | saveState
  | saveIndex
  | saveBid
  | saveOut
  | clearOut
  | argState
  | argIndex
  | argTemp
  | lookupState (afterCall : Bool)
  | lookupIndex (afterCall : Bool)
  | countUpper (afterCall : Bool)
  | countLower (afterCall : Bool)
  | countAddr (afterCall : Bool)
  | countLoad (afterCall : Bool)
  | partUpper (afterCall : Bool)
  | partLower (afterCall : Bool)
  | partAddr (afterCall : Bool)
  | partLoad (afterCall : Bool)
  | tableAddr (afterCall : Bool)
  | stride (afterCall : Bool)
  | indexOffset (afterCall : Bool)
  | builderAddr (afterCall : Bool)
  | callStatus
  | builderBalance
  | pendingBalance
  | minimumUpper
  | minimumLower
  | addPending
  | sumOverflow
  | tooLow
  | remaining
  | bidLoad
  | compareBid
  | coverBool
  | writeOut
  | statusOk
  | statusOverflow
  | statusInvalidIndex
  | indexRange (afterCall : Bool)

def Site.offset : Preset → Site → Nat
  | _, .saveState => 0x18
  | _, .saveIndex => 0x1a
  | _, .saveBid => 0x1c
  | _, .saveOut => 0x1e
  | _, .clearOut => 0x20
  | .mainnet, .argState => 0x56
  | .minimal, .argState => 0x52
  | .mainnet, .argIndex => 0x58
  | .minimal, .argIndex => 0x54
  | .mainnet, .argTemp => 0x5a
  | .minimal, .argTemp => 0x56
  | p, .lookupState b => lookupStart p b + 0x0
  | p, .lookupIndex b => lookupStart p b + 0x2
  | p, .countUpper b => lookupStart p b + 0x6
  | .mainnet, .countLower b => lookupStart .mainnet b + 0xa
  | .minimal, .countLower b => lookupStart .minimal b + 0x8
  | .mainnet, .countAddr b => lookupStart .mainnet b + 0xe
  | .minimal, .countAddr b => lookupStart .minimal b + 0xc
  | .mainnet, .countLoad b => lookupStart .mainnet b + 0x10
  | .minimal, .countLoad b => lookupStart .minimal b + 0xe
  | .mainnet, .partUpper b => lookupStart .mainnet b + 0x14
  | .minimal, .partUpper b => lookupStart .minimal b + 0x12
  | .mainnet, .partLower b => lookupStart .mainnet b + 0x18
  | .minimal, .partLower b => lookupStart .minimal b + 0x14
  | .mainnet, .partAddr b => lookupStart .mainnet b + 0x1c
  | .minimal, .partAddr b => lookupStart .minimal b + 0x18
  | .mainnet, .partLoad b => lookupStart .mainnet b + 0x1e
  | .minimal, .partLoad b => lookupStart .minimal b + 0x1a
  | .mainnet, .tableAddr b => lookupStart .mainnet b + 0x22
  | .minimal, .tableAddr b => lookupStart .minimal b + 0x1e
  | .mainnet, .stride b => lookupStart .mainnet b + 0x28
  | .minimal, .stride b => lookupStart .minimal b + 0x24
  | .mainnet, .indexOffset b => lookupStart .mainnet b + 0x2c
  | .minimal, .indexOffset b => lookupStart .minimal b + 0x28
  | .mainnet, .builderAddr b => lookupStart .mainnet b + 0x30
  | .minimal, .builderAddr b => lookupStart .minimal b + 0x2c
  | .mainnet, .callStatus => 0x64
  | .minimal, .callStatus => 0x60
  | .mainnet, .builderBalance => 0x98
  | .minimal, .builderBalance => 0x90
  | .mainnet, .pendingBalance => 0x9c
  | .minimal, .pendingBalance => 0x94
  | .mainnet, .minimumUpper => 0x9e
  | .minimal, .minimumUpper => 0x96
  | .mainnet, .minimumLower => 0xa2
  | .minimal, .minimumLower => 0x9a
  | .mainnet, .addPending => 0xa6
  | .minimal, .addPending => 0x9e
  | .mainnet, .sumOverflow => 0xa8
  | .minimal, .sumOverflow => 0xa0
  | .mainnet, .tooLow => 0xac
  | .minimal, .tooLow => 0xa4
  | .mainnet, .remaining => 0xb0
  | .minimal, .remaining => 0xa8
  | .mainnet, .bidLoad => 0xb4
  | .minimal, .bidLoad => 0xac
  | .mainnet, .compareBid => 0xb8
  | .minimal, .compareBid => 0xb0
  | .mainnet, .coverBool => 0xbc
  | .minimal, .coverBool => 0xb4
  | .mainnet, .writeOut => 0xc0
  | .minimal, .writeOut => 0xb8
  | .mainnet, .statusOk => 0xc4
  | .minimal, .statusOk => 0xbc
  | .mainnet, .statusOverflow => 0xe0
  | .minimal, .statusOverflow => 0xd8
  | .mainnet, .statusInvalidIndex => 0xfc
  | .minimal, .statusInvalidIndex => 0xf4
  | .mainnet, .indexRange b => lookupStart .mainnet b + 0x24
  | .minimal, .indexRange b => lookupStart .minimal b + 0x20

def Site.encoding : Preset → Site → Encoding
  | _, .saveState => .half 0x84aa#16 (Ins.mv 9#5 10#5)
  | _, .saveIndex => .half 0x892e#16 (Ins.mv 18#5 11#5)
  | _, .saveBid => .half 0x89b2#16 (Ins.mv 19#5 12#5)
  | _, .saveOut => .half 0x8a36#16 (Ins.mv 20#5 13#5)
  | _, .clearOut => .word 0x000a3023#32 (Ins.store 0#12 20#5 0#5)
  | _, .argState => .half 0x8526#16 (Ins.mv 10#5 9#5)
  | _, .argIndex => .half 0x85ca#16 (Ins.mv 11#5 18#5)
  | _, .argTemp => .half 0x860a#16 (Ins.mv 12#5 2#5)
  | _, .lookupState _ => .half 0x8526#16 (Ins.mv 10#5 9#5)
  | _, .lookupIndex _ => .word 0x00093583#32 (Ins.load 0#12 18#5 11#5)
  | .mainnet, .countUpper _ => .word 0x0029c8b7#32 (Ins.lui 0x29c#20 17#5)
  | .minimal, .countUpper _ => .half 0x688d#16 (Ins.clui)
  | .mainnet, .countLower _ => .word 0x50088893#32 (Ins.aluI .ADDI 0x500#12 17#5 17#5)
  | .minimal, .countLower _ => .word 0x98088893#32 (Ins.aluI .ADDI 0x980#12 17#5 17#5)
  | _, .countAddr _ => .half 0x98aa#16 (Ins.cadd 17#5 10#5)
  | _, .countLoad _ => .word 0x0008b303#32 (Ins.load 0#12 17#5 6#5)
  | .mainnet, .partUpper _ => .word 0x0029c8b7#32 (Ins.lui 0x29c#20 17#5)
  | .minimal, .partUpper _ => .half 0x688d#16 (Ins.clui)
  | .mainnet, .partLower _ => .word 0x4f888893#32 (Ins.aluI .ADDI 0x4f8#12 17#5 17#5)
  | .minimal, .partLower _ => .word 0x97888893#32 (Ins.aluI .ADDI 0x978#12 17#5 17#5)
  | _, .partAddr _ => .half 0x98aa#16 (Ins.cadd 17#5 10#5)
  | _, .partLoad _ => .word 0x0008b283#32 (Ins.load 0#12 17#5 5#5)
  | _, .tableAddr _ => .half 0x92aa#16 (Ins.cadd 5#5 10#5)
  | _, .stride _ => .word 0x06000313#32 (Ins.aluI .ADDI 96#12 0#5 6#5)
  | _, .indexOffset _ => .word 0x02658333#32 (Ins.mul 11#5 6#5 6#5)
  | _, .builderAddr _ => .half 0x929a#16 (Ins.cadd 5#5 6#5)
  | .mainnet, .callStatus => .half 0xe12d#16 (Ins.cbnez 0x31#8)
  | .minimal, .callStatus => .half 0xed39#16 (Ins.cbnez 0x2f#8)
  | _, .builderBalance => .word 0x0482b303#32 (Ins.load 0x48#12 5#5 6#5)
  | _, .pendingBalance => .half 0x6382#16 (loadSlot 0#6 7#5)
  | _, .minimumUpper => .word 0x3b9ade37#32 (Ins.lui 0x3b9ad#20 28#5)
  | _, .minimumLower => .word 0xa00e0e13#32 (Ins.aluI .ADDI 0xa00#12 28#5 28#5)
  | _, .addPending => .half 0x9e1e#16 (Ins.cadd 28#5 7#5)
  | _, .sumOverflow => .word 0x027e6c63#32 (Ins.branch .BLTU 0x38#13 28#5 7#5)
  | _, .tooLow => .word 0x01c36c63#32 (Ins.branch .BLTU 0x18#13 6#5 28#5)
  | _, .remaining => .word 0x41c30333#32 (Ins.aluR .SUB 6#5 28#5 6#5)
  | _, .bidLoad => .word 0x0009be83#32 (Ins.load 0#12 19#5 29#5)
  | _, .compareBid => .word 0x01d33333#32 (Ins.aluR .SLTU 6#5 29#5 6#5)
  | _, .coverBool => .word 0x00134313#32 (Ins.aluI .XORI 1#12 6#5 6#5)
  | _, .writeOut => .word 0x006a3023#32 (Ins.store 0#12 20#5 6#5)
  | _, .statusOk => .half 0x4501#16 (Ins.li 0#6 10#5)
  | _, .statusOverflow => .half 0x4511#16 (Ins.li 4#6 10#5)
  | _, .statusInvalidIndex => .half 0x457d#16 (Ins.li 31#6 10#5)

  | .mainnet, .indexRange false => .word 0x0a65fa63#32 (Ins.branch .BGEU 0xb4#13 11#5 6#5)
  | .minimal, .indexRange false => .word 0x0a65f863#32 (Ins.branch .BGEU 0xb0#13 11#5 6#5)
  | _, .indexRange true => .word 0x0665f963#32 (Ins.branch .BGEU 0x72#13 11#5 6#5)

private theorem runM (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  rw [currentlyEnabled.eq_def]
  simp [hartSupports, run_andM, run_map, run_readRegister m b.misa]
  rfl

private theorem registerNotZero (n : Reg) : ((.Regidx n : regidx) != zreg) = (n != 0#5) := rfl
private theorem registerNotSp (n : Reg) : ((.Regidx n : regidx) != sp) = (n != 2#5) := rfl

private theorem decodeMul (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02658333#32).run m = .ok (Ins.mul 11#5 6#5 6#5) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rw [show BitVec.extractLsb' 12 (14 - 12 + 1) (0x02658333#32 : BitVec 32) = 0#3 from by decide]
  rw [show encdec_mul_op_backwards (0#3 : BitVec 3) = pure Ins.mulOp from rfl]
  simp only [run_pure, run_orM, runM m b, ite_true]
  rfl

private theorem encodeFits (p : Preset) (site : Site) :
    site.offset p % 2 = 0 ∧ site.offset p + (site.encoding p).width ≤ (objectBytes p).size ∧
    (site.encoding p).hasWidth := by
  cases p <;> cases site <;> try (cases ‹Bool›)
  all_goals
    simp only [Site.encoding, Site.offset, lookupStart, Encoding.width, Encoding.hasWidth]
    decide +kernel

set_option linter.unusedSimpArgs false in
private theorem encodeBytes (p : Preset) (site : Site) (l : Placement) :
    (site.encoding p).bytes l p (site.offset p) := by
  cases p <;> cases site <;> try (cases ‹Bool›)
  all_goals
    simp (disch := decide) only [Site.encoding, Site.offset, lookupStart, Encoding.bytes, linkedHalf,
      linkedWord, linkedByte, callOffset, ite_eq_right, ite_eq_left]
    decide +kernel



set_option linter.unusedSimpArgs false in
private theorem decode_84aa (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.half 0x84aa#16 (Ins.mv 9#5 10#5)).Decodes m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

set_option linter.unusedSimpArgs false in
private theorem decode_892e (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.half 0x892e#16 (Ins.mv 18#5 11#5)).Decodes m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

set_option linter.unusedSimpArgs false in
private theorem decode_89b2 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.half 0x89b2#16 (Ins.mv 19#5 12#5)).Decodes m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

set_option linter.unusedSimpArgs false in
private theorem decode_8a36 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.half 0x8a36#16 (Ins.mv 20#5 13#5)).Decodes m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

private theorem decode_000a3023 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.word 0x000a3023#32 (Ins.store 0#12 20#5 0#5)).Decodes m := by
  change (ext_decode _).run m = _
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option linter.unusedSimpArgs false in
private theorem decode_8526 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.half 0x8526#16 (Ins.mv 10#5 9#5)).Decodes m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

set_option linter.unusedSimpArgs false in
private theorem decode_85ca (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.half 0x85ca#16 (Ins.mv 11#5 18#5)).Decodes m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

set_option linter.unusedSimpArgs false in
private theorem decode_860a (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.half 0x860a#16 (Ins.mv 12#5 2#5)).Decodes m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

private theorem decode_00093583 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.word 0x00093583#32 (Ins.load 0#12 18#5 11#5)).Decodes m := by
  change (ext_decode _).run m = _
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem decode_0029c8b7 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.word 0x0029c8b7#32 (Ins.lui 0x29c#20 17#5)).Decodes m := by
  change (ext_decode _).run m = _
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option linter.unusedSimpArgs false in
private theorem decode_688d (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.half 0x688d#16 (Ins.clui)).Decodes m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

private theorem decode_50088893 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.word 0x50088893#32 (Ins.aluI .ADDI 0x500#12 17#5 17#5)).Decodes m := by
  change (ext_decode _).run m = _
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem decode_98088893 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.word 0x98088893#32 (Ins.aluI .ADDI 0x980#12 17#5 17#5)).Decodes m := by
  change (ext_decode _).run m = _
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option linter.unusedSimpArgs false in
private theorem decode_98aa (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.half 0x98aa#16 (Ins.cadd 17#5 10#5)).Decodes m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

private theorem decode_0008b303 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.word 0x0008b303#32 (Ins.load 0#12 17#5 6#5)).Decodes m := by
  change (ext_decode _).run m = _
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem decode_4f888893 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.word 0x4f888893#32 (Ins.aluI .ADDI 0x4f8#12 17#5 17#5)).Decodes m := by
  change (ext_decode _).run m = _
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem decode_97888893 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.word 0x97888893#32 (Ins.aluI .ADDI 0x978#12 17#5 17#5)).Decodes m := by
  change (ext_decode _).run m = _
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem decode_0008b283 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.word 0x0008b283#32 (Ins.load 0#12 17#5 5#5)).Decodes m := by
  change (ext_decode _).run m = _
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option linter.unusedSimpArgs false in
private theorem decode_92aa (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.half 0x92aa#16 (Ins.cadd 5#5 10#5)).Decodes m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

private theorem decode_06000313 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.word 0x06000313#32 (Ins.aluI .ADDI 96#12 0#5 6#5)).Decodes m := by
  change (ext_decode _).run m = _
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem decode_02658333 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.word 0x02658333#32 (Ins.mul 11#5 6#5 6#5)).Decodes m := by
  exact decodeMul m b

set_option linter.unusedSimpArgs false in
private theorem decode_929a (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.half 0x929a#16 (Ins.cadd 5#5 6#5)).Decodes m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

set_option linter.unusedSimpArgs false in
private theorem decode_e12d (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.half 0xe12d#16 (Ins.cbnez 0x31#8)).Decodes m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

set_option linter.unusedSimpArgs false in
private theorem decode_ed39 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.half 0xed39#16 (Ins.cbnez 0x2f#8)).Decodes m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

private theorem decode_0482b303 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.word 0x0482b303#32 (Ins.load 0x48#12 5#5 6#5)).Decodes m := by
  change (ext_decode _).run m = _
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option linter.unusedSimpArgs false in
private theorem decode_6382 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.half 0x6382#16 (loadSlot 0#6 7#5)).Decodes m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

private theorem decode_3b9ade37 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.word 0x3b9ade37#32 (Ins.lui 0x3b9ad#20 28#5)).Decodes m := by
  change (ext_decode _).run m = _
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem decode_a00e0e13 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.word 0xa00e0e13#32 (Ins.aluI .ADDI 0xa00#12 28#5 28#5)).Decodes m := by
  change (ext_decode _).run m = _
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option linter.unusedSimpArgs false in
private theorem decode_9e1e (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.half 0x9e1e#16 (Ins.cadd 28#5 7#5)).Decodes m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

private theorem decode_027e6c63 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.word 0x027e6c63#32 (Ins.branch .BLTU 0x38#13 28#5 7#5)).Decodes m := by
  change (ext_decode _).run m = _
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem decode_01c36c63 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.word 0x01c36c63#32 (Ins.branch .BLTU 0x18#13 6#5 28#5)).Decodes m := by
  change (ext_decode _).run m = _
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem decode_41c30333 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.word 0x41c30333#32 (Ins.aluR .SUB 6#5 28#5 6#5)).Decodes m := by
  change (ext_decode _).run m = _
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem decode_0009be83 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.word 0x0009be83#32 (Ins.load 0#12 19#5 29#5)).Decodes m := by
  change (ext_decode _).run m = _
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem decode_01d33333 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.word 0x01d33333#32 (Ins.aluR .SLTU 6#5 29#5 6#5)).Decodes m := by
  change (ext_decode _).run m = _
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem decode_00134313 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.word 0x00134313#32 (Ins.aluI .XORI 1#12 6#5 6#5)).Decodes m := by
  change (ext_decode _).run m = _
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem decode_006a3023 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.word 0x006a3023#32 (Ins.store 0#12 20#5 6#5)).Decodes m := by
  change (ext_decode _).run m = _
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option linter.unusedSimpArgs false in
private theorem decode_4501 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.half 0x4501#16 (Ins.li 0#6 10#5)).Decodes m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

set_option linter.unusedSimpArgs false in
private theorem decode_4511 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.half 0x4511#16 (Ins.li 4#6 10#5)).Decodes m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

set_option linter.unusedSimpArgs false in
private theorem decode_457d (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.half 0x457d#16 (Ins.li 31#6 10#5)).Decodes m := by
  change (encdec_compressed_backwards _).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, registerNotZero, registerNotSp,
    bne_regidx, zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

private theorem decode_0a65fa63 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.word 0x0a65fa63#32 (Ins.branch .BGEU 0xb4#13 11#5 6#5)).Decodes m := by
  change (ext_decode _).run m = _
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem decode_0a65f863 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.word 0x0a65f863#32 (Ins.branch .BGEU 0xb0#13 11#5 6#5)).Decodes m := by
  change (ext_decode _).run m = _
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem decode_0665f963 (m : SailMachine) (b : ScalarBoard m) :
    (Encoding.word 0x0665f963#32 (Ins.branch .BGEU 0x72#13 11#5 6#5)).Decodes m := by
  change (ext_decode _).run m = _
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option linter.unusedSimpArgs false in
private theorem encodeDecode (p : Preset) (site : Site) (m : SailMachine) (b : ScalarBoard m) :
    (site.encoding p).Decodes m := by
  cases p <;> cases site <;> try (cases ‹Bool›)
  all_goals
    simp only [Site.encoding, (decode_84aa m b), (decode_892e m b), (decode_89b2 m b), (decode_8a36 m b), (decode_000a3023 m b), (decode_8526 m b), (decode_85ca m b),
      (decode_860a m b), (decode_00093583 m b), (decode_0029c8b7 m b), (decode_688d m b), (decode_50088893 m b), (decode_98088893 m b), (decode_98aa m b),
      (decode_0008b303 m b), (decode_4f888893 m b), (decode_97888893 m b), (decode_0008b283 m b), (decode_92aa m b), (decode_06000313 m b), (decode_02658333 m b),
      (decode_929a m b), (decode_e12d m b), (decode_ed39 m b), (decode_0482b303 m b), (decode_6382 m b), (decode_3b9ade37 m b), (decode_a00e0e13 m b),
      (decode_9e1e m b), (decode_027e6c63 m b), (decode_01c36c63 m b), (decode_41c30333 m b), (decode_0009be83 m b), (decode_01d33333 m b), (decode_00134313 m b), (decode_006a3023 m b), (decode_4501 m b), (decode_4511 m b), (decode_457d m b), (decode_0a65fa63 m b), (decode_0a65f863 m b), (decode_0665f963 m b)]

theorem siteVerified (p : Preset) (site : Site) : (site.encoding p).At p (site.offset p) :=
  ⟨(encodeFits p site).1, (encodeFits p site).2.1, (encodeFits p site).2.2,
    encodeBytes p site, encodeDecode p site⟩

end Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid
