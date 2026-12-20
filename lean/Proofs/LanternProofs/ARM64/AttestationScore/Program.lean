import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternReference.AttestationScore
import LanternModels.ARM64.lantern_attestation_scoreImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.AttestationScore

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AttestationScore
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

abbrev contract := spec
abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) := budget a
abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)
abbrev store (src base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 (if src = 31 then .xzr else r src) (.Offset (r base) off)
abbrev copyReg (dst src : Nat) : Instr := .logicalShift .W64 .ORR (r dst) .xzr (r src) .LSL 0
abbrev sumReg (dst x y : Nat) : Instr := regOp .ADD (r dst) (r x) (r y)
abbrev shr (d x : Nat) (k : Nat) : Instr := .bitfield .W64 .UBFM (r d) (r x) k 63
abbrev shl (d x : Nat) (k : Nat) : Instr := .bitfield .W64 .UBFM (r d) (r x) (64-k) (63-k)
def words (pr : Preset) : Array (BitVec 32) :=
  #[0xf9408408,
    0x8b000108,
    0xf9400029,
    0x8b080129,
    0xf9402129,
    0xf9408c03,
    0x8b000063,
    0xf940900a,
    0x8b0a014a,
    0xd280000b,
    (if pr = .mainnet then 0xd280480c else 0xd280290c),
    0x9280000d,
    0xf100095f,
    0x540007c3,
    0xf9400c64,
    0x92400484,
    0xf100049f,
    0x540006e1,
    0xf9400464,
    0xeb0d009f,
    0x54000680,
    0x9b0c7c84,
    0x8b080084,
    0xf9400425,
    0xf1000cbf,
    0x54000200,
    0xf9408485,
    0xeb0d00bf,
    0x540000c0,
    0x9b0c7ca5,
    0x8b0800a5,
    0xf94068a5,
    0xf10004bf,
    0x540004e0,
    0xf9402085,
    0xf9400066,
    0xeb0600bf,
    0x54000162,
    0xf9400c65,
    0x927d00a5,
    0xb40000c5,
    0xf9406885,
    0xf10004bf,
    0x540003a0,
    0xd2800025,
    0x14000004,
    0xd2800005,
    0x14000002,
    0xd2800045,
    0xf9402086,
    0xeb06013f,
    0x54000102,
    0xf9408085,
    0xf9402884,
    0xeb0d009f,
    0x54000340,
    0x9b0c7c84,
    0x8b080084,
    0x17fffff7,
    0xcb080084,
    0xf9400026,
    0xeb06009f,
    0x54000141,
    0xf9400424,
    0xf100089f,
    0x54000062,
    0xeb05009f,
    0x540000a1,
    0xf9400864,
    0xab04016b,
    0x54000043,
    0xb240014a,
    0x91008063,
    0xd100094a,
    0x17ffffc2,
    0xb500008a,
    0xf900004b,
    0xd2800000,
    0xd65f03c0,
    0xd2800080,
    0xd65f03c0,
    0xd2800420,
    0xd65f03c0]

theorem template (pr : Preset) : words pr =
    (if pr = .mainnet then lantern_attestation_score.words0 else lantern_attestation_score.words1) := by
  cases pr <;> rfl

def instructions (pr : Preset) : Array Instr :=
  #[field 8 0 264,
    .addSubShift .W64 .ADD (r 8) (r 8) (r 0) .LSL 0,
    field 9 1 0,
    .addSubShift .W64 .ADD (r 9) (r 9) (r 8) .LSL 0,
    field 9 9 64,
    field 3 0 280,
    .addSubShift .W64 .ADD (r 3) (r 3) (r 0) .LSL 0,
    field 10 0 288,
    .addSubShift .W64 .ADD (r 10) (r 10) (r 10) .LSL 0,
    movZ 11 0x0,
    movZ 12 (if pr = .mainnet then 576 else 328),
    .moveWide .W64 .MOVN (r 13) 0 0,
    .addSubImm .W64 .SUBS .xzr (r 10) 0x2 false,
    .bCond .CC (248),
    field 4 3 24,
    .logicalImm .W64 .AND (r 4) (r 4) 0x3,
    .addSubImm .W64 .SUBS .xzr (r 4) 0x1 false,
    .bCond .NE (220),
    field 4 3 8,
    .addSubShift .W64 .SUBS .xzr (r 4) (r 13) .LSL 0,
    .bCond .EQ (208),
    .dataProc3 .W64 .MADD (r 4) (r 4) (r 12) .xzr,
    .addSubShift .W64 .ADD (r 4) (r 4) (r 8) .LSL 0,
    field 5 1 8,
    .addSubImm .W64 .SUBS .xzr (r 5) 0x3 false,
    .bCond .EQ (64),
    field 5 4 264,
    .addSubShift .W64 .SUBS .xzr (r 5) (r 13) .LSL 0,
    .bCond .EQ (24),
    .dataProc3 .W64 .MADD (r 5) (r 5) (r 12) .xzr,
    .addSubShift .W64 .ADD (r 5) (r 5) (r 8) .LSL 0,
    field 5 5 208,
    .addSubImm .W64 .SUBS .xzr (r 5) 0x1 false,
    .bCond .EQ (156),
    field 5 4 64,
    field 6 3 0,
    .addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0,
    .bCond .CS (44),
    field 5 3 24,
    .logicalImm .W64 .AND (r 5) (r 5) 0x8,
    .cbz .W64 false (r 5) (24),
    field 5 4 208,
    .addSubImm .W64 .SUBS .xzr (r 5) 0x1 false,
    .bCond .EQ (116),
    movZ 5 0x1,
    .b (16),
    movZ 5 0x0,
    .b (8),
    movZ 5 0x2,
    field 6 4 64,
    .addSubShift .W64 .SUBS .xzr (r 9) (r 6) .LSL 0,
    .bCond .CS (32),
    field 5 4 256,
    field 4 4 80,
    .addSubShift .W64 .SUBS .xzr (r 4) (r 13) .LSL 0,
    .bCond .EQ (104),
    .dataProc3 .W64 .MADD (r 4) (r 4) (r 12) .xzr,
    .addSubShift .W64 .ADD (r 4) (r 4) (r 8) .LSL 0,
    .b (-36),
    .addSubShift .W64 .SUB (r 4) (r 4) (r 8) .LSL 0,
    field 6 1 0,
    .addSubShift .W64 .SUBS .xzr (r 4) (r 6) .LSL 0,
    .bCond .NE (40),
    field 4 1 8,
    .addSubImm .W64 .SUBS .xzr (r 4) 0x2 false,
    .bCond .CS (12),
    .addSubShift .W64 .SUBS .xzr (r 4) (r 5) .LSL 0,
    .bCond .NE (20),
    field 4 3 16,
    .addSubShift .W64 .ADDS (r 11) (r 11) (r 4) .LSL 0,
    .bCond .CC (8),
    .logicalImm .W64 .ORR (r 10) (r 10) 0x1,
    immOp .ADD 3 3 0x20,
    immOp .SUB 10 10 0x2,
    .b (-248),
    .cbz .W64 true (r 10) (16),
    store 11 2 0,
    movZ 0 0x0,
    retInst,
    movZ 0 0x4,
    retInst,
    movZ 0 0x21,
    retInst]

theorem decodeWords (pr : Preset) (i : Fin 83) :
    decode (words pr)[i.val]! = some (instructions pr)[i.val]! := by
  obtain ⟨i,h⟩ := i
  match i with
  | 0 => change decode (words pr)[0]! = some (instructions pr)[0]!; cases pr <;> decide
  | 1 => change decode (words pr)[1]! = some (instructions pr)[1]!; cases pr <;> decide
  | 2 => change decode (words pr)[2]! = some (instructions pr)[2]!; cases pr <;> decide
  | 3 => change decode (words pr)[3]! = some (instructions pr)[3]!; cases pr <;> decide
  | 4 => change decode (words pr)[4]! = some (instructions pr)[4]!; cases pr <;> decide
  | 5 => change decode (words pr)[5]! = some (instructions pr)[5]!; cases pr <;> decide
  | 6 => change decode (words pr)[6]! = some (instructions pr)[6]!; cases pr <;> decide
  | 7 => change decode (words pr)[7]! = some (instructions pr)[7]!; cases pr <;> decide
  | 8 => change decode (words pr)[8]! = some (instructions pr)[8]!; cases pr <;> decide
  | 9 => change decode (words pr)[9]! = some (instructions pr)[9]!; cases pr <;> decide
  | 10 => change decode (words pr)[10]! = some (instructions pr)[10]!; cases pr <;> decide
  | 11 => change decode (words pr)[11]! = some (instructions pr)[11]!; cases pr <;> decide
  | 12 => change decode (words pr)[12]! = some (instructions pr)[12]!; cases pr <;> decide
  | 13 => change decode (words pr)[13]! = some (instructions pr)[13]!; cases pr <;> decide
  | 14 => change decode (words pr)[14]! = some (instructions pr)[14]!; cases pr <;> decide
  | 15 => change decode (words pr)[15]! = some (instructions pr)[15]!; cases pr <;> decide
  | 16 => change decode (words pr)[16]! = some (instructions pr)[16]!; cases pr <;> decide
  | 17 => change decode (words pr)[17]! = some (instructions pr)[17]!; cases pr <;> decide
  | 18 => change decode (words pr)[18]! = some (instructions pr)[18]!; cases pr <;> decide
  | 19 => change decode (words pr)[19]! = some (instructions pr)[19]!; cases pr <;> decide
  | 20 => change decode (words pr)[20]! = some (instructions pr)[20]!; cases pr <;> decide
  | 21 => change decode (words pr)[21]! = some (instructions pr)[21]!; cases pr <;> decide
  | 22 => change decode (words pr)[22]! = some (instructions pr)[22]!; cases pr <;> decide
  | 23 => change decode (words pr)[23]! = some (instructions pr)[23]!; cases pr <;> decide
  | 24 => change decode (words pr)[24]! = some (instructions pr)[24]!; cases pr <;> decide
  | 25 => change decode (words pr)[25]! = some (instructions pr)[25]!; cases pr <;> decide
  | 26 => change decode (words pr)[26]! = some (instructions pr)[26]!; cases pr <;> decide
  | 27 => change decode (words pr)[27]! = some (instructions pr)[27]!; cases pr <;> decide
  | 28 => change decode (words pr)[28]! = some (instructions pr)[28]!; cases pr <;> decide
  | 29 => change decode (words pr)[29]! = some (instructions pr)[29]!; cases pr <;> decide
  | 30 => change decode (words pr)[30]! = some (instructions pr)[30]!; cases pr <;> decide
  | 31 => change decode (words pr)[31]! = some (instructions pr)[31]!; cases pr <;> decide
  | 32 => change decode (words pr)[32]! = some (instructions pr)[32]!; cases pr <;> decide
  | 33 => change decode (words pr)[33]! = some (instructions pr)[33]!; cases pr <;> decide
  | 34 => change decode (words pr)[34]! = some (instructions pr)[34]!; cases pr <;> decide
  | 35 => change decode (words pr)[35]! = some (instructions pr)[35]!; cases pr <;> decide
  | 36 => change decode (words pr)[36]! = some (instructions pr)[36]!; cases pr <;> decide
  | 37 => change decode (words pr)[37]! = some (instructions pr)[37]!; cases pr <;> decide
  | 38 => change decode (words pr)[38]! = some (instructions pr)[38]!; cases pr <;> decide
  | 39 => change decode (words pr)[39]! = some (instructions pr)[39]!; cases pr <;> decide
  | 40 => change decode (words pr)[40]! = some (instructions pr)[40]!; cases pr <;> decide
  | 41 => change decode (words pr)[41]! = some (instructions pr)[41]!; cases pr <;> decide
  | 42 => change decode (words pr)[42]! = some (instructions pr)[42]!; cases pr <;> decide
  | 43 => change decode (words pr)[43]! = some (instructions pr)[43]!; cases pr <;> decide
  | 44 => change decode (words pr)[44]! = some (instructions pr)[44]!; cases pr <;> decide
  | 45 => change decode (words pr)[45]! = some (instructions pr)[45]!; cases pr <;> decide
  | 46 => change decode (words pr)[46]! = some (instructions pr)[46]!; cases pr <;> decide
  | 47 => change decode (words pr)[47]! = some (instructions pr)[47]!; cases pr <;> decide
  | 48 => change decode (words pr)[48]! = some (instructions pr)[48]!; cases pr <;> decide
  | 49 => change decode (words pr)[49]! = some (instructions pr)[49]!; cases pr <;> decide
  | 50 => change decode (words pr)[50]! = some (instructions pr)[50]!; cases pr <;> decide
  | 51 => change decode (words pr)[51]! = some (instructions pr)[51]!; cases pr <;> decide
  | 52 => change decode (words pr)[52]! = some (instructions pr)[52]!; cases pr <;> decide
  | 53 => change decode (words pr)[53]! = some (instructions pr)[53]!; cases pr <;> decide
  | 54 => change decode (words pr)[54]! = some (instructions pr)[54]!; cases pr <;> decide
  | 55 => change decode (words pr)[55]! = some (instructions pr)[55]!; cases pr <;> decide
  | 56 => change decode (words pr)[56]! = some (instructions pr)[56]!; cases pr <;> decide
  | 57 => change decode (words pr)[57]! = some (instructions pr)[57]!; cases pr <;> decide
  | 58 => change decode (words pr)[58]! = some (instructions pr)[58]!; cases pr <;> decide
  | 59 => change decode (words pr)[59]! = some (instructions pr)[59]!; cases pr <;> decide
  | 60 => change decode (words pr)[60]! = some (instructions pr)[60]!; cases pr <;> decide
  | 61 => change decode (words pr)[61]! = some (instructions pr)[61]!; cases pr <;> decide
  | 62 => change decode (words pr)[62]! = some (instructions pr)[62]!; cases pr <;> decide
  | 63 => change decode (words pr)[63]! = some (instructions pr)[63]!; cases pr <;> decide
  | 64 => change decode (words pr)[64]! = some (instructions pr)[64]!; cases pr <;> decide
  | 65 => change decode (words pr)[65]! = some (instructions pr)[65]!; cases pr <;> decide
  | 66 => change decode (words pr)[66]! = some (instructions pr)[66]!; cases pr <;> decide
  | 67 => change decode (words pr)[67]! = some (instructions pr)[67]!; cases pr <;> decide
  | 68 => change decode (words pr)[68]! = some (instructions pr)[68]!; cases pr <;> decide
  | 69 => change decode (words pr)[69]! = some (instructions pr)[69]!; cases pr <;> decide
  | 70 => change decode (words pr)[70]! = some (instructions pr)[70]!; cases pr <;> decide
  | 71 => change decode (words pr)[71]! = some (instructions pr)[71]!; cases pr <;> decide
  | 72 => change decode (words pr)[72]! = some (instructions pr)[72]!; cases pr <;> decide
  | 73 => change decode (words pr)[73]! = some (instructions pr)[73]!; cases pr <;> decide
  | 74 => change decode (words pr)[74]! = some (instructions pr)[74]!; cases pr <;> decide
  | 75 => change decode (words pr)[75]! = some (instructions pr)[75]!; cases pr <;> decide
  | 76 => change decode (words pr)[76]! = some (instructions pr)[76]!; cases pr <;> decide
  | 77 => change decode (words pr)[77]! = some (instructions pr)[77]!; cases pr <;> decide
  | 78 => change decode (words pr)[78]! = some (instructions pr)[78]!; cases pr <;> decide
  | 79 => change decode (words pr)[79]! = some (instructions pr)[79]!; cases pr <;> decide
  | 80 => change decode (words pr)[80]! = some (instructions pr)[80]!; cases pr <;> decide
  | 81 => change decode (words pr)[81]! = some (instructions pr)[81]!; cases pr <;> decide
  | 82 => change decode (words pr)[82]! = some (instructions pr)[82]!; cases pr <;> decide
  | _ + 83 => omega

abbrev ops (_ : Env) (a : Args) := instructions a.preset

def program (e : Env) (a : Args) : Program := .ofWords e.base (words a.preset).toList

structure Image (e : Env) (a : Args) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 332
  prog : e.prog = program e a
  mkEvent : e.mkEvent = event

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image e a ∧ Admissible (argsList a) 0 (contract.readable m a) (contract.writable m a) e m

def floatingState (s : State) := (s.vregs, s.fpsr)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := State
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.state
  samePublic := SamePublic

theorem fetch {e : Env} {a : Args} (hm : Image e a) {s : State}
    (hload : e.prog.CodeLoaded s.mem) (i : Fin 83)
    (hpc : s.pc = e.base + addr (4 * i.val)) :
    e.prog.fetchMem s.mem s.pc = some (ops e a)[i.val]! := by
  rw [hm.prog] at hload ⊢
  rw [hpc, program, fetch_word_at _ _ _ hload ⟨i.val,i.isLt⟩]
  have h := decodeWords a.preset i
  rw [getElem!_pos _ i.val i.isLt] at h
  exact h

end Lantern.ARM64.AttestationScore
