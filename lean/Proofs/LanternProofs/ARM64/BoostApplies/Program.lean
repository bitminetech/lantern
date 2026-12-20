import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternReference.BoostApplies
import LanternModels.ARM64.lantern_boost_appliesImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.BoostApplies

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BoostApplies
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
  #[0xf9400448,
    0xf9408c09,
    0x8b000129,
    0xf940900a,
    0xd28002cc,
    0xb40001aa,
    0xf9400d2b,
    0x8a0c016b,
    0xf100497f,
    0x54000520,
    0xf100597f,
    0x54000081,
    0xf940092b,
    0xab0b0108,
    0x54000442,
    0x91008129,
    0xd100054a,
    0x17fffff4,
    0xf940004b,
    0xeb0b011f,
    0x540002a2,
    0xf9402022,
    0xf9402428,
    0xf9408409,
    0x8b000129,
    0xf940880a,
    0xb40001ea,
    0xeb01013f,
    0x54000140,
    0xf940552b,
    0x927f016b,
    0xb40000eb,
    0xf940252b,
    0xeb08017f,
    0x54000081,
    0xf940212b,
    0xeb02017f,
    0x54000100,
    (if pr = .mainnet then 0x91090129 else 0x91052129),
    0xd100054a,
    0x17fffff2,
    0xd280002b,
    0xf900006b,
    0xd2800000,
    0xd65f03c0,
    0xd2800000,
    0xf9000060,
    0xd65f03c0,
    0xd2800080,
    0xd65f03c0,
    0xd28003e0,
    0xd65f03c0]

theorem template (pr : Preset) : words pr =
    (if pr = .mainnet then lantern_boost_applies.words0 else lantern_boost_applies.words1) := by
  cases pr <;> rfl

def instructions (pr : Preset) : Array Instr :=
  #[field 8 2 8,
    field 9 0 280,
    .addSubShift .W64 .ADD (r 9) (r 9) (r 0) .LSL 0,
    field 10 0 288,
    movZ 12 0x16,
    .cbz .W64 false (r 10) (52),
    field 11 9 24,
    .logicalShift .W64 .AND (r 11) (r 11) (r 12) .LSL 0,
    .addSubImm .W64 .SUBS .xzr (r 11) 0x12 false,
    .bCond .EQ (164),
    .addSubImm .W64 .SUBS .xzr (r 11) 0x16 false,
    .bCond .NE (16),
    field 11 9 16,
    .addSubShift .W64 .ADDS (r 8) (r 8) (r 11) .LSL 0,
    .bCond .CS (136),
    immOp .ADD 9 9 0x20,
    immOp .SUB 10 10 0x1,
    .b (-48),
    field 11 2 0,
    .addSubShift .W64 .SUBS .xzr (r 8) (r 11) .LSL 0,
    .bCond .CS (84),
    field 2 1 64,
    field 8 1 72,
    field 9 0 264,
    .addSubShift .W64 .ADD (r 9) (r 9) (r 0) .LSL 0,
    field 10 0 272,
    .cbz .W64 false (r 10) (60),
    .addSubShift .W64 .SUBS .xzr (r 9) (r 1) .LSL 0,
    .bCond .EQ (40),
    field 11 9 168,
    .logicalImm .W64 .AND (r 11) (r 11) 2,
    .cbz .W64 false (r 11) (28),
    field 11 9 72,
    .addSubShift .W64 .SUBS .xzr (r 11) (r 8) .LSL 0,
    .bCond .NE (16),
    field 11 9 64,
    .addSubShift .W64 .SUBS .xzr (r 11) (r 2) .LSL 0,
    .bCond .EQ (32),
    immOp .ADD 9 9 (if pr = .mainnet then 576 else 328),
    immOp .SUB 10 10 0x1,
    .b (-56),
    movZ 11 0x1,
    store 11 3 0,
    movZ 0 0x0,
    retInst,
    movZ 0 0x0,
    store 0 3 0,
    retInst,
    movZ 0 0x4,
    retInst,
    movZ 0 0x1f,
    retInst]

theorem decodeWords (pr : Preset) (i : Fin 52) :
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
  | _ + 52 => omega

abbrev ops (_ : Env) (a : Args) := instructions a.preset

def program (e : Env) (a : Args) : Program := .ofWords e.base (words a.preset).toList

structure Image (e : Env) (a : Args) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 208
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
    (hload : e.prog.CodeLoaded s.mem) (i : Fin 52)
    (hpc : s.pc = e.base + addr (4 * i.val)) :
    e.prog.fetchMem s.mem s.pc = some (ops e a)[i.val]! := by
  rw [hm.prog] at hload ⊢
  rw [hpc, program, fetch_word_at _ _ _ hload ⟨i.val,i.isLt⟩]
  have h := decodeWords a.preset i
  rw [getElem!_pos _ i.val i.isLt] at h
  exact h

end Lantern.ARM64.BoostApplies
