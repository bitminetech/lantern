import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.SrLayout
import LanternModels.ARM64.lantern_sr_layoutImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.SrLayout

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SrLayout
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

abbrev contract := spec
abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) := budget a
abbrev words := lantern_sr_layout.words0

abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)
abbrev store (src base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 (if src = 31 then .xzr else r src) (.Offset (r base) off)
abbrev copyReg (dst src : Nat) : Instr := .logicalShift .W64 .ORR (r dst) .xzr (r src) .LSL 0
abbrev sumReg (dst x y : Nat) : Instr := regOp .ADD (r dst) (r x) (r y)
abbrev shr (d x : Nat) (k : Nat) : Instr := .bitfield .W64 .UBFM (r d) (r x) k 63
abbrev shl (d x : Nat) (k : Nat) : Instr := .bitfield .W64 .UBFM (r d) (r x) (64-k) (63-k)
abbrev sel1 : Instr := .condSelect .W64 .CSEL (r 7) (r 7) .xzr .CS
abbrev sel2 : Instr := .condSelect .W64 .CSEL (r 7) (r 7) (r 8) .CC

def instrs : Array Instr :=
  #[field 0 0 0,field 4 1 0,sumReg 5 1 4,immOp .ADD 1 1 24,immOp .SUB 6 3 24,
    field 7 1 16,.cbz .W64 true (r 7) 20,field 8 1 0,sumReg 7 0 8,field 8 1 8,
    .dataProc2 .W64 .LSRV (r 7) (r 7) (r 8),field 8 1 32,regOp .SUBS (r 7) (r 7) (r 8),
    sel1,field 8 1 40,regOp .SUBS .xzr (r 7) (r 8),sel2,field 8 1 24,
    copyReg 9 7,movZ 10 0,movZ 11 0,sumReg 10 10 9,immOp .ADD 12 9 63,shr 12 12 6,
    sumReg 11 11 12,.addSubImm .W64 .SUBS .xzr (r 9) 1 false,.bCond .LS 16,
    immOp .ADD 9 9 1,shr 9 9 1,.b (-32),copyReg 9 4,shl 10 10 5,sumReg 10 4 10,
    shl 12 11 3,sumReg 4 10 12,movZ 12 0,.cbz .W64 false (r 8) 16,copyReg 12 4,
    .dataProc3 .W64 .MADD (r 13) (r 7) (r 8) .xzr,sumReg 4 4 13,.cbz .W64 false (r 3) 56,
    store 7 3 0,store 31 3 8,store 9 3 16,store 10 3 24,store 12 3 32,store 8 3 40,
    immOp .ADD 3 3 48,sumReg 12 6 10,.cbz .W64 false (r 11) 20,store 31 12 0,
    immOp .ADD 12 12 8,immOp .SUB 11 11 1,.b (-16),immOp .ADD 1 1 48,
    regOp .SUBS .xzr (r 1) (r 5),.bCond .NE (-204),store 4 2 0,movZ 0 0,retInst]

theorem decoded (i : Fin 60) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 240
  prog : e.prog = program e
  mkEvent : e.mkEvent = event

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image e ∧ Admissible (argsList a) 0 (contract.readable m a) (contract.writable m a) e m

def floatingState (s : State) := (s.vregs, s.fpsr)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := State
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.state
  samePublic := SamePublic

theorem fetchAtWord {e : Env} (h : Image e) {s : State}
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 60} (pc : s.pc = pcAt e i.val) :
    e.prog.fetchMem s.mem s.pc = some (instrs)[i.val]! := by
  rw [h.prog] at placed ⊢
  rw [pc, pcAt, program, fetch_word_at _ _ _ placed ⟨i.val, i.isLt⟩]
  have ix : i.val < (words).size := i.isLt
  simpa only [getElem!_pos (words) i.val ix] using decoded i

end Lantern.ARM64.SrLayout
