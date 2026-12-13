import LanternProofs.SeenSize.Arithmetic
import LanternModels.ARM64.lantern_seen_sizeImage
import LanternProofs.ARM64.Helpers

namespace Lantern.Proofs.ARM64.lantern_seen_size

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_seen_size
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open Lantern.Reference Lantern.Reference.SeenSize Lantern.Proofs.SeenSize

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

abbrev r := argReg
abbrev ldp (x y : Nat) (off : BitVec 64) : Instr :=
  .ldp .W64 false (r x) (r y) (.Offset (r 0) off)
abbrev loadRoots : Instr := .ldr .W64 .X64 false (r 4) (.Offset (r 0) 32)
abbrev movZ (x : Nat) (v : BitVec 16) : Instr := .moveWide .W64 .MOVZ (r x) v 0
abbrev lsr (x y n : Nat) : Instr := .bitfield .W64 .UBFM (r x) (r y) n 63
abbrev lsl (x y n : Nat) : Instr := .bitfield .W64 .UBFM (r x) (r y) (64 - n) (63 - n)
abbrev add (x y z n : Nat) : Instr := .addSubShift .W64 .ADD (r x) (r y) (r z) .LSL n
abbrev adds (x y z n : Nat) : Instr := .addSubShift .W64 .ADDS (r x) (r y) (r z) .LSL n
abbrev cmpSlots : Instr := .addSubShift .W64 .SUBS .xzr (r 7) (r 8) .LSL 0
abbrev storeSize : Instr := .str .X64 (r 6) (.Offset (r 1) 0)
abbrev retInst : Instr := .ret (r 30)
abbrev cbnz (x : Nat) (disp : BitVec 64) : Instr := .cbz .W64 true (r x) disp
abbrev umulh (x y : Nat) : Instr := .dataProc3 .W64 .UMULH (r 8) (r x) (r y) .xzr
abbrev mul (x y : Nat) : Instr := .dataProc3 .W64 .MADD (r 8) (r x) (r y) .xzr
abbrev plus7 : Instr := .addSubImm .W64 .ADD (r 7) (r 7) 7 false
abbrev mask : Instr := .logicalImm .W64 .AND (r 7) (r 7) (-8)

def instrs : Array Instr := #[
  ldp 2 3 0, ldp 4 5 16, movZ 6 112, lsr 7 2 31, cbnz 7 136,
  lsl 8 2 1, movZ 7 1, cmpSlots, .bCond .CS 12, lsl 7 7 1, .b (-12),
  lsl 7 7 2, plus7, mask, add 6 6 7 0, add 6 6 2 5,
  movZ 7 320, umulh 3 7, cbnz 8 80, mul 3 7, adds 6 6 8 0, .bCond .CS 68,
  movZ 7 48, umulh 4 7, cbnz 8 56, mul 4 7, adds 6 6 8 0, .bCond .CS 44,
  adds 6 6 5 0, .bCond .CS 36, loadRoots, lsr 8 4 57, cbnz 8 24,
  adds 6 6 4 7, .bCond .CS 16, storeSize, movZ 0 0, retInst, movZ 0 4, retInst
]

theorem wordsSize : words0.size = 40 := by decide
theorem wordEncoding :
    words0.toList.flatMap Program.wordToBytesLE = bytes0.data.toList.map UInt8.toBitVec := by decide

theorem decodeWords (i : Fin 40) :
    decode words0[i.val]! = some instrs[i.val]! := by decide +revert

def event (i : Instr) (s : State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, match i with
    | .bl d => some (s.pc + d)
    | .blr r => some (s.readReg64 r)
    | _ => none⟩

def program (e : Env) : Program := .ofWords e.base words0.toList

structure Match (e : Env) (p : Preset) : Prop where
  variant : ∃ v ∈ variants, v.preset = p ∧ v.fork = none ∧ v.imageIdx = 0
  offset : e.entryOffset = 0
  size : e.textBytes = 160
  program : e.prog = program e
  event : e.mkEvent = event

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Match e a.preset ∧ Admissible (argsList a) 0 (readable m a) (writable m a) e m

def floatingState (s : State) := (s.vregs, s.fpsr)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := State
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.state
  samePublic := SamePublic

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 166

theorem fetch {e : Env} {p : Preset} (hm : Match e p) {s : State}
    (hload : e.prog.CodeLoaded s.mem) {i : Fin 40}
    (hpc : s.pc = e.base + addr (4 * i.val)) :
    e.prog.fetchMem s.mem s.pc = some instrs[i.val]! := by
  rw [hm.program] at hload ⊢
  rw [hpc, program, fetch_word_at _ _ _ hload ⟨i.val, by rw [wordsSize]; exact i.isLt⟩]
  rw [← getElem!_pos words0 i.val (by rw [wordsSize]; exact i.isLt)]
  exact decodeWords i

abbrev put (s : State) (x : Nat) (v : BitVec 64) : State := s.writeReg64 (r x) v
abbrev value (s : State) (x : Nat) : BitVec 64 := s.readReg64 (r x)

theorem pairStep (p : Program) (s : State) (x y : Nat) (off : BitVec 64)
    (ha : s.mem.canRead (value s 0 + off) 8 = true)
    (hb : s.mem.canRead (value s 0 + off + 8) 8 = true) :
    p.evalInst (ldp x y off) s =
      (put (put s x (s.mem.read64 (value s 0 + off)))
        y (s.mem.read64 (value s 0 + off + 8))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr 0#5) + off) 8 = true at ha
  change s.mem.canRead (s.readReg64 (.gpr 0#5) + off + 8#64) 8 = true at hb
  simp [Program.evalInst, execInstWithSvc, execLdp, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, State.writeReg, argReg, put, value, ha, hb]

theorem loadStep (p : Program) (s : State)
    (hc : s.mem.canRead (value s 0 + 32) 8 = true) :
    p.evalInst loadRoots s = (put s 4 (s.mem.read64 (value s 0 + 32))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr 0#5) + 32#64) 8 = true at hc
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, State.writeReg, argReg, put, value, hc]

theorem zeroBranch (p : Program) (s : State) (x : Nat) (disp : BitVec 64)
    (take : Bool) (hc : (value s x != 0) = take) :
    p.evalInst (cbnz x disp) s = s.setPC (if take then s.pc + disp else s.pc + 4) := by
  cases take <;> simp_all [Program.evalInst, execInstWithSvc,
    State.readReg, State.advancePC, State.setPC, beq_iff_eq, bne_iff_ne]

theorem condBranch (p : Program) (s : State) (disp : BitVec 64)
    (take : Bool) (hc : s.pstate.c = take) :
    p.evalInst (.bCond .CS disp) s = s.setPC (if take then s.pc + disp else s.pc + 4) := by
  cases take <;> simp [Program.evalInst, execInstWithSvc, State.advancePC, State.setPC,
    ConditionHolds, hc]

theorem jumpStep (p : Program) (s : State) :
    p.evalInst (.b (-12)) s = s.setPC (s.pc + (-12#64)) := by
  simp only [Program.evalInst, execInstWithSvc]
  congr 2

theorem cmpStep (p : Program) (s : State) :
    p.evalInst cmpSlots s =
      (s.setPState (AddWithCarry64 (value s 7) (~~~(value s 8)) true).2).advancePC := by
  simp [Program.evalInst, execInstWithSvc, shiftVal, shift64, State.readReg, evalAddSub,
    State.writeReg, State.writeReg64]

theorem cmpCarry (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  simp only [AddWithCarry64, ite_true]
  have hNot : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := by simp [BitVec.toNat_not]
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have hy : y.toNat < 2 ^ 64 := y.isLt
  have hSum : (1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).toNat = 2 ^ 64 - y.toNat + x.toNat := by
    simp only [BitVec.zeroExtend, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
    rw [hNot, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [BitVec.msb_eq_decide, hSum]
  by_cases hle : y.toNat ≤ x.toNat <;> simp [hle] <;> omega

theorem moveStep (p : Program) (s : State) (x : Nat) (v : BitVec 16) :
    p.evalInst (movZ x v) s = (put s x (v.zeroExtend 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.writeReg]

theorem lsrStep (p : Program) (s : State) (x y : Nat) (n : Nat) (hn : n < 64) :
    p.evalInst (lsr x y n) s = (put s x (value s y >>> n)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.readReg, State.writeReg, evalBitfield,
    Nat.mod_eq_of_lt hn, show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl]

theorem lslStep (p : Program) (s : State) (x y n : Nat) (hn : 0 < n) (hm : n < 64) :
    p.evalInst (lsl x y n) s = (put s x (value s y <<< n)).advancePC := by
  have ha : 64 - n < 64 := by omega
  have hb : 63 - n < 64 := by omega
  have hc : 63 - n + 1 = 64 - n := by omega
  have hd : ¬64 - n = 64 := by omega
  have he : 63 - n < 64 - n := by omega
  have hf : 64 - (64 - n) = n := by omega
  simp [Program.evalInst, execInstWithSvc, State.readReg, State.writeReg, evalBitfield,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, hc, hd, he, hf,
    show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl]

theorem plus7Step (p : Program) (s : State) :
    p.evalInst plus7 s = (put s 7 (value s 7 + 7)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.readReg, State.writeReg,
    addWithCarry64_false_res]

theorem maskStep (p : Program) (s : State) :
    p.evalInst mask s = (put s 7 (value s 7 &&& -8#64)).advancePC := rfl

theorem addStep (p : Program) (s : State) (x y z n : Nat) (hn : n < 64) :
    p.evalInst (add x y z n) s = (put s x (value s y + (value s z <<< n))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, shiftVal, shift64, State.readReg, State.writeReg,
    evalAddSub, Nat.mod_eq_of_lt hn, addWithCarry64_false_res]

theorem addsStep (p : Program) (s : State) (x y z n : Nat) (hn : n < 64) :
    p.evalInst (adds x y z n) s =
      ((put s x (value s y + (value s z <<< n))).setPState
        (AddWithCarry64 (value s y) (value s z <<< n) false).2).advancePC := by
  simp [Program.evalInst, execInstWithSvc, shiftVal, shift64, State.readReg, State.writeReg,
    evalAddSub, Nat.mod_eq_of_lt hn, addWithCarry64_false_res]

theorem highStep (p : Program) (s : State) (x y : Nat) :
    p.evalInst (umulh x y) s = (put s 8
      ((((value s x).zeroExtend 128 * (value s y).zeroExtend 128) >>> 64).truncate 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.writeReg]

theorem lowStep (p : Program) (s : State) (x y : Nat) :
    p.evalInst (mul x y) s = (put s 8 (value s x * value s y)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.readReg64, State.writeReg, value]

theorem storeStep (p : Program) (s : State) (hc : s.mem.canWrite (value s 1) 8 = true) :
    p.evalInst storeSize s = (s.setMem (s.mem.write64 (value s 1) (value s 6))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 1#5)) 8 = true at hc
  simp [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, put, value, hc]

theorem retStep (p : Program) (s : State) :
    p.evalInst retInst s = s.setPC (value s 30) := rfl

end Lantern.Proofs.ARM64.lantern_seen_size
