import LanternReference.CommitteeCacheSize
import LanternModels.ARM64.lantern_committee_cache_sizeImage
import LanternProofs.ARM64.Helpers

namespace Lantern.Proofs.ARM64.lantern_committee_cache_size

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_committee_cache_size
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open Lantern.Reference Lantern.Reference.CommitteeCacheSize

set_option maxRecDepth 4096

def presetWords : Preset → Array (BitVec 32)
  | .mainnet => words0
  | .minimal => words1

def low (p : Preset) : BitVec 16 := BitVec.ofNat 16 (baseBytes p)
def high (p : Preset) : BitVec 16 := BitVec.ofNat 16 (baseBytes p / 65536)

abbrev r (k : Nat) : Reg := .gpr (BitVec.ofNat 5 k)
abbrev pushFrame : Instr := .stp .W64 (r 29) (r 30) (.PreIndex .sp (-32#64))
abbrev setFrame : Instr := .addSubImm .W64 .ADD (r 29) .sp 0 false
abbrev loadCount : Instr := .ldr .W64 .X64 false (r 9) (.Offset (r 0) 0)
def loadLow (p : Preset) : Instr := .moveWide .W64 .MOVZ (r 10) (low p) 0
def loadHigh (p : Preset) : Instr := .moveWide .W64 .MOVK (r 10) (high p) 16
abbrev invertBase : Instr := .logicalShift .W64 .ORN (r 11) .xzr (r 10) .LSL 0
abbrev shiftLimit : Instr := .bitfield .W64 .UBFM (r 11) (r 11) 5 63
abbrev setFailure : Instr := .moveWide .W64 .MOVZ (r 0) 4 0
abbrev compareCount : Instr := .addSubShift .W64 .SUBS .xzr (r 9) (r 11) .LSL 0
abbrev branchOverflow : Instr := .bCond .HI 16
abbrev addSize : Instr := .addSubShift .W64 .ADD (r 9) (r 10) (r 9) .LSL 5
abbrev storeSize : Instr := .str .X64 (r 9) (.Offset (r 1) 0)
abbrev setSuccess : Instr := .moveWide .W64 .MOVZ (r 0) 0 0
abbrev popFrame : Instr := .ldp .W64 false (r 29) (r 30) (.PostIndex .sp 32)
abbrev returnInst : Instr := .ret (r 30)

def program (p : Preset) : List Instr :=
  [pushFrame, setFrame, loadCount, loadLow p, loadHigh p, invertBase, shiftLimit,
    setFailure, compareCount, branchOverflow, addSize, storeSize, setSuccess, popFrame, returnInst]

theorem decoded (p : Preset) : (presetWords p).toList.map Arm64.decode = (program p).map some := by
  cases p <;> decide

theorem wordCount (p : Preset) : (presetWords p).size = 15 := by cases p <;> decide

def mkEvent (i : Instr) (s : Arm64.State) : Event := ⟨s.pc, s.sp, dataAccesses i s, none⟩

def Match (e : Env) (p : Preset) (f : Fork) : Prop :=
  (∃ v ∈ variants, v.preset = p ∧ v.fork = some f ∧
    (if v.imageIdx = 0 then words0 else words1) = presetWords p) ∧
  e.entryOffset = 0 ∧ e.textBytes = 60 ∧
  e.prog = Arm64.Program.ofWords e.base (presetWords p).toList ∧ e.mkEvent = mkEvent

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Match e a.preset a.fork ∧ Admissible (argsList a) 32 (readable m a) (writable m a) e m

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Arm64.State
  admissible := admitted
  stack := stack
  exec := Exec
  returned := Returned
  samePublic := SamePublic

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 15

theorem fetch {e : Env} {p : Preset} {f : Fork} (hm : Match e p f) {s : Arm64.State}
    (hcode : e.prog.CodeLoaded s.mem) (k : Fin 15)
    (hpc : s.pc = e.base + addr (4 * k.val)) {i : Instr}
    (hi : (program p)[k.val]? = some i) : e.prog.fetchMem s.mem s.pc = some i := by
  have hp := hm.2.2.2.1
  rw [hp, hpc]
  rw [hp] at hcode
  have hstep := fetch_word_at e.base (presetWords p) s.mem hcode ⟨k.val, by rw [wordCount]; exact k.isLt⟩
  rw [hstep]
  have hx := congrArg (fun l : List (Option Instr) => l[k.val]?) (decoded p)
  have hix : k.val < (presetWords p).size := by rw [wordCount]; exact k.isLt
  have hg : (presetWords p)[k.val]? = some (presetWords p)[k.val] := getElem?_pos (presetWords p) k.val hix
  simp only [List.getElem?_map, Array.getElem?_toList, hg, hi, Option.map_some, Option.some.injEq] at hx
  exact hx

def spFrame (s : Arm64.State) : BitVec 64 := s.sp - 32

theorem frameNeg (s : Arm64.State) : s.sp + -32#64 = spFrame s := by
  unfold spFrame
  bv_omega

theorem frameRestore (s : Arm64.State) : spFrame s + 32 = s.sp := BitVec.sub_add_cancel _ _

def frameMem (s : Arm64.State) : Arm64.Memory :=
  (s.mem.write64 (spFrame s) (s.readReg64 (r 29))).write64
    (spFrame s + 8#64) (s.readReg64 (r 30))

theorem doPush (prog : Program) (s : Arm64.State)
    (hsp : s.spAligned = true)
    (h0 : s.mem.canWrite (spFrame s) 8 = true)
    (h1 : s.mem.canWrite (spFrame s + 8#64) 8 = true) :
    prog.evalInst pushFrame s = ((s.setMem (frameMem s)).writeReg64 .sp (spFrame s)).advancePC := by
  have hc : Arm64.checkAddrSPAligned s (.PreIndex .sp (-32#64)) = true := by
    simpa [Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg] using hsp
  have hev : Arm64.evalAddrMode s (.PreIndex .sp (-32#64)) =
      (spFrame s, some (.sp, spFrame s)) := by
    change (s.sp + -32#64, some (Reg.sp, s.sp + -32#64)) = _
    rw [frameNeg]
  simp only [Program.evalInst, Arm64.execInstWithSvc, Arm64.execStp, hc, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, hev, Arm64.MemWidth.bytes, h0, h1, Bool.and_self,
    Arm64.Memory.writeSized, frameMem]

theorem doSetFrame (prog : Program) (s : Arm64.State) :
    prog.evalInst setFrame s = (s.writeReg64 (r 29) s.sp).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, addWithCarry64_false_res,
    State.writeReg, State.readReg, State.readReg64]

theorem doLoad (prog : Program) (s : Arm64.State)
    (h : s.mem.canRead (s.readReg64 (r 0)) 8 = true) :
    prog.evalInst loadCount s = (s.writeReg64 (r 9) (s.mem.read64 (s.readReg64 (r 0)))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, h, MemWidth.bytes, Arm64.Memory.readSized, State.writeReg]

theorem lowWord (p : Preset) :
    BitVec.zeroExtend 64 (low p) = addr (baseBytes p % 65536) := by cases p <;> decide

theorem doLow (prog : Program) (s : Arm64.State) (p : Preset) :
    prog.evalInst (loadLow p) s = (s.writeReg64 (r 10) (addr (baseBytes p % 65536))).advancePC := by
  simp [Program.evalInst, loadLow, execInstWithSvc, execMoveWide, State.writeReg, lowWord]

theorem doHigh (prog : Program) (s : Arm64.State) (p : Preset)
    (h : s.readReg64 (r 10) = addr (baseBytes p % 65536)) :
    prog.evalInst (loadHigh p) s = (s.writeReg64 (r 10) (addr (baseBytes p))).advancePC := by
  simp only [Program.evalInst, loadHigh, execInstWithSvc, execMoveWide, State.readReg, State.writeReg, h]
  have hx : (addr (baseBytes p % 65536) &&& ~~~(0xffff#64 <<< (16 : Nat))) |||
      ((high p).zeroExtend 64 <<< (16 : Nat)) = addr (baseBytes p) := by cases p <;> decide
  rw [hx]

theorem doInvert (prog : Program) (s : Arm64.State) :
    prog.evalInst invertBase s = (s.writeReg64 (r 11) (~~~s.readReg64 (r 10))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64,
    State.readReg, State.readReg64, State.writeReg]

theorem doShift (prog : Program) (s : Arm64.State) :
    prog.evalInst shiftLimit s = (s.writeReg64 (r 11) (s.readReg64 (r 11) >>> (5 : Nat))).advancePC := by
  have hb : evalBitfield .W64 .UBFM (s.readReg .W64 (r 11)) (s.readReg .W64 (r 11)) 5 63 =
      s.readReg64 (r 11) >>> (5 : Nat) := by
    simp only [evalBitfield]
    rw [show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl]
    simp [State.readReg]
  simp only [Program.evalInst, execInstWithSvc, execBitfield, hb, State.writeReg]

theorem limitWord (p : Preset) :
    (~~~(addr (baseBytes p))) >>> (5 : Nat) = addr (maxValidators p) := by cases p <;> decide

theorem doCompare (prog : Program) (s : Arm64.State) :
    prog.evalInst compareCount s =
      (s.setPState (AddWithCarry64 (s.readReg64 (r 9)) (~~~s.readReg64 (r 11)) true).2).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, State.writeReg64]

theorem doBranch (prog : Program) (s : Arm64.State) :
    prog.evalInst branchOverflow s =
      if ConditionHolds .HI s.pstate then s.setPC (s.pc + 16) else s.advancePC := rfl

theorem doAdd (prog : Program) (s : Arm64.State) :
    prog.evalInst addSize s =
      (s.writeReg64 (r 9) (s.readReg64 (r 10) + (s.readReg64 (r 9) <<< (5 : Nat)))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
    addWithCarry64_false_res, State.readReg, State.writeReg]

theorem doStore (prog : Program) (s : Arm64.State)
    (h : s.mem.canWrite (s.readReg64 (r 1)) 8 = true) :
    prog.evalInst storeSize s =
      (s.setMem (s.mem.write64 (s.readReg64 (r 1)) (s.readReg64 (r 9)))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, h, MemWidth.bytes, Arm64.Memory.writeSized]

theorem doPop (prog : Program) (s : Arm64.State) (hsp : s.spAligned = true)
    (h0 : s.mem.canRead s.sp 8 = true) (h1 : s.mem.canRead (s.sp + 8#64) 8 = true) :
    prog.evalInst popFrame s =
      ((((s.writeReg64 (r 29) (s.mem.read64 s.sp)).writeReg64 (r 30)
        (s.mem.read64 (s.sp + 8#64))).writeReg64 .sp (s.sp + 32)).advancePC) := by
  have hc : Arm64.checkAddrSPAligned s (.PostIndex .sp 32) = true := by
    simpa [Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg] using hsp
  have hev : Arm64.evalAddrMode s (.PostIndex .sp 32) = (s.sp, some (.sp, s.sp + 32)) := rfl
  simp only [Program.evalInst, Arm64.execInstWithSvc, Arm64.execLdp, hc, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, hev, Arm64.MemWidth.bytes, h0, h1, Bool.and_self,
    Arm64.Memory.readSized, State.writeReg]
  rfl

private theorem subs64_c_eq (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  dsimp only [AddWithCarry64, ↓reduceIte]
  simp only [BitVec.msb_eq_toNat, BitVec.toNat_add, BitVec.toNat_setWidth,
    BitVec.toNat_not, Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 65),
    Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 1 - y.toNat < 2 ^ 65)]
  have hlt1 : 2 ^ 64 - 1 - y.toNat + x.toNat < 2 ^ 65 := by omega
  have hlt2 : 1 + (2 ^ 64 - 1 - y.toNat + x.toNat) < 2 ^ 65 := by omega
  simp only [Nat.mod_eq_of_lt hlt1]
  change decide ((1 + (2 ^ 64 - 1 - y.toNat + x.toNat)) % 2 ^ 65 ≥ 2 ^ 64) = _
  simp only [Nat.mod_eq_of_lt hlt2]
  by_cases hle : y.toNat ≤ x.toNat <;> simp [hle] <;> omega

private theorem subs64_z_eq (x y : BitVec 64) :
    ((AddWithCarry64 x (~~~y) true).1 == 0#64) = decide (x.toNat = y.toNat) := by
  dsimp only [AddWithCarry64, ↓reduceIte]
  have hval : (1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).truncate 64 = x - y := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate, BitVec.toNat_add, BitVec.toNat_setWidth,
      BitVec.toNat_not, BitVec.toNat_sub,
      Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 65),
      Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 1 - y.toNat < 2 ^ 65)]
    have h1 : (1#65 : BitVec 65).toNat = 1 := rfl
    rw [h1]
    omega
  change ((1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).truncate 64 == 0#64) = _
  rw [hval]
  by_cases heq : x = y
  · subst heq; simp
  · have hne : x - y ≠ 0#64 := fun h => heq (by
      apply BitVec.eq_of_toNat_eq
      have ht := congrArg BitVec.toNat h
      simp [BitVec.toNat_sub] at ht
      omega)
    have hnat : x.toNat ≠ y.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
    simp [hne, hnat]

theorem compareAbove (x y : BitVec 64) :
    ConditionHolds .HI (AddWithCarry64 x (~~~y) true).2 = decide (y.toNat < x.toNat) := by
  change ((AddWithCarry64 x (~~~y) true).2.c && !(AddWithCarry64 x (~~~y) true).2.z) = _
  have hz : (AddWithCarry64 x (~~~y) true).2.z = ((AddWithCarry64 x (~~~y) true).1 == 0#64) := rfl
  rw [subs64_c_eq, hz, subs64_z_eq]
  by_cases h : y.toNat < x.toNat
  · simp [h, show y.toNat ≤ x.toNat by omega, show x.toNat ≠ y.toNat by omega]
  · by_cases hle : y.toNat ≤ x.toNat
    · simp [show x.toNat = y.toNat by omega]
    · simp [h, hle]

end Lantern.Proofs.ARM64.lantern_committee_cache_size
