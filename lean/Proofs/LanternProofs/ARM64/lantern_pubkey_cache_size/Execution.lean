import LanternReference.PubkeyCacheSize
import LanternModels.ARM64.lantern_pubkey_cache_sizeImage
import LanternProofs.ARM64.Helpers

namespace Lantern.Proofs.ARM64.lantern_pubkey_cache_size

open Arm64 Lantern.Models
open Lantern.Models.ARM64 Lantern.Models.ARM64.lantern_pubkey_cache_size
open Lantern.Reference Lantern.Reference.PubkeyCacheSize
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def presetWords : Preset → Array (BitVec 32)
  | .mainnet => words0
  | .minimal => words1

def imageWords (i : Nat) : Array (BitVec 32) := if i = 0 then words0 else words1

theorem variantWords (v : Variant) (hv : v ∈ variants) :
    imageWords v.imageIdx = presetWords v.preset := by
  have h : ∀ i : Fin variants.length,
      imageWords variants[i.val].imageIdx = presetWords variants[i.val].preset := by decide
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hv
  rw [← he]
  exact h ⟨i, hi⟩

theorem wordsSize (p : Preset) : (presetWords p).size = 22 := by cases p <;> decide

theorem wordEncoding (p : Preset) :
    (presetWords p).toList.flatMap Program.wordToBytesLE =
      ((match p with | .mainnet => bytes0 | .minimal => bytes1).data.toList.map UInt8.toBitVec) := by
  cases p <;> decide

abbrev saveFrame : Instr := .stp .W64 (argReg 29) (argReg 30) (.PreIndex .sp 0xffffffffffffffe0)
abbrev setFrame : Instr := .addSubImm .W64 .ADD (argReg 29) .sp 0 false
abbrev loadCount : Instr := .ldr .W64 .X64 false (argReg 9) (.Offset (argReg 0) 0)
abbrev movZ (r : Nat) (imm : BitVec 16) : Instr := .moveWide .W64 .MOVZ (argReg r) imm 0
abbrev movK (r : Nat) (imm : BitVec 16) (shift : Nat) : Instr := .moveWide .W64 .MOVK (argReg r) imm shift
def limitLow (p : Preset) : BitVec 16 := BitVec.ofNat 16 (maxValidators p)
def prefixLow (p : Preset) : BitVec 16 := BitVec.ofNat 16 (fixedBytes p - 32)
abbrev compare : Instr := .addSubShift .W64 .SUBS .xzr (argReg 9) (argReg 10) .LSL 0
abbrev branch : Instr := .bCond .HI 44
abbrev multiply : Instr := .dataProc3 .W64 .MADD (argReg 9) (argReg 9) (argReg 10) .xzr
abbrev addFields : Instr := .addSubImm .W64 .ADD (argReg 9) (argReg 9) 32 false
abbrev addPrefix : Instr := .addSubShift .W64 .ADD (argReg 9) (argReg 9) (argReg 10) .LSL 0
abbrev storeSize : Instr := .str .X64 (argReg 9) (.Offset (argReg 1) 0)
abbrev restoreFrame : Instr := .ldp .W64 false (argReg 29) (argReg 30) (.PostIndex .sp 32)
abbrev returnInst : Instr := .ret (argReg 30)

def instrs (p : Preset) : Array Instr := #[
  saveFrame, setFrame, loadCount, movZ 10 (limitLow p), movK 10 0xca17 16, movK 10 0x286b 32,
  movK 10 0x01af 48, compare, branch, movZ 10 152, multiply, addFields, movZ 10 (prefixLow p),
  movK 10 0x0200 16, addPrefix, storeSize, movZ 0 0, restoreFrame, returnInst,
  movZ 0 4, restoreFrame, returnInst
]

theorem decodeWords (p : Preset) (i : Fin 22) :
    decode ((presetWords p)[i.val]!) = some ((instrs p)[i.val]!) := by
  cases p <;> decide +revert

def event (i : Instr) (s : State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, match i with
    | .bl d => some (s.pc + d)
    | .blr r => some (s.readReg64 r)
    | _ => none⟩

def program (e : Env) (p : Preset) : Program :=
  .ofWords e.base (presetWords p).toList

structure Match (e : Env) (p : Preset) (f : Fork) : Prop where
  variant : ∃ v ∈ variants, v.preset = p ∧ v.fork = some f ∧ imageWords v.imageIdx = presetWords p
  entryOffset : e.entryOffset = 0
  textBytes : e.textBytes = 88
  program : e.prog = program e p
  event : e.mkEvent = event

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Match e a.preset a.fork ∧ Admissible (argsList a) 32 (readable m a) (writable m a) e m

def floatingState (s : State) := (s.vregs, s.fpsr)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := State
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.state
  samePublic := SamePublic

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 19

theorem fetch {e : Env} {p : Preset} {f : Fork} (hm : Match e p f) {s : State}
    (hload : e.prog.CodeLoaded s.mem) (i : Fin 22)
    (hpc : s.pc = e.base + addr (4 * i.val)) :
    e.prog.fetchMem s.mem s.pc = some ((instrs p)[i.val]!) := by
  rw [hm.program, hpc] at *
  have hwi : i.val < (presetWords p).size := by rw [wordsSize]; exact i.isLt
  have hf := fetch_word_at e.base (presetWords p) s.mem hload ⟨i.val, hwi⟩
  change (Program.ofWords e.base (presetWords p).toList).fetchMem s.mem _ = _
  change (Program.ofWords e.base (presetWords p).toList).fetchMem s.mem (e.base + addr (4 * i.val)) = _ at hf
  rw [hf, ← getElem!_pos (presetWords p) i.val hwi, decodeWords p i]

abbrev run := execInstWithSvc (evalSvc Syscall.standard)

theorem programEval {e : Env} {p : Preset} {f : Fork} (hm : Match e p f) (i : Instr) (s : State) :
    e.prog.evalInst i s = run i s := by
  simp only [hm.program, program, Program.evalInst, Program.ofWords]

theorem stepHere {e : Env} {p : Preset} {f : Fork} (hm : Match e p f) {s t final : State}
    {es : List Event} (i : Fin 22) (hpc : s.pc = e.base + addr (4 * i.val))
    (hload : e.prog.CodeLoaded s.mem) (hlive : s.status = .Running)
    (hnr : isReturn ((instrs p)[i.val]!) = false) (hnc : isCall ((instrs p)[i.val]!) = false)
    (ht : run ((instrs p)[i.val]!) s = t)
    (hrest : DWalk e.prog e.mkEvent 0 t final es) :
    DWalk e.prog e.mkEvent 0 s final (event ((instrs p)[i.val]!) s :: es) := by
  have ht' : e.prog.evalInst ((instrs p)[i.val]!) s = t := (programEval hm _ _).trans ht
  rw [← ht'] at hrest
  rw [← hm.event]
  exact dwalk_flat_step hlive (fetch hm hload i hpc) hnr hnc hrest

theorem execSave (s : State) (hv : s.spAligned = true)
    (hw1 : s.mem.canWrite (s.sp - 32) 8 = true)
    (hw2 : s.mem.canWrite (s.sp - 32 + 8#64) 8 = true) :
    run saveFrame s = (((s.setMem ((s.mem.write64 (s.sp - 32) (s.readReg64 (argReg 29))).write64
      (s.sp - 32 + 8#64) (s.readReg64 (argReg 30)))).writeReg64 .sp (s.sp - 32)).advancePC) := by
  have hc : checkAddrSPAligned s (.PreIndex .sp 0xffffffffffffffe0) = true := hv
  have hev : evalAddrMode s (.PreIndex .sp 0xffffffffffffffe0) =
      (s.sp - 32, some (Reg.sp, s.sp - 32)) := by
    change (s.sp + 0xffffffffffffffe0#64, some (Reg.sp, s.sp + 0xffffffffffffffe0#64)) = _
    rw [show s.sp + 0xffffffffffffffe0#64 = s.sp - 32 by bv_omega]
  simp only [execInstWithSvc, execStp, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hev,
    MemWidth.bytes, hw1, hw2, Bool.and_self, Memory.writeSized]

theorem execRestore (s : State) (hv : s.spAligned = true)
    (hr1 : s.mem.canRead s.sp 8 = true) (hr2 : s.mem.canRead (s.sp + 8#64) 8 = true) :
    run restoreFrame s =
      ((((s.writeReg64 .sp (s.sp + 32)).writeReg64 (argReg 29) (s.mem.read64 s.sp)).writeReg64
        (argReg 30) (s.mem.read64 (s.sp + 8#64))).advancePC) := by
  have hc : checkAddrSPAligned s (.PostIndex .sp 32) = true := hv
  have hev : evalAddrMode s (.PostIndex .sp 32) = (s.sp, some (Reg.sp, s.sp + 32)) := rfl
  simp only [execInstWithSvc, execLdp, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, MemWidth.bytes, hr1, hr2, Bool.and_self, Memory.readSized]
  rfl

end Lantern.Proofs.ARM64.lantern_pubkey_cache_size
