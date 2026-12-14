import LanternReference.PubkeyCacheInit
import LanternModels.ARM64.lantern_pubkey_cache_initImage
import LanternProofs.ARM64.lantern_pubkey_cache_size.Execution

namespace Lantern.Proofs.ARM64.lantern_pubkey_cache_init

open Arm64 Lantern.Models
open Lantern.Models.ARM64 Lantern.Models.ARM64.lantern_pubkey_cache_init
open Lantern.Reference Lantern.Reference.PubkeyCacheInit
open _root_.Lantern.Reference.PubkeyCacheSize (fixedBytes entryBytes exactSize maxValidators)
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

theorem wordsSize (p : Preset) : (presetWords p).size = 39 := by cases p <;> decide

theorem wordEncoding (p : Preset) :
    (presetWords p).toList.flatMap Program.wordToBytesLE =
      ((match p with | .mainnet => bytes0 | .minimal => bytes1).data.toList.map UInt8.toBitVec) := by
  cases p <;> decide

abbrev movZ := lantern_pubkey_cache_size.movZ
abbrev movK := lantern_pubkey_cache_size.movK
abbrev load64 (rt rn : Nat) : Instr :=
  .ldr .W64 .X64 false (argReg rt) (.Offset (argReg rn) 0)
abbrev write64 (rt : Reg) (rn : Nat) (off : BitVec 64) : Instr :=
  .str .X64 rt (.Offset (argReg rn) off)
abbrev cmp (rn rm : Nat) : Instr :=
  .addSubShift .W64 .SUBS .xzr (argReg rn) (argReg rm) .LSL 0
abbrev add (rd rn rm : Nat) : Instr :=
  .addSubShift .W64 .ADD (argReg rd) (argReg rn) (argReg rm) .LSL 0
abbrev subtract (rd rn : Nat) (imm : BitVec 12) : Instr :=
  .addSubImm .W64 .SUB (argReg rd) (argReg rn) imm false

def instrs (p : Preset) : Array Instr := #[
  load64 9 0, movZ 10 (BitVec.ofNat 16 (maxValidators p)),
  movK 10 0xca17 16, movK 10 0x286b 32, movK 10 0x01af 48, cmp 9 10,
  .bCond .HI 116, movZ 10 152, movZ 11 (BitVec.ofNat 16 (fixedBytes p)),
  movK 11 0x0200 16, .dataProc3 .W64 .MADD (argReg 12) (argReg 9) (argReg 10) (argReg 11),
  load64 13 1, cmp 13 12, .bCond .CC 96, movZ 12 128,
  write64 (argReg 12) 1 8, write64 (argReg 11) 1 16, write64 (argReg 9) 1 24,
  write64 .xzr 1 32, movZ 12 0xfff0, movK 12 0x01ff 16, write64 (argReg 12) 1 40,
  movZ 12 32, movK 12 0x0200 16, add 12 1 12, write64 .xzr 12 0,
  subtract 12 11 152, add 12 1 12, .cbz .W64 false (argReg 9) 20,
  add 12 12 10, write64 .xzr 12 0, subtract 9 9 1, .cbz .W64 true (argReg 9) (-12),
  movZ 0 0, .ret (argReg 30), movZ 0 4, .ret (argReg 30), movZ 0 1, .ret (argReg 30)
]

theorem decodeWords (p : Preset) (i : Fin 39) :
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
  textBytes : e.textBytes = 156
  program : e.prog = program e p
  event : e.mkEvent = event

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Match e a.preset a.fork ∧ Admissible (argsList a) 0 (readable m a) (writable m a) e m

def floatingState (s : State) := (s.vregs, s.fpsr)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := State
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.state
  samePublic := SamePublic

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat := 31 + 4 * u64At m a.validators

theorem fetch {e : Env} {p : Preset} {f : Fork} (hm : Match e p f) {s : State}
    (hload : e.prog.CodeLoaded s.mem) (i : Fin 39)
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
    {es : List Event} (i : Fin 39) (hpc : s.pc = e.base + addr (4 * i.val))
    (hload : e.prog.CodeLoaded s.mem) (hlive : s.status = .Running)
    (hnr : isReturn ((instrs p)[i.val]!) = false) (hnc : isCall ((instrs p)[i.val]!) = false)
    (ht : run ((instrs p)[i.val]!) s = t)
    (hrest : DWalk e.prog e.mkEvent 0 t final es) :
    DWalk e.prog e.mkEvent 0 s final (event ((instrs p)[i.val]!) s :: es) := by
  have ht' : e.prog.evalInst ((instrs p)[i.val]!) s = t := (programEval hm _ _).trans ht
  rw [← ht'] at hrest
  rw [← hm.event]
  exact dwalk_flat_step hlive (fetch hm hload i hpc) hnr hnc hrest

end Lantern.Proofs.ARM64.lantern_pubkey_cache_init
