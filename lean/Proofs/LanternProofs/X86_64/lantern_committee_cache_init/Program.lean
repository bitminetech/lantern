import LanternReference.CommitteeCacheInit
import LanternModels.X86_64.lantern_committee_cache_initImage
import LanternProofs.X86_64.lantern_committee_cache_size.Execution

namespace Lantern.Proofs.X86_64.lantern_committee_cache_init

open X86 Lantern.Models Lantern.Models.X86_64.lantern_committee_cache_init
open Lantern.Reference Lantern.Reference.CommitteeCacheInit
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

abbrev subSp := lantern_committee_cache_size.subSp
abbrev loadCount := lantern_committee_cache_size.loadCount
abbrev loadLimit := lantern_committee_cache_size.loadLimit
abbrev compareCount := lantern_committee_cache_size.compare
abbrev overflow := lantern_committee_cache_size.failure
abbrev overflowBranch : Instr := ⟨.jcc .a 73, 2⟩
abbrev copyCount : Instr := ⟨.mov .q (.reg .rdx) (.reg .rcx), 3⟩
abbrev scale : Instr := ⟨.shift .shl .q (.reg .rdx) (.imm8 5), 4⟩
def addFixed (p : Preset) : Instr :=
  ⟨.bin .add .q (.reg .rdx) (.imm (addr (CommitteeCacheSize.baseBytes p))), 7⟩
abbrev loadExtent : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rsi }), 3⟩
abbrev small : Instr := ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
abbrev compareExtent : Instr := ⟨.bin .cmp .q (.reg .r8) (.reg .rdx), 3⟩
abbrev capacityBranch : Instr := ⟨.jcc .b 46, 2⟩
abbrev storeCount : Instr := ⟨.mov .q (.mem { base := some .rsi, disp := 8 }) (.reg .rcx), 4⟩
abbrev storeNext : Instr := ⟨.mov .q (.mem { base := some .rsi, disp := 16 }) (.imm 0), 8⟩
abbrev entryStride : Instr := ⟨.lea .q .rdx { index := some .rcx, scale := .s8, disp := 152 }, 8⟩
abbrev entryCursor : Instr := ⟨.lea .q .rax { base := some .rsi, disp := 24 }, 4⟩
abbrev entryCount : Instr := ⟨.mov .d (.reg .rcx) (.imm 4), 5⟩
abbrev clearEntry : Instr := ⟨.mov .q (.mem { base := some .rax }) (.imm 0), 7⟩
abbrev advanceEntry : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rdx), 3⟩
abbrev decrease : Instr := ⟨.un .dec .q (.reg .rcx), 3⟩
abbrev nextEntry : Instr := ⟨.jcc .ne (-15), 2⟩
abbrev success := lantern_committee_cache_size.success
abbrev addSp := lantern_committee_cache_size.addSp
abbrev returnInst := lantern_committee_cache_size.returnInst

def program (p : Preset) : List (Nat × Instr × List UInt8) :=
  let little := lantern_committee_cache_size.immBytes
  [(0, subSp, [0x48, 0x83, 0xec, 0x18]),
   (4, loadCount, [0x48, 0x8b, 0x0f]),
   (7, loadLimit p, [0x48, 0xba] ++ little (CommitteeCacheSize.maxValidators p) 8),
   (17, overflow, [0xb8, 0x04, 0, 0, 0]),
   (22, compareCount, [0x48, 0x39, 0xd1]),
   (25, overflowBranch, [0x77, 0x49]),
   (27, copyCount, [0x48, 0x89, 0xca]),
   (30, scale, [0x48, 0xc1, 0xe2, 0x05]),
   (34, addFixed p, [0x48, 0x81, 0xc2] ++ little (CommitteeCacheSize.baseBytes p) 4),
   (41, loadExtent, [0x4c, 0x8b, 0x06]),
   (44, small, [0xb8, 0x01, 0, 0, 0]),
   (49, compareExtent, [0x49, 0x39, 0xd0]),
   (52, capacityBranch, [0x72, 0x2e]),
   (54, storeCount, [0x48, 0x89, 0x4e, 0x08]),
   (58, storeNext, [0x48, 0xc7, 0x46, 0x10, 0, 0, 0, 0]),
   (66, entryStride, [0x48, 0x8d, 0x14, 0xcd, 0x98, 0, 0, 0]),
   (74, entryCursor, [0x48, 0x8d, 0x46, 0x18]),
   (78, entryCount, [0xb9, 0x04, 0, 0, 0]),
   (83, clearEntry, [0x48, 0xc7, 0, 0, 0, 0, 0]),
   (90, advanceEntry, [0x48, 0x01, 0xd0]),
   (93, decrease, [0x48, 0xff, 0xc9]),
   (96, nextEntry, [0x75, 0xf1]),
   (98, success, [0x31, 0xc0]),
   (100, addSp, [0x48, 0x83, 0xc4, 0x18]),
   (104, returnInst, [0xc3])]

def instrAt (p : Preset) (off : Nat) : Option Instr :=
  ((program p).find? fun row => row.1 == off).map fun row => row.2.1

theorem programEncoding (p : Preset) :
    ((program p).flatMap fun row => row.2.2) = (presetBytes p).data.toList := by
  cases p <;> decide

theorem imageSize (p : Preset) : (presetBytes p).size = 105 := by cases p <;> decide

def Match (e : Env) (p : Preset) (f : Fork) : Prop :=
  (∃ v ∈ variants, v.preset = p ∧ v.fork = some f ∧
    (if v.imageIdx = 0 then bytes0 else bytes1) = presetBytes p) ∧
  e.entryOffset = 0 ∧ e.textSize = 105 ∧ e.bound = 32 ∧
  e.loaded = bytesLoaded (presetBytes p) e.base ∧
  e.fetch = fetchAt (presetBytes p) (instrAt p) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Match e a.preset a.fork ∧ Admissible (argsList a) (readable m a) (writable m a) e m

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Cpu
  admissible := admitted
  stack := stack
  exec := Exec
  returned := fun e f => Returned e f ∧ f.mxcsr = e.cpu.mxcsr ∧
    f.fsBase = e.cpu.fsBase ∧ f.gsBase = e.cpu.gsBase
  samePublic := SamePublic

def stepBound (_ : Memory) (_ : Args) : Nat := 37

theorem fetch {e : Env} {p : Preset} {f : Fork} (hm : Match e p f) {s : Cpu}
    (hload : bytesLoaded (presetBytes p) e.base s.mem) {off : Nat} {i : Instr}
    (hpc : s.rip = e.base + addr off) (hin : instrAt p off = some i)
    (hsize : off + i.len ≤ 105) : e.fetch s = some i := by
  rw [hm.2.2.2.2.2]
  exact fetchAt_of_loaded _ _ _ _ _ _ hload hpc hin (by rwa [imageSize])

end Lantern.Proofs.X86_64.lantern_committee_cache_init
