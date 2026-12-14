import LanternReference.MetricsObserve
import LanternModels.X86_64.lantern_metrics_observeImage
import LanternProofs.X86_64.Helpers
import X86.Theorems

namespace Lantern.Proofs.X86_64.lantern_metrics_observe

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_metrics_observe
open Lantern.Reference Lantern.Reference.MetricsObserve
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

abbrev fetchBytes : Nat := 75

def rel32 (base : Val) (next target : Nat) : BitVec 32 :=
  (addr target - (base + addr next)).setWidth 32

def displacement (base : Val) (next target : Nat) : Val :=
  (rel32 base next target).signExtend 64

def linkedByte (base : Val) (a : Args) (i : Nat) : UInt8 :=
  if 20 ≤ i ∧ i < 24 then
    ⟨(rel32 base 24 a.descriptors).extractLsb' ((i - 20) * 8) 8⟩
  else if 39 ≤ i ∧ i < 43 then
    ⟨(rel32 base 43 a.limits).extractLsb' ((i - 39) * 8) 8⟩
  else bytes0[i]!

def linkedCode (base : Val) (a : Args) : ByteArray :=
  ⟨Array.ofFn (n := fetchBytes) fun i => linkedByte base a i.val⟩

@[simp] theorem linkedCode_size (base : Val) (a : Args) :
    (linkedCode base a).size = fetchBytes := by simp [linkedCode, ByteArray.size]

abbrev qmem (r : GPR) (off : Val := 0) : Operand := .mem {base := some r, disp := off}
abbrev loadId : Instr := ⟨.mov .q (.reg .rsi) (qmem .rsi), 3⟩
abbrev loadValue : Instr := ⟨.mov .q (.reg .rdx) (qmem .rdx), 3⟩
abbrev incCount : Instr := ⟨.un .inc .q (qmem .rdi), 3⟩
abbrev addSum : Instr := ⟨.bin .add .q (qmem .rdi 8) (.reg .rdx), 4⟩
abbrev scaleId : Instr := ⟨.shift .shl .q (.reg .rsi) (.imm8 4), 4⟩
abbrev descriptorAddr (disp : Val) : Instr := ⟨.lea .q .rax {ripRel := true, disp := disp}, 7⟩
abbrev selectDescriptor : Instr := ⟨.bin .add .q (.reg .rsi) (.reg .rax), 3⟩
abbrev loadCount : Instr := ⟨.mov .d (.reg .rcx) (qmem .rsi), 2⟩
abbrev loadFirst : Instr := ⟨.mov .d (.reg .rax) (qmem .rsi 8), 3⟩
abbrev scaleFirst : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 4), 4⟩
abbrev limitsAddr (disp : Val) : Instr := ⟨.lea .q .r8 {ripRel := true, disp := disp}, 7⟩
abbrev selectLimits : Instr := ⟨.bin .add .q (.reg .r8) (.reg .rax), 3⟩
abbrev zeroIndex : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
abbrev cmpCount : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .rcx), 3⟩
abbrev enough : Instr := ⟨.jcc .ae 14, 2⟩
abbrev cmpEdge : Instr := ⟨.bin .cmp .q (.reg .rdx) (qmem .r8), 3⟩
abbrev withinEdge : Instr := ⟨.jcc .be 9, 2⟩
abbrev nextEdge : Instr := ⟨.bin .add .q (.reg .r8) (.imm 16), 4⟩
abbrev incIndex : Instr := ⟨.un .inc .q (.reg .rax), 3⟩
abbrev loopBack : Instr := ⟨.jmp (.rel (-19)), 2⟩
abbrev incBucket : Instr :=
  ⟨.un .inc .q (.mem {base := some .rdi, index := some .rax, scale := .s8, disp := 16}), 5⟩
abbrev returnInst : Instr := ⟨.ret, 1⟩

/-- Instruction boundaries, operands and signed branches of the exact reachable span. -/
def instrAt (d1 d2 : Val) : Nat → Option Instr
  | 0 => some loadId
  | 3 => some loadValue
  | 6 => some incCount
  | 9 => some addSum
  | 13 => some scaleId
  | 17 => some (descriptorAddr d1)
  | 24 => some selectDescriptor
  | 27 => some loadCount
  | 29 => some loadFirst
  | 32 => some scaleFirst
  | 36 => some (limitsAddr d2)
  | 43 => some selectLimits
  | 46 => some zeroIndex
  | 48 => some cmpCount
  | 51 => some enough
  | 53 => some cmpEdge
  | 56 => some withinEdge
  | 58 => some nextEdge
  | 62 => some incIndex
  | 65 => some loopBack
  | 67 => some incBucket
  | 72 => some zeroIndex
  | 74 => some returnInst
  | _ => none

def instructions (base : Val) (a : Args) :=
  instrAt (displacement base 24 a.descriptors) (displacement base 43 a.limits)

structure Placement (base : Val) (descriptors limits : Nat) : Prop where
  descriptor : base + 24 + displacement base 24 descriptors = addr descriptors
  limit : base + 43 + displacement base 43 limits = addr limits

structure Match (e : Env) (a : Args) : Prop where
  variant : ∃ v ∈ variants, v.preset = a.preset ∧ v.fork = none ∧ v.imageIdx = 0
  size : e.textSize = fetchBytes
  offset : e.entryOffset = 0
  bound : e.bound = 8
  placement : Placement e.base a.descriptors a.limits
  loaded : e.loaded = bytesLoaded (linkedCode e.base a) e.base
  fetch : e.fetch = fetchAt (linkedCode e.base a) (instructions e.base a) e.base
  canonicalData : ∀ p, readable (fun _ => 0) a p ∨ stack e p → canonical p = true
  readOnlyTables : ∀ p, Within a.descriptors descriptorBytes p ∨ Within a.limits limitsBytes p →
    ¬e.authority.writable p

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Match e a ∧ Admissible (argsList a) (readable m a) (writable m a) e m

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Cpu
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.cpu
  samePublic := SamePublic

def stepBound (_ : Memory) (_ : Args) : Nat := 13 + 7 * 11 + 4 + 3

theorem fetch {e : Env} {a : Args} (hm : Match e a) {s : Cpu}
    (hload : bytesLoaded (linkedCode e.base a) e.base s.mem) {off : Nat} {i : Instr}
    (hpc : s.rip = e.base + addr off) (hin : instructions e.base a off = some i)
    (hsize : off + i.len ≤ fetchBytes) : e.fetch s = some i := by
  rw [hm.fetch]
  exact fetchAt_of_loaded _ _ _ _ _ _ hload hpc hin (by simpa using hsize) (by unfold fetchBytes at hsize; omega)

theorem codeAt {e : Env} {a : Args} (hm : Match e a) {i : Nat} (hi : i < fetchBytes) :
    code e (e.base + addr i) := by
  unfold code
  rw [hm.size, BitVec.add_comm e.base, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by unfold fetchBytes at hi; omega)]
  exact hi

theorem loaded_of_same {e : Env} {a : Args} (hm : Match e a) {m m' : Mem}
    (hload : bytesLoaded (linkedCode e.base a) e.base m)
    (heq : ∀ p, code e p → m'.read p = m.read p) :
    bytesLoaded (linkedCode e.base a) e.base m' := by
  refine ⟨hload.1, fun i => ⟨(hload.2 i).1, ?_⟩⟩
  rw [heq _ (codeAt hm (by simpa using i.isLt))]
  exact (hload.2 i).2

end Lantern.Proofs.X86_64.lantern_metrics_observe
