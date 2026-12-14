import LanternReference.NodePending
import LanternModels.X86_64.lantern_node_pendingImage
import LanternProofs.X86_64.Helpers
import X86.Theorems

namespace Lantern.Proofs.X86_64.lantern_node_pending

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_node_pending
open Lantern.Reference Lantern.Reference.NodePending
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers

set_option maxHeartbeats 1500000

def active (f : Fork) : Bool := available f .deposits

def imageIndex (p : Preset) (f : Fork) : Nat :=
  if active f then if p == .mainnet then (if f == .gloas then 2 else 1)
    else (if f == .gloas then 4 else 3) else 0

def image (p : Preset) (f : Fork) : ByteArray :=
  if active f then if p == .mainnet then (if f == .gloas then bytes2 else bytes1)
    else (if f == .gloas then bytes4 else bytes3) else bytes0

theorem selectedVariant (p : Preset) (f : Fork) :
    (⟨none, p, some f, imageIndex p f⟩ : Variant) ∈ variants := by
  cases p <;> cases f <;> decide

def kindLoad : Instr := ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi}), 3⟩
def compare (n : Nat) : Instr :=
  if n = 0 then ⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩
  else ⟨.bin .cmp .q (.reg .rsi) (.imm (addr n)), 4⟩
def je (off target : Nat) : Instr := ⟨.jcc .e (addr (target - off - 2)), 2⟩
def jump (off target : Nat) : Instr := ⟨.jmp (.rel (addr (target - off - 2))), 2⟩
def move (r : GPR) (n : Nat) : Instr := ⟨.mov .d (.reg r) (.imm (addr n)), 5⟩
def copyOffset : Instr := ⟨.mov .q (.reg .rax) (.reg .r8), 3⟩
def readOffset : Instr :=
  ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, index := some .rax}), 4⟩
def readCount : Instr :=
  ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, index := some .rax, disp := 8}), 5⟩
def store (r : GPR) (off len : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some .rdx, disp := addr off}) (.reg r), len⟩
def okInst : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
def retInst : Instr := ⟨.ret, 1⟩

def compareOffset (n : Nat) : Nat := if n = 0 then 3 else 2 + 6 * n
def branchOffset (n : Nat) : Nat := 6 + 6 * n
def absentOffset (f : Fork) : Nat := if active f then if f == .gloas then 32 else 20 else 0
def descriptorOffset (f : Fork) : Nat := if f == .gloas then 101 else 60
def storeOffset (f : Fork) : Nat := descriptorOffset f + 12

def caseOffset (f : Fork) (k : Kind) : Nat :=
  absentOffset f + 6 + 12 * k.number + if k = .builderWithdrawals then 5 else 0

def imm32 (n : Nat) : List UInt8 :=
  (List.range 4).map fun i => UInt8.ofNat (n / 256 ^ i)

structure Encoded where
  offset : Nat
  instr : Instr
  bytes : List UInt8

def kindEntry : Encoded := ⟨0, kindLoad, [0x48, 0x8b, 0x36]⟩

def compareEntry (k : Kind) : Encoded :=
  ⟨compareOffset k.number, compare k.number,
    if k.number = 0 then [0x48, 0x85, 0xf6] else [0x48, 0x83, 0xfe, UInt8.ofNat k.number]⟩

def branchEntry (f : Fork) (k : Kind) : Encoded :=
  let off := branchOffset k.number
  let dst := caseOffset f k
  ⟨off, je off dst, [0x74, UInt8.ofNat (dst - off - 2)]⟩

def moveEntry (off : Nat) (r : GPR) (opcode : UInt8) (n : Nat) : Encoded :=
  ⟨off, move r n, opcode :: imm32 n⟩

def jumpEntry (off target : Nat) : Encoded :=
  ⟨off, jump off target, [0xeb, UInt8.ofNat (target - off - 2)]⟩

def absentEntries (f : Fork) : List Encoded :=
  [moveEntry (absentOffset f) .rax 0xb8 noStateAnswer, ⟨absentOffset f + 5, retInst, [0xc3]⟩]

def caseEntries (p : Preset) (f : Fork) (k : Kind) : List Encoded :=
  let start := caseOffset f k
  let imm := moveEntry start .rax 0xb8 (field p f k)
  if k = .builderPayments then
    [imm, moveEntry (start + 5) .rcx 0xb9 (paymentCount p),
      moveEntry (start + 10) .rsi 0xbe (stride k), jumpEntry (start + 15) (storeOffset f)]
  else
    [imm, moveEntry (start + 5) .rsi 0xbe (stride k)] ++
    (if k = .builderWithdrawals ∨ (k = .consolidations ∧ f ≠ .gloas) then []
      else [jumpEntry (start + 10) (descriptorOffset f)])

def descEntries (f : Fork) : List Encoded :=
  let off := descriptorOffset f
  [⟨off, readOffset, [0x4c, 0x8b, 0x04, 0x07]⟩,
   ⟨off + 4, readCount, [0x48, 0x8b, 0x4c, 0x07, 0x08]⟩,
   ⟨off + 9, copyOffset, [0x4c, 0x89, 0xc0]⟩]

def storeEntries (f : Fork) : List Encoded :=
  let off := storeOffset f
  [⟨off, store .rax 0 3, [0x48, 0x89, 0x02]⟩,
   ⟨off + 3, store .rcx 8 4, [0x48, 0x89, 0x4a, 0x08]⟩,
   ⟨off + 7, store .rsi 16 4, [0x48, 0x89, 0x72, 0x10]⟩,
   ⟨off + 11, okInst, [0x31, 0xc0]⟩,
   ⟨off + 13, retInst, [0xc3]⟩]

def kinds (f : Fork) : List Kind :=
  ([.deposits, .partialWithdrawals, .consolidations, .builderPayments, .builderWithdrawals] :
    List Kind).filter (available f)

def program (p : Preset) (f : Fork) : List Encoded :=
  if active f then
    [kindEntry] ++ (kinds f).flatMap (fun k => [compareEntry k, branchEntry f k]) ++
      absentEntries f ++ (kinds f).flatMap (caseEntries p f) ++ descEntries f ++ storeEntries f
  else absentEntries f

theorem encodingMatches (p : Preset) (f : Fork) :
    ((program p f).map Encoded.bytes).flatten = (image p f).data.toList ∧
    (program p f).all (fun i => i.bytes.length == i.instr.len) = true := by
  cases p <;> cases f <;> decide

def instrAt (p : Preset) (f : Fork) (off : Nat) : Option Instr :=
  ((program p f).find? fun i => i.offset == off).map Encoded.instr

def admittedInstr (p : Preset) (f : Fork) (off : Nat) (i : Instr) : Prop :=
  instrAt p f off = some i ∧ off + i.len ≤ (image p f).size

instance (p : Preset) (f : Fork) (off : Nat) (i : Instr) : Decidable (admittedInstr p f off i) := by
  unfold admittedInstr
  infer_instance

theorem kindAt (p : Preset) (f : Fork) (h : active f = true) :
    admittedInstr p f 0 kindLoad := by
  cases p <;> cases f <;> (first | contradiction | decide)

theorem compareAt (p : Preset) (f : Fork) (k : Kind) (h : available f k = true) :
    admittedInstr p f (compareOffset k.number) (compare k.number) := by
  cases p <;> cases f <;> cases k <;> (first | contradiction | decide)

theorem branchAt (p : Preset) (f : Fork) (k : Kind) (h : available f k = true) :
    admittedInstr p f (branchOffset k.number) (je (branchOffset k.number) (caseOffset f k)) := by
  cases p <;> cases f <;> cases k <;> (first | contradiction | decide)

theorem caseTarget (p : Preset) (f : Fork) (k : Kind) (h : available f k = true) :
    caseOffset f k < (image p f).size ∧ branchOffset k.number + 2 ≤ caseOffset f k := by
  cases p <;> cases f <;> cases k <;> (first | contradiction | decide)

structure Match (e : Env) (a : Args) : Prop where
  entryOffset : e.entryOffset = 0
  textSize : e.textSize = (image a.preset a.fork).size
  bound : e.bound = 8
  loaded : e.loaded = bytesLoaded (image a.preset a.fork) e.base
  fetch : e.fetch = fetchAt (image a.preset a.fork) (instrAt a.preset a.fork) e.base

abbrev admitted (e : Env) (m : Memory) (a : Args) : Prop :=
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

def stepBound (_ : Memory) (a : Args) : Nat := (program a.preset a.fork).length

def returnRead (e : Env) : DataAccess := ⟨false, e.cpu.regs.get .rsp, 8⟩

def put (s : Cpu) (r : GPR) (v : Val) (len : Nat) : Cpu :=
  (s.setReg .q r v).setRip (s.rip + addr len)

def putMem (s : Cpu) (a v : Val) (len : Nat) : Cpu :=
  (s.writeMem .q a v).setRip (s.rip + addr len)

def ok (s : Cpu) : Cpu :=
  put (s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)) .rax 0 2

def returned (s : Cpu) (retAddr : Val) : Cpu :=
  (s.setReg .q .rsp (s.regs.get .rsp + 8)).setRip retAddr

theorem loadBytes {e : Env} {a : Args} {m : Memory} (h : admitted e m a) :
    bytesLoaded (image a.preset a.fork) e.base e.cpu.mem := by
  rw [← h.1.loaded]; exact h.2.loaded

theorem fetch {e : Env} {a : Args} (h : Match e a) {s : Cpu}
    (loaded : bytesLoaded (image a.preset a.fork) e.base s.mem)
    {off : Nat} {i : Instr} (pc : s.rip = e.base + addr off)
    (atOffset : admittedInstr a.preset a.fork off i) : e.fetch s = some i := by
  rw [h.fetch]
  have size : (image a.preset a.fork).size < 2 ^ 64 := by cases a.preset <;> cases a.fork <;> decide
  have fits := atOffset.2
  exact fetchAt_of_loaded _ _ _ _ _ _ loaded pc atOffset.1 fits (by omega)

end Lantern.Proofs.X86_64.lantern_node_pending
