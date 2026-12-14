import LanternReference.NodeEth1Check
import LanternModels.X86_64.lantern_node_eth1_checkImage
import LanternProofs.X86_64.Helpers
import X86.Effects

namespace Lantern.Proofs.X86_64.lantern_node_eth1_check

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_node_eth1_check
open Lantern.Reference Lantern.Reference.NodeEth1Check
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def imageIndex (p : Preset) (f : Fork) : Nat :=
  (if p == .mainnet then 0 else 3) + (if compares f then 1 else if deprecated f then 2 else 0)

theorem selectedVariant (p : Preset) (f : Fork) :
    (⟨none, p, some f, imageIndex p f⟩ : Variant) ∈ variants := by
  cases p <;> cases f <;> decide

def image (p : Preset) (f : Fork) : ByteArray :=
  if p == .mainnet then
    if compares f then bytes1 else if deprecated f then bytes2 else bytes0
  else
    if compares f then bytes4 else if deprecated f then bytes5 else bytes3

def push (r : GPR) (n : Nat) : Instr := ⟨.push .q (.reg r), n⟩
def pop (r : GPR) (n : Nat) : Instr := ⟨.pop .q (.reg r), n⟩
def subSp : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩
def addSp : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩
def loadInst (reg : GPR) (off : Nat) : Instr :=
  ⟨.mov .q (.reg reg) (.mem { base := some .rdi, disp := addr off }), 7⟩
def storeInst (value : Operand) (off len : Nat) : Instr :=
  ⟨.mov .q (.mem { base := some .rsi, disp := addr off }) value, len⟩
def compareInst (p : Preset) : Instr :=
  ⟨.bin .cmp .q (.reg .rax) (.mem { base := some .rdi, disp := addr (requestsOffset p) }), 7⟩
def nonzeroInst : Instr := ⟨.setcc .ne (.reg .rcx), 3⟩
def openInst : Instr := ⟨.mov .d (.reg .rcx) (.imm 1), 5⟩
def zeroCx : Instr := ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩
def okInst : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
def retInst : Instr := ⟨.ret, 1⟩

def saves : List Instr := [push .rbx 1, push .rbp 1, push .r12 2, push .r13 2,
  push .r14 2, push .r15 2, subSp]
def restores : List Instr := [addSp, pop .r15 2, pop .r14 2, pop .r13 2, pop .r12 2,
  pop .rbp 1, pop .rbx 1, retInst]
def checkInsts (p : Preset) (f : Fork) : List Instr :=
  if compares f then [zeroCx, compareInst p, nonzeroInst] else if deprecated f then [zeroCx] else []
def resultInsts : List Instr := [storeInst (.reg .rcx) 0 3, storeInst (.reg .rax) 8 4, okInst]

def instructions (p : Preset) (f : Fork) : List Instr :=
  saves ++ [loadInst .rax (indexOffset p), openInst] ++ checkInsts p f ++ resultInsts ++ restores

def offsets : Nat → List Instr → List (Nat × Instr)
  | _, [] => []
  | off, i :: tail => (off, i) :: offsets (off + i.len) tail

def program (p : Preset) (f : Fork) : List (Nat × Instr) := offsets 0 (instructions p f)

def instrAt (p : Preset) (f : Fork) (off : Nat) : Option Instr :=
  ((program p f).find? fun pos => pos.1 == off).map Prod.snd

def encoding (p : Preset) (f : Fork) : List (List UInt8) :=
  let indexBytes := if p == .mainnet then [0x20, 0x01, 0x08, 0] else [0x20, 0x11, 0, 0]
  let reqBytes := if p == .mainnet then [0x88, 0xc2, 0x29, 0] else [0x88, 0x28, 0, 0]
  [[0x53], [0x55], [0x41, 0x54], [0x41, 0x55], [0x41, 0x56], [0x41, 0x57],
   [0x48, 0x83, 0xec, 0x28], [0x48, 0x8b, 0x87] ++ indexBytes, [0xb9, 1, 0, 0, 0]] ++
  (if compares f then [[0x31, 0xc9], [0x48, 0x3b, 0x87] ++ reqBytes, [0x0f, 0x95, 0xc1]]
   else if deprecated f then [[0x31, 0xc9]] else []) ++
  [[0x48, 0x89, 0x0e], [0x48, 0x89, 0x46, 0x08], [0x31, 0xc0], [0x48, 0x83, 0xc4, 0x28],
   [0x41, 0x5f], [0x41, 0x5e], [0x41, 0x5d], [0x41, 0x5c], [0x5d], [0x5b], [0xc3]]

theorem encodingMatches (p : Preset) (f : Fork) :
    (encoding p f).flatten = (image p f).data.toList ∧
    (encoding p f).map List.length = (program p f).map (fun r => r.2.len) := by
  cases p <;> cases f <;> decide

theorem displacements (p : Preset) :
    (indexOffset p, requestsOffset p) =
      if p == .mainnet then (0x80120, 0x29c288) else (0x1120, 0x2888) := by
  cases p <;> decide

structure Match (e : Env) (a : Args) : Prop where
  entryOffset : e.entryOffset = 0
  textSize : e.textSize = (image a.preset a.fork).size
  bound : e.bound = 96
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

def path (e : Env) (a : Args) : List (Val × Instr) :=
  (program a.preset a.fork).map (fun (off, instr) => (e.base + addr off, instr))

def reads (a : Args) : List DataAccess :=
  [⟨false, addr (a.state + indexOffset a.preset), 8⟩] ++
    if compares a.fork then [⟨false, addr (a.state + requestsOffset a.preset), 8⟩] else []

def writes (a : Args) : List DataAccess :=
  [⟨true, addr a.out, 8⟩, ⟨true, addr (a.out + 8), 8⟩]

def saveAccesses (e : Env) : List DataAccess :=
  [8, 16, 24, 32, 40, 48].map fun off => ⟨true, e.cpu.regs.get .rsp - addr off, 8⟩

def restoreAccesses (e : Env) : List DataAccess :=
  [48, 40, 32, 24, 16, 8].map fun off => ⟨false, e.cpu.regs.get .rsp - addr off, 8⟩

def returnRead (e : Env) : DataAccess := ⟨false, e.cpu.regs.get .rsp, 8⟩

def put (s : Cpu) (r : GPR) (v : Val) (len : Nat) : Cpu :=
  (s.setReg .q r v).setRip (s.rip + addr len)

def putMem (s : Cpu) (a v : Val) (len : Nat) : Cpu :=
  (s.writeMem .q a v).setRip (s.rip + addr len)

def ok (s : Cpu) : Cpu :=
  put (s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)) .rax 0 2

def returned (s : Cpu) (retAddr : Val) : Cpu :=
  (s.setReg .q .rsp (s.regs.get .rsp + 8)).setRip retAddr

theorem pcStart {e : Env} {a : Args} {m : Memory} (h : admitted e m a) :
    e.cpu.rip = e.base := by simpa [h.1.entryOffset] using h.2.pc

theorem argumentRegs {e : Env} {a : Args} {m : Memory} (h : admitted e m a) :
    e.cpu.regs.get .rdi = addr a.state ∧ e.cpu.regs.get .rsi = addr a.out :=
  ⟨h.2.argValues 0 (by change 0 < 2; decide), h.2.argValues 1 (by change 1 < 2; decide)⟩

theorem loadStep (s : Cpu) (h : s.ms = none) (reg : GPR) (off : Nat) :
    X86.step (loadInst reg off) s =
      put s reg (s.mem.readSize .q (s.regs.get .rdi + addr off)) 7 := by
  have stop : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, stop, loadInst, put, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]

theorem storeRegStep (s : Cpu) (h : s.ms = none) (reg : GPR) (off len : Nat) :
    X86.step (storeInst (.reg reg) off len) s =
      putMem s (s.regs.get .rsi + addr off) (s.regs.get reg) len := by
  have stop : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, stop, storeInst, putMem, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset, getReg_q]

theorem storeImmStep (s : Cpu) (h : s.ms = none) (v : Val) (off len : Nat) :
    X86.step (storeInst (.imm v) off len) s =
      putMem s (s.regs.get .rsi + addr off) v len := by
  have stop : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, stop, storeInst, putMem, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset]

theorem okStep (s : Cpu) (h : s.ms = none) : X86.step okInst s = ok s := by
  have stop : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, stop, okInst, ok, put, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Value.writeView, Value.trunc]

theorem retStep (s : Cpu) (h : s.ms = none) (target : Val)
    (hread : s.mem.readSize .q (s.regs.get .rsp) = target)
    (hcan : canonical target = true) :
    X86.step retInst s = returned s target := by
  have stop : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, stop, retInst, returned, Cpu.readMem, hread, hcan, Cpu.setRip]

theorem fetch {e : Env} {a : Args} (h : Match e a) {s : Cpu}
    (loaded : bytesLoaded (image a.preset a.fork) e.base s.mem)
    {off : Nat} {i : Instr} (pc : s.rip = e.base + addr off)
    (lookup : instrAt a.preset a.fork off = some i)
    (fits : off + i.len ≤ (image a.preset a.fork).size) : e.fetch s = some i := by
  rw [h.fetch]
  have size : (image a.preset a.fork).size < 2 ^ 64 := by
    cases a.preset <;> cases a.fork <;> decide
  exact fetchAt_of_loaded _ _ _ _ _ _ loaded pc lookup fits (by omega)

theorem loadBytes {e : Env} {a : Args} {m : Memory} (h : admitted e m a) :
    bytesLoaded (image a.preset a.fork) e.base e.cpu.mem := by
  rw [← h.1.loaded]; exact h.2.loaded

end Lantern.Proofs.X86_64.lantern_node_eth1_check
