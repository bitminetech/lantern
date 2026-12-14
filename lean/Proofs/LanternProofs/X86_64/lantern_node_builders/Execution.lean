import LanternReference.NodeBuilders
import LanternModels.X86_64.lantern_node_buildersImage
import LanternProofs.X86_64.Helpers
import X86.Effects

namespace Lantern.Proofs.X86_64.lantern_node_builders

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_node_builders
open Lantern.Reference Lantern.Reference.NodeBuilders
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def imageIndex (p : Preset) (f : Fork) : Nat :=
  if f == .gloas then if p == .mainnet then 1 else 2 else 0

theorem selectedVariant (p : Preset) (f : Fork) :
    (⟨none, p, some f, imageIndex p f⟩ : Variant) ∈ variants := by
  cases p <;> cases f <;> decide

def image (p : Preset) (f : Fork) : ByteArray :=
  if hasBuilders f then if p == .mainnet then bytes1 else bytes2 else bytes0

def loadInst (reg : GPR) (off : Nat) : Instr :=
  ⟨.mov .q (.reg reg) (.mem { base := some .rdi, disp := addr off }), 7⟩

def storeInst (value : Operand) (off len : Nat) : Instr :=
  ⟨.mov .q (.mem { base := some .rsi, disp := addr off }) value, len⟩

def okInst : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
def absentInst : Instr := ⟨.mov .d (.reg .rax) (.imm (addr noStateAnswer)), 5⟩
def retInst : Instr := ⟨.ret, 1⟩

def program (p : Preset) (f : Fork) : List (Nat × Instr) :=
  if hasBuilders f then
    [(0, loadInst .rcx (buildersRef p + 8)),
     (7, loadInst .rax (buildersRef p)),
     (14, storeInst (.reg .rax) 0 3),
     (17, storeInst (.reg .rcx) 8 4),
     (21, storeInst (.imm (addr stride)) 16 8),
     (29, okInst), (31, retInst)]
  else [(0, absentInst), (5, retInst)]

def instrAt (p : Preset) (f : Fork) (off : Nat) : Option Instr :=
  ((program p f).find? fun pos => pos.1 == off).map Prod.snd

def encoding (p : Preset) (f : Fork) : List (List UInt8) :=
  if hasBuilders f then
    let refBytes := if p == .mainnet then ([0xf8, 0xc4, 0x29, 0x00], [0x00, 0xc5, 0x29, 0x00])
                    else ([0x78, 0x29, 0x00, 0x00], [0x80, 0x29, 0x00, 0x00])
    [[0x48, 0x8b, 0x8f] ++ refBytes.2, [0x48, 0x8b, 0x87] ++ refBytes.1,
     [0x48, 0x89, 0x06], [0x48, 0x89, 0x4e, 0x08], [0x48, 0xc7, 0x46, 0x10, 0x60, 0, 0, 0],
     [0x31, 0xc0], [0xc3]]
  else [[0xb8, 0x42, 0, 0, 0], [0xc3]]

theorem encodingMatches (p : Preset) (f : Fork) :
    (encoding p f).flatten = (image p f).data.toList ∧
    (encoding p f).map List.length = (program p f).map (fun r => r.2.len) := by
  cases p <;> cases f <;> decide

theorem displacements (p : Preset) :
    (buildersRef p, buildersRef p + 8) =
      if p == .mainnet then (0x29c4f8, 0x29c500) else (0x2978, 0x2980) := by
  cases p <;> decide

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

def path (e : Env) (a : Args) : List (Val × Instr) :=
  (program a.preset a.fork).map (fun (off, instr) => (e.base + addr off, instr))

def reads (a : Args) : List DataAccess :=
  if hasBuilders a.fork then
    [⟨false, addr (a.state + buildersRef a.preset + 8), 8⟩,
     ⟨false, addr (a.state + buildersRef a.preset), 8⟩]
  else []

def writes (a : Args) : List DataAccess :=
  if hasBuilders a.fork then
    [⟨true, addr a.out, 8⟩, ⟨true, addr (a.out + 8), 8⟩, ⟨true, addr (a.out + 16), 8⟩]
  else []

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

theorem absentStep (s : Cpu) (h : s.ms = none) :
    X86.step absentInst s = put s .rax (addr noStateAnswer) 5 := by
  have stop : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, stop, absentInst, put, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Value.writeView, Value.trunc, noStateAnswer]
  have val : addr 66 &&& Size.d.mask &&& Size.d.mask = addr 66 := by decide
  rw [val]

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

end Lantern.Proofs.X86_64.lantern_node_builders
