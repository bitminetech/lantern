import LanternReference.GetMaxPayloadGasLimit
import LanternReference.SidecarCall
import LanternModels.X86_64.lantern_verify_data_column_sidecarImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.SidecarGloas

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.VerifyDataColumnSidecar Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 750000
set_option maxRecDepth 8192

abbrev contract := gloasSpec


def imageBytes (_ : Preset) := lantern_verify_data_column_sidecar.bytes1

abbrev stepBound (_ : Memory) (_ : Args) : Nat := 13

def op0 : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.imm 0), 7⟩
def op1 : Instr := ⟨.bin .cmp .q (.mem { base := some .rdi, disp := 8 }) (.imm 128), 8⟩
def op2 : Instr := ⟨.jcc .ae 31, 2⟩
def op3 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := 24 }), 4⟩
def op4 : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
def op5 : Instr := ⟨.jcc .e 22, 2⟩
def op6 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem { base := some .rsi, disp := 208 }), 7⟩
def op7 : Instr := ⟨.jcc .ne 13, 2⟩
def op8 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem { base := some .rdi, disp := 40 }), 4⟩
def op9 : Instr := ⟨.jcc .ne 7, 2⟩
def op10 : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.imm 1), 7⟩
def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

def program (_ : Preset) : List (Nat × Instr × List UInt8) :=
  [(0, op0, [0x48, 0xc7, 0x2, 0x0, 0x0, 0x0, 0x0]),
   (7, op1, [0x48, 0x81, 0x7f, 0x8, 0x80, 0x0, 0x0, 0x0]),
   (15, op2, [0x73, 0x1f]),
   (17, op3, [0x48, 0x8b, 0x47, 0x18]),
   (21, op4, [0x48, 0x85, 0xc0]),
   (24, op5, [0x74, 0x16]),
   (26, op6, [0x48, 0x3b, 0x86, 0xd0, 0x0, 0x0, 0x0]),
   (33, op7, [0x75, 0xd]),
   (35, op8, [0x48, 0x3b, 0x47, 0x28]),
   (39, op9, [0x75, 0x7]),
   (41, op10, [0x48, 0xc7, 0x2, 0x1, 0x0, 0x0, 0x0]),
   (48, zeroStatus, [0x31, 0xc0]),
   (50, returnInstr, [0xc3])]

theorem encodingMatches (p : Preset) : (program p).flatMap (·.2.2) = (imageBytes p).data.toList := by cases p <;> decide

def instrAt (p : Preset) (offset : Nat) : Option Instr :=
  ((program p).find? (·.1 == offset)).map (·.2.1)

theorem bodySize (p : Preset) : (imageBytes p).size = 51 := by cases p <;> decide

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (p : Preset) (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = (imageBytes p).size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt (imageBytes p) (instrAt p) e.base
  loaded : e.loaded = bytesLoaded (imageBytes p) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image a.preset e ∧ Admissible (argsList a) (contract.readable m a) (contract.writable m a) e m

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Cpu
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.cpu
  samePublic := SamePublic

structure At (e : Env) (s : Cpu) (off : Nat) (mem : Mem) : Prop where
  live : s.ms = none
  pc : s.rip = e.base + addr off
  memory : s.mem = mem
  regs : ∀ g, g ≠ .rax → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg => (regs g hg).trans (h.regs g hg),
    direction.trans h.direction, fp.trans h.fp⟩

theorem zeroFP {s : Cpu} (h : s.ms = none) :
    floatingState (X86.step zeroStatus s) = floatingState s := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, zeroStatus, Lantern.Proofs.X86_64.lantern_app_fork.i34,
    hlive, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand]
  rfl

theorem returnFP {s : Cpu} (h : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    floatingState (X86.step returnInstr s) = floatingState s := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, returnInstr, Lantern.Proofs.X86_64.lantern_app_fork.i36,
    Op.lockIllegal, Cpu.readMem, hlive, hcan, floatingState]
  constructor <;> rfl

theorem encodedFetch {e : Env} {s : Cpu} {off : Nat} {i : Instr}
    {p : Preset} (h : Image p e) (hl : bytesLoaded (imageBytes p) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : (instrAt p) off = some i)
    (fits : off + i.len ≤ (imageBytes p).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded (imageBytes p) (instrAt p) e.base s off i hl pc hi fits (by have := bodySize p; omega)

theorem ccBelow (a b : Val) (f : Flags) :
    Cc.eval .b (Flags.sub .q a b f) = decide (a < b) := by
  simp only [Cc.eval, Flags.sub, Flags.subCF, uval_q, BitVec.lt_def]

end Lantern.X86_64.SidecarGloas
