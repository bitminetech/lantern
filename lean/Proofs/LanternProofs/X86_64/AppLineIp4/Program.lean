import LanternProofs.X86_64.AppNameIs
import LanternProofs.X86_64.lantern_node_size.Steps
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.AppLineIp4
import LanternModels.X86_64.lantern_app_line_ip4Image
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.AppLineIp4

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppLineIp4 Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.X86_64.lantern_node_size (shift shlStep shrStep)

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 750000
set_option maxRecDepth 8192

abbrev contract := spec

abbrev imageBytes := lantern_app_line_ip4.bytes0

abbrev stepBound (_ : Memory) (_ : Args) : Nat := 300

def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

abbrev i0 : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rsi }), 3⟩
abbrev i3 : Instr := ⟨.mov .d (.reg .rcx) (.imm 10), 5⟩
abbrev i8 : Instr := ⟨.mov .d (.reg .r9) (.imm 0), 6⟩
abbrev i14 : Instr := ⟨.movx .zero .d .b .rax (.mem { base := some .rdi, index := some .r9 }), 5⟩
abbrev i19 : Instr := ⟨.bin .add .q (.reg .r9) (.imm 1), 4⟩
abbrev i23 : Instr := ⟨.mov .d (.reg .r10) (.imm 0), 6⟩
abbrev i29 : Instr := ⟨.bin .cmp .q (.reg .r9) (.imm 4), 4⟩
abbrev i33 : Instr := ⟨.jcc .e 6, 2⟩
abbrev i35 : Instr := ⟨.mov .d (.reg .r10) (.imm 46), 6⟩
abbrev i41 : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
abbrev i43 : Instr := ⟨.muldiv .div .q (.reg .rcx), 3⟩
abbrev i46 : Instr := ⟨.bin .add .q (.reg .rdx) (.imm 48), 4⟩
abbrev i50 : Instr := shift .shl .r10 8
abbrev i54 : Instr := ⟨.bin .add .q (.reg .r10) (.reg .rdx), 3⟩
abbrev i57 : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
abbrev i60 : Instr := ⟨.jcc .ne (-21), 2⟩
abbrev i62 : Instr := ⟨.bin .cmp .q (.reg .r8) (.imm 512), 7⟩
abbrev i69 : Instr := ⟨.jcc .ae 24, 2⟩
abbrev i71 : Instr := ⟨.mov .b (.mem { base := some .rsi, index := some .r8, disp := 8 }) (.reg .r10), 5⟩
abbrev i76 : Instr := ⟨.bin .add .q (.reg .r8) (.imm 1), 4⟩
abbrev i80 : Instr := shift .shr .r10 8
abbrev i84 : Instr := ⟨.bin .test .q (.reg .r10) (.reg .r10), 3⟩
abbrev i87 : Instr := ⟨.jcc .ne (-27), 2⟩
abbrev i89 : Instr := ⟨.bin .cmp .q (.reg .r9) (.imm 4), 4⟩
abbrev i93 : Instr := ⟨.jcc .b (-81), 2⟩
abbrev i95 : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .r8), 3⟩
abbrev i98 : Instr := zeroStatus
abbrev i100 : Instr := returnInstr

def program : List (Nat × Instr × List UInt8) :=
  [(0, i0, [0x4c, 0x8b, 0x06]),
   (3, i3, [0xb9, 0x0a, 0x00, 0x00, 0x00]),
   (8, i8, [0x41, 0xb9, 0x00, 0x00, 0x00, 0x00]),
   (14, i14, [0x42, 0x0f, 0xb6, 0x04, 0x0f]),
   (19, i19, [0x49, 0x83, 0xc1, 0x01]),
   (23, i23, [0x41, 0xba, 0x00, 0x00, 0x00, 0x00]),
   (29, i29, [0x49, 0x83, 0xf9, 0x04]),
   (33, i33, [0x74, 0x06]),
   (35, i35, [0x41, 0xba, 0x2e, 0x00, 0x00, 0x00]),
   (41, i41, [0x31, 0xd2]),
   (43, i43, [0x48, 0xf7, 0xf1]),
   (46, i46, [0x48, 0x83, 0xc2, 0x30]),
   (50, i50, [0x49, 0xc1, 0xe2, 0x08]),
   (54, i54, [0x49, 0x01, 0xd2]),
   (57, i57, [0x48, 0x85, 0xc0]),
   (60, i60, [0x75, 0xeb]),
   (62, i62, [0x49, 0x81, 0xf8, 0x00, 0x02, 0x00, 0x00]),
   (69, i69, [0x73, 0x18]),
   (71, i71, [0x46, 0x88, 0x54, 0x06, 0x08]),
   (76, i76, [0x49, 0x83, 0xc0, 0x01]),
   (80, i80, [0x49, 0xc1, 0xea, 0x08]),
   (84, i84, [0x4d, 0x85, 0xd2]),
   (87, i87, [0x75, 0xe5]),
   (89, i89, [0x49, 0x83, 0xf9, 0x04]),
   (93, i93, [0x72, 0xaf]),
   (95, i95, [0x4c, 0x89, 0x06]),
   (98, i98, [0x31, 0xc0]),
   (100, i100, [0xc3])]

theorem encodingMatches : (program).flatMap (·.2.2) = (imageBytes).data.toList := by decide

def instrAt (offset : Nat) : Option Instr :=
  ((program).find? (·.1 == offset)).map (·.2.1)

theorem bodySize : (imageBytes).size = 101 := by decide

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = (imageBytes).size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt (imageBytes) (instrAt) e.base
  loaded : e.loaded = bytesLoaded (imageBytes) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image e ∧ Admissible (argsList a) (contract.readable m a) (contract.writable m a) e m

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
  regs : ∀ g, g ≠ .rax → g ≠ .r10 → g ≠ .rcx → g ≠ .r8 → g ≠ .rdi → g ≠ .rdx → g ≠ .r9 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .r10 → g ≠ .rcx → g ≠ .r8 → g ≠ .rdi → g ≠ .rdx → g ≠ .r9 → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd he8 h10 hs hn => (regs g hg hc hd he8 h10 hs hn).trans (h.regs g hg hc hd he8 h10 hs hn),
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
    (h : Image e) (hl : bytesLoaded (imageBytes) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : (instrAt) off = some i)
    (fits : off + i.len ≤ (imageBytes).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded (imageBytes) (instrAt) e.base s off i hl pc hi fits (by have := bodySize; omega)

end Lantern.X86_64.AppLineIp4
