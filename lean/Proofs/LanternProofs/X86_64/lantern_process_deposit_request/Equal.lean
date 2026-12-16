import LanternProofs.X86_64.lantern_db_size.Execution
import LanternProofs.ProcessDepositRequest
import LanternModels.X86_64.lantern_process_deposit_requestImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.Proofs.X86_64.lantern_process_deposit_request

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ProcessDepositRequest Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000


def imageBytes (p : Shape) := match p with
  | .mainnetE => lantern_process_deposit_request.bytes0
  | .mainnetF => lantern_process_deposit_request.bytes1
  | .mainnetG => lantern_process_deposit_request.bytes2
  | .minimalE => lantern_process_deposit_request.bytes3
  | .minimalF => lantern_process_deposit_request.bytes4
  | .minimalG => lantern_process_deposit_request.bytes5

def cut (p : Shape) := if p.first then 100 else 73
def lengthOf (p : Shape) := cut p + 19

abbrev stepBound (_ : Memory) (_ : Args) : Nat := 212

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev contract := spec

private def i0 (p : Shape) : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := addr (head p)}), 7⟩
private def i7 (p : Shape) : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := addr (head p+8)}), 7⟩
private def i14 (p : Shape) : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi, disp := addr (head p+16)}), 7⟩
private def i21 : Instr := ⟨.mov .q (.reg .r10) (.reg .rcx), 3⟩
private def i24 (p : Shape) : Instr := ⟨.shift .shr .q (.reg .r10) (.imm8 (BitVec.ofNat 8 p.bits)), 4⟩
private def i28 : Instr := ⟨.jcc .ne 22, 2⟩
private def i30 : Instr := ⟨.imulr .q .r10 (.reg .rcx) (some (addr 192)), 7⟩
private def i37 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r10), 3⟩
private def i40 : Instr := ⟨.bin .sub .q (.reg .rdx) (.reg .rax), 3⟩
private def i43 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.imm 192), 7⟩
private def i50 : Instr := ⟨.jcc .ae 6, 2⟩
private def i52 : Instr := ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
private def i58 : Instr := ⟨.bin .add .q (.reg .rcx) (.imm 1), 4⟩
private def i62 (p : Shape) : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr (head p+8)}) (.reg .rcx), 7⟩
private def i69 : Instr := ⟨.mov .q (.reg .r11) (.mem {base := some .rdi, disp := 48}), 4⟩
private def i73 (p : Shape) : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi, disp := addr (head p-48)}), 7⟩
private def i80 : Instr := ⟨.bin .add .q (.reg .rdx) (.imm 1), 4⟩
private def i84 : Instr := ⟨.jcc .ne 14, 2⟩
private def i86 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := 184}), 7⟩
private def i93 (p : Shape) : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr (head p-48)}) (.reg .rdx), 7⟩
private def i100 : Instr := ⟨.bin .add .q (.reg .rdi) (.reg .rax), 3⟩
private def i103 : Instr := ⟨.mov .d (.reg .rcx) (.imm 184), 5⟩
private abbrev i108 : Instr := ⟨.repstrop .rep .movs .b, 2⟩
private def i110 : Instr := ⟨.mov .q (.mem {base := some .rdi}) (.reg .r11), 3⟩
private def i115 : Instr := ⟨.mov .q (.mem {base := some .r8}) (.reg .rax), 3⟩

def program (p : Shape) : List (Nat × Instr × List UInt8) := match p with
  | .mainnetE =>
    [(0, (i0 p), [0x48, 0x8b, 0x87, 0xb8, 0xc2, 0x29, 0x00]),
     (7, (i7 p), [0x48, 0x8b, 0x8f, 0xc0, 0xc2, 0x29, 0x00]),
     (14, (i14 p), [0x48, 0x8b, 0x97, 0xc8, 0xc2, 0x29, 0x00]),
     (21, i21, [0x49, 0x89, 0xca]),
     (24, (i24 p), [0x49, 0xc1, 0xea, 0x1b]),
     (28, i28, [0x75, 0x16]),
     (30, i30, [0x4c, 0x69, 0xd1, 0xc0, 0x00, 0x00, 0x00]),
     (37, i37, [0x4c, 0x01, 0xd0]),
     (40, i40, [0x48, 0x29, 0xc2]),
     (43, i43, [0x48, 0x81, 0xfa, 0xc0, 0x00, 0x00, 0x00]),
     (50, i50, [0x73, 0x06]),
     (52, i52, [0xb8, 0x01, 0x00, 0x00, 0x00]),
     (57, returnInstr, [0xc3]),
     (58, i58, [0x48, 0x83, 0xc1, 0x01]),
     (62, (i62 p), [0x48, 0x89, 0x8f, 0xc0, 0xc2, 0x29, 0x00]),
     (69, i69, [0x4c, 0x8b, 0x5f, 0x30]),
     (73, (i73 p), [0x48, 0x8b, 0x97, 0x88, 0xc2, 0x29, 0x00]),
     (80, i80, [0x48, 0x83, 0xc2, 0x01]),
     (84, i84, [0x75, 0x0e]),
     (86, i86, [0x48, 0x8b, 0x96, 0xb8, 0x00, 0x00, 0x00]),
     (93, (i93 p), [0x48, 0x89, 0x97, 0x88, 0xc2, 0x29, 0x00]),
     (100, i100, [0x48, 0x01, 0xc7]),
     (103, i103, [0xb9, 0xb8, 0x00, 0x00, 0x00]),
     (108, i108, [0xf3, 0xa4]),
     (110, i110, [0x4c, 0x89, 0x1f]),
     (113, zeroStatus, [0x31, 0xc0]),
     (115, i115, [0x49, 0x89, 0x00]),
     (118, returnInstr, [0xc3])]
  | .mainnetF =>
    [(0, (i0 p), [0x48, 0x8b, 0x87, 0xb8, 0xc2, 0x29, 0x00]),
     (7, (i7 p), [0x48, 0x8b, 0x8f, 0xc0, 0xc2, 0x29, 0x00]),
     (14, (i14 p), [0x48, 0x8b, 0x97, 0xc8, 0xc2, 0x29, 0x00]),
     (21, i21, [0x49, 0x89, 0xca]),
     (24, (i24 p), [0x49, 0xc1, 0xea, 0x1b]),
     (28, i28, [0x75, 0x16]),
     (30, i30, [0x4c, 0x69, 0xd1, 0xc0, 0x00, 0x00, 0x00]),
     (37, i37, [0x4c, 0x01, 0xd0]),
     (40, i40, [0x48, 0x29, 0xc2]),
     (43, i43, [0x48, 0x81, 0xfa, 0xc0, 0x00, 0x00, 0x00]),
     (50, i50, [0x73, 0x06]),
     (52, i52, [0xb8, 0x01, 0x00, 0x00, 0x00]),
     (57, returnInstr, [0xc3]),
     (58, i58, [0x48, 0x83, 0xc1, 0x01]),
     (62, (i62 p), [0x48, 0x89, 0x8f, 0xc0, 0xc2, 0x29, 0x00]),
     (69, i69, [0x4c, 0x8b, 0x5f, 0x30]),
     (73, i100, [0x48, 0x01, 0xc7]),
     (76, i103, [0xb9, 0xb8, 0x00, 0x00, 0x00]),
     (81, i108, [0xf3, 0xa4]),
     (83, i110, [0x4c, 0x89, 0x1f]),
     (86, zeroStatus, [0x31, 0xc0]),
     (88, i115, [0x49, 0x89, 0x00]),
     (91, returnInstr, [0xc3])]
  | .mainnetG =>
    [(0, (i0 p), [0x48, 0x8b, 0x87, 0xc8, 0xc2, 0x29, 0x00]),
     (7, (i7 p), [0x48, 0x8b, 0x8f, 0xd0, 0xc2, 0x29, 0x00]),
     (14, (i14 p), [0x48, 0x8b, 0x97, 0xd8, 0xc2, 0x29, 0x00]),
     (21, i21, [0x49, 0x89, 0xca]),
     (24, (i24 p), [0x49, 0xc1, 0xea, 0x3f]),
     (28, i28, [0x75, 0x16]),
     (30, i30, [0x4c, 0x69, 0xd1, 0xc0, 0x00, 0x00, 0x00]),
     (37, i37, [0x4c, 0x01, 0xd0]),
     (40, i40, [0x48, 0x29, 0xc2]),
     (43, i43, [0x48, 0x81, 0xfa, 0xc0, 0x00, 0x00, 0x00]),
     (50, i50, [0x73, 0x06]),
     (52, i52, [0xb8, 0x01, 0x00, 0x00, 0x00]),
     (57, returnInstr, [0xc3]),
     (58, i58, [0x48, 0x83, 0xc1, 0x01]),
     (62, (i62 p), [0x48, 0x89, 0x8f, 0xd0, 0xc2, 0x29, 0x00]),
     (69, i69, [0x4c, 0x8b, 0x5f, 0x30]),
     (73, i100, [0x48, 0x01, 0xc7]),
     (76, i103, [0xb9, 0xb8, 0x00, 0x00, 0x00]),
     (81, i108, [0xf3, 0xa4]),
     (83, i110, [0x4c, 0x89, 0x1f]),
     (86, zeroStatus, [0x31, 0xc0]),
     (88, i115, [0x49, 0x89, 0x00]),
     (91, returnInstr, [0xc3])]
  | .minimalE =>
    [(0, (i0 p), [0x48, 0x8b, 0x87, 0xb8, 0x28, 0x00, 0x00]),
     (7, (i7 p), [0x48, 0x8b, 0x8f, 0xc0, 0x28, 0x00, 0x00]),
     (14, (i14 p), [0x48, 0x8b, 0x97, 0xc8, 0x28, 0x00, 0x00]),
     (21, i21, [0x49, 0x89, 0xca]),
     (24, (i24 p), [0x49, 0xc1, 0xea, 0x1b]),
     (28, i28, [0x75, 0x16]),
     (30, i30, [0x4c, 0x69, 0xd1, 0xc0, 0x00, 0x00, 0x00]),
     (37, i37, [0x4c, 0x01, 0xd0]),
     (40, i40, [0x48, 0x29, 0xc2]),
     (43, i43, [0x48, 0x81, 0xfa, 0xc0, 0x00, 0x00, 0x00]),
     (50, i50, [0x73, 0x06]),
     (52, i52, [0xb8, 0x01, 0x00, 0x00, 0x00]),
     (57, returnInstr, [0xc3]),
     (58, i58, [0x48, 0x83, 0xc1, 0x01]),
     (62, (i62 p), [0x48, 0x89, 0x8f, 0xc0, 0x28, 0x00, 0x00]),
     (69, i69, [0x4c, 0x8b, 0x5f, 0x30]),
     (73, (i73 p), [0x48, 0x8b, 0x97, 0x88, 0x28, 0x00, 0x00]),
     (80, i80, [0x48, 0x83, 0xc2, 0x01]),
     (84, i84, [0x75, 0x0e]),
     (86, i86, [0x48, 0x8b, 0x96, 0xb8, 0x00, 0x00, 0x00]),
     (93, (i93 p), [0x48, 0x89, 0x97, 0x88, 0x28, 0x00, 0x00]),
     (100, i100, [0x48, 0x01, 0xc7]),
     (103, i103, [0xb9, 0xb8, 0x00, 0x00, 0x00]),
     (108, i108, [0xf3, 0xa4]),
     (110, i110, [0x4c, 0x89, 0x1f]),
     (113, zeroStatus, [0x31, 0xc0]),
     (115, i115, [0x49, 0x89, 0x00]),
     (118, returnInstr, [0xc3])]
  | .minimalF =>
    [(0, (i0 p), [0x48, 0x8b, 0x87, 0xb8, 0x28, 0x00, 0x00]),
     (7, (i7 p), [0x48, 0x8b, 0x8f, 0xc0, 0x28, 0x00, 0x00]),
     (14, (i14 p), [0x48, 0x8b, 0x97, 0xc8, 0x28, 0x00, 0x00]),
     (21, i21, [0x49, 0x89, 0xca]),
     (24, (i24 p), [0x49, 0xc1, 0xea, 0x1b]),
     (28, i28, [0x75, 0x16]),
     (30, i30, [0x4c, 0x69, 0xd1, 0xc0, 0x00, 0x00, 0x00]),
     (37, i37, [0x4c, 0x01, 0xd0]),
     (40, i40, [0x48, 0x29, 0xc2]),
     (43, i43, [0x48, 0x81, 0xfa, 0xc0, 0x00, 0x00, 0x00]),
     (50, i50, [0x73, 0x06]),
     (52, i52, [0xb8, 0x01, 0x00, 0x00, 0x00]),
     (57, returnInstr, [0xc3]),
     (58, i58, [0x48, 0x83, 0xc1, 0x01]),
     (62, (i62 p), [0x48, 0x89, 0x8f, 0xc0, 0x28, 0x00, 0x00]),
     (69, i69, [0x4c, 0x8b, 0x5f, 0x30]),
     (73, i100, [0x48, 0x01, 0xc7]),
     (76, i103, [0xb9, 0xb8, 0x00, 0x00, 0x00]),
     (81, i108, [0xf3, 0xa4]),
     (83, i110, [0x4c, 0x89, 0x1f]),
     (86, zeroStatus, [0x31, 0xc0]),
     (88, i115, [0x49, 0x89, 0x00]),
     (91, returnInstr, [0xc3])]
  | .minimalG =>
    [(0, (i0 p), [0x48, 0x8b, 0x87, 0xc8, 0x28, 0x00, 0x00]),
     (7, (i7 p), [0x48, 0x8b, 0x8f, 0xd0, 0x28, 0x00, 0x00]),
     (14, (i14 p), [0x48, 0x8b, 0x97, 0xd8, 0x28, 0x00, 0x00]),
     (21, i21, [0x49, 0x89, 0xca]),
     (24, (i24 p), [0x49, 0xc1, 0xea, 0x3f]),
     (28, i28, [0x75, 0x16]),
     (30, i30, [0x4c, 0x69, 0xd1, 0xc0, 0x00, 0x00, 0x00]),
     (37, i37, [0x4c, 0x01, 0xd0]),
     (40, i40, [0x48, 0x29, 0xc2]),
     (43, i43, [0x48, 0x81, 0xfa, 0xc0, 0x00, 0x00, 0x00]),
     (50, i50, [0x73, 0x06]),
     (52, i52, [0xb8, 0x01, 0x00, 0x00, 0x00]),
     (57, returnInstr, [0xc3]),
     (58, i58, [0x48, 0x83, 0xc1, 0x01]),
     (62, (i62 p), [0x48, 0x89, 0x8f, 0xd0, 0x28, 0x00, 0x00]),
     (69, i69, [0x4c, 0x8b, 0x5f, 0x30]),
     (73, i100, [0x48, 0x01, 0xc7]),
     (76, i103, [0xb9, 0xb8, 0x00, 0x00, 0x00]),
     (81, i108, [0xf3, 0xa4]),
     (83, i110, [0x4c, 0x89, 0x1f]),
     (86, zeroStatus, [0x31, 0xc0]),
     (88, i115, [0x49, 0x89, 0x00]),
     (91, returnInstr, [0xc3])]

theorem encodingMatches (p : Shape) : (program p).flatMap (·.2.2) = (imageBytes p).data.toList := by cases p <;> decide

def instrAt (p : Shape) (offset : Nat) : Option Instr :=
  ((program p).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize (p : Shape) : (imageBytes p).size = lengthOf p := by cases p <;> decide

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (e : Env) (p : Shape) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = (imageBytes p).size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt (imageBytes p) (instrAt p) e.base
  loaded : e.loaded = bytesLoaded (imageBytes p) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image e (shape a) ∧ Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m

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
  regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdi → g ≠ .r8 → g ≠ .r10 → g ≠ .rsi → g ≠ .rcx → g ≠ .rdx → g ≠ .r11 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdi → g ≠ .r8 → g ≠ .r10 → g ≠ .rsi → g ≠ .rcx → g ≠ .rdx → g ≠ .r11 → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd he8 h10 hs hj hk h11 => (regs g hg hc hd he8 h10 hs hj hk h11).trans (h.regs g hg hc hd he8 h10 hs hj hk h11),
    direction.trans h.direction, fp.trans h.fp⟩

private theorem zeroFP {s : Cpu} (h : s.ms = none) :
    floatingState (X86.step zeroStatus s) = floatingState s := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, zeroStatus, Lantern.Proofs.X86_64.lantern_app_fork.i34,
    hlive, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand]
  rfl

private theorem returnFP {s : Cpu} (h : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    floatingState (X86.step returnInstr s) = floatingState s := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, returnInstr, Lantern.Proofs.X86_64.lantern_app_fork.i36,
    Op.lockIllegal, Cpu.readMem, hlive, hcan, floatingState]
  constructor <;> rfl

private theorem encodedFetch {e : Env} {s : Cpu} {off : Nat} {i : Instr}
    {p : Shape} (h : Image e p) (hl : bytesLoaded (imageBytes p) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : (instrAt p) off = some i)
    (fits : off + i.len ≤ (imageBytes p).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded (imageBytes p) (instrAt p) e.base s off i hl pc hi fits (by have := bodySize p;unfold lengthOf cut at *;split at * <;> omega)

private theorem codeRetAddr (e : Env) {p : Shape} (h : Image e p) (j : Nat) (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp + addr j) := by
  unfold stack stackLow
  rw [h.bound]
  change ((e.cpu.regs.get .rsp + addr j) - (e.cpu.regs.get .rsp + 8#64 - 8#64)).toNat < 8
  rw [BitVec.add_sub_cancel, BitVec.add_comm (e.cpu.regs.get .rsp), BitVec.add_sub_cancel]
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] using hj


abbrev Log := List (Val × Instr)

def Runs (e : Env) (m : Memory) (a : Args) (s : Cpu) (tr : Log) (acc : List DataAccess) : Prop :=
  ∃ f, Run e.fetch s tr f ∧ closes 0 tr = true ∧
    Post m a (f.regs.get .rax).toNat f.mem.read ∧
    (machine.returned e f ∧ f.ms = none) ∧ accessList (observe s (tr.map Prod.snd)) = acc ∧
    calls e (observe s (tr.map Prod.snd)) = [] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp)

private theorem loaded {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) :
    bytesLoaded (imageBytes (shape a)) e.base s.mem := by
  rw [h.memory, ← ha.1.loaded]
  exact ha.2.loaded

private theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)


private theorem write {a : Args} {e : Env} {m : Memory} (ha : admitted e m a)
    {old : Mem} (codeOK : bytesLoaded (imageBytes (shape a)) e.base old) (p v : Nat) (hf : Fits p 8) (hv : v < 2^64)
    (allow : ∀ q, Within p 8 q → Writable a q) :
    let post := old.writeSize .q (addr p) (addr v)
    bytesLoaded (imageBytes (shape a)) e.base post ∧ Write old.read p v post.read := by
  intro post
  have outside : ∀ q, ¬Within p 8 q → post.read q = old.read q :=
    writeSize_q_unchanged _ _ _ hf
  refine ⟨⟨codeOK.1,fun j => ⟨(codeOK.2 j).1,?_⟩⟩,
    ⟨⟨hv,(readLE_write8 old p (addr v) hf).trans (Nat.mod_eq_of_lt hv)⟩,outside⟩⟩
  have inCode : Lantern.Proofs.X86_64.Contract.code e (e.base + addr j.val) := by
    unfold Lantern.Proofs.X86_64.Contract.code
    rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have : j.val < (imageBytes (shape a)).size := j.isLt; have := bodySize (shape a);unfold lengthOf cut at *;split at * <;> omega)]
    exact j.isLt
  rw [outside _ (fun hw => ha.2.dataApart _ (allow _ hw) inCode)]
  exact (codeOK.2 j).2

private theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) (bytes : bytesLoaded (imageBytes (shape a)) e.base s.mem)
    {op : Instr} (found : instrAt (shape a) i = some op)
    (fits : i + op.len ≤ lengthOf (shape a)) (ht : t = step op s)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    {items : List DataAccess} (acc : accessOf op s = items)
    {rest : Log} {remaining : List DataAccess}
    (tail : Runs e m a t rest remaining) :
    Runs e m a s ((e.base+addr i,op)::rest) (items ++ remaining) := by
  obtain ⟨f,walk,closed,status,abi,data,callsTail,sp⟩ := tail
  have obs : observe s (((e.base+addr i,op)::rest).map Prod.snd) =
      (s,op)::observe t (rest.map Prod.snd) := by
    rw [ht]; rfl
  refine ⟨f,?_,?_,status,abi,?_,?_,?_⟩
  · rw [← h.pc]
    refine .step h.live (encodedFetch ha.1 bytes h.pc found (by rw [bodySize]; exact fits)) ?_
    rw [← ht]; exact walk
  · simp only [closes, nr,nc, Bool.false_eq_true,ite_false,closed]
  · rw [obs]
    change accessOf op s ++ accessList _ = _
    rw [acc,data]
  · rw [obs]
    simp only [calls,List.filterMap_cons,nm]
    exact callsTail
  · intro x hx; rw [obs,List.mem_cons] at hx
    rcases hx with rfl|hx
    · exact h.sp
    · exact sp _ hx


private theorem done {e : Env} {m : Memory} {a : Args} (_he : Entry m a) (ha : admitted e m a)
    (i : Nat) (op : instrAt (shape a) i = some returnInstr) (bound : i+1 ≤ lengthOf (shape a))
    (s : Cpu) {mem : Mem} (p : At e s i mem) (bytes : bytesLoaded (imageBytes (shape a)) e.base mem)
    (ok : Post m a (s.regs.get .rax).toNat mem.read) :
    Runs e m a s [(e.base + addr i,returnInstr)] [⟨false,e.cpu.regs.get .rsp,8⟩] := by
  have mem : s.mem.readSize .q (s.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [p.memory,p.sp]
    unfold Mem.readSize
    apply Mem.readN_congr
    intro j hj
    rw [ok.2 _ (ha.2.stackApart _ (codeRetAddr e ha.1 j hj)).2.2,ha.2.memory]
  have can : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true := mem.symm ▸ ha.2.returnCanonical
  let f := step returnInstr s
  obtain ⟨live,mf,pcf,dff,spf,gf⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 s p.live can
  have preserved : Returned e f := by
    refine ⟨pcf.trans mem,spf.trans (congrArg (· + 8) p.sp),?_,dff.trans p.direction⟩
    intro g hg
    simp [sysvCalleeSaved] at hg
    have nr : g ≠ .rsp := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine (gf g nr).trans ?_
    apply p.regs <;> rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have post : Post m a (f.regs.get .rax).toNat f.mem.read := by
    rw [show f.regs.get .rax = _ from gf .rax (by decide),show f.mem = _ from mf.trans p.memory]
    exact ok
  refine ⟨f,?_,rfl,post,⟨⟨preserved,(returnFP p.live can).trans p.fp⟩,live⟩,?_,rfl,?_⟩
  · rw [← p.pc]
    exact .step p.live (encodedFetch ha.1 (p.memory.symm ▸ bytes) p.pc op
      (by rw [bodySize]; exact bound)) (.nil _)
  · rw [← p.sp]; rfl
  · intro x hx
    change x ∈ [(s,returnInstr)] at hx
    rw [List.mem_singleton.mp hx]
    exact p.sp

private theorem ccBelow (a b : Val) (f : Flags) :
    Cc.eval .b (Flags.sub .q a b f) = decide (a < b) := by
  simp only [Cc.eval, Flags.sub, Flags.subCF, uval_q, BitVec.lt_def]

private theorem chooseVal (P : Prop) [Decidable P] (x y : Val) :
    (if decide P then x else y) = (if P then x else y) := by by_cases hp : P <;> simp [hp]

private theorem cc_eq (a b : Val) (f : Flags) :
    Cc.eval .e (Flags.sub .q a b f) = decide (a = b) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega

open lantern_db_size (put next)
def shiftReg (s : Cpu) (kind : ShiftKind) (reg : GPR) (count : Nat) (value : Val) : Cpu :=
  next { put s reg value with
    flags := Flags.shiftFlags kind .q (s.regs.get reg) value count
      (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
      (s.oracle.bits (s.oracle.cursor + 2)) s.flags
    oracle := { s.oracle with cursor := s.oracle.cursor + 3 } } 4



private theorem i0Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i0 p) s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi + addr (head p)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i0Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i0 p) s) :
    At e b (i+7) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rdi + addr (head p))) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i0Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | contradiction
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i7Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i7 p) s = (s.setReg .q .rcx (s.mem.readSize .q (s.regs.get .rdi + addr (head p+8)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i7,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i7Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i7 p) s) :
    At e b (i+7) mem ∧ b.regs.get .rcx = (s.mem.readSize .q (s.regs.get .rdi + addr (head p+8))) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i7Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hj rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i14Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i14 p) s = (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rdi + addr (head p+16)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i14,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i14Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i14 p) s) :
    At e b (i+7) mem ∧ b.regs.get .rdx = (s.mem.readSize .q (s.regs.get .rdi + addr (head p+16))) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i14Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i69Step {s : Cpu} (h : s.ms = none) :
    X86.step i69 s = (s.setReg .q .r11 (s.mem.readSize .q (s.regs.get .rdi + addr (48)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i69,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i69Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i69 s) :
    At e b (i+4) mem ∧ b.regs.get .r11 = (s.mem.readSize .q (s.regs.get .rdi + addr (48))) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i69Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (h11 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i73Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i73 p) s = (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rdi + addr (head p-48)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i73,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i73Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i73 p) s) :
    At e b (i+7) mem ∧ b.regs.get .rdx = (s.mem.readSize .q (s.regs.get .rdi + addr (head p-48))) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i73Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i86Step {s : Cpu} (h : s.ms = none) :
    X86.step i86 s = (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rsi + addr (184)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i86,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i86Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i86 s) :
    At e b (i+7) mem ∧ b.regs.get .rdx = (s.mem.readSize .q (s.regs.get .rsi + addr (184))) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i86Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i21Step {s : Cpu} (h : s.ms = none) :
    X86.step i21 s = (s.setReg .q .r10 (s.regs.get .rcx)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i21,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i21Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i21 s) :
    At e b (i+3) mem ∧ b.regs.get .r10 = (s.regs.get .rcx) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i21Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
theorem limitStep (p : Shape) (s : Cpu) (h : Live s) :
    step (i24 p) s =
    shiftReg s .shr .r10 (p.bits) (s.regs.get .r10 >>> (p.bits)) := by
  have hc : Flags.shiftCount .q (BitVec.ofNat 8 (p.bits)) = p.bits := by cases p <;> decide
  have hn : Flags.shiftCount .q (BitVec.ofNat 8 (p.bits)) ≠ 0 := by cases p <;> decide
  rw [i24, step_shift_reg_nonzero .shr .q .r10 _ h hn]
  simp only [hc, getReg_q, trunc_q, Value.writeView]
  rfl

theorem limitZF (s : Cpu) (p : Shape) (word : Val) :
    (shiftReg s .shr .r10 (p.bits) word).flags.zf = (word == 0) := by
  dsimp only [shiftReg, Flags.shiftFlags, Flags.fromResult, Value.isZero]
  rw [trunc_q]
private theorem i24Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i24 p) s) :
    At e b (i+4) mem ∧ b.regs.get .r10 = s.regs.get .r10 >>> (p.bits) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,limitStep p _ h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | contradiction | rfl
  · intro g hg; cases g <;> first | contradiction | rfl
private theorem mulExact (x y : Val) : (Value.imulPair .q x y).1 = x*y := by
  let z := Value.sval .q x * Value.sval .q y
  change BitVec.ofNat 64 ((z % (2^128 : Int)).toNat % 2^64) = _
  have mod64 (x : Val) : Value.sval .q x % 2^64 = (x.toNat : Int) := by
    have h := x.isLt
    simp only [Value.sval,uval_q,Size.bits]
    split <;> omega
  have h : (z % (2^128 : Int)).toNat % 2^64 = (x.toNat * y.toNat) % 2^64 := by
    apply Int.ofNat_inj.mp
    rw [Int.natCast_emod,Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)),Int.natCast_emod,
      Int.natCast_mul,Int.natCast_pow,show ((2 : Nat) : Int) = 2 from rfl,Int.emod_emod_of_dvd _ (by decide : (2:Int)^64 ∣ 2^128)]
    unfold z
    rw [Int.mul_emod (Value.sval .q x),mod64,mod64]
  rw [h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat,BitVec.toNat_mul,Nat.mod_mod]
private theorem i30Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i30 s) :
    At e b (i+7) mem ∧ b.regs.get .r10 = s.regs.get .rcx * addr 192 ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i30,step_imulr .q .r10 _ (some (addr 192)) (show Live s from h.live) rfl rfl]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ _ hg _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Cpu.readOperand,getReg_q,Value.writeView,Regs.get_set_same,mulExact,trunc_q]
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i37Step {s : Cpu} (h : s.ms = none) :
    X86.step i37 s = ((s.setFlags (Flags.add .q (s.regs.get .rax) (s.regs.get .r10) s.flags)).setReg .q .rax (s.regs.get .rax + s.regs.get .r10)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i37,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i37Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i37 s) :
    At e b (i+3) mem ∧ b.regs.get .rax = (s.regs.get .rax + s.regs.get .r10) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i37Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | contradiction
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i40Step {s : Cpu} (h : s.ms = none) :
    X86.step i40 s = ((s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.regs.get .rax) s.flags)).setReg .q .rdx (s.regs.get .rdx - s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i40,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i40Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i40 s) :
    At e b (i+3) mem ∧ b.regs.get .rdx = (s.regs.get .rdx - s.regs.get .rax) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i40Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i58Step {s : Cpu} (h : s.ms = none) :
    X86.step i58 s = ((s.setFlags (Flags.add .q (s.regs.get .rcx) (1) s.flags)).setReg .q .rcx (s.regs.get .rcx + 1)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i58,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i58Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i58 s) :
    At e b (i+4) mem ∧ b.regs.get .rcx = (s.regs.get .rcx + 1) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i58Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hj rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i80Step {s : Cpu} (h : s.ms = none) :
    X86.step i80 s = ((s.setFlags (Flags.add .q (s.regs.get .rdx) (1) s.flags)).setReg .q .rdx (s.regs.get .rdx + 1)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i80,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i80Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i80 s) :
    At e b (i+4) mem ∧ b.regs.get .rdx = (s.regs.get .rdx + 1) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i80Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i100Step {s : Cpu} (h : s.ms = none) :
    X86.step i100 s = ((s.setFlags (Flags.add .q (s.regs.get .rdi) (s.regs.get .rax) s.flags)).setReg .q .rdi (s.regs.get .rdi + s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i100,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i100Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i100 s) :
    At e b (i+3) mem ∧ b.regs.get .rdi = (s.regs.get .rdi + s.regs.get .rax) ∧
      ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  rw [hb,i100Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrdi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i52Step {s : Cpu} (h : s.ms = none) :
    X86.step i52 s =
      (s.setReg .d .rax (1#64)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i52,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i52Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i52 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (1#64) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i52Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | contradiction
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i103Step {s : Cpu} (h : s.ms = none) :
    X86.step i103 s =
      (s.setReg .d .rcx (184#64)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i103,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i103Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i103 s) :
    At e b (i+5) mem ∧ b.regs.get .rcx = (184#64) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i103Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | contradiction
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i43Step {s : Cpu} (h : s.ms = none) :
    X86.step i43 s = (s.setFlags (Flags.sub .q (s.regs.get .rdx) 192 s.flags)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i43,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i43Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i43 s) :
    At e b (i+7) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rdx) 192 s.flags)).flags := by
  rw [hb,i43Step h.live]
  exact ⟨h.same (len := 7) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩
private theorem jump28 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 28 e.cpu.mem) (ht : t = step i28 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 52 else 30) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 30 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (22) = e.base + addr 52 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (22)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨52,by rw [bodySize];cases shape a <;> decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 52 else e.base+addr 30} := by
    rw [ht,i28,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump50 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 50 e.cpu.mem) (ht : t = step i50 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ae s.flags = decide P) :
    At e t (if P then 58 else 52) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 52 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (6) = e.base + addr 58 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (6)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨58,by rw [bodySize];cases shape a <;> decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 58 else e.base+addr 52} := by
    rw [ht,i50,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump84 {e : Env} {s t : Cpu} {a : Args}
    (early : (shape a).first = true) (img : bytesLoaded (imageBytes (shape a)) e.base s.mem) {mem : Mem} (h : At e s 84 mem) (ht : t = step i84 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 100 else 86) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 86 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (14) = e.base + addr 100 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (14)) = true := by
    rw [jump]
    exact ((img).2 ⟨100,by rw [bodySize];unfold lengthOf cut;rw [ite_eq_left early];decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 100 else e.base+addr 86} := by
    rw [ht,i84,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem i113Step {s : Cpu} (h : s.ms = none) :
    X86.step zeroStatus s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,zeroStatus,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i113Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = (0) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i113Step h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | contradiction
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem step_i108_iter (s : Cpu) (live : s.ms = none)
    (nz : s.regs.get .rcx ≠ 0) (df : s.flags.df = false) :
    X86.step i108 s =
      { s with
        regs := ((s.regs.set .rsi (s.regs.get .rsi + 1#64)).set .rdi (s.regs.get .rdi + 1#64)).set .rcx
          (s.regs.get .rcx - 1#64)
        mem := s.mem.writeSize .b (s.regs.get .rdi) (s.mem.readSize .b (s.regs.get .rsi)) } := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, live]
  have nz' : (s.regs.get .rcx == 0#64) = false := beq_false_of_ne nz
  simp (config := {decide := true}) [X86.step, hstop, nz',
    stringIter, RepPrefix.terminates, df, Cpu.readMem, Cpu.writeMem, Cpu.setReg, Cpu.setRip,
    Value.writeView, Size.bytes]

private theorem step_i108_done (s : Cpu) (live : s.ms = none) (z : s.regs.get .rcx = 0) :
    X86.step i108 s = { s with rip := s.rip + 2#64 } := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, live]
  have z' : (s.regs.get .rcx == 0#64) = true := beq_iff_eq.mpr z
  simp (config := {decide := true}) [X86.step, hstop, z', Cpu.setRip]

private theorem write_b_read_same (mem : Mem) (a : Val) (v : BitVec 8) :
    (mem.writeSize .b a (v.zeroExtend 64)).read a = v := by
  simp only [Mem.writeSize, Mem.writeN, Size.bytes, Mem.read_write_same]
  apply BitVec.eq_of_toNat_eq
  simp

private theorem write_b_read_ne (mem : Mem) (a p v : Val) (hne : p ≠ a) :
    (mem.writeSize .b a v).read p = mem.read p := by
  simp only [Mem.writeSize, Mem.writeN, Size.bytes]
  exact Mem.read_write_ne mem a p (v.setWidth 8) hne

private theorem bytesLoaded_write_b {bytes : ByteArray} {base : Val} {mem : Mem}
    (hload : bytesLoaded bytes base mem) (a v : Val)
    (hnc : ¬((a - base).toNat < bytes.size)) :
    bytesLoaded bytes base (mem.writeSize .b a v) := by
  refine ⟨hload.1, fun k => ⟨(hload.2 k).1, ?_⟩⟩
  have hne : base + BitVec.ofNat 64 k.val ≠ a := by
    intro heq
    apply hnc
    rw [← heq, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := k.isLt; omega)]
    exact k.isLt
  rw [write_b_read_ne mem a _ v hne]
  exact (hload.2 k).2

private theorem i62Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i62 p) s = (s.writeMem .q (s.regs.get .rdi + addr (head p+8)) (s.regs.get .rcx)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i62,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i93Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i93 p) s = (s.writeMem .q (s.regs.get .rdi + addr (head p-48)) (s.regs.get .rdx)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i93,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i110Step {s : Cpu} (h : s.ms = none) :
    X86.step i110 s = (s.writeMem .q (s.regs.get .rdi + addr (0)) (s.regs.get .r11)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i110,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i115Step {s : Cpu} (h : s.ms = none) :
    X86.step i115 s = (s.writeMem .q (s.regs.get .r8 + addr (0)) (s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i115,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem fetch73 (p : Shape) (early : p.first = true) : instrAt p 73 = some (i73 p) := by
  cases p <;> first | rfl | contradiction
private theorem bound73 (p : Shape) (early : p.first = true) : 73 + (i73 p).len ≤ lengthOf p := by
  cases p <;> first | decide | contradiction

private theorem fetch80 (p : Shape) (early : p.first = true) : instrAt p 80 = some i80 := by
  cases p <;> first | rfl | contradiction
private theorem bound80 (p : Shape) (early : p.first = true) : 80 + i80.len ≤ lengthOf p := by
  cases p <;> first | decide | contradiction

private theorem fetch84 (p : Shape) (early : p.first = true) : instrAt p 84 = some i84 := by
  cases p <;> first | rfl | contradiction
private theorem bound84 (p : Shape) (early : p.first = true) : 84 + i84.len ≤ lengthOf p := by
  cases p <;> first | decide | contradiction

private theorem fetch86 (p : Shape) (early : p.first = true) : instrAt p 86 = some i86 := by
  cases p <;> first | rfl | contradiction
private theorem bound86 (p : Shape) (early : p.first = true) : 86 + i86.len ≤ lengthOf p := by
  cases p <;> first | decide | contradiction

private theorem fetch93 (p : Shape) (early : p.first = true) : instrAt p 93 = some (i93 p) := by
  cases p <;> first | rfl | contradiction
private theorem bound93 (p : Shape) (early : p.first = true) : 93 + (i93 p).len ≤ lengthOf p := by
  cases p <;> first | decide | contradiction
def returnData (e : Env) : List DataAccess := [⟨false,e.cpu.regs.get .rsp,8⟩]


def loopLog (e : Env) (a : Args) : Nat → Log
  | 0 => [(e.base+addr (cut (shape a)+8),i108),(e.base+addr (cut (shape a)+10),i110),
      (e.base+addr (cut (shape a)+13),zeroStatus),(e.base+addr (cut (shape a)+15),i115),
      (e.base+addr (cut (shape a)+18),returnInstr)]
  | n+1 => (e.base+addr (cut (shape a)+8),i108)::loopLog e a n

def loopData (e : Env) (a : Args) (k : Nat) : Nat → List DataAccess
  | 0 => ⟨true,addr (prev a+184),8⟩ :: ⟨true,addr a.out,8⟩ :: returnData e
  | n+1 => ⟨false,addr (a.deposit+k),1⟩ :: ⟨true,addr (prev a+k),1⟩ :: loopData e a (k+1) n
private theorem preserveImage {e : Env} {m : Memory} {a : Args} {x : Nat} (ha : admitted e m a)
    (he : Entry m a) {b : Mem} (hload : bytesLoaded (imageBytes (shape a)) e.base b)
    (h : Mutable a x 1) (v : Val) :
    bytesLoaded (imageBytes (shape a)) e.base (b.writeSize .b (addr x) v) := by
  apply bytesLoaded_write_b hload
  intro hlt
  have hw : spec.writable m a (addr x) := by
    apply h.wr
    have := h.fits he
    unfold Fits at this
    unfold Within
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  apply ha.2.dataApart _ hw
  unfold Contract.code
  rw [ha.1.size]
  exact hlt


private theorem finishCopy {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hit : sufficient a)
    (s110 : Cpu) (H110 : At e s110 (cut (shape a)+10) s110.mem)
    (img110 : bytesLoaded (imageBytes (shape a)) e.base s110.mem)
    (dst : s110.regs.get .rdi = addr (prev a+184))
    (sl : s110.regs.get .r11 = addr (slot m a))
    (out : s110.regs.get .r8 = addr a.out)
    (pref : Prefix m a 184 (expected m a) s110.mem.read) :
    Runs e m a s110 (loopLog e a 0).tail (loopData e a 184 0) := by
  have hb := bounds he hit
  have dest := prevInside hb (i := 184) (n := 8) (by decide)
  obtain ⟨s113,eq110⟩ : ∃ t, t = step i110 s110 := ⟨_,rfl⟩
  have loc110 : s110.regs.get .rdi + addr (0) = addr (prev a+184) := by rw [dst];exact BitVec.add_zero _
  have obs110 : accessOf i110 s110 = [⟨true,addr (prev a+184),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i110,Ea.addr,Ea.offset] <;> simpa [addr] using loc110
  have val110 : s110.regs.get .r11 = addr (slot m a) := by exact sl
  have regs110 : s113.regs = s110.regs := by rw [eq110,i110Step H110.live];rfl
  have H113 : At e s113 (cut (shape a)+13) s113.mem := by
    rw [eq110,i110Step H110.live]
    exact ⟨H110.live,by rw [Cpu.setRip_rip,H110.pc,BitVec.add_assoc];cases shape a <;> rfl,rfl,H110.regs,H110.direction,H110.fp⟩
  have mem110 : s113.mem = s110.mem.writeSize .q (addr (prev a+184)) (addr (slot m a)) := by
    rw [eq110,i110Step H110.live,loc110,val110];rfl
  obtain ⟨img113,w110⟩ := write ha img110 (prev a+184) (slot m a) (dest.fits he)
    (ProcessDepositRequest.u64At_lt ..) (dest.wr)
  rw [← mem110] at img113 w110
  obtain ⟨s115,eq113⟩ : ∃ t, t = step zeroStatus s113 := ⟨_,rfl⟩
  obtain ⟨H115,set113,keep113⟩ := i113Write H113 eq113
  have img115 : bytesLoaded (imageBytes (shape a)) e.base s115.mem := by rw [H115.memory];exact img113
  obtain ⟨s118,eq115⟩ : ∃ t, t = step i115 s115 := ⟨_,rfl⟩
  have loc115 : s115.regs.get .r8 + addr (0) = addr (a.out) := by rw [keep113 _ (by decide),regs110,out];exact BitVec.add_zero _
  have obs115 : accessOf i115 s115 = [⟨true,addr (a.out),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i115,Ea.addr,Ea.offset] <;> simpa [addr] using loc115
  have val115 : s115.regs.get .rax = addr (0) := by exact set113
  have regs115 : s118.regs = s115.regs := by rw [eq115,i115Step H115.live];rfl
  have H118 : At e s118 (cut (shape a)+18) s118.mem := by
    rw [eq115,i115Step H115.live]
    exact ⟨H115.live,by rw [Cpu.setRip_rip,H115.pc,BitVec.add_assoc];cases shape a <;> rfl,rfl,H115.regs,H115.direction,H115.fp⟩
  have mem115 : s118.mem = s115.mem.writeSize .q (addr (a.out)) (addr (0)) := by
    rw [eq115,i115Step H115.live,loc115,val115];rfl
  obtain ⟨img118,w115⟩ := write ha img115 (a.out) (0) (he.outFits)
    (by decide) (fun _ hq => Or.inl hq)
  rw [← mem115] at img118 w115
  have ok : Post m a (s118.regs.get .rax).toNat s118.mem.read := by
    rw [regs115,val115]
    rw [H115.memory] at w115
    exact (pref.putSlot hb w110).finish he hit w115
  have rest := done he ha (cut (shape a)+18) (by cases shape a <;> rfl) (by cases shape a <;> decide) _ H118 img118 ok
  have run115 := prepend ha H115 img115 (op := i115) (by cases shape a <;> rfl) (by cases shape a <;> decide) eq115 rfl rfl rfl obs115 rest
  have run113 := prepend ha H113 img113 (op := zeroStatus) (by cases shape a <;> rfl) (by cases shape a <;> decide) eq113 rfl rfl rfl (items := []) rfl run115
  have run110 := prepend ha H110 img110 (op := i110) (by cases shape a <;> rfl) (by cases shape a <;> decide) eq110 rfl rfl rfl obs110 run113
  exact run110
private theorem copyLoop {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hit : sufficient a) (rem k : Nat) (hsum : rem+k = 184)
    (s : Cpu) (h : At e s (cut (shape a)+8) s.mem)
    (hrcx : s.regs.get .rcx = addr rem) (hrdi : s.regs.get .rdi = addr (prev a+k))
    (hrsi : s.regs.get .rsi = addr (a.deposit+k))
    (hload : bytesLoaded (imageBytes (shape a)) e.base s.mem)
    (sl : s.regs.get .r11 = addr (slot m a)) (out : s.regs.get .r8 = addr a.out)
    (pref : Prefix m a k (expected m a) s.mem.read) :
    Runs e m a s (loopLog e a rem) (loopData e a k rem) := by
  have lim := bounds he hit
  induction rem generalizing k s with
  | zero =>
    have hk : k = 184 := by omega
    have hz : s.regs.get .rcx = 0 := hrcx
    have data : accessOf i108 s = [] := by simp [accessOf,dataAccesses,hz]
    let t := {s with rip := s.rip + 2#64}
    have ht : t = step i108 s := (step_i108_done s h.live hz).symm
    have H : At e t (cut (shape a)+10) s.mem := h.same (len := 2) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl
    subst k
    have ret := finishCopy he ha hit t H hload hrdi sl out pref
    exact prepend ha h hload (op := i108) (by cases shape a <;> rfl) (by cases shape a <;> decide) ht rfl rfl rfl data ret
  | succ rem ih =>
    have hms := h.live
    have hdf := h.direction
    have hrip := h.pc
    have hk_lt : k < 184 := by omega
    have hrem_lt : rem + 1 < 2 ^ 64 := by omega
    have hnz : s.regs.get .rcx ≠ 0 := by
      rw [hrcx]
      intro heq
      have ht := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt] at ht
    have hstep := step_i108_iter s hms hnz hdf
    let s1 := X86.step i108 s
    have hs1_ms : s1.ms = none := by dsimp [s1]; rw [hstep]; exact hms
    have hs1_rip : s1.rip = e.base + addr (cut (shape a)+8) := by dsimp [s1]; rw [hstep]; exact hrip
    have hs1_df : s1.flags = s.flags := by dsimp [s1]; rw [hstep]
    have hs1_rcx : s1.regs.get .rcx = BitVec.ofNat 64 rem := by
      dsimp [s1]; rw [hstep]; simp only [regs_set_same, hrcx]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hrem_lt, Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64)]
      omega
    have hs1_rsi : s1.regs.get .rsi = addr (a.deposit + (k + 1)) := by
      dsimp [s1]; rw [hstep]
      rw [regs_set_ne _ .rcx .rsi (by decide), regs_set_ne _ .rdi .rsi (by decide),
        regs_set_same, hrsi]
      change BitVec.ofNat 64 (a.deposit + k) + BitVec.ofNat 64 1 = BitVec.ofNat 64 (a.deposit + (k + 1))
      rw [← BitVec.ofNat_add, Nat.add_assoc]
    have hs1_rdi : s1.regs.get .rdi = addr (prev a + (k + 1)) := by
      dsimp [s1]; rw [hstep]
      rw [regs_set_ne _ .rcx .rdi (by decide), regs_set_same, hrdi]
      change BitVec.ofNat 64 (prev a + k) + BitVec.ofNat 64 1 = BitVec.ofNat 64 (prev a + (k + 1))
      rw [← BitVec.ofNat_add, Nat.add_assoc]
    have inside : Mutable a (prev a+k) 1 := prevInside lim (by omega)
    have src : s.mem.read (addr (a.deposit+k)) = m (addr (a.deposit+k)) := by
      exact pref.source lim (by omega) (by omega)
    have hread_src : s.mem.readSize .b (s.regs.get .rsi) = (m (addr (a.deposit + k))).zeroExtend 64 := by
      rw [hrsi]
      simp only [Mem.readSize, Size.bytes, Mem.readN]
      rw [src]
      simp [BitVec.zeroExtend]
    have hs1_mem_eq : s1.mem = s.mem.writeSize .b (addr (prev a + k)) ((m (addr (a.deposit + k))).zeroExtend 64) := by
      dsimp [s1]; rw [hstep, hrdi, hread_src]
    have hs1 : At e s1 (cut (shape a)+8) s1.mem := by
      refine ⟨hs1_ms,hs1_rip,rfl,?_,hs1_df ▸ hdf,?_⟩
      · intro g h0 h9 hd h8 h10 hsi hc hx h11
        dsimp [s1];rw [hstep]
        rw [regs_set_ne _ .rcx g hc.symm,regs_set_ne _ .rdi g hd.symm,regs_set_ne _ .rsi g hsi.symm]
        exact h.regs g h0 h9 hd h8 h10 hsi hc hx h11
      · dsimp [s1];rw [hstep];exact h.fp
    have next : Prefix m a (k+1) (expected m a) s1.mem.read := by
      apply pref.copy lim (by omega)
      · intro x hx
        have : x = 0 := by omega
        subst x
        simp only [Nat.add_zero,hs1_mem_eq,write_b_read_same]
      · intro q hq
        rw [hs1_mem_eq]
        apply write_b_read_ne
        intro eq
        have := inside.fits he
        unfold Fits at this
        apply hq
        unfold Within
        rw [eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
        omega
    have tail := ih (k+1) (by omega) s1 hs1 hs1_rcx hs1_rdi hs1_rsi
      (by rw [hs1_mem_eq];exact preserveImage ha he hload inside _)
      (by dsimp [s1];rw [hstep];exact sl) (by dsimp [s1];rw [hstep];exact out) next
    have data : accessOf i108 s =
        ([⟨false,addr (a.deposit+k),1⟩,⟨true,addr (prev a+k),1⟩] : List DataAccess) := by
      simp [accessOf,dataAccesses,hrsi,hrdi,Size.bytes,show (s.regs.get .rcx = 0#64) ↔ False from iff_false_intro hnz]
    exact prepend ha h hload (op := i108) (by cases shape a <;> rfl) (by cases shape a <;> decide)
      (show s1 = _ from rfl) rfl rfl rfl data tail


def copyLog (e : Env) (a : Args) : Log :=
  (e.base+addr (cut (shape a)),i100) :: (e.base+addr (cut (shape a)+3),i103) :: loopLog e a 184

def indexLog (e : Env) (m : Memory) (a : Args) : Log :=
  if (shape a).first then (e.base+addr 73,(i73 (shape a))) :: (e.base+addr 80,i80) :: (e.base+addr 84,i84) ::
    (if prior m a = 2^64-1 then (e.base+addr 86,i86) :: (e.base+addr 93,(i93 (shape a))) :: copyLog e a else copyLog e a)
  else copyLog e a

def indexData (e : Env) (m : Memory) (a : Args) :=
  if (shape a).first then ⟨false,addr (indexPtr a),8⟩ ::
    (if prior m a = 2^64-1 then ⟨false,addr (a.deposit+184),8⟩ ::
      ⟨true,addr (indexPtr a),8⟩ :: loopData e a 0 184 else loopData e a 0 184)
  else loopData e a 0 184

def missLog (e : Env) : Log := (e.base+addr 52,i52) :: (e.base+addr 57,returnInstr) :: []

def commitLog (e : Env) (m : Memory) (a : Args) :=
  (e.base+addr 58,i58) :: (e.base+addr 62,(i62 (shape a))) :: (e.base+addr 69,i69) :: indexLog e m a

def roomLog (e : Env) (m : Memory) (a : Args) :=
  (e.base+addr 30,i30) :: (e.base+addr 37,i37) :: (e.base+addr 40,i40) :: (e.base+addr 43,i43) :: (e.base+addr 50,i50) ::
    if 192 ≤ room a then commitLog e m a else missLog e

def trace (e : Env) (m : Memory) (a : Args) :=
  (e.base+addr 0,(i0 (shape a))) :: (e.base+addr 7,(i7 (shape a))) :: (e.base+addr 14,(i14 (shape a))) :: (e.base+addr 21,i21) :: (e.base+addr 24,(i24 (shape a))) :: (e.base+addr 28,i28) ::
    if a.count >>> (shape a).bits = 0 then roomLog e m a else missLog e

def commitData (e : Env) (m : Memory) (a : Args) :=
  ⟨true,addr (prevCount a),8⟩ :: ⟨false,addr (a.state+48),8⟩ :: indexData e m a

def accesses (e : Env) (m : Memory) (a : Args) :=
  ⟨false,addr (base a),8⟩ :: ⟨false,addr (prevCount a),8⟩ :: ⟨false,addr (base a+16),8⟩ ::
    if sufficient a then commitData e m a else returnData e

private theorem copy {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hit : sufficient a) (s100 : Cpu) (H100 : At e s100 (cut (shape a)+0) s100.mem)
    (state : s100.regs.get .rdi = addr (a.state))
    (src : s100.regs.get .rsi = addr (a.deposit))
    (out : s100.regs.get .r8 = addr (a.out))
    (dst : s100.regs.get .rax = addr (destOff a))
    (sl : s100.regs.get .r11 = addr (slot m a))
    (img100 : bytesLoaded (imageBytes (shape a)) e.base s100.mem)
    (pref : Prefix m a 0 (expected m a) s100.mem.read)
    : Runs e m a s100 (copyLog e a) (loopData e a 0 184) := by
  obtain ⟨s103,eq100⟩ : ∃ t, t = step i100 s100 := ⟨_,rfl⟩
  obtain ⟨H103,set100,keep100⟩ := i100Write H100 eq100
  have img103 : bytesLoaded (imageBytes (shape a)) e.base s103.mem := by rw [H103.memory];exact img100
  obtain ⟨s108,eq103⟩ : ∃ t, t = step i103 s103 := ⟨_,rfl⟩
  obtain ⟨H108,set103,keep103⟩ := i103Write H103 eq103
  have tail : Runs e m a s108 (loopLog e a 184) (loopData e a 0 184) := by
    apply copyLoop he ha hit 184 0 rfl s108 (by rw [H108.memory];exact H108) set103
    · rw [keep103 _ (by decide),set100,state,dst,← BitVec.ofNat_add];rfl
    · rw [keep103 _ (by decide),keep100 _ (by decide),src,Nat.add_zero]
    · rw [H108.memory];exact img100
    · rw [keep103 _ (by decide),keep100 _ (by decide),sl]
    · rw [keep103 _ (by decide),keep100 _ (by decide),out]
    · rw [H108.memory];exact pref
  have rest := tail
  have run103 := prepend ha H103 img103 (op := i103) (by cases shape a <;> rfl) (by cases shape a <;> decide) eq103 rfl rfl rfl (items := []) rfl rest
  have run100 := prepend ha H100 img100 (op := i100) (by cases shape a <;> rfl) (by cases shape a <;> decide) eq100 rfl rfl rfl (items := []) rfl run103
  exact run100

private theorem indexStep {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hit : sufficient a) (s73 : Cpu) (H73 : At e s73 73 s73.mem)
    (state : s73.regs.get .rdi = addr (a.state))
    (src : s73.regs.get .rsi = addr (a.deposit))
    (out : s73.regs.get .r8 = addr (a.out))
    (dst : s73.regs.get .rax = addr (destOff a))
    (sl : s73.regs.get .r11 = addr (slot m a))
    (img73 : bytesLoaded (imageBytes (shape a)) e.base s73.mem)
    (pref : Prefix m a 0 (prior m a) s73.mem.read)
    : Runs e m a s73 (indexLog e m a) (indexData e m a) := by
  unfold indexLog indexData
  have hb := bounds he hit
  have lim := limits he
  by_cases early : (shape a).first = true
  case neg =>
    rw [ite_eq_right early,ite_eq_right early]
    apply copy he ha hit _ _ state src out dst sl img73 (pref.skipIndex (fun z => early z.1))
    simpa [cut,early] using H73
  rw [ite_eq_left early,ite_eq_left early]
  have fin : cut (shape a) = 100 := by simp [cut,early]
  have idx : Mutable a (indexPtr a) 8 := fixedInside he (by unfold indexPtr base;omega)
  obtain ⟨s80,eq73⟩ : ∃ t, t = step (i73 (shape a)) s73 := ⟨_,rfl⟩
  obtain ⟨H80,set73,keep73⟩ := i73Write (shape a) H73 eq73
  have loc73 : s73.regs.get .rdi + addr (head (shape a)-48) = addr (indexPtr a) := by rw [state,← BitVec.ofNat_add];rfl
  have obs73 : accessOf (i73 (shape a)) s73 = [⟨false,addr (indexPtr a),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i73,Ea.addr,Ea.offset] <;> simpa [addr] using loc73
  have saved : s80.regs.get .rdx = addr (prior m a) := by
    rw [set73,loc73,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (idx.fits he)]
    exact congrArg addr (pref.idx.2)
  have img80 : bytesLoaded (imageBytes (shape a)) e.base s80.mem := by rw [H80.memory];exact img73
  obtain ⟨s84,eq80⟩ : ∃ t, t = step i80 s80 := ⟨_,rfl⟩
  obtain ⟨H84,set80,keep80⟩ := i80Write H80 eq80
  have img84 : bytesLoaded (imageBytes (shape a)) e.base s84.mem := by rw [H84.memory];exact img73
  obtain ⟨s86,eq84⟩ : ∃ t, t = step i84 s84 := ⟨_,rfl⟩
  have test : Cc.eval .ne s84.flags = decide (prior m a ≠ 2^64-1) := by
    rw [eq80,i80Step H80.live]
    simp only [Cpu.setRip,Cpu.setReg,Cpu.setFlags,Cc.eval,Flags.add,Flags.fromResult,Value.isZero,
      Flags.addResult,trunc_q,saved]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',beq_eq_false_iff_ne,decide_eq_true_eq]
    exact not_congr (wrap _ (ProcessDepositRequest.u64At_lt ..))
  obtain ⟨H86,regs84⟩ := jump84 early img84 H84 eq84 _ test
  by_cases eq : prior m a = 2^64-1
  case neg =>
    rw [ite_eq_right eq,ite_eq_right eq]
    rw [ite_eq_left eq,← fin] at H86
    have tail : Runs e m a s86 (copyLog e a) (loopData e a 0 184) := by
      apply copy he ha hit s86 (by rw [H86.memory];exact H86)
      · rw [regs84, keep80 .rdi (by decide), keep73 .rdi (by decide), state]
      · rw [regs84, keep80 .rsi (by decide), keep73 .rsi (by decide), src]
      · rw [regs84, keep80 .r8 (by decide), keep73 .r8 (by decide), out]
      · rw [regs84, keep80 .rax (by decide), keep73 .rax (by decide), dst]
      · rw [regs84, keep80 .r11 (by decide), keep73 .r11 (by decide), sl]
      · rw [H86.memory];exact img73
      · rw [H86.memory];exact pref.skipIndex (fun z => eq z.2)
    have rest := tail
    have run84 := prepend ha H84 img84 (op := i84) (fetch84 _ early) (bound84 _ early) eq84 rfl rfl rfl (items := []) rfl rest
    have run80 := prepend ha H80 img80 (op := i80) (fetch80 _ early) (bound80 _ early) eq80 rfl rfl rfl (items := []) rfl run84
    have run73 := prepend ha H73 img73 (op := (i73 (shape a))) (fetch73 _ early) (bound73 _ early) eq73 rfl rfl rfl obs73 run80
    exact run73
  rw [ite_eq_left eq,ite_eq_left eq]
  rw [ite_eq_right (fun h => h eq)] at H86
  have dep := currInside a (i := 184) (n := 8) (by decide)
  have indexWord : u64At s86.mem.read (a.deposit+184) = index m a := by
    rw [H86.memory]
    apply GetMaxPayloadGasLimit.u64At_congr
    intro x hx
    rw [Nat.add_assoc]
    exact pref.source hb (by decide) (by omega)
  have img86 : bytesLoaded (imageBytes (shape a)) e.base s86.mem := by rw [H86.memory];exact img73
  obtain ⟨s93,eq86⟩ : ∃ t, t = step i86 s86 := ⟨_,rfl⟩
  obtain ⟨H93,set86,keep86⟩ := i86Write H86 eq86
  have loc86 : s86.regs.get .rsi + addr (184) = addr (a.deposit+184) := by rw [regs84, keep80 .rsi (by decide), keep73 .rsi (by decide), src,← BitVec.ofNat_add]
  have obs86 : accessOf i86 s86 = [⟨false,addr (a.deposit+184),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i86,Ea.addr,Ea.offset] <;> simpa [addr] using loc86
  have ix : s93.regs.get .rdx = addr (index m a) := by
    rw [set86,loc86,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (dep.fits he)]
    exact congrArg addr (indexWord)
  have img93 : bytesLoaded (imageBytes (shape a)) e.base s93.mem := by rw [H93.memory];exact img73
  obtain ⟨s100,eq93⟩ : ∃ t, t = step (i93 (shape a)) s93 := ⟨_,rfl⟩
  have loc93 : s93.regs.get .rdi + addr (head (shape a)-48) = addr (indexPtr a) := by rw [keep86 .rdi (by decide), regs84, keep80 .rdi (by decide), keep73 .rdi (by decide), state,← BitVec.ofNat_add];rfl
  have obs93 : accessOf (i93 (shape a)) s93 = [⟨true,addr (indexPtr a),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i93,Ea.addr,Ea.offset] <;> simpa [addr] using loc93
  have val93 : s93.regs.get .rdx = addr (index m a) := by exact ix
  have regs93 : s100.regs = s93.regs := by rw [eq93,i93Step _ H93.live];rfl
  have H100 : At e s100 100 s100.mem := by
    rw [eq93,i93Step _ H93.live]
    exact ⟨H93.live,by rw [Cpu.setRip_rip,H93.pc,BitVec.add_assoc];cases shape a <;> rfl,rfl,H93.regs,H93.direction,H93.fp⟩
  have mem93 : s100.mem = s93.mem.writeSize .q (addr (indexPtr a)) (addr (index m a)) := by
    rw [eq93,i93Step _ H93.live,loc93,val93];rfl
  obtain ⟨img100,w93⟩ := write ha img93 (indexPtr a) (index m a) (idx.fits he)
    (ProcessDepositRequest.u64At_lt ..) (idx.wr)
  rw [← mem93] at img100 w93
  rw [H93.memory] at w93
  rw [← fin] at H100
  have tail : Runs e m a s100 (copyLog e a) (loopData e a 0 184) := by
    apply copy he ha hit _ H100 _ _ _ _ _ img100 (pref.updateIndex hb (by decide) ⟨early,eq⟩ w93)
    · rw [regs93, keep86 .rdi (by decide), regs84, keep80 .rdi (by decide), keep73 .rdi (by decide), state]
    · rw [regs93, keep86 .rsi (by decide), regs84, keep80 .rsi (by decide), keep73 .rsi (by decide), src]
    · rw [regs93, keep86 .r8 (by decide), regs84, keep80 .r8 (by decide), keep73 .r8 (by decide), out]
    · rw [regs93, keep86 .rax (by decide), regs84, keep80 .rax (by decide), keep73 .rax (by decide), dst]
    · rw [regs93, keep86 .r11 (by decide), regs84, keep80 .r11 (by decide), keep73 .r11 (by decide), sl]
  have rest := tail
  have run93 := prepend ha H93 img93 (op := (i93 (shape a))) (fetch93 _ early) (bound93 _ early) eq93 rfl rfl rfl obs93 rest
  have run86 := prepend ha H86 img86 (op := i86) (fetch86 _ early) (bound86 _ early) eq86 rfl rfl rfl obs86 run93
  have run84 := prepend ha H84 img84 (op := i84) (fetch84 _ early) (bound84 _ early) eq84 rfl rfl rfl (items := []) rfl run86
  have run80 := prepend ha H80 img80 (op := i80) (fetch80 _ early) (bound80 _ early) eq80 rfl rfl rfl (items := []) rfl run84
  have run73 := prepend ha H73 img73 (op := (i73 (shape a))) (fetch73 _ early) (bound73 _ early) eq73 rfl rfl rfl obs73 run80
  exact run73

private theorem commit {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hit : sufficient a) (s58 : Cpu) (H58 : At e s58 58 e.cpu.mem)
    (state : s58.regs.get .rdi = addr (a.state))
    (src : s58.regs.get .rsi = addr (a.deposit))
    (out : s58.regs.get .r8 = addr (a.out))
    (dst : s58.regs.get .rax = addr (destOff a))
    (nc : s58.regs.get .rcx = addr (a.count))
    : Runs e m a s58 (commitLog e m a) (commitData e m a) := by
  obtain ⟨s62,eq58⟩ : ∃ t, t = step i58 s58 := ⟨_,rfl⟩
  obtain ⟨H62,set58,keep58⟩ := i58Write H58 eq58
  have lim := limits he
  have inside : Mutable a (prevCount a) 8 := fixedInside he (by unfold prevCount base;omega)
  have img62 := loaded ha H62
  obtain ⟨s69,eq62⟩ : ∃ t, t = step (i62 (shape a)) s62 := ⟨_,rfl⟩
  have loc62 : s62.regs.get .rdi + addr (head (shape a)+8) = addr (prevCount a) := by rw [keep58 _ (by decide),state,← BitVec.ofNat_add];unfold prevCount base;rw [Nat.add_assoc]
  have obs62 : accessOf (i62 (shape a)) s62 = [⟨true,addr (prevCount a),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i62,Ea.addr,Ea.offset] <;> simpa [addr] using loc62
  have val62 : s62.regs.get .rcx = addr (a.count+1) := by rw [set58,nc];exact (BitVec.ofNat_add (n := 64) a.count 1).symm
  have regs62 : s69.regs = s62.regs := by rw [eq62,i62Step _ H62.live];rfl
  have H69 : At e s69 69 s69.mem := by
    rw [eq62,i62Step _ H62.live]
    exact ⟨H62.live,by rw [Cpu.setRip_rip,H62.pc,BitVec.add_assoc];cases shape a <;> rfl,rfl,H62.regs,H62.direction,H62.fp⟩
  have mem62 : s69.mem = s62.mem.writeSize .q (addr (prevCount a)) (addr (a.count+1)) := by
    rw [eq62,i62Step _ H62.live,loc62,val62];rfl
  obtain ⟨img69,w62⟩ := write ha img62 (prevCount a) (a.count+1) (inside.fits he)
    (by omega) (inside.wr)
  rw [← mem62] at img69 w62
  rw [H62.memory,show e.cpu.mem.read = m from funext ha.2.memory] at w62
  have pref := start (bounds he hit) w62
  have stateSlot : Inside a (a.state+48) 8 := (fixedInside he (by unfold base;omega)).inside
  obtain ⟨s73,eq69⟩ : ∃ t, t = step i69 s69 := ⟨_,rfl⟩
  obtain ⟨H73,set69,keep69⟩ := i69Write H69 eq69
  have loc69 : s69.regs.get .rdi + addr (48) = addr (a.state+48) := by rw [regs62, keep58 .rdi (by decide), state,← BitVec.ofNat_add]
  have obs69 : accessOf i69 s69 = [⟨false,addr (a.state+48),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i69,Ea.addr,Ea.offset] <;> simpa [addr] using loc69
  have sl : s73.regs.get .r11 = addr (slot m a) := by
    rw [set69,loc69,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (stateSlot.fits he)]
    exact congrArg addr (pref.slotWord (bounds he hit) (by decide))
  have tail : Runs e m a s73 (indexLog e m a) (indexData e m a) := by
    refine indexStep he ha hit s73 (by rw [H73.memory];exact H73) ?_ ?_ ?_ ?_ sl ?_ ?_
    · rw [keep69 .rdi (by decide), regs62, keep58 .rdi (by decide), state]
    · rw [keep69 .rsi (by decide), regs62, keep58 .rsi (by decide), src]
    · rw [keep69 .r8 (by decide), regs62, keep58 .r8 (by decide), out]
    · rw [keep69 .rax (by decide), regs62, keep58 .rax (by decide), dst]
    · rw [H73.memory];exact img69
    · rw [H73.memory];exact pref
  have rest := tail
  have run69 := prepend ha H69 img69 (op := i69) (by cases shape a <;> rfl) (by cases shape a <;> decide) eq69 rfl rfl rfl obs69 rest
  have run62 := prepend ha H62 img62 (op := (i62 (shape a))) (by cases shape a <;> rfl) (by cases shape a <;> decide) eq62 rfl rfl rfl obs62 run69
  have run58 := prepend ha H58 (loaded ha H58) (op := i58) (by cases shape a <;> rfl) (by cases shape a <;> decide) eq58 rfl rfl rfl (items := []) rfl run62
  exact run58
private theorem miss {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s52 : Cpu) (H52 : At e s52 52 e.cpu.mem) (miss : ¬sufficient a) :
    Runs e m a s52 (missLog e) (returnData e) := by
  obtain ⟨s57,eq52⟩ : ∃ t, t = step i52 s52 := ⟨_,rfl⟩
  obtain ⟨H57,set52,keep52⟩ := i52Write H52 eq52
  have ok : Post m a (s57.regs.get .rax).toNat e.cpu.mem.read := by
    rw [set52,show e.cpu.mem.read = m from funext ha.2.memory];exact postError miss
  have rest := done he ha 57 (by cases shape a <;> rfl) (by cases shape a <;> decide) s57 H57 (H57.memory ▸ loaded ha H57) ok
  have run52 := prepend ha H52 (loaded ha H52) (op := i52) (by cases shape a <;> rfl) (by cases shape a <;> decide) eq52 rfl rfl rfl (items := []) rfl rest
  exact run52
private theorem subNat {x y : Nat} (h : y ≤ x) : addr x - addr y = addr (x-y) := by
  have eq : addr (x-y) + addr y = addr x := by rw [← BitVec.ofNat_add,Nat.sub_add_cancel h]
  exact (congrArg (fun v => v - addr y) eq.symm).trans (BitVec.add_sub_cancel ..)

private theorem checkRoom {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (ok : a.count >>> (shape a).bits = 0) (s30 : Cpu) (H30 : At e s30 30 e.cpu.mem)
    (state : s30.regs.get .rdi = addr a.state)
    (src : s30.regs.get .rsi = addr a.deposit)
    (out : s30.regs.get .r8 = addr a.out)
    (pr : s30.regs.get .rax = addr a.start)
    (nc : s30.regs.get .rcx = addr a.count)
    (nxt : s30.regs.get .rdx = addr a.next) :
    Runs e m a s30 (roomLog e m a) (if sufficient a then commitData e m a else returnData e) := by
  have lim := limits he
  unfold roomLog
  obtain ⟨s37,eq30⟩ : ∃ t, t = step i30 s30 := ⟨_,rfl⟩
  obtain ⟨H37,set30,keep30⟩ := i30Write H30 eq30
  obtain ⟨s40,eq37⟩ : ∃ t, t = step i37 s37 := ⟨_,rfl⟩
  obtain ⟨H40,set37,keep37⟩ := i37Write H37 eq37
  obtain ⟨s43,eq40⟩ : ∃ t, t = step i40 s40 := ⟨_,rfl⟩
  obtain ⟨H43,set40,keep40⟩ := i40Write H40 eq40
  obtain ⟨s50,eq43⟩ : ∃ t, t = step i43 s43 := ⟨_,rfl⟩
  obtain ⟨H50,regs43,flags43⟩ := i43Write H43 eq43
  obtain ⟨s52,eq50⟩ : ∃ t, t = step i50 s50 := ⟨_,rfl⟩
  have dst : s40.regs.get .rax = addr (destOff a) := by
    rw [set37,keep30 _ (by decide),pr,set30,nc,← BitVec.ofNat_mul,← BitVec.ofNat_add];rfl
  have left : s43.regs.get .rdx = addr (room a) := by
    rw [set40,dst,keep37 _ (by decide),keep30 _ (by decide),nxt,subNat lim.2.2.2.1];rfl
  have test : Cc.eval .ae s50.flags = decide (192 ≤ room a) := by
    rw [flags43]
    have ub : room a < 2^64 := by unfold room;unfold destOff at *;omega
    simp only [Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,left,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ub,show (192#64).toNat = 192 from rfl]
    by_cases h : 192 ≤ room a
    · simp [h,Nat.not_lt.mpr h]
    · simp [h,Nat.lt_of_not_ge h]
  obtain ⟨H52,regs50⟩ := jump50 ha H50 eq50 _ test
  by_cases fit : 192 ≤ room a
  · have hit := (enough he).mpr ⟨ok,fit⟩
    rw [ite_eq_left fit] at H52 ⊢
    rw [ite_eq_left hit]
    have tail : Runs e m a s52 (commitLog e m a) (commitData e m a) := by
      apply commit he ha hit _ H52
      · rw [regs50, regs43, keep40 .rdi (by decide), keep37 .rdi (by decide), keep30 .rdi (by decide), state]
      · rw [regs50, regs43, keep40 .rsi (by decide), keep37 .rsi (by decide), keep30 .rsi (by decide), src]
      · rw [regs50, regs43, keep40 .r8 (by decide), keep37 .r8 (by decide), keep30 .r8 (by decide), out]
      · rw [regs50, regs43, keep40 .rax (by decide), dst]
      · rw [regs50, regs43, keep40 .rcx (by decide), keep37 .rcx (by decide), keep30 .rcx (by decide), nc]
    have rest := tail
    have run50 := prepend ha H50 (loaded ha H50) (op := i50) (by cases shape a <;> rfl) (by cases shape a <;> decide) eq50 rfl rfl rfl (items := []) rfl rest
    have run43 := prepend ha H43 (loaded ha H43) (op := i43) (by cases shape a <;> rfl) (by cases shape a <;> decide) eq43 rfl rfl rfl (items := []) rfl run50
    have run40 := prepend ha H40 (loaded ha H40) (op := i40) (by cases shape a <;> rfl) (by cases shape a <;> decide) eq40 rfl rfl rfl (items := []) rfl run43
    have run37 := prepend ha H37 (loaded ha H37) (op := i37) (by cases shape a <;> rfl) (by cases shape a <;> decide) eq37 rfl rfl rfl (items := []) rfl run40
    have run30 := prepend ha H30 (loaded ha H30) (op := i30) (by cases shape a <;> rfl) (by cases shape a <;> decide) eq30 rfl rfl rfl (items := []) rfl run37
    exact run30
  have bad : ¬sufficient a := fun h => fit ((enough he).mp h).2
  rw [ite_eq_right fit] at H52 ⊢
  rw [ite_eq_right bad]
  have rest := miss he ha _ H52 bad
  have run50 := prepend ha H50 (loaded ha H50) (op := i50) (by cases shape a <;> rfl) (by cases shape a <;> decide) eq50 rfl rfl rfl (items := []) rfl rest
  have run43 := prepend ha H43 (loaded ha H43) (op := i43) (by cases shape a <;> rfl) (by cases shape a <;> decide) eq43 rfl rfl rfl (items := []) rfl run50
  have run40 := prepend ha H40 (loaded ha H40) (op := i40) (by cases shape a <;> rfl) (by cases shape a <;> decide) eq40 rfl rfl rfl (items := []) rfl run43
  have run37 := prepend ha H37 (loaded ha H37) (op := i37) (by cases shape a <;> rfl) (by cases shape a <;> decide) eq37 rfl rfl rfl (items := []) rfl run40
  have run30 := prepend ha H30 (loaded ha H30) (op := i30) (by cases shape a <;> rfl) (by cases shape a <;> decide) eq30 rfl rfl rfl (items := []) rfl run37
  exact run30
theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  let s0 := e.cpu
  have state : s0.regs.get .rdi = addr a.state := ha.2.argValues 0 (by simp [argsList])
  have src : s0.regs.get .rsi = addr a.deposit := ha.2.argValues 1 (by simp [argsList])
  have out : s0.regs.get .r8 = addr a.out := ha.2.argValues 4 (by simp [argsList])
  have lim := limits he
  unfold trace accesses
  have inside0 : Inside a (base a) 8 := (fixedInside he (by simp only [prevCount,base];omega)).inside
  obtain ⟨s7,eq0⟩ : ∃ t, t = step (i0 (shape a)) s0 := ⟨_,rfl⟩
  obtain ⟨H7,set0,keep0⟩ := i0Write (shape a) H0 eq0
  have loc0 : s0.regs.get .rdi + addr (head (shape a)) = addr (base a) := by rw [state,← BitVec.ofNat_add];rfl
  have obs0 : accessOf (i0 (shape a)) s0 = [⟨false,addr (base a),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset] <;> simpa [addr] using loc0
  have pr : s7.regs.get .rax = addr (a.start) := by
    rw [set0,loc0,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (inside0.fits he)]
    exact congrArg addr (by rw [H0.memory,show e.cpu.mem.read = m from funext ha.2.memory];exact (headerEq he).1)
  have inside7 : Inside a (prevCount a) 8 := (fixedInside he (by simp only [prevCount,base];omega)).inside
  obtain ⟨s14,eq7⟩ : ∃ t, t = step (i7 (shape a)) s7 := ⟨_,rfl⟩
  obtain ⟨H14,set7,keep7⟩ := i7Write (shape a) H7 eq7
  have loc7 : s7.regs.get .rdi + addr (head (shape a)+8) = addr (prevCount a) := by rw [keep0 .rdi (by decide), state,← BitVec.ofNat_add];simp only [prevCount,base,Nat.add_assoc]
  have obs7 : accessOf (i7 (shape a)) s7 = [⟨false,addr (prevCount a),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i7,Ea.addr,Ea.offset] <;> simpa [addr] using loc7
  have nc : s14.regs.get .rcx = addr (a.count) := by
    rw [set7,loc7,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (inside7.fits he)]
    exact congrArg addr (by rw [H7.memory,show e.cpu.mem.read = m from funext ha.2.memory];exact (headerEq he).2.1)
  have inside14 : Inside a (base a+16) 8 := (fixedInside he (by simp only [prevCount,base];omega)).inside
  obtain ⟨s21,eq14⟩ : ∃ t, t = step (i14 (shape a)) s14 := ⟨_,rfl⟩
  obtain ⟨H21,set14,keep14⟩ := i14Write (shape a) H14 eq14
  have loc14 : s14.regs.get .rdi + addr (head (shape a)+16) = addr (base a+16) := by rw [keep7 .rdi (by decide), keep0 .rdi (by decide), state,← BitVec.ofNat_add];simp only [prevCount,base,Nat.add_assoc]
  have obs14 : accessOf (i14 (shape a)) s14 = [⟨false,addr (base a+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i14,Ea.addr,Ea.offset] <;> simpa [addr] using loc14
  have nxt : s21.regs.get .rdx = addr (a.next) := by
    rw [set14,loc14,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (inside14.fits he)]
    exact congrArg addr (by rw [H14.memory,show e.cpu.mem.read = m from funext ha.2.memory];exact (headerEq he).2.2)
  obtain ⟨s24,eq21⟩ : ∃ t, t = step i21 s21 := ⟨_,rfl⟩
  obtain ⟨H24,set21,keep21⟩ := i21Write H21 eq21
  obtain ⟨s28,eq24⟩ : ∃ t, t = step (i24 (shape a)) s24 := ⟨_,rfl⟩
  obtain ⟨H28,set24,keep24⟩ := i24Write (shape a) H24 eq24
  obtain ⟨s30,eq28⟩ : ∃ t, t = step i28 s28 := ⟨_,rfl⟩
  have test : Cc.eval .ne s28.flags = decide (a.count >>> (shape a).bits ≠ 0) := by
    rw [eq24,limitStep _ _ H24.live]
    change (! (shiftReg _ _ _ _ _).flags.zf) = _
    rw [limitZF,set21,keep14 _ (by decide),nc,shiftNat he]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',beq_eq_false_iff_ne,decide_eq_true_eq]
    exact not_congr (ProcessDepositRequest.shifted he)
  obtain ⟨H30,regs28⟩ := jump28 ha H28 eq28 _ test
  by_cases ok : a.count >>> (shape a).bits = 0
  · rw [ite_eq_right (fun h => h ok)] at H30
    rw [ite_eq_left ok]
    have tail : Runs e m a s30 (roomLog e m a) (if sufficient a then commitData e m a else returnData e) := by
      apply checkRoom he ha ok _ H30
      · rw [regs28, keep24 .rdi (by decide), keep21 .rdi (by decide), keep14 .rdi (by decide), keep7 .rdi (by decide), keep0 .rdi (by decide), state]
      · rw [regs28, keep24 .rsi (by decide), keep21 .rsi (by decide), keep14 .rsi (by decide), keep7 .rsi (by decide), keep0 .rsi (by decide), src]
      · rw [regs28, keep24 .r8 (by decide), keep21 .r8 (by decide), keep14 .r8 (by decide), keep7 .r8 (by decide), keep0 .r8 (by decide), out]
      · rw [regs28, keep24 .rax (by decide), keep21 .rax (by decide), keep14 .rax (by decide), keep7 .rax (by decide), pr]
      · rw [regs28, keep24 .rcx (by decide), keep21 .rcx (by decide), keep14 .rcx (by decide), nc]
      · rw [regs28, keep24 .rdx (by decide), keep21 .rdx (by decide), nxt]
    have rest := tail
    have run28 := prepend ha H28 (loaded ha H28) (op := i28) (by cases shape a <;> rfl) (by cases shape a <;> decide) eq28 rfl rfl rfl (items := []) rfl rest
    have run24 := prepend ha H24 (loaded ha H24) (op := (i24 (shape a))) (by cases shape a <;> rfl) (by cases shape a <;> decide) eq24 rfl rfl rfl (items := []) rfl run28
    have run21 := prepend ha H21 (loaded ha H21) (op := i21) (by cases shape a <;> rfl) (by cases shape a <;> decide) eq21 rfl rfl rfl (items := []) rfl run24
    have run14 := prepend ha H14 (loaded ha H14) (op := (i14 (shape a))) (by cases shape a <;> rfl) (by cases shape a <;> decide) eq14 rfl rfl rfl obs14 run21
    have run7 := prepend ha H7 (loaded ha H7) (op := (i7 (shape a))) (by cases shape a <;> rfl) (by cases shape a <;> decide) eq7 rfl rfl rfl obs7 run14
    have run0 := prepend ha H0 (loaded ha H0) (op := (i0 (shape a))) (by cases shape a <;> rfl) (by cases shape a <;> decide) eq0 rfl rfl rfl obs0 run7
    exact run0
  have bad : ¬sufficient a := fun h => ok ((enough he).mp h).1
  rw [ite_eq_left ok] at H30
  rw [ite_eq_right ok,ite_eq_right bad]
  have rest := miss he ha _ H30 bad
  have run28 := prepend ha H28 (loaded ha H28) (op := i28) (by cases shape a <;> rfl) (by cases shape a <;> decide) eq28 rfl rfl rfl (items := []) rfl rest
  have run24 := prepend ha H24 (loaded ha H24) (op := (i24 (shape a))) (by cases shape a <;> rfl) (by cases shape a <;> decide) eq24 rfl rfl rfl (items := []) rfl run28
  have run21 := prepend ha H21 (loaded ha H21) (op := i21) (by cases shape a <;> rfl) (by cases shape a <;> decide) eq21 rfl rfl rfl (items := []) rfl run24
  have run14 := prepend ha H14 (loaded ha H14) (op := (i14 (shape a))) (by cases shape a <;> rfl) (by cases shape a <;> decide) eq14 rfl rfl rfl obs14 run21
  have run7 := prepend ha H7 (loaded ha H7) (op := (i7 (shape a))) (by cases shape a <;> rfl) (by cases shape a <;> decide) eq7 rfl rfl rfl obs7 run14
  have run0 := prepend ha H0 (loaded ha H0) (op := (i0 (shape a))) (by cases shape a <;> rfl) (by cases shape a <;> decide) eq0 rfl rfl rfl obs0 run7
  exact run0
def okAccess (e : Env) (a : Args) (x : DataAccess) : Prop :=
    x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨
    (∃ q, Writable a q ∧ x = ⟨true,q,1⟩) ∨ (∃ q, Readable a q ∧ x = ⟨false,q,1⟩) ∨
    (∃ p, Inside a p 8 ∧ x = ⟨false,addr p,8⟩) ∨
    (∃ p, Mutable a p 8 ∧ x = ⟨true,addr p,8⟩) ∨ x = ⟨true,addr a.out,8⟩

private def Good (e : Env) (a : Args) (xs : List DataAccess) := ∀ x ∈ xs, okAccess e a x

theorem allowed (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    Good e a (accesses e m a) := by
  have ret : Good e a (returnData e) := fun _ h => Or.inl (List.mem_singleton.mp h)
  have inside {x : Nat} (h : Inside a x 1) : Readable a (addr x) := by
    simpa only [BitVec.add_zero,show addr 0 = 0#64 from rfl] using h.atByte he (by decide : 0 < 1)
  have dst {x : Nat} (h : Mutable a x 1) : Writable a (addr x) := by
    simpa only [BitVec.add_zero,show addr 0 = 0#64 from rfl] using h.atByte he (by decide : 0 < 1)
  have rd {p} (h : Inside a p 8) : okAccess e a ⟨false,addr p,8⟩ :=
    .inr (.inr (.inr (.inl ⟨_,h,rfl⟩)))
  have wr {p} (h : Mutable a p 8) : okAccess e a ⟨true,addr p,8⟩ :=
    .inr (.inr (.inr (.inr (.inl ⟨_,h,rfl⟩))))
  have lim := limits he
  have loop (hit : Bounds a) (k n : Nat) (lim : k+n = 184) :
      Good e a (loopData e a k n) := by
    induction n generalizing k with
    | zero =>
      intro x hx
      rw [loopData] at hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact wr (prevInside hit (by decide))
      rcases List.mem_cons.mp hx with rfl|hx
      · exact .inr (.inr (.inr (.inr (.inr rfl))))
      exact ret _ hx
    | succ n ih =>
      intro x hx
      rw [loopData] at hx
      rcases List.mem_cons.mp hx with rfl|hx
      · right;right;left
        exact ⟨_,inside (currInside a (by omega)),rfl⟩
      rcases List.mem_cons.mp hx with rfl|hx
      · right;left
        exact ⟨_,dst (prevInside hit (by omega)),rfl⟩
      exact ih (k+1) (by omega) x hx
  intro x hx
  simp only [accesses,List.mem_cons] at hx
  rcases hx with rfl|rfl|rfl|hx
  · exact rd (fixedInside he (by unfold base;omega)).inside
  · exact rd (fixedInside he (by unfold prevCount base;omega)).inside
  · exact rd (fixedInside he (by unfold base;omega)).inside
  split at hx
  · next hit =>
    have c := loop (bounds he hit) 0 184 (by decide)
    simp only [commitData,List.mem_cons] at hx
    rcases hx with rfl|rfl|hx
    · exact wr (fixedInside he (by unfold prevCount base;omega))
    · exact rd (fixedInside he (by unfold base;omega)).inside
    unfold indexData at hx
    split at hx
    · rcases List.mem_cons.mp hx with rfl|hx
      · exact rd (fixedInside he (by unfold indexPtr base;omega)).inside
      split at hx
      · rcases List.mem_cons.mp hx with rfl|hx
        · exact rd (currInside a (by decide))
        rcases List.mem_cons.mp hx with rfl|hx
        · exact wr (fixedInside he (by unfold indexPtr base;omega))
        exact c _ hx
      exact c _ hx
    exact c _ hx
  exact ret _ hx
private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e (shape a)) (he : Entry m a) (hacc : accessList obs = accesses e m a)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then contract.writable m a q else contract.readable m a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hraw := (List.mem_filter.mp hx).1
  clear hx hq
  rcases allowed e m a he x hraw with rfl | ⟨d,fit,rfl⟩ | ⟨d,fit,rfl⟩ | ⟨d,fit,rfl⟩ | ⟨d,fit,rfl⟩ | rfl
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have h : j < 1 := List.mem_range.mp hj
    have : j = 0 := by omega
    subst j
    simp [addr]
    exact fit
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have h : j < 1 := List.mem_range.mp hj
    have : j = 0 := by omega
    subst j
    simp [addr]
    exact fit
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact fit.atByte he (List.mem_range.mp hj)
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact fit.atByte he (List.mem_range.mp hj)
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have hj' : j < 8 := List.mem_range.mp hj
    apply Or.inl
    have fit := he.outFits
    unfold Fits at fit
    unfold Within
    rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn

theorem short (e : Env) (m : Memory) (a : Args) :
    (trace e m a).length ≤ stepBound m a ∧ observe e.cpu ((trace e m a).map Prod.snd) ≠ [] := by
  have len (n : Nat) : (loopLog e a n).length = n+5 := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [loopLog,List.length_cons,ih]
  constructor
  · simp only [trace,roomLog,missLog,commitLog,indexLog,copyLog,len,List.length_cons,
        List.length_nil,stepBound]
    repeat' split
    all_goals simp only [List.length_cons,List.length_nil,len] <;> decide
  · simp only [trace,List.map_cons,observe,ne_eq,List.cons_ne_nil,not_false_eq_true]
attribute [local irreducible] result

private theorem contractAt (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a)
    (tr : Log) (hlen : tr.length ≤ stepBound m a) (hn : observe e.cpu (tr.map Prod.snd) ≠ [])
    (h : Runs e m a e.cpu tr (accesses e m a)) :
    (∃ f run, machine.exec e f run) ∧
    ∀ f run, machine.exec e f run → spec.Guarantees .x86_64 stepBound (machine.stack e) m a run ∧ machine.returned e f := by
  obtain ⟨f, hr, hcl, hs, habi, hacc, hc, hsp⟩ := h
  refine ⟨⟨f, project e f tr, ⟨tr, hr, hcl, rfl⟩⟩, ?_⟩
  intro f' run ⟨tr', hr', hcl', hrun⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun]
  have w := dataAllowed ha.1 he hacc true
  have r := dataAllowed ha.1 he hacc false
  have hh := stackExact hsp hn
  refine ⟨⟨?_,fun q hq => Or.inl (w q hq),fun q hq => Or.inl (r q hq),
    fun q hq _ _ => hs.2 q hq, rollback hs.1, fun _ => rfl, ?_, Nat.le_of_eq hh, hlen,rfl⟩,habi.1⟩
  · change result m a (f.regs.get .rax).toNat f.mem.read
    exact hs.1
  · intro c hmem
    change c ∈ calls e (observe e.cpu (tr.map Prod.snd)) at hmem
    rw [hc] at hmem
    exact (List.not_mem_nil hmem).elim

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  obtain ⟨hlen,hn⟩ := short e m a
  exact contractAt e m a he ha _ hlen hn (execution e m a he ha)

private theorem sameData {e₁ e₂ : Env} {l₁ l₂ : List (Cpu × Instr)}
    (hpub : SamePublic e₁ e₂) (hacc : accessList l₁ = accessList l₂) (w : Bool) :
    dataBytes e₁ w l₁ = dataBytes e₂ w l₂ := by
  obtain ⟨base, text, _, bound, _, sp, _⟩ := hpub
  unfold dataBytes
  rw [hacc]
  simp only [stack, stackLow, Lantern.Proofs.X86_64.Contract.code, base, text, bound, sp]
  rfl
private theorem samePath {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a := by
  have p := samePrior he (fun q h => hm q h (fun x => x))
  have data (k i : Nat) : loopData e₁ a k i = loopData e₂ a k i := by
    induction i generalizing k with
    | zero => simp only [loopData,returnData,hp.2.2.2.2.2.1]
    | succ i ih => simp only [loopData,ih]
  have loop (i : Nat) : loopLog e₁ a i = loopLog e₂ a i := by
    induction i with
    | zero => simp only [loopLog,hp.1]
    | succ i ih => simp only [loopLog,ih,hp.1]
  simp only [trace,accesses,roomLog,copyLog,missLog,loop,indexData,indexLog,commitData,commitLog,data,p,returnData,
    hp.1,hp.2.2.2.2.2.1] <;> constructor <;> first | rfl | trivial

theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂

  have u := execution e₁ m₁ a he₁ ha₁
  have v := execution e₂ m₂ a he₂ ha₂
  obtain ⟨ht,hd⟩ := samePath he₁ hpub hm
  generalize trace e₁ m₁ a = t₁ at u ht
  generalize trace e₂ m₂ a = t₂ at v ht
  generalize accesses e₁ m₁ a = x₁ at u hd
  generalize accesses e₂ m₂ a = x₂ at v hd
  obtain ⟨_,hw₁,hcl₁,_,_,hacc₁,hc₁,_⟩ := u
  obtain ⟨_,hw₂,hcl₂,_,_,hacc₂,hc₂,_⟩ := v
  obtain ⟨l₁, hr₁, hclose₁, hp₁⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, hp₂⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  have heq := hacc₁.trans (hd.trans hacc₂.symm)
  rw [hp₁, hp₂]
  exact ⟨sameData hpub heq false, sameData hpub heq true, hc₁.trans hc₂.symm, rfl,
    congrArg List.length ht⟩

def controlExecution (e : Env) (f : Cpu) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ l, Run e.fetch e.cpu l f ∧ closes 0 l = true ∧ pcs = l.map Prod.fst

abbrev ControlTrace : Prop := Lantern.Reference.ProcessDepositRequest.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨q₂, hw₂, hcl₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨l₁, hr₁, hclose₁, rfl⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, rfl⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  exact congrArg (List.map Prod.fst) (samePath he₁ hpub hm).1

set_option maxHeartbeats 7000000 in
theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000
  let args : Args := ⟨⟨.minimal,.fulu,0x20038,0x30000,0x8000,0x4000,0,0x4000⟩,0x40000,0x50000,0x60000,1928,8⟩
  let mem : Mem := ((((mkCodeMem base (imageBytes .minimalF)).write 0x20039 128).write 0x228f1 64).write 0x22901 64).write 0x50000 8
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((((Regs.set default .rdi (addr args.state)).set .rsi (addr args.deposit)).set .rdx (addr args.config)).set .rcx (addr args.scratch)).set .r8 (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .minimalF).size, fetchAt (imageBytes .minimalF) (instrAt .minimalF) base, bytesLoaded (imageBytes .minimalF) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    · constructor <;> first | (unfold Fits;decide) | (unfold Apart;decide) | decide +kernel
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (decide +kernel)
  have hload : bytesLoaded (imageBytes .minimalF) base mem := by
    exact ⟨by decide, by decide⟩
  have hstack (q : Val) (h : stack e q) : 0x10008 ≤ q.toNat ∧ q.toNat < 0x10010 := by
    change (q - (0x10008#64 + 8 - 8#64)).toNat < 8 at h
    rw [show (0x10008#64 + 8 - 8#64 : Val) = 0x10008#64 from rfl] at h
    bv_omega
  refine ⟨e, mem.read, args, ent, ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩, ?_⟩
  · refine { valid := trivial
             loaded := hload
             live := rfl
             pc := by simp [e, c]
             memory := fun _ => rfl
             argCount := by decide
             argFit := ?_
             argValues := ?_
             direction := rfl
             aligned := by decide
             stackFits := by decide
             returnCanonical := by decide
             stackApart := ?_
             dataApart := ?_
             codePerm := fun _ _ => ⟨trivial, trivial⟩
             stackPerm := fun _ _ => ⟨trivial, trivial⟩
             readPerm := fun _ _ => trivial
             writePerm := fun _ _ => ⟨trivial, trivial⟩ }
    · intro i hi; simp only [argsList, args, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by change i < 5 at hi; omega
      rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes .minimalF).size)
        rw [bodySize,show lengthOf .minimalF = 92 by decide]; bv_omega
      · change ¬(Within 0x20038 0x8000 p ∨ Within 0x30000 192 p)
        unfold Within
        omega
      · change ¬(Within 0x60000 8 p ∨ Within 0x20038 0x8000 p); unfold Within; omega
    · intro p hp
      change (Within 0x60000 8 p ∨ Within 0x20038 0x8000 p) at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimalF).size)
      rw [bodySize,show lengthOf .minimalF = 92 by decide]; bv_omega

end Lantern.Proofs.X86_64.lantern_process_deposit_request

namespace Lantern.X86_64.lantern_process_deposit_request

abbrev machine := Lantern.Proofs.X86_64.lantern_process_deposit_request.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_process_deposit_request.stepBound

theorem equal : Lantern.Reference.ProcessDepositRequest.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_process_deposit_request.equal

theorem publicTrace : Lantern.Reference.ProcessDepositRequest.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_process_deposit_request.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ProcessDepositRequest.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_process_deposit_request.nonVacuity

theorem controlTrace : Lantern.Proofs.X86_64.lantern_process_deposit_request.ControlTrace :=
  Lantern.Proofs.X86_64.lantern_process_deposit_request.controlTrace

end Lantern.X86_64.lantern_process_deposit_request
