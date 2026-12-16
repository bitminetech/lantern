import LanternProofs.X86_64.lantern_db_size.Execution
import LanternProofs.ViableLeaf
import LanternModels.X86_64.lantern_viable_leafImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.Proofs.X86_64.lantern_viable_leaf

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ViableLeaf Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000


def imageBytes (p : Shape) := match p with
  | .mainnet => lantern_viable_leaf.bytes0
  | .mainnetG => lantern_viable_leaf.bytes0
  | .minimal => lantern_viable_leaf.bytes1
  | .minimalG => lantern_viable_leaf.bytes1


abbrev stepBound (_m : Memory) (a : Args) : Nat := 7*a.size+50

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev contract := spec

def amount (p : Shape) : Nat := if p.bytes = 576 then 5 else 3

theorem amountEq (a : Args) : amount a.shape = ComputeStartSlotAtEpoch.log2SlotsPerEpoch a.preset := by
  unfold amount
  rw [shapeBytes]
  cases a.preset <;> rfl

private def i0 : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rdx, disp := 0 }), 3⟩
private def i3 : Instr := ⟨.mov .q (.reg .r9) (.mem { base := some .rsi, disp := 0 }), 3⟩
private def i6 (p : Shape) : Instr := ⟨.imulr .q .r9 (.reg .r9) (some (addr p.bytes)), 7⟩
private def i13 : Instr := ⟨.mov .q (.reg .r10) (.mem { base := some .rdi, disp := 264 }), 7⟩
private def i20 : Instr := ⟨.bin .add .q (.reg .r10) (.reg .rdi), 3⟩
private def i23 : Instr := ⟨.bin .add .q (.reg .r9) (.reg .r10), 3⟩
private def i26 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .r9, disp := 64 }), 4⟩
private def i30 (p : Shape) : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 (BitVec.ofNat 8 (amount p))), 4⟩
private def i34 : Instr := ⟨.mov .q (.reg .r10) (.mem { base := some .r9, disp := 88 }), 4⟩
private def i38 : Instr := ⟨.mov .q (.reg .r9) (.mem { base := some .r9, disp := 128 }), 7⟩
private def i45 : Instr := ⟨.bin .cmp .q (.reg .r8) (.reg .rax), 3⟩
private def i48 : Instr := ⟨.cmov .a .q .r10 (.reg .r9), 4⟩
private def i52 : Instr := ⟨.mov .d (.reg .r11) (.imm 1), 6⟩
private def i58 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := 24 }), 4⟩
private def i62 : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
private def i65 : Instr := ⟨.jcc .e 19, 2⟩
private def i67 : Instr := ⟨.bin .cmp .q (.reg .r10) (.reg .rax), 3⟩
private def i70 : Instr := ⟨.jcc .e 14, 2⟩
private def i72 : Instr := ⟨.bin .add .q (.reg .r10) (.imm 2), 4⟩
private def i76 : Instr := ⟨.jcc .b 73, 2⟩
private def i78 : Instr := ⟨.bin .cmp .q (.reg .r10) (.reg .r8), 3⟩
private def i81 : Instr := ⟨.jcc .ae 3, 2⟩
private def i83 : Instr := ⟨.bin .xor .d (.reg .r11) (.reg .r11), 3⟩
private def i86 : Instr := ⟨.lea .q .rdx { base := some .rdi, disp := 64 }, 4⟩
private def i90 : Instr := ⟨.mov .q (.reg .r9) (.mem { base := some .rdx }), 3⟩
private def i93 : Instr := ⟨.mov .q (.reg .rax) (.reg .r9), 3⟩
private def i96 (p : Shape) : Instr := ⟨.shift .shl .q (.reg .r9) (.imm8 (BitVec.ofNat 8 (amount p))), 4⟩
private def i100 (p : Shape) : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 (BitVec.ofNat 8 (64 - amount p))), 4⟩
private def i104 : Instr := ⟨.jcc .ne 45, 2⟩
private def i106 : Instr := ⟨.mov .q (.reg .r10) (.mem { base := some .rdi, disp := 264 }), 7⟩
private def i113 : Instr := ⟨.bin .add .q (.reg .r10) (.reg .rdi), 3⟩
private def i116 : Instr := ⟨.mov .q (.reg .rsi) (.mem { base := some .rsi, disp := 0 }), 3⟩
private def i119 (p : Shape) : Instr := ⟨.imulr .q .r8 (.reg .rsi) (some (addr p.bytes)), 7⟩
private def i126 : Instr := ⟨.bin .add .q (.reg .r8) (.reg .r10), 3⟩
private def i129 : Instr := ⟨.bin .cmp .q (.mem { base := some .r8, disp := 64 }) (.reg .r9), 4⟩
private def i133 : Instr := ⟨.jcc .be (22), 2⟩
private def i135 : Instr := ⟨.mov .q (.reg .rsi) (.mem { base := some .r8, disp := 80 }), 4⟩
private def i139 : Instr := ⟨.bin .cmp .q (.reg .rsi) (.imm (-1)), 4⟩
private def i143 : Instr := ⟨.jcc .ne (-26), 2⟩
private def i145 : Instr := ⟨.mov .d (.reg .rax) (.imm (33)), 5⟩
private def i151 : Instr := ⟨.mov .d (.reg .rax) (.imm (4)), 5⟩
private def i157 : Instr := ⟨.mov .q (.reg .rsi) (.mem { base := some .r8, disp := 0 }), 3⟩
private def i160 : Instr := ⟨.bin .xor .q (.reg .rsi) (.mem { base := some .rdx, disp := 8 }), 4⟩
private def i164 : Instr := ⟨.mov .q (.reg .rdi) (.mem { base := some .r8, disp := 8 }), 4⟩
private def i168 : Instr := ⟨.bin .xor .q (.reg .rdi) (.mem { base := some .rdx, disp := 16 }), 4⟩
private def i172 : Instr := ⟨.bin .or .q (.reg .rsi) (.reg .rdi), 3⟩
private def i175 : Instr := ⟨.mov .q (.reg .rdi) (.mem { base := some .r8, disp := 16 }), 4⟩
private def i179 : Instr := ⟨.bin .xor .q (.reg .rdi) (.mem { base := some .rdx, disp := 24 }), 4⟩
private def i183 : Instr := ⟨.bin .or .q (.reg .rsi) (.reg .rdi), 3⟩
private def i186 : Instr := ⟨.mov .q (.reg .rdi) (.mem { base := some .r8, disp := 24 }), 4⟩
private def i190 : Instr := ⟨.bin .xor .q (.reg .rdi) (.mem { base := some .rdx, disp := 32 }), 4⟩
private def i194 : Instr := ⟨.bin .or .q (.reg .rsi) (.reg .rdi), 3⟩
private def i197 : Instr := ⟨.setcc .e (.reg .rax), 3⟩
private def i200 : Instr := ⟨.bin .cmp .q (.mem { base := some .rdx, disp := 0 }) (.imm 0), 4⟩
private def i204 : Instr := ⟨.cmov .e .q .rax (.reg .r11), 4⟩
private def i208 : Instr := ⟨.bin .and .q (.reg .rax) (.reg .r11), 3⟩
private def i211 : Instr := ⟨.mov .q (.mem { base := some .rcx }) (.reg .rax), 3⟩

def program (p : Shape) : List (Nat × Instr × List UInt8) :=
  [(0, i0, [0x4c, 0x8b, 0x02]),
   (3, i3, [0x4c, 0x8b, 0x0e]),
   (6, (i6 p), if p.bytes = 576 then [0x4d, 0x69, 0xc9, 0x40, 0x02, 0x00, 0x00] else [0x4d, 0x69, 0xc9, 0x48, 0x01, 0x00, 0x00]),
   (13, i13, [0x4c, 0x8b, 0x97, 0x08, 0x01, 0x00, 0x00]),
   (20, i20, [0x49, 0x01, 0xfa]),
   (23, i23, [0x4d, 0x01, 0xd1]),
   (26, i26, [0x49, 0x8b, 0x41, 0x40]),
   (30, (i30 p), if p.bytes = 576 then [0x48, 0xc1, 0xe8, 0x05] else [0x48, 0xc1, 0xe8, 0x03]),
   (34, i34, [0x4d, 0x8b, 0x51, 0x58]),
   (38, i38, [0x4d, 0x8b, 0x89, 0x80, 0x00, 0x00, 0x00]),
   (45, i45, [0x49, 0x39, 0xc0]),
   (48, i48, [0x4d, 0x0f, 0x47, 0xd1]),
   (52, i52, [0x41, 0xbb, 0x01, 0x00, 0x00, 0x00]),
   (58, i58, [0x48, 0x8b, 0x47, 0x18]),
   (62, i62, [0x48, 0x85, 0xc0]),
   (65, i65, [0x74, 0x13]),
   (67, i67, [0x49, 0x39, 0xc2]),
   (70, i70, [0x74, 0x0e]),
   (72, i72, [0x49, 0x83, 0xc2, 0x02]),
   (76, i76, [0x72, 0x49]),
   (78, i78, [0x4d, 0x39, 0xc2]),
   (81, i81, [0x73, 0x03]),
   (83, i83, [0x45, 0x31, 0xdb]),
   (86, i86, [0x48, 0x8d, 0x57, 0x40]),
   (90, i90, [0x4c, 0x8b, 0x0a]),
   (93, i93, [0x4c, 0x89, 0xc8]),
   (96, (i96 p), if p.bytes = 576 then [0x49, 0xc1, 0xe1, 0x05] else [0x49, 0xc1, 0xe1, 0x03]),
   (100, (i100 p), if p.bytes = 576 then [0x48, 0xc1, 0xe8, 0x3b] else [0x48, 0xc1, 0xe8, 0x3d]),
   (104, i104, [0x75, 0x2d]),
   (106, i106, [0x4c, 0x8b, 0x97, 0x08, 0x01, 0x00, 0x00]),
   (113, i113, [0x49, 0x01, 0xfa]),
   (116, i116, [0x48, 0x8b, 0x36]),
   (119, (i119 p), if p.bytes = 576 then [0x4c, 0x69, 0xc6, 0x40, 0x02, 0x00, 0x00] else [0x4c, 0x69, 0xc6, 0x48, 0x01, 0x00, 0x00]),
   (126, i126, [0x4d, 0x01, 0xd0]),
   (129, i129, [0x4d, 0x39, 0x48, 0x40]),
   (133, i133, [0x76, 0x16]),
   (135, i135, [0x49, 0x8b, 0x70, 0x50]),
   (139, i139, [0x48, 0x83, 0xfe, 0xff]),
   (143, i143, [0x75, 0xe6]),
   (145, i145, [0xb8, 0x21, 0x00, 0x00, 0x00]),
   (150, returnInstr, [0xc3]),
   (151, i151, [0xb8, 0x04, 0x00, 0x00, 0x00]),
   (156, returnInstr, [0xc3]),
   (157, i157, [0x49, 0x8b, 0x30]),
   (160, i160, [0x48, 0x33, 0x72, 0x08]),
   (164, i164, [0x49, 0x8b, 0x78, 0x08]),
   (168, i168, [0x48, 0x33, 0x7a, 0x10]),
   (172, i172, [0x48, 0x09, 0xfe]),
   (175, i175, [0x49, 0x8b, 0x78, 0x10]),
   (179, i179, [0x48, 0x33, 0x7a, 0x18]),
   (183, i183, [0x48, 0x09, 0xfe]),
   (186, i186, [0x49, 0x8b, 0x78, 0x18]),
   (190, i190, [0x48, 0x33, 0x7a, 0x20]),
   (194, i194, [0x48, 0x09, 0xfe]),
   (197, i197, [0x0f, 0x94, 0xc0]),
   (200, i200, [0x48, 0x83, 0x3a, 0x00]),
   (204, i204, [0x49, 0x0f, 0x44, 0xc3]),
   (208, i208, [0x4c, 0x21, 0xd8]),
   (211, i211, [0x48, 0x89, 0x01]),
   (214, zeroStatus, [0x31, 0xc0]),
   (216, returnInstr, [0xc3])]

theorem encodingMatches (p : Shape) : (program p).flatMap (·.2.2) = (imageBytes p).data.toList := by cases p <;> decide

def instrAt (p : Shape) (offset : Nat) : Option Instr :=
  ((program p).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize (p : Shape) : (imageBytes p).size = 217 := by cases p <;> decide

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (e : Env) (p : Shape) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = (imageBytes p).size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt (imageBytes p) (instrAt p) e.base
  loaded : e.loaded = bytesLoaded (imageBytes p) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image e a.shape ∧ Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m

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
  regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdi → g ≠ .r8 → g ≠ .r10 → g ≠ .rsi → g ≠ .rdx → g ≠ .r11 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdi → g ≠ .r8 → g ≠ .r10 → g ≠ .rsi → g ≠ .rdx → g ≠ .r11 → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd he8 h10 hs hx hj => (regs g hg hc hd he8 h10 hs hx hj).trans (h.regs g hg hc hd he8 h10 hs hx hj),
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
  exact fetchAt_of_loaded (imageBytes p) (instrAt p) e.base s off i hl pc hi fits (by have := bodySize p; omega)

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
    bytesLoaded (imageBytes a.shape) e.base s.mem := by
  rw [h.memory, ← ha.1.loaded]
  exact ha.2.loaded

private theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)


private theorem write {a : Args} {e : Env} {m : Memory} (ha : admitted e m a)
    {old : Mem} (codeOK : bytesLoaded (imageBytes a.shape) e.base old) (p v : Nat) (hf : Fits p 8) (hv : v < 2^64)
    (allow : ∀ q, Within p 8 q → Writable a q) :
    let post := old.writeSize .q (addr p) (addr v)
    bytesLoaded (imageBytes a.shape) e.base post ∧ Write old.read p v post.read := by
  intro post
  have outside : ∀ q, ¬Within p 8 q → post.read q = old.read q :=
    writeSize_q_unchanged _ _ _ hf
  refine ⟨⟨codeOK.1,fun j => ⟨(codeOK.2 j).1,?_⟩⟩,
    ⟨⟨hv,(readLE_write8 old p (addr v) hf).trans (Nat.mod_eq_of_lt hv)⟩,outside⟩⟩
  have inCode : Lantern.Proofs.X86_64.Contract.code e (e.base + addr j.val) := by
    unfold Lantern.Proofs.X86_64.Contract.code
    rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have : j.val < (imageBytes a.shape).size := j.isLt; have := bodySize a.shape; omega)]
    exact j.isLt
  rw [outside _ (fun hw => ha.2.dataApart _ (allow _ hw) inCode)]
  exact (codeOK.2 j).2

private theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) (bytes : bytesLoaded (imageBytes a.shape) e.base s.mem)
    {op : Instr} (found : instrAt a.shape i = some op)
    (fits : i + op.len ≤ 217) (ht : t = step op s)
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
    (i : Nat) (op : instrAt a.shape i = some returnInstr) (bound : i+1 ≤ 217)
    (s : Cpu) {mem : Mem} (p : At e s i mem) (bytes : bytesLoaded (imageBytes a.shape) e.base mem)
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

private theorem i106Step {s : Cpu} (h : s.ms = none) :
    X86.step i106 s =
      (s.setReg .q .r10 ((s.mem.readSize .q (s.regs.get .rdi + addr 264)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i106,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s98.toVal = 8 from rfl,show Scale.s91.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i113Step {s : Cpu} (h : s.ms = none) :
    X86.step i113 s =
      ((s.setFlags (Flags.add .q (s.regs.get .r10) (s.regs.get .rdi) s.flags)).setReg .q .r10 (s.regs.get .r10 + s.regs.get .rdi)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i113,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s98.toVal = 8 from rfl,show Scale.s91.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i116Step {s : Cpu} (h : s.ms = none) :
    X86.step i116 s =
      (s.setReg .q .rsi ((s.mem.readSize .q (s.regs.get .rsi + addr 0)))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i116,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s98.toVal = 8 from rfl,show Scale.s91.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i126Step {s : Cpu} (h : s.ms = none) :
    X86.step i126 s =
      ((s.setFlags (Flags.add .q (s.regs.get .r8) (s.regs.get .r10) s.flags)).setReg .q .r8 (s.regs.get .r8 + s.regs.get .r10)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i126,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s98.toVal = 8 from rfl,show Scale.s91.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i135Step {s : Cpu} (h : s.ms = none) :
    X86.step i135 s =
      (s.setReg .q .rsi ((s.mem.readSize .q (s.regs.get .r8 + addr 80)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i135,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s98.toVal = 8 from rfl,show Scale.s91.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i145Step {s : Cpu} (h : s.ms = none) :
    X86.step i145 s =
      (s.setReg .d .rax (33#64)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i145,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s98.toVal = 8 from rfl,show Scale.s91.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i214Step {s : Cpu} (h : s.ms = none) :
    X86.step zeroStatus s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,zeroStatus,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s98.toVal = 8 from rfl,show Scale.s91.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i129Step {s : Cpu} (h : s.ms = none) :
    X86.step i129 s =
      (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.get .r8 + addr 64)) (s.regs.get .r9) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i129,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.readMem,Ea.addr,Ea.offset,show Scale.s98.toVal = 8 from rfl,trunc_q]
  <;> rfl

private theorem i139Step {s : Cpu} (h : s.ms = none) :
    X86.step i139 s =
      (s.setFlags (Flags.sub .q (s.regs.get .rsi) (-1#64) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i139,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.readMem,Ea.addr,Ea.offset,show Scale.s98.toVal = 8 from rfl,trunc_q]
  <;> rfl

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
private theorem i119Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i119 p) s) :
    At e b (i+7) mem ∧ b.regs.get .r8 = s.regs.get .rsi * addr p.bytes ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i119,step_imulr .q .r8 _ (some (addr p.bytes)) (show Live s from h.live) rfl rfl]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ hg _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Cpu.readOperand,getReg_q,Value.writeView,Regs.get_set_same,mulExact,trunc_q]
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i106Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i106 s) :
    At e b (i+7) mem ∧ b.regs.get .r10 = ((s.mem.readSize .q (s.regs.get .rdi + addr 264))) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i106Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hj
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i113Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i113 s) :
    At e b (i+3) mem ∧ b.regs.get .r10 = (s.regs.get .r10 + s.regs.get .rdi) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i113Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hj
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i116Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i116 s) :
    At e b (i+3) mem ∧ b.regs.get .rsi = ((s.mem.readSize .q (s.regs.get .rsi + addr 0))) ∧
      ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  rw [hb,i116Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hj
    cases g <;> first | rfl | exact (hrsi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i126Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i126 s) :
    At e b (i+3) mem ∧ b.regs.get .r8 = (s.regs.get .r8 + s.regs.get .r10) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i126Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hj
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i135Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i135 s) :
    At e b (i+4) mem ∧ b.regs.get .rsi = ((s.mem.readSize .q (s.regs.get .r8 + addr 80))) ∧
      ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  rw [hb,i135Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hj
    cases g <;> first | rfl | exact (hrsi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i145Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i145 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (33#64) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i145Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hj
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i214Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = (0) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i214Step h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hj
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i129Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i129 s) :
    At e b (i+4) mem ∧ Cc.eval .be b.flags = decide ((s.mem.readSize .q (s.regs.get .r8 + addr 64)).toNat ≤ (s.regs.get .r9).toNat) ∧ b.regs = s.regs := by
  rw [hb,i129Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  simp only [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,Flags.fromResult,Value.isZero,
    Flags.subResult,trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp
  bv_omega

private theorem i139Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i139 s) :
    At e b (i+4) mem ∧ Cc.eval .ne b.flags = decide (s.regs.get .rsi ≠ -1#64) ∧ b.regs = s.regs := by
  rw [hb,i139Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  simp only [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,Flags.fromResult,Value.isZero,
    Flags.subResult,trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp
  bv_omega

private theorem jump133 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 133 e.cpu.mem) (ht : t = step i133 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .be s.flags = decide P) :
    At e t (if P then 157 else 135) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 135 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (22) = e.base + addr 157 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (22)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨157,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 157 else e.base+addr 135} := by
    rw [ht,i133,step_jcc .be _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump143 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 143 e.cpu.mem) (ht : t = step i143 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 119 else 145) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 145 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (-26) = e.base + addr 119 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-26)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨119,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 119 else e.base+addr 145} := by
    rw [ht,i143,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


private theorem jump104 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 104 e.cpu.mem) (ht : t = step i104 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 151 else 106) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 106 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (45) = e.base + addr 151 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (45)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨151,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 151 else e.base+addr 106} := by
    rw [ht,i104,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


def returnData (e : Env) : List DataAccess := [⟨false,e.cpu.regs.get .rsp,8⟩]
private theorem i211Step {s : Cpu} (h : s.ms = none) :
    X86.step i211 s = (s.writeMem .q (s.regs.get .rcx) (s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i211,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s91.toVal = 1 from rfl,show Scale.s98.toVal = 8 from rfl] <;> rfl

def errLog33 (e : Env) : Log := [(e.base+addr 145,i145),(e.base+addr 150,returnInstr)]

private theorem err33 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) {b : Cpu} (B : At e b 145 e.cpu.mem) (h : ref m a = (33,none)) :
    Runs e m a b (errLog33 e) (returnData e) := by
  obtain ⟨c,hc⟩ : ∃ c, c = step i145 b := ⟨_,rfl⟩
  obtain ⟨C,v,_⟩ := i145Write B hc
  have last := done he ha 150 rfl (by decide) c C (ha.1.loaded ▸ ha.2.loaded) (by
    rw [v,show e.cpu.mem.read = m from funext ha.2.memory]
    exact postError he h)
  exact prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl (items := []) rfl last

private theorem i151Step {s : Cpu} (h : s.ms = none) :
    X86.step i151 s =
      (s.setReg .d .rax (4#64)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i151,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s98.toVal = 8 from rfl,show Scale.s91.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i151Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i151 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (4#64) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i151Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hrsi hx hj
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

def errLog4 (e : Env) : Log := [(e.base+addr 151,i151),(e.base+addr 156,returnInstr)]

private theorem err4 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) {b : Cpu} (B : At e b 151 e.cpu.mem) (h : ref m a = (4,none)) :
    Runs e m a b (errLog4 e) (returnData e) := by
  obtain ⟨c,hc⟩ : ∃ c, c = step i151 b := ⟨_,rfl⟩
  obtain ⟨C,v,_⟩ := i151Write B hc
  have last := done he ha 156 rfl (by decide) c C (ha.1.loaded ▸ ha.2.loaded) (by
    rw [v,show e.cpu.mem.read = m from funext ha.2.memory]
    exact postError he h)
  exact prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl (items := []) rfl last

open lantern_db_size (put next)
def shifted (s : Cpu) (kind : ShiftKind) (reg : GPR) (count : Nat) (value : Val) : Cpu :=
  next { put s reg value with
    flags := Flags.shiftFlags kind .q (s.regs.get reg) value count
      (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
      (s.oracle.bits (s.oracle.cursor + 2)) s.flags
    oracle := { s.oracle with cursor := s.oracle.cursor + 3 } } 4

theorem scaleStep (p : Shape) (s : Cpu) (h : Live s) :
    step (i96 p) s = shifted s .shl .r9 (amount p) (s.regs.get .r9 <<< amount p) := by
  have hc : Flags.shiftCount .q (BitVec.ofNat 8 (amount p)) = amount p := by cases p <;> decide
  have hn : Flags.shiftCount .q (BitVec.ofNat 8 (amount p)) ≠ 0 := by cases p <;> decide
  rw [i96, step_shift_reg_nonzero .shl .q .r9 _ h hn]
  simp only [hc, getReg_q, trunc_q, Value.writeView]
  rfl

theorem limitStep (p : Shape) (s : Cpu) (h : Live s) :
    step (i100 p) s =
    shifted s .shr .rax (64 - amount p) (s.regs.get .rax >>> (64 - amount p)) := by
  have hc : Flags.shiftCount .q (BitVec.ofNat 8 (64 - amount p)) = 64 - amount p := by cases p <;> decide
  have hn : Flags.shiftCount .q (BitVec.ofNat 8 (64 - amount p)) ≠ 0 := by cases p <;> decide
  rw [i100, step_shift_reg_nonzero .shr .q .rax _ h hn]
  simp only [hc, getReg_q, trunc_q, Value.writeView]
  rfl

theorem limitZF (s : Cpu) (p : Shape) (word : Val) :
    (shifted s .shr .rax (64 - amount p) word).flags.zf = (word == 0) := by
  dsimp only [shifted, Flags.shiftFlags, Flags.fromResult, Value.isZero]
  rw [trunc_q]


private theorem setResult {e : Env} {s b : Cpu} {i : Nat} {mem : Mem} {dst : GPR}
    (h : At e s i mem) (n : Nat) (v : Val)
    (notSaved : dst = .rax ∨ dst = .r9 ∨ dst = .rdi ∨ dst = .rsi)
    (base : Cpu) (same : base.regs = s.regs) (live : base.ms = s.ms)
    (hm : base.mem = s.mem) (df : base.flags.df = s.flags.df) (fp : floatingState base = floatingState s)
    (hb : b = (base.setReg .q dst v).setRip (s.rip + addr n)) :
    At e b (i+n) mem ∧ b.regs.get dst = v ∧ ∀ g, g ≠ dst → b.regs.get g = s.regs.get g := by
  rw [hb]
  refine ⟨h.same (len := n) (live.trans h.live) rfl hm ?_ df fp,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hj
    rw [← same]
    rcases notSaved with rfl|rfl|rfl|rfl <;> cases g <;> first | rfl | contradiction
  · cases dst <;> rfl
  · intro g hg
    rw [← same]
    rcases notSaved with rfl|rfl|rfl|rfl <;> cases g <;> first | rfl | contradiction

private theorem i90Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i90 s) :
    At e b (i+3) mem ∧ b.regs.get .r9 = s.mem.readSize .q (s.regs.get .rdx + addr 0) ∧
      (∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g) := by
  exact setResult (b := b) (dst := .r9) h 3 (s.mem.readSize .q (s.regs.get .rdx + addr 0)) (by decide) s
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i90,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)

private theorem i93Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i93 s) :
    At e b (i+3) mem ∧ b.regs.get .rax = s.regs.get .r9 ∧
      (∀ g, g ≠ .rax → b.regs.get g = s.regs.get g) := by
  exact setResult (b := b) (dst := .rax) h 3 (s.regs.get .r9) (by decide) s
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i93,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)

private theorem i157Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i157 s) :
    At e b (i+3) mem ∧ b.regs.get .rsi = s.mem.readSize .q (s.regs.get .r8 + addr 0) ∧
      (∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g) := by
  exact setResult (b := b) (dst := .rsi) h 3 (s.mem.readSize .q (s.regs.get .r8 + addr 0)) (by decide) s
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i157,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)

private theorem i160Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i160 s) :
    At e b (i+4) mem ∧ b.regs.get .rsi = s.regs.get .rsi ^^^ s.mem.readSize .q (s.regs.get .rdx + addr 8) ∧
      (∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g) := by
  exact setResult (b := b) (dst := .rsi) h 4 (s.regs.get .rsi ^^^ s.mem.readSize .q (s.regs.get .rdx + addr 8)) (by decide) (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rsi ^^^ s.mem.readSize .q (s.regs.get .rdx + addr 8)) s.undefBit.1 s.flags))
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i160,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)

private theorem i164Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i164 s) :
    At e b (i+4) mem ∧ b.regs.get .rdi = s.mem.readSize .q (s.regs.get .r8 + addr 8) ∧
      (∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g) := by
  exact setResult (b := b) (dst := .rdi) h 4 (s.mem.readSize .q (s.regs.get .r8 + addr 8)) (by decide) s
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i164,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)

private theorem i168Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i168 s) :
    At e b (i+4) mem ∧ b.regs.get .rdi = s.regs.get .rdi ^^^ s.mem.readSize .q (s.regs.get .rdx + addr 16) ∧
      (∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g) := by
  exact setResult (b := b) (dst := .rdi) h 4 (s.regs.get .rdi ^^^ s.mem.readSize .q (s.regs.get .rdx + addr 16)) (by decide) (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rdi ^^^ s.mem.readSize .q (s.regs.get .rdx + addr 16)) s.undefBit.1 s.flags))
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i168,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)

private theorem i172Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i172 s) :
    At e b (i+3) mem ∧ b.regs.get .rsi = s.regs.get .rsi ||| s.regs.get .rdi ∧
      (∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g) ∧ Cc.eval .e b.flags = (s.regs.get .rsi ||| s.regs.get .rdi == 0) := by
  have fact := setResult (b := b) (dst := .rsi) h 3 (s.regs.get .rsi ||| s.regs.get .rdi) (by decide) (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rsi ||| s.regs.get .rdi) s.undefBit.1 s.flags))
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i172,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)
  refine ⟨fact.1,fact.2.1,fact.2.2,?_⟩
  rw [hb]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  simp [X86.step,i172,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.setFlags,Cpu.setReg,Cpu.setRip,Cc.eval,Flags.logic,
    Flags.fromResult,Value.isZero, trunc_q]

private theorem i175Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i175 s) :
    At e b (i+4) mem ∧ b.regs.get .rdi = s.mem.readSize .q (s.regs.get .r8 + addr 16) ∧
      (∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g) := by
  exact setResult (b := b) (dst := .rdi) h 4 (s.mem.readSize .q (s.regs.get .r8 + addr 16)) (by decide) s
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i175,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)

private theorem i179Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i179 s) :
    At e b (i+4) mem ∧ b.regs.get .rdi = s.regs.get .rdi ^^^ s.mem.readSize .q (s.regs.get .rdx + addr 24) ∧
      (∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g) := by
  exact setResult (b := b) (dst := .rdi) h 4 (s.regs.get .rdi ^^^ s.mem.readSize .q (s.regs.get .rdx + addr 24)) (by decide) (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rdi ^^^ s.mem.readSize .q (s.regs.get .rdx + addr 24)) s.undefBit.1 s.flags))
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i179,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)

private theorem i183Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i183 s) :
    At e b (i+3) mem ∧ b.regs.get .rsi = s.regs.get .rsi ||| s.regs.get .rdi ∧
      (∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g) ∧ Cc.eval .e b.flags = (s.regs.get .rsi ||| s.regs.get .rdi == 0) := by
  have fact := setResult (b := b) (dst := .rsi) h 3 (s.regs.get .rsi ||| s.regs.get .rdi) (by decide) (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rsi ||| s.regs.get .rdi) s.undefBit.1 s.flags))
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i183,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)
  refine ⟨fact.1,fact.2.1,fact.2.2,?_⟩
  rw [hb]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  simp [X86.step,i183,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.setFlags,Cpu.setReg,Cpu.setRip,Cc.eval,Flags.logic,
    Flags.fromResult,Value.isZero, trunc_q]

private theorem i186Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i186 s) :
    At e b (i+4) mem ∧ b.regs.get .rdi = s.mem.readSize .q (s.regs.get .r8 + addr 24) ∧
      (∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g) := by
  exact setResult (b := b) (dst := .rdi) h 4 (s.mem.readSize .q (s.regs.get .r8 + addr 24)) (by decide) s
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i186,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)

private theorem i190Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i190 s) :
    At e b (i+4) mem ∧ b.regs.get .rdi = s.regs.get .rdi ^^^ s.mem.readSize .q (s.regs.get .rdx + addr 32) ∧
      (∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g) := by
  exact setResult (b := b) (dst := .rdi) h 4 (s.regs.get .rdi ^^^ s.mem.readSize .q (s.regs.get .rdx + addr 32)) (by decide) (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rdi ^^^ s.mem.readSize .q (s.regs.get .rdx + addr 32)) s.undefBit.1 s.flags))
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i190,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)

private theorem i194Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i194 s) :
    At e b (i+3) mem ∧ b.regs.get .rsi = s.regs.get .rsi ||| s.regs.get .rdi ∧
      (∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g) ∧ Cc.eval .e b.flags = (s.regs.get .rsi ||| s.regs.get .rdi == 0) := by
  have fact := setResult (b := b) (dst := .rsi) h 3 (s.regs.get .rsi ||| s.regs.get .rdi) (by decide) (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rsi ||| s.regs.get .rdi) s.undefBit.1 s.flags))
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i194,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)
  refine ⟨fact.1,fact.2.1,fact.2.2,?_⟩
  rw [hb]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  simp [X86.step,i194,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.setFlags,Cpu.setReg,Cpu.setRip,Cc.eval,Flags.logic,
    Flags.fromResult,Value.isZero, trunc_q]

private theorem i96Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i96 p) s) :
    At e b (i+4) mem ∧ b.regs.get .r9 = s.regs.get .r9 <<< amount p ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,scaleStep p _ h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hj
    cases g <;> first | rfl | contradiction
  · intro g hg; cases g <;> first | rfl | contradiction

private theorem i100Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i100 p) s) :
    At e b (i+4) mem ∧ b.regs.get .rax = s.regs.get .rax >>> (64 - amount p) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,limitStep p _ h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hj
    cases g <;> first | rfl | contradiction
  · intro g hg; cases g <;> first | rfl | contradiction


private theorem mark {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i197 s) (zero : s.regs.get .rax = 0) :
    At e b (i+3) mem ∧ b.regs.get .rax = (if Cc.e.eval s.flags then 1 else 0) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  apply setResult (dst := .rax) h 3 _ (by decide) s rfl rfl rfl rfl rfl
  rw [hb,i197,step_setcc_reg .e .rax h.live,zero]
  cases Cc.e.eval s.flags <;> rfl


private theorem i0Step {s : Cpu} (h : s.ms = none) :
    X86.step i0 s = (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rdx + addr 0))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i0Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i0 s) :
    At e b (i+3) mem ∧ b.regs.get .r8 = (s.mem.readSize .q (s.regs.get .rdx + addr 0)) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i0Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hj
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i3Step {s : Cpu} (h : s.ms = none) :
    X86.step i3 s = (s.setReg .q .r9 (s.mem.readSize .q (s.regs.get .rsi + addr 0))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i3,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i3Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i3 s) :
    At e b (i+3) mem ∧ b.regs.get .r9 = (s.mem.readSize .q (s.regs.get .rsi + addr 0)) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i3Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hj
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i13Step {s : Cpu} (h : s.ms = none) :
    X86.step i13 s = (s.setReg .q .r10 (s.mem.readSize .q (s.regs.get .rdi + addr 264))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i13,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i13Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i13 s) :
    At e b (i+7) mem ∧ b.regs.get .r10 = (s.mem.readSize .q (s.regs.get .rdi + addr 264)) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i13Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hj
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i26Step {s : Cpu} (h : s.ms = none) :
    X86.step i26 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .r9 + addr 64))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i26,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i26Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i26 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .r9 + addr 64)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i26Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hj
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i34Step {s : Cpu} (h : s.ms = none) :
    X86.step i34 s = (s.setReg .q .r10 (s.mem.readSize .q (s.regs.get .r9 + addr 88))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i34Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i34 s) :
    At e b (i+4) mem ∧ b.regs.get .r10 = (s.mem.readSize .q (s.regs.get .r9 + addr 88)) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i34Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hj
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i38Step {s : Cpu} (h : s.ms = none) :
    X86.step i38 s = (s.setReg .q .r9 (s.mem.readSize .q (s.regs.get .r9 + addr 128))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i38,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i38Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i38 s) :
    At e b (i+7) mem ∧ b.regs.get .r9 = (s.mem.readSize .q (s.regs.get .r9 + addr 128)) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i38Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hj
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i58Step {s : Cpu} (h : s.ms = none) :
    X86.step i58 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi + addr 24))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i58,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i58Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i58 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rdi + addr 24)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i58Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hj
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i20Step {s : Cpu} (h : s.ms = none) :
    X86.step i20 s = ((s.setFlags (Flags.add .q (s.regs.get .r10) (s.regs.get .rdi) s.flags)).setReg .q .r10 (s.regs.get .r10 + s.regs.get .rdi)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i20,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i20Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i20 s) :
    At e b (i+3) mem ∧ b.regs.get .r10 = (s.regs.get .r10 + s.regs.get .rdi) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i20Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hj
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i23Step {s : Cpu} (h : s.ms = none) :
    X86.step i23 s = ((s.setFlags (Flags.add .q (s.regs.get .r9) (s.regs.get .r10) s.flags)).setReg .q .r9 (s.regs.get .r9 + s.regs.get .r10)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i23,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i23Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i23 s) :
    At e b (i+3) mem ∧ b.regs.get .r9 = (s.regs.get .r9 + s.regs.get .r10) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i23Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hj
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i72Step {s : Cpu} (h : s.ms = none) :
    X86.step i72 s = ((s.setFlags (Flags.add .q (s.regs.get .r10) (2) s.flags)).setReg .q .r10 (s.regs.get .r10 + 2)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i72,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i72Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i72 s) :
    At e b (i+4) mem ∧ b.regs.get .r10 = (s.regs.get .r10 + 2) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i72Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hj
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i86Step {s : Cpu} (h : s.ms = none) :
    X86.step i86 s = (s.setReg .q .rdx (s.regs.get .rdi + addr 64)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i86,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i86Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i86 s) :
    At e b (i+4) mem ∧ b.regs.get .rdx = (s.regs.get .rdi + addr 64) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i86Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hj
    cases g <;> first | rfl | exact (hx rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i52Step {s : Cpu} (h : s.ms = none) :
    X86.step i52 s = (s.setReg .q .r11 (1)).setRip (s.rip + 6) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i52,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i52Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i52 s) :
    At e b (i+6) mem ∧ b.regs.get .r11 = (1) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i52Step h.live]
  refine ⟨h.same (len := 6) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hj
    cases g <;> first | rfl | exact (hj rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i83Step {s : Cpu} (h : s.ms = none) :
    X86.step i83 s = ((s.undefBit.2.setFlags (Flags.logic .d (Value.trunc .d (s.regs.get .r11) ^^^ Value.trunc .d (s.regs.get .r11)) s.undefBit.1 s.flags)).setReg .q .r11 (0)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i83,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i83Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i83 s) :
    At e b (i+3) mem ∧ b.regs.get .r11 = (0) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i83Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hj
    cases g <;> first | rfl | exact (hj rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i208Step {s : Cpu} (h : s.ms = none) :
    X86.step i208 s = ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rax &&& s.regs.get .r11) s.undefBit.1 s.flags)).setReg .q .rax (s.regs.get .rax &&& s.regs.get .r11)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i208,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i208Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i208 s) :
    At e b (i+3) mem ∧ b.regs.get .rax = (s.regs.get .rax &&& s.regs.get .r11) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i208Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hj
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i48Step {s : Cpu} (h : s.ms = none) :
    X86.step i48 s = (s.setReg .q .r10 (if Cc.eval .a s.flags then s.regs.get .r9 else s.regs.get .r10)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i48,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i48Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i48 s) :
    At e b (i+4) mem ∧ b.regs.get .r10 = (if Cc.eval .a s.flags then s.regs.get .r9 else s.regs.get .r10) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i48Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hj
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i204Step {s : Cpu} (h : s.ms = none) :
    X86.step i204 s = (s.setReg .q .rax (if Cc.eval .e s.flags then s.regs.get .r11 else s.regs.get .rax)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i204,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i204Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i204 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (if Cc.eval .e s.flags then s.regs.get .r11 else s.regs.get .rax) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i204Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hj
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i6Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i6 p) s) :
    At e b (i+7) mem ∧ b.regs.get .r9 = s.regs.get .r9 * addr p.bytes ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i6,step_imulr .q .r9 _ (some (addr p.bytes)) (show Live s from h.live) rfl rfl]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ hg _ _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Cpu.readOperand,getReg_q,Value.writeView,Regs.get_set_same,mulExact,trunc_q]
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
theorem blockStep (p : Shape) (s : Cpu) (h : Live s) :
    step (i30 p) s =
    shifted s .shr .rax (amount p) (s.regs.get .rax >>> (amount p)) := by
  have hc : Flags.shiftCount .q (BitVec.ofNat 8 (amount p)) = amount p := by cases p <;> decide
  have hn : Flags.shiftCount .q (BitVec.ofNat 8 (amount p)) ≠ 0 := by cases p <;> decide
  rw [i30, step_shift_reg_nonzero .shr .q .rax _ h hn]
  simp only [hc, getReg_q, trunc_q, Value.writeView]
  rfl

private theorem i30Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i30 p) s) :
    At e b (i+4) mem ∧ b.regs.get .rax = s.regs.get .rax >>> (amount p) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,blockStep p _ h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hj
    cases g <;> first | rfl | contradiction
  · intro g hg; cases g <;> first | rfl | contradiction

private theorem i45Step {s : Cpu} (h : s.ms = none) :
    X86.step i45 s = (s.setFlags (Flags.sub .q (s.regs.get .r8) (s.regs.get .rax) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i45,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i45Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i45 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .r8) (s.regs.get .rax) s.flags)).flags := by
  rw [hb,i45Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem i62Step {s : Cpu} (h : s.ms = none) :
    X86.step i62 s = (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rax &&& s.regs.get .rax) s.undefBit.1 s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i62,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i62Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i62 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rax &&& s.regs.get .rax) s.undefBit.1 s.flags)).flags := by
  rw [hb,i62Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem i67Step {s : Cpu} (h : s.ms = none) :
    X86.step i67 s = (s.setFlags (Flags.sub .q (s.regs.get .r10) (s.regs.get .rax) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i67,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i67Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i67 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .r10) (s.regs.get .rax) s.flags)).flags := by
  rw [hb,i67Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem i78Step {s : Cpu} (h : s.ms = none) :
    X86.step i78 s = (s.setFlags (Flags.sub .q (s.regs.get .r10) (s.regs.get .r8) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i78,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i78Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i78 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .r10) (s.regs.get .r8) s.flags)).flags := by
  rw [hb,i78Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem i200Step {s : Cpu} (h : s.ms = none) :
    X86.step i200 s = (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.get .rdx + addr 0)) (0) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i200,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i200Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i200 s) :
    At e b (i+4) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.get .rdx + addr 0)) (0) s.flags)).flags := by
  rw [hb,i200Step h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩
private theorem jump65 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 65 e.cpu.mem) (ht : t = step i65 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .e s.flags = decide P) :
    At e t (if P then 86 else 67) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 67 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (19) = e.base + addr 86 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (19)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨86,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 86 else e.base+addr 67} := by
    rw [ht,i65,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump70 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 70 e.cpu.mem) (ht : t = step i70 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .e s.flags = decide P) :
    At e t (if P then 86 else 72) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 72 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (14) = e.base + addr 86 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (14)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨86,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 86 else e.base+addr 72} := by
    rw [ht,i70,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump76 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 76 e.cpu.mem) (ht : t = step i76 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .b s.flags = decide P) :
    At e t (if P then 151 else 78) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 78 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (73) = e.base + addr 151 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (73)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨151,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 151 else e.base+addr 78} := by
    rw [ht,i76,step_jcc .b _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump81 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 81 e.cpu.mem) (ht : t = step i81 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ae s.flags = decide P) :
    At e t (if P then 86 else 83) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 83 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (3) = e.base + addr 86 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (3)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨86,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 86 else e.base+addr 83} := by
    rw [ht,i81,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
def finishLog (e : Env) : Log :=
  [(e.base+addr 157,i157),
   (e.base+addr 160,i160),
   (e.base+addr 164,i164),
   (e.base+addr 168,i168),
   (e.base+addr 172,i172),
   (e.base+addr 175,i175),
   (e.base+addr 179,i179),
   (e.base+addr 183,i183),
   (e.base+addr 186,i186),
   (e.base+addr 190,i190),
   (e.base+addr 194,i194),
   (e.base+addr 197,i197),
   (e.base+addr 200,i200),(e.base+addr 204,i204),(e.base+addr 208,i208),
   (e.base+addr 211,i211),
   (e.base+addr 214,zeroStatus),
   (e.base+addr 216,returnInstr)]


def exitData (e : Env) (a : Args) (i : Nat) : List DataAccess :=
  [⟨false,addr (row a i),8⟩,⟨false,addr (a.slot+8),8⟩,
   ⟨false,addr (row a i+8),8⟩,⟨false,addr (a.slot+16),8⟩,
   ⟨false,addr (row a i+16),8⟩,⟨false,addr (a.slot+24),8⟩,
   ⟨false,addr (row a i+24),8⟩,⟨false,addr (a.slot+32),8⟩,
   ⟨false,addr a.slot,8⟩,⟨true,addr a.out,8⟩,⟨false,e.cpu.regs.get .rsp,8⟩]

private theorem writeFlag {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {b : Cpu} (B : At e b 211 e.cpu.mem) (i : Nat)
    (value : b.regs.get .rax = addr (matchesRoot m a i))
    (hit : ref m a = (0,some (matchesRoot m a i))) :
    Runs e m a b [(e.base+addr 211,i211),(e.base+addr 214,zeroStatus),(e.base+addr 216,returnInstr)]
      [⟨true,addr a.out,8⟩,⟨false,e.cpu.regs.get .rsp,8⟩] := by
  obtain ⟨c,hc⟩ : ∃ c, c = step i211 b := ⟨_,rfl⟩
  obtain ⟨f,hf⟩ : ∃ f, f = step zeroStatus c := ⟨_,rfl⟩
  have out : b.regs.get .rcx = addr a.out :=
    (B.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.argValues 3 (by simp [argsList]))
  let first := e.cpu.mem.writeSize .q (addr a.out) (addr (matchesRoot m a i))
  have C : At e c 214 first := by
    rw [hc,i211Step B.live,out,value]
    exact ⟨B.live,by rw [Cpu.setRip_rip,B.pc,BitVec.add_assoc];rfl,
      by change b.mem.writeSize _ _ _ = _;rw [B.memory] <;> rfl,B.regs,B.direction,B.fp⟩
  obtain ⟨img,w⟩ := write ha (old := e.cpu.mem) (ha.1.loaded ▸ ha.2.loaded) a.out (matchesRoot m a i)
    he.outFits (by have := flagBound m a i;omega) (fun _ h => h)
  obtain ⟨F,v,_⟩ := i214Write C hf
  have last := done he ha 216 rfl (by decide) f F img (by
    rw [v]
    rw [show e.cpu.mem.read = m from funext ha.2.memory] at w
    exact postHit he hit w)
  have clear := prepend ha C (C.memory.symm ▸ img) rfl (by decide) hf rfl rfl rfl (items := []) rfl last
  have w1 : accessOf i211 b = [⟨true,addr a.out,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i211,Ea.addr,Ea.offset,out]
  exact prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl w1 clear


private theorem combineExit {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {s200 : Cpu} (H200 : At e s200 200 e.cpu.mem) (i : Nat)
    (cp : s200.regs.get .rdx = addr a.slot) (jg : s200.regs.get .r11 = addr (gate m a))
    (val : s200.regs.get .rax = addr (CheckpointIs.matchesRoot m a i))
    (hit : ref m a = (0,some (matchesRoot m a i))) :
    Runs e m a s200 [(e.base+addr 200,i200),(e.base+addr 204,i204),(e.base+addr 208,i208),
      (e.base+addr 211,i211),(e.base+addr 214,zeroStatus),(e.base+addr 216,returnInstr)]
      [⟨false,addr a.slot,8⟩,⟨true,addr a.out,8⟩,⟨false,e.cpu.regs.get .rsp,8⟩] := by
  obtain ⟨s204,eq200⟩ : ∃ t, t = step i200 s200 := ⟨_,rfl⟩
  obtain ⟨H204,regs200,flags200⟩ := i200Write H200 eq200
  have load200 : s200.mem.readSize .q (s200.regs.get .rdx + addr 0) = addr (target m a) := by
    rw [cp,BitVec.add_zero,H200.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits a.slot 8 by
      have hf := he.slotFit;unfold Fits at hf ⊢;omega)
  have obs200 : accessOf i200 s200 = [⟨false,addr a.slot,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i200,Ea.addr,Ea.offset,cp]
  have test : Cc.eval .e s204.flags = decide (target m a = 0) := by
    rw [flags200,load200]
    simp only [Cpu.setFlags,cc_eq,← BitVec.toNat_inj,wordNat (show target m a < 2^64 from SeenSize.u64At_lt ..)] <;> rfl
  obtain ⟨s208,eq204⟩ : ∃ t, t = step i204 s204 := ⟨_,rfl⟩
  obtain ⟨H208,set204,keep204⟩ := i204Write H204 eq204
  obtain ⟨s211,eq208⟩ : ∃ t, t = step i208 s208 := ⟨_,rfl⟩
  obtain ⟨H211,set208,keep208⟩ := i208Write H208 eq208
  have value : s211.regs.get .rax = addr (matchesRoot m a i) := by
    rw [set208,set204,test,keep204 .r11 (by decide),regs200,jg,val,chooseVal,andFlag]
  have rest := writeFlag he ha H211 i value hit
  have run208 := prepend ha H208 (loaded ha H208) (op := i208) rfl (by change 208 + 3 ≤ 217;decide) eq208 rfl rfl rfl (items := []) rfl rest
  have run204 := prepend ha H204 (loaded ha H204) (op := i204) rfl (by change 204 + 4 ≤ 217;decide) eq204 rfl rfl rfl (items := []) rfl run208
  have run200 := prepend ha H200 (loaded ha H200) (op := i200) rfl (by change 200 + 4 ≤ 217;decide) eq200 rfl rfl rfl obs200 run204
  exact run200
private theorem finishExit {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {s157 : Cpu} (H157 : At e s157 157 e.cpu.mem) (i : Nat) (live : i < a.size)
    (ptr : s157.regs.get .r8 = addr (row a i)) (zero : s157.regs.get .rax = 0)
    (cp : s157.regs.get .rdx = addr a.slot) (jg : s157.regs.get .r11 = addr (gate m a))
    (hit : ref m a = (0,some (matchesRoot m a i))) : Runs e m a s157 (finishLog e) (exitData e a i) := by
  have fit := bounds he live
  obtain ⟨s160,eq157⟩ : ∃ b, b = step i157 s157 := ⟨_,rfl⟩
  obtain ⟨H160,set157,keep157⟩ := i157Write H157 eq157
  have loc157 : s157.regs.get .r8 + addr 0 = addr (row a i+0) := by
    rw [ptr,← BitVec.ofNat_add]
  have load157 : s157.mem.readSize .q (s157.regs.get .r8 + addr 0) = addr (u64At m (row a i+0)) := by
    rw [loc157,H157.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (row a i+0) 8 by
      have hf := he.storeFit;unfold Fits at hf ⊢;unfold row;omega)
  have obs157 : accessOf i157 s157 = [⟨false,addr (row a i+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i157,Ea.addr,Ea.offset] <;> simpa [addr] using loc157
  obtain ⟨s164,eq160⟩ : ∃ b, b = step i160 s160 := ⟨_,rfl⟩
  obtain ⟨H164,set160,keep160⟩ := i160Write H160 eq160
  have cp160 : s160.regs.get .rdx = addr a.slot := by rw [keep157 .rdx (by decide), cp]
  have loc160 : s160.regs.get .rdx + addr 8 = addr (a.slot+8) := by
    rw [cp160,← BitVec.ofNat_add]
  have load160 : s160.mem.readSize .q (s160.regs.get .rdx + addr 8) = addr (u64At m (a.slot+8)) := by
    rw [loc160,H160.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.slot+8) 8 by
      have hf := he.slotFit;unfold Fits at hf ⊢;omega)
  have obs160 : accessOf i160 s160 = [⟨false,addr (a.slot+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i160,Ea.addr,Ea.offset] <;> simpa [addr] using loc160
  have v160 : s164.regs.get .rsi = diff m a i 0 := by
    rw [set160,set157,load157,load160]; rfl
  obtain ⟨s168,eq164⟩ : ∃ b, b = step i164 s164 := ⟨_,rfl⟩
  obtain ⟨H168,set164,keep164⟩ := i164Write H164 eq164
  have loc164 : s164.regs.get .r8 + addr 8 = addr (row a i+8) := by
    rw [keep160 .r8 (by decide),keep157 .r8 (by decide),ptr,← BitVec.ofNat_add]
  have load164 : s164.mem.readSize .q (s164.regs.get .r8 + addr 8) = addr (u64At m (row a i+8)) := by
    rw [loc164,H164.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (row a i+8) 8 by
      have hf := he.storeFit;unfold Fits at hf ⊢;unfold row;omega)
  have obs164 : accessOf i164 s164 = [⟨false,addr (row a i+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i164,Ea.addr,Ea.offset] <;> simpa [addr] using loc164
  obtain ⟨s172,eq168⟩ : ∃ b, b = step i168 s168 := ⟨_,rfl⟩
  obtain ⟨H172,set168,keep168⟩ := i168Write H168 eq168
  have cp168 : s168.regs.get .rdx = addr a.slot := by rw [keep164 .rdx (by decide), keep160 .rdx (by decide), keep157 .rdx (by decide), cp]
  have loc168 : s168.regs.get .rdx + addr 16 = addr (a.slot+16) := by
    rw [cp168,← BitVec.ofNat_add]
  have load168 : s168.mem.readSize .q (s168.regs.get .rdx + addr 16) = addr (u64At m (a.slot+16)) := by
    rw [loc168,H168.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.slot+16) 8 by
      have hf := he.slotFit;unfold Fits at hf ⊢;omega)
  have obs168 : accessOf i168 s168 = [⟨false,addr (a.slot+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i168,Ea.addr,Ea.offset] <;> simpa [addr] using loc168
  have v168 : s172.regs.get .rdi = diff m a i 8 := by
    rw [set168,set164,load164,load168]; rfl
  obtain ⟨s175,eq172⟩ : ∃ b, b = step i172 s172 := ⟨_,rfl⟩
  obtain ⟨H175,set172,keep172,flag172⟩ := i172Write H172 eq172
  have v172 : s175.regs.get .rsi = diff m a i 0 ||| diff m a i 8 := by
    rw [set172,keep168 .rsi (by decide),keep164 .rsi (by decide),v160,v168]
  obtain ⟨s179,eq175⟩ : ∃ b, b = step i175 s175 := ⟨_,rfl⟩
  obtain ⟨H179,set175,keep175⟩ := i175Write H175 eq175
  have loc175 : s175.regs.get .r8 + addr 16 = addr (row a i+16) := by
    rw [keep172 .r8 (by decide),keep168 .r8 (by decide),keep164 .r8 (by decide),keep160 .r8 (by decide),keep157 .r8 (by decide),ptr,← BitVec.ofNat_add]
  have load175 : s175.mem.readSize .q (s175.regs.get .r8 + addr 16) = addr (u64At m (row a i+16)) := by
    rw [loc175,H175.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (row a i+16) 8 by
      have hf := he.storeFit;unfold Fits at hf ⊢;unfold row;omega)
  have obs175 : accessOf i175 s175 = [⟨false,addr (row a i+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i175,Ea.addr,Ea.offset] <;> simpa [addr] using loc175
  obtain ⟨s183,eq179⟩ : ∃ b, b = step i179 s179 := ⟨_,rfl⟩
  obtain ⟨H183,set179,keep179⟩ := i179Write H179 eq179
  have cp179 : s179.regs.get .rdx = addr a.slot := by rw [keep175 .rdx (by decide), keep172 .rdx (by decide), keep168 .rdx (by decide), keep164 .rdx (by decide), keep160 .rdx (by decide), keep157 .rdx (by decide), cp]
  have loc179 : s179.regs.get .rdx + addr 24 = addr (a.slot+24) := by
    rw [cp179,← BitVec.ofNat_add]
  have load179 : s179.mem.readSize .q (s179.regs.get .rdx + addr 24) = addr (u64At m (a.slot+24)) := by
    rw [loc179,H179.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.slot+24) 8 by
      have hf := he.slotFit;unfold Fits at hf ⊢;omega)
  have obs179 : accessOf i179 s179 = [⟨false,addr (a.slot+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i179,Ea.addr,Ea.offset] <;> simpa [addr] using loc179
  have v179 : s183.regs.get .rdi = diff m a i 16 := by
    rw [set179,set175,load175,load179]; rfl
  obtain ⟨s186,eq183⟩ : ∃ b, b = step i183 s183 := ⟨_,rfl⟩
  obtain ⟨H186,set183,keep183,flag183⟩ := i183Write H183 eq183
  have v183 : s186.regs.get .rsi = diff m a i 0 ||| diff m a i 8 ||| diff m a i 16 := by
    rw [set183,keep179 .rsi (by decide),keep175 .rsi (by decide),v172,v179]
  obtain ⟨s190,eq186⟩ : ∃ b, b = step i186 s186 := ⟨_,rfl⟩
  obtain ⟨H190,set186,keep186⟩ := i186Write H186 eq186
  have loc186 : s186.regs.get .r8 + addr 24 = addr (row a i+24) := by
    rw [keep183 .r8 (by decide),keep179 .r8 (by decide),keep175 .r8 (by decide),keep172 .r8 (by decide),keep168 .r8 (by decide),keep164 .r8 (by decide),keep160 .r8 (by decide),keep157 .r8 (by decide),ptr,← BitVec.ofNat_add]
  have load186 : s186.mem.readSize .q (s186.regs.get .r8 + addr 24) = addr (u64At m (row a i+24)) := by
    rw [loc186,H186.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (row a i+24) 8 by
      have hf := he.storeFit;unfold Fits at hf ⊢;unfold row;omega)
  have obs186 : accessOf i186 s186 = [⟨false,addr (row a i+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i186,Ea.addr,Ea.offset] <;> simpa [addr] using loc186
  obtain ⟨s194,eq190⟩ : ∃ b, b = step i190 s190 := ⟨_,rfl⟩
  obtain ⟨H194,set190,keep190⟩ := i190Write H190 eq190
  have cp190 : s190.regs.get .rdx = addr a.slot := by rw [keep186 .rdx (by decide), keep183 .rdx (by decide), keep179 .rdx (by decide), keep175 .rdx (by decide), keep172 .rdx (by decide), keep168 .rdx (by decide), keep164 .rdx (by decide), keep160 .rdx (by decide), keep157 .rdx (by decide), cp]
  have loc190 : s190.regs.get .rdx + addr 32 = addr (a.slot+32) := by
    rw [cp190,← BitVec.ofNat_add]
  have load190 : s190.mem.readSize .q (s190.regs.get .rdx + addr 32) = addr (u64At m (a.slot+32)) := by
    rw [loc190,H190.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.slot+32) 8 by
      have hf := he.slotFit;unfold Fits at hf ⊢;omega)
  have obs190 : accessOf i190 s190 = [⟨false,addr (a.slot+32),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i190,Ea.addr,Ea.offset] <;> simpa [addr] using loc190
  have v190 : s194.regs.get .rdi = diff m a i 24 := by
    rw [set190,set186,load186,load190]; rfl
  obtain ⟨s197,eq194⟩ : ∃ b, b = step i194 s194 := ⟨_,rfl⟩
  obtain ⟨H197,set194,keep194,flag194⟩ := i194Write H194 eq194
  have v194 : s197.regs.get .rsi = diff m a i 0 ||| diff m a i 8 ||| diff m a i 16 ||| diff m a i 24 := by
    rw [set194,keep190 .rsi (by decide),keep186 .rsi (by decide),v183,v190]

  have z : s197.regs.get .rax = 0 := by
    rw [keep194 .rax (by decide),keep190 .rax (by decide),keep186 .rax (by decide),keep183 .rax (by decide),keep179 .rax (by decide),keep175 .rax (by decide),keep172 .rax (by decide),keep168 .rax (by decide),keep164 .rax (by decide),keep160 .rax (by decide),keep157 .rax (by decide),zero]
  obtain ⟨s200,eq197⟩ : ∃ b, b = step i197 s197 := ⟨_,rfl⟩
  obtain ⟨H200,set197,keep197⟩ := mark H197 eq197 z
  have eq : Cc.eval .e s197.flags = (mask m a i == 0) := by
    rw [flag194,← set194,v194];rfl
  have val : s200.regs.get .rax = addr (CheckpointIs.matchesRoot m a i) := by
    rw [set197,eq]
    simp only [beq_iff_eq]
    exact flag m a i
  have rest := combineExit he ha H200 i
    (by rw [keep197 .rdx (by decide), keep194 .rdx (by decide), keep190 .rdx (by decide), keep186 .rdx (by decide), keep183 .rdx (by decide), keep179 .rdx (by decide), keep175 .rdx (by decide), keep172 .rdx (by decide), keep168 .rdx (by decide), keep164 .rdx (by decide), keep160 .rdx (by decide), keep157 .rdx (by decide), cp])
    (by rw [keep197 .r11 (by decide), keep194 .r11 (by decide), keep190 .r11 (by decide), keep186 .r11 (by decide), keep183 .r11 (by decide), keep179 .r11 (by decide), keep175 .r11 (by decide), keep172 .r11 (by decide), keep168 .r11 (by decide), keep164 .r11 (by decide), keep160 .r11 (by decide), keep157 .r11 (by decide), jg]) val hit
  have run197 := prepend ha H197 (loaded ha H197) (op := i197) rfl (by change 197 + 3 ≤ 217; decide) eq197 rfl rfl rfl (items := []) rfl rest
  have run194 := prepend ha H194 (loaded ha H194) (op := i194) rfl (by change 194 + 3 ≤ 217; decide) eq194 rfl rfl rfl (items := []) rfl run197
  have run190 := prepend ha H190 (loaded ha H190) (op := i190) rfl (by change 190 + 4 ≤ 217; decide) eq190 rfl rfl rfl obs190 run194
  have run186 := prepend ha H186 (loaded ha H186) (op := i186) rfl (by change 186 + 4 ≤ 217; decide) eq186 rfl rfl rfl obs186 run190
  have run183 := prepend ha H183 (loaded ha H183) (op := i183) rfl (by change 183 + 3 ≤ 217; decide) eq183 rfl rfl rfl (items := []) rfl run186
  have run179 := prepend ha H179 (loaded ha H179) (op := i179) rfl (by change 179 + 4 ≤ 217; decide) eq179 rfl rfl rfl obs179 run183
  have run175 := prepend ha H175 (loaded ha H175) (op := i175) rfl (by change 175 + 4 ≤ 217; decide) eq175 rfl rfl rfl obs175 run179
  have run172 := prepend ha H172 (loaded ha H172) (op := i172) rfl (by change 172 + 3 ≤ 217; decide) eq172 rfl rfl rfl (items := []) rfl run175
  have run168 := prepend ha H168 (loaded ha H168) (op := i168) rfl (by change 168 + 4 ≤ 217; decide) eq168 rfl rfl rfl obs168 run172
  have run164 := prepend ha H164 (loaded ha H164) (op := i164) rfl (by change 164 + 4 ≤ 217; decide) eq164 rfl rfl rfl obs164 run168
  have run160 := prepend ha H160 (loaded ha H160) (op := i160) rfl (by change 160 + 4 ≤ 217; decide) eq160 rfl rfl rfl obs160 run164
  have run157 := prepend ha H157 (loaded ha H157) (op := i157) rfl (by change 157 + 3 ≤ 217; decide) eq157 rfl rfl rfl obs157 run160
  exact run157

def pathRest (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : Log) :=
  (e.base+addr 135,i135) :: (e.base+addr 139,i139) :: (e.base+addr 143,i143) ::
      (if parent m a i = missing then errLog33 e else tail)

def path (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → Log
  | 0, _ => []
  | fuel+1, i => (e.base+addr 119,(i119 a.shape)) :: (e.base+addr 126,i126) :: (e.base+addr 129,i129) ::
      (e.base+addr 133,i133) :: (if height m a i ≤ scaled m a then finishLog e
      else pathRest e m a i (path e m a fuel (parent m a i)))


def tailTrace (e : Env) (m : Memory) (a : Args) :=
  (e.base+addr 90,i90) :: (e.base+addr 93,i93) :: (e.base+addr 96,i96 a.shape) ::
    (e.base+addr 100,i100 a.shape) :: (e.base+addr 104,i104) ::
    (if high m a ≠ 0 then errLog4 e else
      (e.base+addr 106,i106) :: (e.base+addr 113,i113) :: (e.base+addr 116,i116) ::
      path e m a a.size (index m a))

def itemsRest (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List DataAccess) :=
  ⟨false,addr (row a i+80),8⟩ :: (if parent m a i = missing then returnData e else tail)

def items (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List DataAccess
  | 0, _ => []
  | fuel+1, i => ⟨false,addr (row a i+64),8⟩ :: (if height m a i ≤ scaled m a then exitData e a i
      else itemsRest e m a i (items e m a fuel (parent m a i)))


def tailAccess (e : Env) (m : Memory) (a : Args) :=
  ⟨false,addr a.slot,8⟩ :: (if high m a ≠ 0 then returnData e else
    ⟨false,addr (a.store+264),8⟩ :: ⟨false,addr a.node,8⟩ :: items e m a a.size (index m a))

private theorem word (m : Lantern.Reference.Memory) (p : Nat) :
    (addr (u64At m p)).toNat = u64At m p := Nat.mod_eq_of_lt (SeenSize.u64At_lt ..)

private theorem parentEq (m : Lantern.Reference.Memory) (a : Args) (i : Nat) :
    addr (parent m a i) = -1#64 ↔ parent m a i = missing := by
  rw [← BitVec.toNat_inj,parent,word]
  rfl

private theorem rowAddr (a : Args) (i : Nat) :
    addr (a.store + start) + addr i * addr a.shape.bytes = addr (row a i) := by
  rw [shapeBytes,← BitVec.ofNat_mul,← BitVec.ofNat_add,row,offset,Nat.add_assoc]



private def Chain (e : Env) (m : Memory) (a : Args) (fuel i : Nat) :=
  ∀ {s : Cpu}, At e s 119 e.cpu.mem →
    s.regs.get .rsi = addr i → s.regs.get .rax = 0 →
    s.regs.get .r9 = addr (scaled m a) → s.regs.get .r10 = addr (a.store+start) →
    s.regs.get .rdx = addr a.slot → s.regs.get .r11 = addr (gate m a) →
    Runs e m a s (path e m a fuel i) (items e m a fuel i)

private theorem descend {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (fuel i : Nat) (live : i < a.size)
    (go : parent m a i ≠ missing → Chain e m a fuel (parent m a i))
    (bad : parent m a i = missing → ref m a = (33,none))
    {s135 : Cpu} (H135 : At e s135 135 e.cpu.mem) (ptr : s135.regs.get .r8 = addr (row a i))
    (slot : s135.regs.get .r9 = addr (scaled m a)) (base : s135.regs.get .r10 = addr (a.store+start))
    (zero : s135.regs.get .rax = 0) (cp : s135.regs.get .rdx = addr a.slot)
    (jg : s135.regs.get .r11 = addr (gate m a)) :
    Runs e m a s135 (pathRest e m a i (path e m a fuel (parent m a i)))
      (itemsRest e m a i (items e m a fuel (parent m a i))) := by
  have fit := bounds he live
  unfold pathRest itemsRest
  obtain ⟨s139,eq135⟩ : ∃ b, b = step i135 s135 := ⟨_,rfl⟩
  obtain ⟨H139,set135,keep135⟩ := i135Write H135 eq135
  have loc135 : s135.regs.get .r8 + addr 80 = addr (row a i+80) := by
    rw [ptr,← BitVec.ofNat_add]
  have load135 : s135.mem.readSize .q (s135.regs.get .r8 + addr 80) = addr (u64At m (row a i+80)) := by
    rw [loc135,H135.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (row a i+80) 8 by
      have hf := he.storeFit;unfold Fits at hf ⊢;unfold row;omega)
  have obs135 : accessOf i135 s135 = [⟨false,addr (row a i+80),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i135,Ea.addr,Ea.offset]
    simpa [addr] using loc135
  have val135 : s139.regs.get .rsi = addr (parent m a i) := by
    rw [set135,load135] <;> rfl
  obtain ⟨s143,eq139⟩ : ∃ b, b = step i139 s139 := ⟨_,rfl⟩
  obtain ⟨H143,set139,regs139⟩ := i139Write H139 eq139
  obtain ⟨s145,eq143⟩ : ∃ b, b = step i143 s143 := ⟨_,rfl⟩
  obtain ⟨H145,regs143⟩ := jump143 ha H143 eq143 (parent m a i ≠ missing) (by
    rw [set139,val135];simp only [ne_eq,parentEq])
  by_cases lost : parent m a i = missing
  case pos =>
    rw [ite_eq_right (fun h => h lost)] at H145
    simp only [ite_eq_left lost]
    have rest := err33 he ha H145 (bad lost)
    have run143 := prepend ha H143 (loaded ha H143) (op := i143) rfl (by change 143 + 2 ≤ 217; decide) eq143 rfl rfl rfl (items := []) rfl rest
    have run139 := prepend ha H139 (loaded ha H139) (op := i139) rfl (by change 139 + 4 ≤ 217; decide) eq139 rfl rfl rfl (items := []) rfl run143
    have run135 := prepend ha H135 (loaded ha H135) (op := i135) rfl (by change 135 + 4 ≤ 217; decide) eq135 rfl rfl rfl obs135 run139
    exact run135

  rw [ite_eq_left lost] at H145
  simp only [ite_eq_right lost]
  have rest := go lost H145
      (by rw [regs143,regs139,val135] <;> rfl) (by rw [regs143,regs139,keep135 .rax (by decide),zero] <;> rfl)
      (by rw [regs143,regs139,keep135 .r9 (by decide),slot] <;> rfl) (by rw [regs143,regs139,keep135 .r10 (by decide),base] <;> rfl)
      (by rw [regs143,regs139,keep135 .rdx (by decide),cp]) (by rw [regs143,regs139,keep135 .r11 (by decide),jg])
  have run143 := prepend ha H143 (loaded ha H143) (op := i143) rfl (by change 143 + 2 ≤ 217; decide) eq143 rfl rfl rfl (items := []) rfl rest
  have run139 := prepend ha H139 (loaded ha H139) (op := i139) rfl (by change 139 + 4 ≤ 217; decide) eq139 rfl rfl rfl (items := []) rfl run143
  have run135 := prepend ha H135 (loaded ha H135) (op := i135) rfl (by change 135 + 4 ≤ 217; decide) eq135 rfl rfl rfl obs135 run139
  exact run135

private theorem inspect {e : Env} {m : Memory} {a : Args} (ok : high m a = 0 ∧ eligible m a ≠ none) (he : Entry m a) (ha : admitted e m a) (fuel i : Nat) (live : i < a.size)
    (correct : answer m a = walk m a (fuel+1) i)
    (go : ¬ height m a i ≤ scaled m a → parent m a i ≠ missing → Chain e m a fuel (parent m a i)) :
    Chain e m a (fuel+1) i := by
  intro s119 H119 idx status slot base cp jg
  have fit := bounds he live
  rw [walk] at correct
  rw [path,items]
  obtain ⟨s126,eq119⟩ : ∃ b, b = step (i119 a.shape) s119 := ⟨_,rfl⟩
  obtain ⟨H126,set119,keep119⟩ := i119Write a.shape H119 eq119
  have val119 : s126.regs.get .r8 = addr i * addr a.shape.bytes := by
    rw [set119,idx] <;> rfl
  obtain ⟨s129,eq126⟩ : ∃ b, b = step i126 s126 := ⟨_,rfl⟩
  obtain ⟨H129,set126,keep126⟩ := i126Write H126 eq126
  have val126 : s129.regs.get .r8 = addr (row a i) := by
    rw [set126,val119,keep119 .r10 (by decide),base,BitVec.add_comm,rowAddr] <;> rfl
  obtain ⟨s133,eq129⟩ : ∃ b, b = step i129 s129 := ⟨_,rfl⟩
  obtain ⟨H133,set129,regs129⟩ := i129Write H129 eq129
  have loc129 : s129.regs.get .r8 + addr 64 = addr (row a i+64) := by
    rw [val126,← BitVec.ofNat_add]
  have load129 : s129.mem.readSize .q (s129.regs.get .r8 + addr 64) = addr (u64At m (row a i+64)) := by
    rw [loc129,H129.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (row a i+64) 8 by
      have hf := he.storeFit;unfold Fits at hf ⊢;unfold row;omega)
  have obs129 : accessOf i129 s129 = [⟨false,addr (row a i+64),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i129,Ea.addr,Ea.offset]
    simpa [addr] using loc129
  obtain ⟨s135,eq133⟩ : ∃ b, b = step i133 s133 := ⟨_,rfl⟩
  obtain ⟨H135,regs133⟩ := jump133 ha H133 eq133 (height m a i ≤ scaled m a) (by
    rw [set129,load129,keep126 .r9 (by decide),keep119 .r9 (by decide),slot,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (CheckpointBlock.lowLt ok.1)];rfl)
  by_cases stop : height m a i ≤ scaled m a
  case pos =>
    rw [ite_eq_left stop] at H135
    simp only [ite_eq_left stop] at correct ⊢
    have rest := finishExit he ha H135 i live (by rw [regs133,regs129,val126])
      (by rw [regs133,regs129,keep126 .rax (by decide),keep119 .rax (by decide),status])
      (by rw [regs133,regs129,keep126 .rdx (by decide),keep119 .rdx (by decide),cp])
      (by rw [regs133,regs129,keep126 .r11 (by decide),keep119 .r11 (by decide),jg])
      (by rw [success ok,correct])
    have run133 := prepend ha H133 (loaded ha H133) (op := i133) rfl (by change 133 + 2 ≤ 217; decide) eq133 rfl rfl rfl (items := []) rfl rest
    have run129 := prepend ha H129 (loaded ha H129) (op := i129) rfl (by change 129 + 4 ≤ 217; decide) eq129 rfl rfl rfl obs129 run133
    have run126 := prepend ha H126 (loaded ha H126) (op := i126) rfl (by change 126 + 3 ≤ 217; decide) eq126 rfl rfl rfl (items := []) rfl run129
    have run119 := prepend ha H119 (loaded ha H119) (op := (i119 a.shape)) rfl (by change 119 + 7 ≤ 217; decide) eq119 rfl rfl rfl (items := []) rfl run126
    exact run119

  rw [ite_eq_right stop] at H135
  simp only [ite_eq_right stop] at correct ⊢
  have rest := descend he ha fuel i live (go stop) (fun h => by rw [success ok,correct,ite_eq_left h]) H135
      (by rw [regs133,regs129,val126] <;> rfl) (by rw [regs133,regs129,keep126 .r9 (by decide),keep119 .r9 (by decide),slot] <;> rfl) (by rw [regs133,regs129,keep126 .r10 (by decide),keep119 .r10 (by decide),base] <;> rfl)
      (by rw [regs133,regs129,keep126 .rax (by decide),keep119 .rax (by decide),status])
      (by rw [regs133,regs129,keep126 .rdx (by decide),keep119 .rdx (by decide),cp])
      (by rw [regs133,regs129,keep126 .r11 (by decide),keep119 .r11 (by decide),jg])
  have run133 := prepend ha H133 (loaded ha H133) (op := i133) rfl (by change 133 + 2 ≤ 217; decide) eq133 rfl rfl rfl (items := []) rfl rest
  have run129 := prepend ha H129 (loaded ha H129) (op := i129) rfl (by change 129 + 4 ≤ 217; decide) eq129 rfl rfl rfl obs129 run133
  have run126 := prepend ha H126 (loaded ha H126) (op := i126) rfl (by change 126 + 3 ≤ 217; decide) eq126 rfl rfl rfl (items := []) rfl run129
  have run119 := prepend ha H119 (loaded ha H119) (op := (i119 a.shape)) rfl (by change 119 + 7 ≤ 217; decide) eq119 rfl rfl rfl (items := []) rfl run126
  exact run119

private theorem loop {e : Env} {m : Memory} {a : Args} (ok : high m a = 0 ∧ eligible m a ≠ none) (he : Entry m a) (ha : admitted e m a) (fuel i : Nat) (live : i < a.size) (enough : i < fuel)
    (correct : answer m a = walk m a fuel i) :
    Chain e m a fuel i := by
  induction fuel generalizing i with
  | zero => omega
  | succ fuel ih =>
    apply inspect ok he ha fuel i live correct
    intro stop present
    have lt := (he.order i live).resolve_left present
    intro s hs
    exact ih (parent m a i) (by omega) (by omega) (by rw [correct,walk,ite_eq_right stop,ite_eq_right present]) hs


private theorem enter {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {s90 : Cpu} (H90 : At e s90 90 e.cpu.mem) (good : eligible m a ≠ none)
    (arg0 : s90.regs.get .rdx = addr a.slot) (jg : s90.regs.get .r11 = addr (gate m a))
    (base : s90.regs.get .rdi = addr a.store) (nd : s90.regs.get .rsi = addr a.node) :
    Runs e m a s90 (tailTrace e m a) (tailAccess e m a) := by
  have fit := bounds he he.current
  unfold offset start at fit
  obtain ⟨s93,eq90⟩ : ∃ b, b = step i90 s90 := ⟨_,rfl⟩
  obtain ⟨H93,set90,keep90⟩ := i90Write H90 eq90

  have loc90 : s90.regs.get .rdx + addr 0 = addr (a.slot+0) := by
    rw [arg0,← BitVec.ofNat_add]
  have load90 : s90.mem.readSize .q (s90.regs.get .rdx + addr 0) = addr (u64At m (a.slot+0)) := by
    rw [loc90,H90.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.slot+0) 8 by
      have hf := he.slotFit;unfold Fits at hf ⊢;omega)
  have obs90 : accessOf i90 s90 = [⟨false,addr (a.slot+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i90,Ea.addr,Ea.offset] <;> simpa [addr] using loc90
  obtain ⟨s96,eq93⟩ : ∃ b, b = step i93 s93 := ⟨_,rfl⟩
  obtain ⟨H96,set93,keep93⟩ := i93Write H93 eq93
  obtain ⟨s100,eq96⟩ : ∃ b, b = step (i96 a.shape) s96 := ⟨_,rfl⟩
  obtain ⟨H100,set96,keep96⟩ := i96Write a.shape H96 eq96
  obtain ⟨s104,eq100⟩ : ∃ b, b = step (i100 a.shape) s100 := ⟨_,rfl⟩
  obtain ⟨H104,set100,keep100⟩ := i100Write a.shape H100 eq100

  have word0 : s96.regs.get .r9 = addr (target m a) := by rw [keep93 .r9 (by decide),set90,load90];rfl
  have lo : s100.regs.get .r9 = addr (scaled m a) := by
    rw [set96,word0,amountEq]
    apply BitVec.eq_of_toNat_eq
    simp only [CheckpointBlock.scaled,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,target,
      Nat.mod_eq_of_lt (SeenSize.u64At_lt m a.slot)]
  have hi : high m a < 2^64 := Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) (SeenSize.u64At_lt m a.slot)
  have hiVal : s104.regs.get .rax = addr (high m a) := by
    rw [set100,keep96 .rax (by decide),set93,set90,load90,amountEq,
      ← BitVec.toNat_inj,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt (SeenSize.u64At_lt m _)]
    rfl
  obtain ⟨s106,eq104⟩ : ∃ b, b = step i104 s104 := ⟨_,rfl⟩
  obtain ⟨H106,regs104⟩ := jump104 ha H104 eq104 (high m a ≠ 0) (by
    have z : s104.flags.zf = (s104.regs.get .rax == 0) := by
      rw [set100,eq100,limitStep _ _ H100.live,limitZF]
    rw [Cc.eval,z,hiVal]
    apply Bool.eq_iff_iff.mpr
    simp [← BitVec.toNat_inj,addr,Nat.mod_eq_of_lt hi])
  unfold tailTrace tailAccess
  by_cases ok : high m a = 0
  case neg =>
    rw [ite_eq_left ok] at H106
    simp only [ite_eq_left ok]
    have rest := err4 he ha H106 (overflow ok)
    have run104 := prepend ha H104 (loaded ha H104) (op := i104) rfl (by change 104 + 2 ≤ 217; decide) eq104 rfl rfl rfl (items := []) rfl rest
    have run100 := prepend ha H100 (loaded ha H100) (op := (i100 a.shape)) rfl (by change 100 + 4 ≤ 217; decide) eq100 rfl rfl rfl (items := []) rfl run104
    have run96 := prepend ha H96 (loaded ha H96) (op := (i96 a.shape)) rfl (by change 96 + 4 ≤ 217; decide) eq96 rfl rfl rfl (items := []) rfl run100
    have run93 := prepend ha H93 (loaded ha H93) (op := i93) rfl (by change 93 + 3 ≤ 217; decide) eq93 rfl rfl rfl (items := []) rfl run96
    have run90 := prepend ha H90 (loaded ha H90) (op := i90) rfl (by change 90 + 3 ≤ 217; decide) eq90 rfl rfl rfl obs90 run93
    exact run90

  rw [ite_eq_right (fun h => h ok)] at H106
  simp only [ite_eq_right (show ¬high m a ≠ 0 from fun h => h ok)]
  have zero : s106.regs.get .rax = 0 := by rw [regs104,hiVal,ok];rfl
  have store : s106.regs.get .rdi = addr a.store := by
    rw [regs104,keep100 .rdi (by decide),keep96 .rdi (by decide),keep93 .rdi (by decide),keep90 .rdi (by decide)]
    exact base
  obtain ⟨s113,eq106⟩ : ∃ b, b = step i106 s106 := ⟨_,rfl⟩
  obtain ⟨H113,set106,keep106⟩ := i106Write H106 eq106
  have loc106 : s106.regs.get .rdi + addr 264 = addr (a.store+264) := by
    rw [store,← BitVec.ofNat_add]
  have load106 : s106.mem.readSize .q (s106.regs.get .rdi + addr 264) = addr (u64At m (a.store+264)) := by
    rw [loc106,H106.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.store+264) 8 by
      have hf := he.storeFit;unfold Fits at hf ⊢;omega)
  have obs106 : accessOf i106 s106 = [⟨false,addr (a.store+264),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i106,Ea.addr,Ea.offset] <;> simpa [addr] using loc106
  obtain ⟨s116,eq113⟩ : ∃ b, b = step i113 s113 := ⟨_,rfl⟩
  obtain ⟨H116,set113,keep113⟩ := i113Write H113 eq113
  obtain ⟨s119,eq116⟩ : ∃ b, b = step i116 s116 := ⟨_,rfl⟩
  obtain ⟨H119,set116,keep116⟩ := i116Write H116 eq116

  have node : s116.regs.get .rsi = addr a.node := by
    rw [keep113 .rsi (by decide),keep106 .rsi (by decide),regs104,keep100 .rsi (by decide),
      keep96 .rsi (by decide),keep93 .rsi (by decide),keep90 .rsi (by decide)]
    exact nd
  have loc116 : s116.regs.get .rsi + addr 0 = addr (a.node+0) := by
    rw [node,← BitVec.ofNat_add]
  have load116 : s116.mem.readSize .q (s116.regs.get .rsi + addr 0) = addr (u64At m (a.node+0)) := by
    rw [loc116,H116.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.node+0) 8 by
      have hf := he.nodeFit;unfold Fits at hf ⊢;omega)
  have obs116 : accessOf i116 s116 = [⟨false,addr (a.node+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i116,Ea.addr,Ea.offset] <;> simpa [addr] using loc116

  have rest := loop ⟨ok,good⟩ he ha a.size _ he.current he.current rfl H119
    (by rw [set116,load116];rfl)
    (by rw [keep116 .rax (by decide),keep113 .rax (by decide),keep106 .rax (by decide),zero])
    (by rw [keep116 .r9 (by decide),keep113 .r9 (by decide),keep106 .r9 (by decide),regs104,keep100 .r9 (by decide),lo])
    (by rw [keep116 .r10 (by decide),set113,set106,load106,he.blocks,keep106 .rdi (by decide),store,BitVec.add_comm,← BitVec.ofNat_add])
    (by rw [keep116 .rdx (by decide),keep113 .rdx (by decide),keep106 .rdx (by decide),regs104,keep100 .rdx (by decide),keep96 .rdx (by decide),keep93 .rdx (by decide),keep90 .rdx (by decide),arg0])
    (by rw [keep116 .r11 (by decide),keep113 .r11 (by decide),keep106 .r11 (by decide),regs104,keep100 .r11 (by decide),keep96 .r11 (by decide),keep93 .r11 (by decide),keep90 .r11 (by decide),jg])
  have run116 := prepend ha H116 (loaded ha H116) (op := i116) rfl (by change 116 + 3 ≤ 217; decide) eq116 rfl rfl rfl obs116 rest
  have run113 := prepend ha H113 (loaded ha H113) (op := i113) rfl (by change 113 + 3 ≤ 217; decide) eq113 rfl rfl rfl (items := []) rfl run116
  have run106 := prepend ha H106 (loaded ha H106) (op := i106) rfl (by change 106 + 7 ≤ 217; decide) eq106 rfl rfl rfl obs106 run113
  have run104 := prepend ha H104 (loaded ha H104) (op := i104) rfl (by change 104 + 2 ≤ 217; decide) eq104 rfl rfl rfl (items := []) rfl run106
  have run100 := prepend ha H100 (loaded ha H100) (op := (i100 a.shape)) rfl (by change 100 + 4 ≤ 217; decide) eq100 rfl rfl rfl (items := []) rfl run104
  have run96 := prepend ha H96 (loaded ha H96) (op := (i96 a.shape)) rfl (by change 96 + 4 ≤ 217; decide) eq96 rfl rfl rfl (items := []) rfl run100
  have run93 := prepend ha H93 (loaded ha H93) (op := i93) rfl (by change 93 + 3 ≤ 217; decide) eq93 rfl rfl rfl (items := []) rfl run96
  have run90 := prepend ha H90 (loaded ha H90) (op := i90) rfl (by change 90 + 3 ≤ 217; decide) eq90 rfl rfl rfl obs90 run93
  exact run90


def finishCheck (e : Env) (m : Memory) (a : Args) :=
  (e.base+addr 86,i86) :: tailTrace e m a

def checkLog (e : Env) (m : Memory) (a : Args) :=
  (e.base+addr 52,i52) :: (e.base+addr 58,i58) :: (e.base+addr 62,i62) :: (e.base+addr 65,i65) ::
  (if justified m a = 0 then finishCheck e m a else
    (e.base+addr 67,i67) :: (e.base+addr 70,i70) ::
    (if source m a = justified m a then finishCheck e m a else
      (e.base+addr 72,i72) :: (e.base+addr 76,i76) ::
      (if ¬ source m a + 2 < 2^64 then errLog4 e else
        (e.base+addr 78,i78) :: (e.base+addr 81,i81) ::
        (if now m a ≤ source m a + 2 then finishCheck e m a else (e.base+addr 83,i83) :: finishCheck e m a))))

def trace (e : Env) (m : Memory) (a : Args) :=
  (e.base+addr 0,i0) :: (e.base+addr 3,i3) :: (e.base+addr 6,(i6 a.shape)) :: (e.base+addr 13,i13) ::
  (e.base+addr 20,i20) :: (e.base+addr 23,i23) :: (e.base+addr 26,i26) :: (e.base+addr 30,(i30 a.shape)) ::
  (e.base+addr 34,i34) :: (e.base+addr 38,i38) :: (e.base+addr 45,i45) :: (e.base+addr 48,i48) :: checkLog e m a

def checkData (e : Env) (m : Memory) (a : Args) :=
  ⟨false,addr (a.store+24),8⟩ :: (if eligible m a = none then returnData e else tailAccess e m a)

def accesses (e : Env) (m : Memory) (a : Args) :=
  ⟨false,addr a.epoch,8⟩ :: ⟨false,addr a.node,8⟩ :: ⟨false,addr (a.store+264),8⟩ ::
  ⟨false,addr (row a (index m a)+64),8⟩ :: ⟨false,addr (row a (index m a)+88),8⟩ ::
  ⟨false,addr (row a (index m a)+128),8⟩ :: checkData e m a

private theorem passed {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {s86 : Cpu} (H86 : At e s86 86 e.cpu.mem) (base : s86.regs.get .rdi = addr a.store)
    (nd : s86.regs.get .rsi = addr a.node) (v : Nat) (val : s86.regs.get .r11 = addr v)
    (eq : eligible m a = some v) :
    Runs e m a s86 (finishCheck e m a) (tailAccess e m a) := by
  obtain ⟨s90,eq86⟩ : ∃ t, t = step i86 s86 := ⟨_,rfl⟩
  obtain ⟨H90,set86,keep86⟩ := i86Write H86 eq86
  have rest := enter he ha H90 (by rw [eq];simp)
    (by rw [set86,base,he.finalized,← BitVec.ofNat_add])
    (by rw [keep86 .r11 (by decide),val,gate,eq];rfl)
    (by rw [keep86 .rdi (by decide),base]) (by rw [keep86 .rsi (by decide),nd])
  have run86 := prepend ha H86 (loaded ha H86) (op := i86) rfl (by change 86 + 4 ≤ 217;decide) eq86 rfl rfl rfl (items := []) rfl rest
  exact run86
private theorem cc_ae (a b : Val) (f : X86.Flags) :
    Cc.eval .ae (X86.Flags.sub .q a b f) = decide (¬ a < b) := by
  change (!Cc.eval .b (X86.Flags.sub .q a b f)) = _
  rw [ccBelow];by_cases h : a < b <;> simp only [h,decide_true,decide_false,not_true_eq_false,not_false_eq_true] <;> rfl
private theorem cc_test (s : Cpu) :
    Cc.eval .e (s.undefBit.2.setFlags (X86.Flags.logic .q (s.regs.get .rax &&& s.regs.get .rax)
      s.undefBit.1 s.flags)).flags = decide (s.regs.get .rax = 0) := by
  simp [Cpu.setFlags,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q]
  <;> try rfl

private theorem cc_carry (x : Val) (f : Flags) :
    Cc.eval .b (Flags.add .q x 2 f) = decide (¬ x.toNat + 2 < 2^64) := by
  simp only [Cc.eval,Flags.add,Flags.addCF,uval_q,Nat.not_lt];rfl

private theorem cc_above (x y : Val) (f : Flags) :
    Cc.eval .a (Flags.sub .q x y f) = decide (y.toNat < x.toNat) := by
  change (!Cc.eval .b (Flags.sub .q x y f) && !Cc.eval .e (Flags.sub .q x y f)) = _
  rw [ccBelow,cc_eq]
  apply Bool.eq_iff_iff.mpr
  simp [BitVec.lt_def,← BitVec.toNat_inj]
  omega

private theorem checkVote {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {s52 : Cpu} (H52 : At e s52 52 e.cpu.mem) (base : s52.regs.get .rdi = addr a.store)
    (node : s52.regs.get .rsi = addr a.node) (cur : s52.regs.get .r8 = addr (now m a))
    (vote : s52.regs.get .r10 = addr (source m a)) :
    Runs e m a s52 (checkLog e m a) (checkData e m a) := by
  have fit := bounds he he.current
  unfold offset start at fit
  have lt := sourceLt m a
  have jl : justified m a < 2^64 := SeenSize.u64At_lt ..
  have cl : now m a < 2^64 := SeenSize.u64At_lt ..
  unfold checkLog checkData
  obtain ⟨s58,eq52⟩ : ∃ t, t = step i52 s52 := ⟨_,rfl⟩
  obtain ⟨H58,set52,keep52⟩ := i52Write H52 eq52
  obtain ⟨s62,eq58⟩ : ∃ t, t = step i58 s58 := ⟨_,rfl⟩
  obtain ⟨H62,set58,keep58⟩ := i58Write H58 eq58
  have loc58 : s58.regs.get .rdi + addr 24 = addr (a.store+24) := by
    rw [keep52 .rdi (by decide),base,← BitVec.ofNat_add]
  have load58 : s58.mem.readSize .q (s58.regs.get .rdi + addr 24) = addr (justified m a) := by
    rw [loc58,H58.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.store+24) 8 by
      have hf := he.storeFit;unfold Fits at hf ⊢;omega)
  have obs58 : accessOf i58 s58 = [⟨false,addr (a.store+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i58,Ea.addr,Ea.offset] <;> simpa [addr] using loc58
  obtain ⟨s65,eq62⟩ : ∃ t, t = step i62 s62 := ⟨_,rfl⟩
  obtain ⟨H65,regs62,flags62⟩ := i62Write H62 eq62
  obtain ⟨s67,eq65⟩ : ∃ t, t = step i65 s65 := ⟨_,rfl⟩
  obtain ⟨H67,regs65⟩ := jump65 ha H65 eq65 (justified m a = 0) (by
    rw [flags62,cc_test,set58,load58];simp only [← BitVec.toNat_inj,wordNat jl] <;> rfl)
  by_cases h65 : justified m a = 0
  case pos =>
    rw [ite_eq_left h65] at H67 ⊢
    have eq : eligible m a = some 1 := by rw [eligible,check,ite_eq_left h65]
    rw [ite_eq_right (by rw [eq];simp : ¬ eligible m a = none)]
    have rest := passed he ha H67
      (by rw [regs65, regs62, keep58 .rdi (by decide), keep52 .rdi (by decide), base]) (by rw [regs65, regs62, keep58 .rsi (by decide), keep52 .rsi (by decide), node]) 1
      (by rw [regs65, regs62, keep58 .r11 (by decide), set52] <;> rfl) eq
    have run65 := prepend ha H65 (loaded ha H65) (op := i65) rfl (by change 65 + 2 ≤ 217;decide) eq65 rfl rfl rfl (items := []) rfl rest
    have run62 := prepend ha H62 (loaded ha H62) (op := i62) rfl (by change 62 + 3 ≤ 217;decide) eq62 rfl rfl rfl (items := []) rfl run65
    have run58 := prepend ha H58 (loaded ha H58) (op := i58) rfl (by change 58 + 4 ≤ 217;decide) eq58 rfl rfl rfl obs58 run62
    have run52 := prepend ha H52 (loaded ha H52) (op := i52) rfl (by change 52 + 6 ≤ 217;decide) eq52 rfl rfl rfl (items := []) rfl run58
    exact run52
  rw [ite_eq_right h65] at H67 ⊢
  obtain ⟨s70,eq67⟩ : ∃ t, t = step i67 s67 := ⟨_,rfl⟩
  obtain ⟨H70,regs67,flags67⟩ := i67Write H67 eq67
  obtain ⟨s72,eq70⟩ : ∃ t, t = step i70 s70 := ⟨_,rfl⟩
  obtain ⟨H72,regs70⟩ := jump70 ha H70 eq70 (source m a = justified m a) (by
    rw [flags67];simp only [Cpu.setFlags,cc_eq,regs65,regs62,set58,load58,keep58 _ (by decide : GPR.r10 ≠ .rax),keep52 _ (by decide : GPR.r10 ≠ .r11),vote,← BitVec.toNat_inj,wordNat lt,wordNat jl])
  by_cases h70 : source m a = justified m a
  case pos =>
    rw [ite_eq_left h70] at H72 ⊢
    have eq : eligible m a = some 1 := by rw [eligible,check,ite_eq_right h65,ite_eq_left h70]
    rw [ite_eq_right (by rw [eq];simp : ¬ eligible m a = none)]
    have rest := passed he ha H72
      (by rw [regs70, regs67, regs65, regs62, keep58 .rdi (by decide), keep52 .rdi (by decide), base]) (by rw [regs70, regs67, regs65, regs62, keep58 .rsi (by decide), keep52 .rsi (by decide), node]) 1
      (by rw [regs70, regs67, regs65, regs62, keep58 .r11 (by decide), set52] <;> rfl) eq
    have run70 := prepend ha H70 (loaded ha H70) (op := i70) rfl (by change 70 + 2 ≤ 217;decide) eq70 rfl rfl rfl (items := []) rfl rest
    have run67 := prepend ha H67 (loaded ha H67) (op := i67) rfl (by change 67 + 3 ≤ 217;decide) eq67 rfl rfl rfl (items := []) rfl run70
    have run65 := prepend ha H65 (loaded ha H65) (op := i65) rfl (by change 65 + 2 ≤ 217;decide) eq65 rfl rfl rfl (items := []) rfl run67
    have run62 := prepend ha H62 (loaded ha H62) (op := i62) rfl (by change 62 + 3 ≤ 217;decide) eq62 rfl rfl rfl (items := []) rfl run65
    have run58 := prepend ha H58 (loaded ha H58) (op := i58) rfl (by change 58 + 4 ≤ 217;decide) eq58 rfl rfl rfl obs58 run62
    have run52 := prepend ha H52 (loaded ha H52) (op := i52) rfl (by change 52 + 6 ≤ 217;decide) eq52 rfl rfl rfl (items := []) rfl run58
    exact run52
  rw [ite_eq_right h70] at H72 ⊢
  obtain ⟨s76,eq72⟩ : ∃ t, t = step i72 s72 := ⟨_,rfl⟩
  obtain ⟨H76,set72,keep72⟩ := i72Write H72 eq72
  have src : s72.regs.get .r10 = addr (source m a) := by rw [regs70, regs67, regs65, regs62, keep58 .r10 (by decide), keep52 .r10 (by decide), vote]
  obtain ⟨s78,eq76⟩ : ∃ t, t = step i76 s76 := ⟨_,rfl⟩
  obtain ⟨H78,regs76⟩ := jump76 ha H76 eq76 (¬ source m a + 2 < 2^64) (by
    rw [eq72,i72Step H72.live];change Cc.eval .b (Flags.add .q (s72.regs.get .r10) 2 s72.flags) = _;rw [cc_carry,src,wordNat lt])
  by_cases h76 : ¬ source m a + 2 < 2^64
  case pos =>
    rw [ite_eq_left h76] at H78 ⊢
    have bad : eligible m a = none := by rw [eligible,check,ite_eq_right h65,ite_eq_right h70,ite_eq_right h76]
    rw [ite_eq_left bad]
    have rest := err4 he ha H78 (early bad)
    have run76 := prepend ha H76 (loaded ha H76) (op := i76) rfl (by change 76 + 2 ≤ 217;decide) eq76 rfl rfl rfl (items := []) rfl rest
    have run72 := prepend ha H72 (loaded ha H72) (op := i72) rfl (by change 72 + 4 ≤ 217;decide) eq72 rfl rfl rfl (items := []) rfl run76
    have run70 := prepend ha H70 (loaded ha H70) (op := i70) rfl (by change 70 + 2 ≤ 217;decide) eq70 rfl rfl rfl (items := []) rfl run72
    have run67 := prepend ha H67 (loaded ha H67) (op := i67) rfl (by change 67 + 3 ≤ 217;decide) eq67 rfl rfl rfl (items := []) rfl run70
    have run65 := prepend ha H65 (loaded ha H65) (op := i65) rfl (by change 65 + 2 ≤ 217;decide) eq65 rfl rfl rfl (items := []) rfl run67
    have run62 := prepend ha H62 (loaded ha H62) (op := i62) rfl (by change 62 + 3 ≤ 217;decide) eq62 rfl rfl rfl (items := []) rfl run65
    have run58 := prepend ha H58 (loaded ha H58) (op := i58) rfl (by change 58 + 4 ≤ 217;decide) eq58 rfl rfl rfl obs58 run62
    have run52 := prepend ha H52 (loaded ha H52) (op := i52) rfl (by change 52 + 6 ≤ 217;decide) eq52 rfl rfl rfl (items := []) rfl run58
    exact run52
  rw [ite_eq_right h76] at H78 ⊢
  have fits := Classical.byContradiction h76
  have lim : s78.regs.get .r10 = addr (source m a+2) := by
    rw [regs76,set72,src];exact (BitVec.ofNat_add ..).symm
  have current : s78.regs.get .r8 = addr (now m a) := by rw [regs76, keep72 .r8 (by decide), regs70, regs67, regs65, regs62, keep58 .r8 (by decide), keep52 .r8 (by decide), cur]
  obtain ⟨s81,eq78⟩ : ∃ t, t = step i78 s78 := ⟨_,rfl⟩
  obtain ⟨H81,regs78,flags78⟩ := i78Write H78 eq78
  obtain ⟨s83,eq81⟩ : ∃ t, t = step i81 s81 := ⟨_,rfl⟩
  obtain ⟨H83,regs81⟩ := jump81 ha H81 eq81 (now m a ≤ source m a + 2) (by
    rw [flags78];simp only [Cpu.setFlags,cc_ae,lim,current,BitVec.lt_def,wordNat cl,wordNat fits,Nat.not_lt])
  by_cases h81 : now m a ≤ source m a + 2
  case pos =>
    rw [ite_eq_left h81] at H83 ⊢
    have eq : eligible m a = some 1 := by rw [eligible,check,ite_eq_right h65,ite_eq_right h70,ite_eq_left fits,ite_eq_left h81]
    rw [ite_eq_right (by rw [eq];simp : ¬ eligible m a = none)]
    have rest := passed he ha H83
      (by rw [regs81, regs78, regs76, keep72 .rdi (by decide), regs70, regs67, regs65, regs62, keep58 .rdi (by decide), keep52 .rdi (by decide), base]) (by rw [regs81, regs78, regs76, keep72 .rsi (by decide), regs70, regs67, regs65, regs62, keep58 .rsi (by decide), keep52 .rsi (by decide), node]) 1
      (by rw [regs81, regs78, regs76, keep72 .r11 (by decide), regs70, regs67, regs65, regs62, keep58 .r11 (by decide), set52] <;> rfl) eq
    have run81 := prepend ha H81 (loaded ha H81) (op := i81) rfl (by change 81 + 2 ≤ 217;decide) eq81 rfl rfl rfl (items := []) rfl rest
    have run78 := prepend ha H78 (loaded ha H78) (op := i78) rfl (by change 78 + 3 ≤ 217;decide) eq78 rfl rfl rfl (items := []) rfl run81
    have run76 := prepend ha H76 (loaded ha H76) (op := i76) rfl (by change 76 + 2 ≤ 217;decide) eq76 rfl rfl rfl (items := []) rfl run78
    have run72 := prepend ha H72 (loaded ha H72) (op := i72) rfl (by change 72 + 4 ≤ 217;decide) eq72 rfl rfl rfl (items := []) rfl run76
    have run70 := prepend ha H70 (loaded ha H70) (op := i70) rfl (by change 70 + 2 ≤ 217;decide) eq70 rfl rfl rfl (items := []) rfl run72
    have run67 := prepend ha H67 (loaded ha H67) (op := i67) rfl (by change 67 + 3 ≤ 217;decide) eq67 rfl rfl rfl (items := []) rfl run70
    have run65 := prepend ha H65 (loaded ha H65) (op := i65) rfl (by change 65 + 2 ≤ 217;decide) eq65 rfl rfl rfl (items := []) rfl run67
    have run62 := prepend ha H62 (loaded ha H62) (op := i62) rfl (by change 62 + 3 ≤ 217;decide) eq62 rfl rfl rfl (items := []) rfl run65
    have run58 := prepend ha H58 (loaded ha H58) (op := i58) rfl (by change 58 + 4 ≤ 217;decide) eq58 rfl rfl rfl obs58 run62
    have run52 := prepend ha H52 (loaded ha H52) (op := i52) rfl (by change 52 + 6 ≤ 217;decide) eq52 rfl rfl rfl (items := []) rfl run58
    exact run52
  rw [ite_eq_right h81] at H83 ⊢
  obtain ⟨s86,eq83⟩ : ∃ t, t = step i83 s83 := ⟨_,rfl⟩
  obtain ⟨H86,set83,keep83⟩ := i83Write H83 eq83
  have eq : eligible m a = some 0 := by rw [eligible,check,ite_eq_right h65,ite_eq_right h70,ite_eq_left fits,ite_eq_right h81]
  rw [ite_eq_right (by rw [eq];simp : ¬ eligible m a = none)]
  have rest := passed he ha H86
    (by rw [keep83 .rdi (by decide), regs81, regs78, regs76, keep72 .rdi (by decide), regs70, regs67, regs65, regs62, keep58 .rdi (by decide), keep52 .rdi (by decide), base]) (by rw [keep83 .rsi (by decide), regs81, regs78, regs76, keep72 .rsi (by decide), regs70, regs67, regs65, regs62, keep58 .rsi (by decide), keep52 .rsi (by decide), node]) 0 set83 eq
  have run83 := prepend ha H83 (loaded ha H83) (op := i83) rfl (by change 83 + 3 ≤ 217;decide) eq83 rfl rfl rfl (items := []) rfl rest
  have run81 := prepend ha H81 (loaded ha H81) (op := i81) rfl (by change 81 + 2 ≤ 217;decide) eq81 rfl rfl rfl (items := []) rfl run83
  have run78 := prepend ha H78 (loaded ha H78) (op := i78) rfl (by change 78 + 3 ≤ 217;decide) eq78 rfl rfl rfl (items := []) rfl run81
  have run76 := prepend ha H76 (loaded ha H76) (op := i76) rfl (by change 76 + 2 ≤ 217;decide) eq76 rfl rfl rfl (items := []) rfl run78
  have run72 := prepend ha H72 (loaded ha H72) (op := i72) rfl (by change 72 + 4 ≤ 217;decide) eq72 rfl rfl rfl (items := []) rfl run76
  have run70 := prepend ha H70 (loaded ha H70) (op := i70) rfl (by change 70 + 2 ≤ 217;decide) eq70 rfl rfl rfl (items := []) rfl run72
  have run67 := prepend ha H67 (loaded ha H67) (op := i67) rfl (by change 67 + 3 ≤ 217;decide) eq67 rfl rfl rfl (items := []) rfl run70
  have run65 := prepend ha H65 (loaded ha H65) (op := i65) rfl (by change 65 + 2 ≤ 217;decide) eq65 rfl rfl rfl (items := []) rfl run67
  have run62 := prepend ha H62 (loaded ha H62) (op := i62) rfl (by change 62 + 3 ≤ 217;decide) eq62 rfl rfl rfl (items := []) rfl run65
  have run58 := prepend ha H58 (loaded ha H58) (op := i58) rfl (by change 58 + 4 ≤ 217;decide) eq58 rfl rfl rfl obs58 run62
  have run52 := prepend ha H52 (loaded ha H52) (op := i52) rfl (by change 52 + 6 ≤ 217;decide) eq52 rfl rfl rfl (items := []) rfl run58
  exact run52
theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  let s0 := e.cpu
  have fit := bounds he he.current
  unfold offset start at fit
  have arg0 : s0.regs.get .rdi = addr a.store := ha.2.argValues 0 (by simp [argsList])
  have arg1 : s0.regs.get .rsi = addr a.node := ha.2.argValues 1 (by simp [argsList])
  have arg2 : s0.regs.get .rdx = addr a.epoch := ha.2.argValues 2 (by simp [argsList])
  have room := bounds he he.current
  obtain ⟨s3,eq0⟩ : ∃ t, t = step i0 s0 := ⟨_,rfl⟩
  obtain ⟨H3,set0,keep0⟩ := i0Write H0 eq0
  have loc0 : s0.regs.get .rdx + addr 0 = addr (a.epoch+0) := by
    rw [arg2,← BitVec.ofNat_add]
  have load0 : s0.mem.readSize .q (s0.regs.get .rdx + addr 0) = addr (now m a) := by
    rw [loc0,H0.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.epoch+0) 8 by
      exact he.epochFit)
  have obs0 : accessOf i0 s0 = [⟨false,addr (a.epoch+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset] <;> simpa [addr] using loc0
  obtain ⟨s6,eq3⟩ : ∃ t, t = step i3 s3 := ⟨_,rfl⟩
  obtain ⟨H6,set3,keep3⟩ := i3Write H3 eq3
  have loc3 : s3.regs.get .rsi + addr 0 = addr (a.node+0) := by
    rw [keep0 .rsi (by decide),arg1,← BitVec.ofNat_add]
  have load3 : s3.mem.readSize .q (s3.regs.get .rsi + addr 0) = addr (index m a) := by
    rw [loc3,H3.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.node+0) 8 by
      exact he.nodeFit)
  have obs3 : accessOf i3 s3 = [⟨false,addr (a.node+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i3,Ea.addr,Ea.offset] <;> simpa [addr] using loc3
  obtain ⟨s13,eq6⟩ : ∃ t, t = step (i6 a.shape) s6 := ⟨_,rfl⟩
  obtain ⟨H13,set6,keep6⟩ := i6Write a.shape H6 eq6
  obtain ⟨s20,eq13⟩ : ∃ t, t = step i13 s13 := ⟨_,rfl⟩
  obtain ⟨H20,set13,keep13⟩ := i13Write H13 eq13
  have loc13 : s13.regs.get .rdi + addr 264 = addr (a.store+264) := by
    rw [keep6 .rdi (by decide),keep3 .rdi (by decide),keep0 .rdi (by decide),arg0,← BitVec.ofNat_add]
  have load13 : s13.mem.readSize .q (s13.regs.get .rdi + addr 264) = addr (u64At m (a.store+264)) := by
    rw [loc13,H13.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.store+264) 8 by
      have hf := he.storeFit;unfold Fits at hf ⊢;omega)
  have obs13 : accessOf i13 s13 = [⟨false,addr (a.store+264),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i13,Ea.addr,Ea.offset] <;> simpa [addr] using loc13
  obtain ⟨s23,eq20⟩ : ∃ t, t = step i20 s20 := ⟨_,rfl⟩
  obtain ⟨H23,set20,keep20⟩ := i20Write H20 eq20
  obtain ⟨s26,eq23⟩ : ∃ t, t = step i23 s23 := ⟨_,rfl⟩
  obtain ⟨H26,set23,keep23⟩ := i23Write H23 eq23
  have base : s20.regs.get .rdi = addr a.store := by rw [keep13 .rdi (by decide), keep6 .rdi (by decide), keep3 .rdi (by decide), keep0 .rdi (by decide), arg0]
  have ptr : s26.regs.get .r9 = addr (row a (index m a)) := by
    rw [set23,set20,base,set13,load13,he.blocks,keep20 .r9 (by decide),keep13 .r9 (by decide),
      set6,set3,load3,BitVec.add_comm (addr start),← BitVec.ofNat_add,BitVec.add_comm,rowAddr]
  obtain ⟨s30,eq26⟩ : ∃ t, t = step i26 s26 := ⟨_,rfl⟩
  obtain ⟨H30,set26,keep26⟩ := i26Write H26 eq26
  have loc26 : s26.regs.get .r9 + addr 64 = addr (row a (index m a)+64) := by
    rw [ptr,← BitVec.ofNat_add]
  have load26 : s26.mem.readSize .q (s26.regs.get .r9 + addr 64) = addr (height m a (index m a)) := by
    rw [loc26,H26.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (row a (index m a)+64) 8 by
      have hf := he.storeFit;unfold Fits at hf ⊢;unfold row;omega)
  have obs26 : accessOf i26 s26 = [⟨false,addr (row a (index m a)+64),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i26,Ea.addr,Ea.offset] <;> simpa [addr] using loc26
  obtain ⟨s34,eq30⟩ : ∃ t, t = step (i30 a.shape) s30 := ⟨_,rfl⟩
  obtain ⟨H34,set30,keep30⟩ := i30Write a.shape H30 eq30
  obtain ⟨s38,eq34⟩ : ∃ t, t = step i34 s34 := ⟨_,rfl⟩
  obtain ⟨H38,set34,keep34⟩ := i34Write H34 eq34
  have loc34 : s34.regs.get .r9 + addr 88 = addr (row a (index m a)+88) := by
    rw [keep30 .r9 (by decide),keep26 .r9 (by decide),ptr,← BitVec.ofNat_add]
  have load34 : s34.mem.readSize .q (s34.regs.get .r9 + addr 88) = addr (realized m a) := by
    rw [loc34,H34.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (row a (index m a)+88) 8 by
      have hf := he.storeFit;unfold Fits at hf ⊢;unfold row;omega)
  have obs34 : accessOf i34 s34 = [⟨false,addr (row a (index m a)+88),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i34,Ea.addr,Ea.offset] <;> simpa [addr] using loc34
  obtain ⟨s45,eq38⟩ : ∃ t, t = step i38 s38 := ⟨_,rfl⟩
  obtain ⟨H45,set38,keep38⟩ := i38Write H38 eq38
  have loc38 : s38.regs.get .r9 + addr 128 = addr (row a (index m a)+128) := by
    rw [keep34 .r9 (by decide),keep30 .r9 (by decide),keep26 .r9 (by decide),ptr,← BitVec.ofNat_add]
  have load38 : s38.mem.readSize .q (s38.regs.get .r9 + addr 128) = addr (pulled m a) := by
    rw [loc38,H38.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (row a (index m a)+128) 8 by
      have hf := he.storeFit;unfold Fits at hf ⊢;unfold row;omega)
  have obs38 : accessOf i38 s38 = [⟨false,addr (row a (index m a)+128),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i38,Ea.addr,Ea.offset] <;> simpa [addr] using loc38
  obtain ⟨s48,eq45⟩ : ∃ t, t = step i45 s45 := ⟨_,rfl⟩
  obtain ⟨H48,regs45,flags45⟩ := i45Write H45 eq45
  obtain ⟨s52,eq48⟩ : ∃ t, t = step i48 s48 := ⟨_,rfl⟩
  obtain ⟨H52,set48,keep48⟩ := i48Write H48 eq48
  have cur : s45.regs.get .r8 = addr (now m a) := by rw [keep38 .r8 (by decide), keep34 .r8 (by decide), keep30 .r8 (by decide), keep26 .r8 (by decide), keep23 .r8 (by decide), keep20 .r8 (by decide), keep13 .r8 (by decide), keep6 .r8 (by decide), keep3 .r8 (by decide), set0,load0]
  have block : s45.regs.get .rax = addr (blockEpoch m a) := by
    have eq : amount a.shape = ComputeEpochAtSlot.log2SlotsPerEpoch a.preset := by
      rw [amountEq];cases a.preset <;> rfl
    rw [keep38 .rax (by decide),keep34 .rax (by decide),set30,set26,load26,eq,blockShift]
  have test : Cc.eval .a s48.flags = decide (blockEpoch m a < now m a) := by
    rw [flags45]
    simp only [Cpu.setFlags,cc_above,cur,block,wordNat (blockLt m a),wordNat (show now m a < 2^64 from SeenSize.u64At_lt ..)]
  have vote : s52.regs.get .r10 = addr (source m a) := by
    rw [set48,test,regs45,set38,load38,keep38 .r10 (by decide),set34,load34,chooseVal,source]
    split <;> rfl
  have rest := checkVote he ha H52
    (by rw [keep48 .rdi (by decide), regs45, keep38 .rdi (by decide), keep34 .rdi (by decide), keep30 .rdi (by decide), keep26 .rdi (by decide), keep23 .rdi (by decide), keep20 .rdi (by decide), base]) (by rw [keep48 .rsi (by decide), regs45, keep38 .rsi (by decide), keep34 .rsi (by decide), keep30 .rsi (by decide), keep26 .rsi (by decide), keep23 .rsi (by decide), keep20 .rsi (by decide), keep13 .rsi (by decide), keep6 .rsi (by decide), keep3 .rsi (by decide), keep0 .rsi (by decide), arg1])
    (by rw [keep48 .r8 (by decide),regs45,cur]) vote
  have run48 := prepend ha H48 (loaded ha H48) (op := i48) rfl (by change 48 + 4 ≤ 217;decide) eq48 rfl rfl rfl (items := []) rfl rest
  have run45 := prepend ha H45 (loaded ha H45) (op := i45) rfl (by change 45 + 3 ≤ 217;decide) eq45 rfl rfl rfl (items := []) rfl run48
  have run38 := prepend ha H38 (loaded ha H38) (op := i38) rfl (by change 38 + 7 ≤ 217;decide) eq38 rfl rfl rfl obs38 run45
  have run34 := prepend ha H34 (loaded ha H34) (op := i34) rfl (by change 34 + 4 ≤ 217;decide) eq34 rfl rfl rfl obs34 run38
  have run30 := prepend ha H30 (loaded ha H30) (op := (i30 a.shape)) rfl (by change 30 + 4 ≤ 217;decide) eq30 rfl rfl rfl (items := []) rfl run34
  have run26 := prepend ha H26 (loaded ha H26) (op := i26) rfl (by change 26 + 4 ≤ 217;decide) eq26 rfl rfl rfl obs26 run30
  have run23 := prepend ha H23 (loaded ha H23) (op := i23) rfl (by change 23 + 3 ≤ 217;decide) eq23 rfl rfl rfl (items := []) rfl run26
  have run20 := prepend ha H20 (loaded ha H20) (op := i20) rfl (by change 20 + 3 ≤ 217;decide) eq20 rfl rfl rfl (items := []) rfl run23
  have run13 := prepend ha H13 (loaded ha H13) (op := i13) rfl (by change 13 + 7 ≤ 217;decide) eq13 rfl rfl rfl obs13 run20
  have run6 := prepend ha H6 (loaded ha H6) (op := (i6 a.shape)) rfl (by change 6 + 7 ≤ 217;decide) eq6 rfl rfl rfl (items := []) rfl run13
  have run3 := prepend ha H3 (loaded ha H3) (op := i3) rfl (by change 3 + 3 ≤ 217;decide) eq3 rfl rfl rfl obs3 run6
  have run0 := prepend ha H0 (loaded ha H0) (op := i0) rfl (by change 0 + 3 ≤ 217;decide) eq0 rfl rfl rfl obs0 run3
  exact run0
private theorem fieldWithin {p n off i : Nat} (hf : Fits p n) (ho : off + 8 ≤ n) (hi : i < 8) :
    Within p n (addr (p + off) + addr i) := by
  have hin : off + i < n := by omega
  simpa only [← BitVec.ofNat_add, Nat.add_assoc] using within_of_add hf hin

def okAccess (e : Env) (a : Args) (x : DataAccess) : Prop :=
    x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ (∃ d, d+8 ≤ 8 ∧ x = ⟨true,addr (a.out+d),8⟩) ∨
      (∃ d, d+8 ≤ a.extent ∧ x = ⟨false,addr (a.store+d),8⟩) ∨
      (∃ d, d+8 ≤ 8 ∧ x = ⟨false,addr (a.node+d),8⟩) ∨
      (∃ d, d+8 ≤ 40 ∧ x = ⟨false,addr (a.slot+d),8⟩) ∨ x = ⟨false,addr a.epoch,8⟩

theorem allowed (e : Env) (m : Memory) (a : Args) (he : Entry m a) (x : DataAccess)
    (h : x ∈ accesses e m a) : okAccess e a x := by
  have ret (hx : x ∈ returnData e) : okAccess e a x := Or.inl (by simpa [returnData] using hx)

  have st (d : Nat) (hd : d+8 ≤ a.extent) (hx : x = ⟨false,addr (a.store+d),8⟩) :
      okAccess e a x := Or.inr (Or.inr (Or.inl ⟨d,hd,hx⟩))
  have cp (d : Nat) (hd : d+8 ≤ 40) (hx : x = ⟨false,addr (a.slot+d),8⟩) :
      okAccess e a x := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d,hd,hx⟩))))
  have exit (i : Nat) (live : i < a.size) (hx : x ∈ exitData e a i) : okAccess e a x := by
    have fit := bounds he live
    simp only [exitData,row,Nat.add_assoc,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with h|h|h|h|h|h|h|h|h|h|h
    · exact st _ (by omega) h
    · exact cp _ (by decide) h
    · exact st _ (by omega) h
    · exact cp _ (by decide) h
    · exact st _ (by omega) h
    · exact cp _ (by decide) h
    · exact st _ (by omega) h
    · exact cp _ (by decide) h
    · exact cp 0 (by decide) h
    · exact Or.inr (Or.inl ⟨0,by decide,h⟩)
    · exact Or.inl h
  have pass (fuel i : Nat) (live : i < a.size) (hx : x ∈ items e m a fuel i) : okAccess e a x := by
    induction fuel generalizing i with
    | zero => simp [items] at hx
    | succ fuel ih =>
      have fit := bounds he live
      rw [items] at hx
      obtain eq | hx := List.mem_cons.mp hx
      · rw [row,Nat.add_assoc] at eq
        exact st _ (by omega) eq
      split at hx
      · exact exit i live hx
      unfold itemsRest at hx
      obtain eq | hx := List.mem_cons.mp hx
      · rw [row,Nat.add_assoc] at eq
        exact st _ (by omega) eq
      split at hx
      · exact ret hx
      next h => exact ih _ (Nat.lt_trans ((he.order i live).resolve_left h) live) hx
  have fit := bounds he he.current
  unfold offset start at fit

  have room := bounds he he.current
  simp only [accesses,checkData,List.mem_cons] at h
  rcases h with p|p|p|p|p|p|p|h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr p))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0,by decide,p⟩)))
  · exact st 264 (by omega) p
  · rw [row,Nat.add_assoc] at p;exact st _ (by omega) p
  · rw [row,Nat.add_assoc] at p;exact st _ (by omega) p
  · rw [row,Nat.add_assoc] at p;exact st _ (by omega) p
  · exact st 24 (by omega) p
  split at h
  · exact ret h
  rw [tailAccess] at h
  obtain p|h := List.mem_cons.mp h
  · exact cp 0 (by decide) p
  split at h
  · exact ret h
  simp only [List.mem_cons] at h
  rcases h with p | p | h
  · exact st 264 (by omega) p
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0,by decide,p⟩)))
  exact pass _ _ he.current h

private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e a.shape) (he : Entry m a) (hacc : accessList obs = accesses e m a)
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
    exact (fieldWithin he.outFits fit (List.mem_range.mp hj))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact Or.inl (fieldWithin he.storeFit fit (List.mem_range.mp hj))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact Or.inr (Or.inl (fieldWithin he.nodeFit fit (List.mem_range.mp hj)))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact Or.inr (Or.inr (Or.inl (fieldWithin he.slotFit fit (List.mem_range.mp hj))))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact Or.inr (Or.inr (Or.inr (fieldWithin he.epochFit (by decide : 0+8 ≤ 8) (List.mem_range.mp hj))))

private theorem pathSize (e : Env) (m : Memory) (a : Args) (fuel i : Nat) :
    (path e m a fuel i).length ≤ 7*fuel+18 := by
  induction fuel generalizing i with
  | zero => simp [path]
  | succ fuel ih =>
    have rest := ih (parent m a i)
    rw [path]
    split
    · simp only [finishLog,List.length_cons,List.length_nil];omega
    unfold pathRest
    split <;> simp only [errLog33,List.length_cons,List.length_nil] <;> omega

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
  constructor
  · have h := pathSize e m a a.size (index m a)
    have pass : (finishCheck e m a).length ≤ 7*a.size+27 := by
      simp only [finishCheck,tailTrace,List.length_cons]
      split <;> simp only [errLog4,List.length_cons,List.length_nil] <;> omega
    simp only [trace,checkLog,stepBound,List.length_cons]
    split
    · omega
    split
    · simp only [List.length_cons];omega
    split
    · simp only [List.length_cons,errLog4,List.length_nil];omega
    split <;> simp only [List.length_cons] <;> omega
  · simp only [trace, List.cons_append, List.map_cons, observe, ne_eq, List.cons_ne_nil, not_false_eq_true]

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
    fun q hq _ _ => hs.2 q hq, fun _ _ hh => hh.elim, fun _ => rfl, ?_, Nat.le_of_eq hh, hlen,rfl⟩,habi.1⟩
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
theorem pathByWords {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (he : Entry m₁ a) (hb : e₁.base = e₂.base) (hs : e₁.cpu.regs.get .rsp = e₂.cpu.regs.get .rsp)
    (st : ∀ d, d+8 ≤ a.extent → u64At m₁ (a.store+d) = u64At m₂ (a.store+d))
    (tgt : target m₁ a = target m₂ a) (idx : index m₁ a = index m₂ a) (ep : now m₁ a = now m₂ a) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a := by
  have fit := bounds he he.current
  have ht : height m₁ a (index m₁ a) = height m₂ a (index m₁ a) := by
    unfold height row
    rw [Nat.add_assoc]
    exact st _ (by omega)
  have jr : realized m₁ a = realized m₂ a := by
    unfold realized row
    rw [← idx,Nat.add_assoc]
    exact st _ (by omega)
  have jp : pulled m₁ a = pulled m₂ a := by
    unfold pulled row
    rw [← idx,Nat.add_assoc]
    exact st _ (by omega)
  have jt : justified m₁ a = justified m₂ a := by
    unfold offset start at fit
    exact st _ (by omega)
  have be : blockEpoch m₁ a = blockEpoch m₂ a := by
    unfold blockEpoch
    rw [← idx,ht]
  have so : source m₁ a = source m₂ a := by rw [source,source,jp,jr,be,ep]
  constructor
  · have aux (fuel i : Nat) (live : i < a.size) :
        path e₁ m₁ a fuel i = path e₂ m₂ a fuel i := by
      induction fuel generalizing i with
      | zero => rfl
      | succ fuel ih =>
        have fit := bounds he live
        have hgt : height m₁ a i = height m₂ a i := by
          unfold height row
          rw [Nat.add_assoc]
          exact st _ (by omega)
        have par : parent m₁ a i = parent m₂ a i := by
          unfold parent row
          rw [Nat.add_assoc]
          exact st _ (by omega)
        by_cases lost : parent m₁ a i = missing
        · simp only [path,pathRest,← par,hgt,CheckpointBlock.scaled,tgt,ite_eq_left lost,errLog33,finishLog,hb]
        have step := ih _ (Nat.lt_trans ((he.order i live).resolve_left lost) live)
        simp only [path,pathRest,← par,hgt,CheckpointBlock.scaled,tgt,ite_eq_right lost,step,errLog33,finishLog,hb]
    have first := aux a.size _ he.current
    simp only [trace,checkLog,finishCheck,tailTrace,ep,so,jt,CheckpointBlock.high,tgt,errLog4,← idx,first,errLog33,finishLog,hb]
  · have aux (fuel i : Nat) (live : i < a.size) :
        items e₁ m₁ a fuel i = items e₂ m₂ a fuel i := by
      induction fuel generalizing i with
      | zero => rfl
      | succ fuel ih =>
        have fit := bounds he live
        have hgt : height m₁ a i = height m₂ a i := by
          unfold height row
          rw [Nat.add_assoc]
          exact st _ (by omega)
        have par : parent m₁ a i = parent m₂ a i := by
          unfold parent row
          rw [Nat.add_assoc]
          exact st _ (by omega)
        by_cases lost : parent m₁ a i = missing
        · simp only [items,itemsRest,← par,hgt,CheckpointBlock.scaled,tgt,ite_eq_left lost,returnData,exitData,hs]
        have step := ih _ (Nat.lt_trans ((he.order i live).resolve_left lost) live)
        simp only [items,itemsRest,← par,hgt,CheckpointBlock.scaled,tgt,ite_eq_right lost,step,returnData,exitData,hs]
    have first := aux a.size _ he.current
    simp only [accesses,checkData,tailAccess,eligible,ep,so,jt,CheckpointBlock.high,tgt,← idx,first,returnData,exitData,hs]

private theorem samePath {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a := by
  have st (d : Nat) (hd : d+8 ≤ a.extent) :
      u64At m₁ (a.store+d) = u64At m₂ (a.store+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.store+d+j) = addr (a.store+d) + addr j from BitVec.ofNat_add ..]
    exact Or.inl (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.storeFit (by omega : d+j < a.extent))
  have nd (d : Nat) (hd : d+8 ≤ 8) :
      u64At m₁ (a.node+d) = u64At m₂ (a.node+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.node+d+j) = addr (a.node+d) + addr j from BitVec.ofNat_add ..]
    exact Or.inr (Or.inl (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.nodeFit (by omega : d+j < 8)))
  have sl (d : Nat) (hd : d+8 ≤ 40) :
      u64At m₁ (a.slot+d) = u64At m₂ (a.slot+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.slot+d+j) = addr (a.slot+d) + addr j from BitVec.ofNat_add ..]
    exact Or.inr (Or.inr (Or.inl (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.slotFit (by omega : d+j < 40))))
  have tgt : target m₁ a = target m₂ a := sl 0 (by decide)
  have idx : index m₁ a = index m₂ a := nd 0 (by decide)
  have ep : now m₁ a = now m₂ a := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.epoch+j) = addr a.epoch + addr j from BitVec.ofNat_add ..]
    exact Or.inr (Or.inr (Or.inr (fieldWithin he.epochFit (by decide : 0+8 ≤ 8) hj)))
  exact pathByWords he hp.1 hp.2.2.2.2.2.1 st tgt idx ep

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

abbrev ControlTrace : Prop := Lantern.Reference.ViableLeaf.ControlTrace machine controlExecution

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
  let args : Args := ⟨⟨.minimal, .gloas, 0x20038, 0x24000, 0x20078, 0x30000, 2552, 1⟩,0x28000⟩
  let mem : Mem := (((((((((((((((mkCodeMem base (imageBytes .minimalG)).write 0x20038 248).write 0x20039 9).write 0x20140 176).write 0x20141 8).write 0x20148 1).write 0x20150 248).write 0x20151 9).write 0x20938 255).write 0x20939 255).write 0x2093a 255).write 0x2093b 255).write 0x2093c 255).write 0x2093d 255).write 0x2093e 255).write 0x2093f 255
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((((Regs.set default .rdi (addr args.store)).set .rsi (addr args.node)).set .rdx
      (addr args.epoch)).set .rcx (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .minimalG).size, fetchAt (imageBytes .minimalG) (instrAt .minimalG) base, bytesLoaded (imageBytes .minimalG) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    refine ⟨?_,rfl,rfl,by unfold Fits;decide,by decide,by unfold Apart;decide⟩
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (intro i hi; change i < 1 at hi; have h : i = 0 := (by omega); subst i; decide +kernel)
      | (decide +kernel)
  have hload : bytesLoaded (imageBytes .minimalG) base mem := by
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
      rcases hi with rfl | rfl | rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by change i < 4 at hi; omega
      rcases h with rfl | rfl | rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes .minimalG).size)
        rw [bodySize]; bv_omega
      · change ¬(Within 0x20038 2552 p ∨ Within 0x24000 8 p ∨ Within 0x20078 40 p ∨ Within 0x28000 8 p)
        unfold Within
        omega
      · change ¬Within 0x30000 8 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimalG).size)
      rw [bodySize]; bv_omega

end Lantern.Proofs.X86_64.lantern_viable_leaf

namespace Lantern.X86_64.lantern_viable_leaf

abbrev machine := Lantern.Proofs.X86_64.lantern_viable_leaf.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_viable_leaf.stepBound

theorem equal : Lantern.Reference.ViableLeaf.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_viable_leaf.equal

theorem publicTrace : Lantern.Reference.ViableLeaf.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_viable_leaf.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ViableLeaf.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_viable_leaf.nonVacuity

theorem controlTrace : Lantern.Proofs.X86_64.lantern_viable_leaf.ControlTrace :=
  Lantern.Proofs.X86_64.lantern_viable_leaf.controlTrace

end Lantern.X86_64.lantern_viable_leaf
