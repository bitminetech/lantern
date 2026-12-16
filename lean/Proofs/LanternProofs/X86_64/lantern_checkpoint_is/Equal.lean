import LanternProofs.X86_64.lantern_db_size.Execution
import LanternProofs.CheckpointIs
import LanternModels.X86_64.lantern_checkpoint_isImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.Proofs.X86_64.lantern_checkpoint_is

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.CheckpointIs Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000


def imageBytes (p : Shape) := match p with
  | .mainnet => lantern_checkpoint_is.bytes0
  | .mainnetG => lantern_checkpoint_is.bytes0
  | .minimal => lantern_checkpoint_is.bytes1
  | .minimalG => lantern_checkpoint_is.bytes1


abbrev stepBound (_m : Memory) (a : Args) : Nat := 7*a.size+23

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev contract := spec

def amount (p : Shape) : Nat := if p.bytes = 576 then 5 else 3

theorem amountEq (a : Args) : amount a.shape = ComputeStartSlotAtEpoch.log2SlotsPerEpoch a.preset := by
  unfold amount
  rw [shapeBytes]
  cases a.preset <;> rfl

private def i0 : Instr := ⟨.mov .q (.reg .r9) (.mem { base := some .rdx }), 3⟩
private def i3 : Instr := ⟨.mov .q (.reg .rax) (.reg .r9), 3⟩
private def i6 (p : Shape) : Instr := ⟨.shift .shl .q (.reg .r9) (.imm8 (BitVec.ofNat 8 (amount p))), 4⟩
private def i10 (p : Shape) : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 (BitVec.ofNat 8 (64 - amount p))), 4⟩
private def i14 : Instr := ⟨.jcc .ne 45, 2⟩
private def i16 : Instr := ⟨.mov .q (.reg .r10) (.mem { base := some .rdi, disp := 264 }), 7⟩
private def i23 : Instr := ⟨.bin .add .q (.reg .r10) (.reg .rdi), 3⟩
private def i26 : Instr := ⟨.mov .q (.reg .rsi) (.mem { base := some .rsi, disp := 0 }), 3⟩
private def i29 (p : Shape) : Instr := ⟨.imulr .q .r8 (.reg .rsi) (some (addr p.bytes)), 7⟩
private def i36 : Instr := ⟨.bin .add .q (.reg .r8) (.reg .r10), 3⟩
private def i39 : Instr := ⟨.bin .cmp .q (.mem { base := some .r8, disp := 64 }) (.reg .r9), 4⟩
private def i43 : Instr := ⟨.jcc .be (22), 2⟩
private def i45 : Instr := ⟨.mov .q (.reg .rsi) (.mem { base := some .r8, disp := 80 }), 4⟩
private def i49 : Instr := ⟨.bin .cmp .q (.reg .rsi) (.imm (-1)), 4⟩
private def i53 : Instr := ⟨.jcc .ne (-26), 2⟩
private def i55 : Instr := ⟨.mov .d (.reg .rax) (.imm (33)), 5⟩
private def i61 : Instr := ⟨.mov .d (.reg .rax) (.imm (4)), 5⟩
private def i67 : Instr := ⟨.mov .q (.reg .rsi) (.mem { base := some .r8, disp := 0 }), 3⟩
private def i70 : Instr := ⟨.bin .xor .q (.reg .rsi) (.mem { base := some .rdx, disp := 8 }), 4⟩
private def i74 : Instr := ⟨.mov .q (.reg .rdi) (.mem { base := some .r8, disp := 8 }), 4⟩
private def i78 : Instr := ⟨.bin .xor .q (.reg .rdi) (.mem { base := some .rdx, disp := 16 }), 4⟩
private def i82 : Instr := ⟨.bin .or .q (.reg .rsi) (.reg .rdi), 3⟩
private def i85 : Instr := ⟨.mov .q (.reg .rdi) (.mem { base := some .r8, disp := 16 }), 4⟩
private def i89 : Instr := ⟨.bin .xor .q (.reg .rdi) (.mem { base := some .rdx, disp := 24 }), 4⟩
private def i93 : Instr := ⟨.bin .or .q (.reg .rsi) (.reg .rdi), 3⟩
private def i96 : Instr := ⟨.mov .q (.reg .rdi) (.mem { base := some .r8, disp := 24 }), 4⟩
private def i100 : Instr := ⟨.bin .xor .q (.reg .rdi) (.mem { base := some .rdx, disp := 32 }), 4⟩
private def i104 : Instr := ⟨.bin .or .q (.reg .rsi) (.reg .rdi), 3⟩
private def i107 : Instr := ⟨.setcc .e (.reg .rax), 3⟩
private def i110 : Instr := ⟨.mov .q (.mem { base := some .rcx }) (.reg .rax), 3⟩

def program (p : Shape) : List (Nat × Instr × List UInt8) :=
  [(0, i0, [0x4c, 0x8b, 0x0a]),
   (3, i3, [0x4c, 0x89, 0xc8]),
   (6, (i6 p), if p.bytes = 576 then [0x49, 0xc1, 0xe1, 0x05] else [0x49, 0xc1, 0xe1, 0x03]),
   (10, (i10 p), if p.bytes = 576 then [0x48, 0xc1, 0xe8, 0x3b] else [0x48, 0xc1, 0xe8, 0x3d]),
   (14, i14, [0x75, 0x2d]),
   (16, i16, [0x4c, 0x8b, 0x97, 0x08, 0x01, 0x00, 0x00]),
   (23, i23, [0x49, 0x01, 0xfa]),
   (26, i26, [0x48, 0x8b, 0x36]),
   (29, (i29 p), if p.bytes = 576 then [0x4c, 0x69, 0xc6, 0x40, 0x02, 0x00, 0x00] else [0x4c, 0x69, 0xc6, 0x48, 0x01, 0x00, 0x00]),
   (36, i36, [0x4d, 0x01, 0xd0]),
   (39, i39, [0x4d, 0x39, 0x48, 0x40]),
   (43, i43, [0x76, 0x16]),
   (45, i45, [0x49, 0x8b, 0x70, 0x50]),
   (49, i49, [0x48, 0x83, 0xfe, 0xff]),
   (53, i53, [0x75, 0xe6]),
   (55, i55, [0xb8, 0x21, 0x00, 0x00, 0x00]),
   (60, returnInstr, [0xc3]),
   (61, i61, [0xb8, 0x04, 0x00, 0x00, 0x00]),
   (66, returnInstr, [0xc3]),
   (67, i67, [0x49, 0x8b, 0x30]),
   (70, i70, [0x48, 0x33, 0x72, 0x08]),
   (74, i74, [0x49, 0x8b, 0x78, 0x08]),
   (78, i78, [0x48, 0x33, 0x7a, 0x10]),
   (82, i82, [0x48, 0x09, 0xfe]),
   (85, i85, [0x49, 0x8b, 0x78, 0x10]),
   (89, i89, [0x48, 0x33, 0x7a, 0x18]),
   (93, i93, [0x48, 0x09, 0xfe]),
   (96, i96, [0x49, 0x8b, 0x78, 0x18]),
   (100, i100, [0x48, 0x33, 0x7a, 0x20]),
   (104, i104, [0x48, 0x09, 0xfe]),
   (107, i107, [0x0f, 0x94, 0xc0]),
   (110, i110, [0x48, 0x89, 0x01]),
   (113, zeroStatus, [0x31, 0xc0]),
   (115, returnInstr, [0xc3])]

theorem encodingMatches (p : Shape) : (program p).flatMap (·.2.2) = (imageBytes p).data.toList := by cases p <;> decide

def instrAt (p : Shape) (offset : Nat) : Option Instr :=
  ((program p).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize (p : Shape) : (imageBytes p).size = 116 := by cases p <;> decide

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
  regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdi → g ≠ .r8 → g ≠ .r10 → g ≠ .rsi → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdi → g ≠ .r8 → g ≠ .r10 → g ≠ .rsi → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd he8 h10 hs => (regs g hg hc hd he8 h10 hs).trans (h.regs g hg hc hd he8 h10 hs),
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
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)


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
    (fits : i + op.len ≤ 116) (ht : t = step op s)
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
    (i : Nat) (op : instrAt a.shape i = some returnInstr) (bound : i+1 ≤ 116)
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

private theorem i16Step {s : Cpu} (h : s.ms = none) :
    X86.step i16 s =
      (s.setReg .q .r10 ((s.mem.readSize .q (s.regs.get .rdi + addr 264)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i16,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i23Step {s : Cpu} (h : s.ms = none) :
    X86.step i23 s =
      ((s.setFlags (Flags.add .q (s.regs.get .r10) (s.regs.get .rdi) s.flags)).setReg .q .r10 (s.regs.get .r10 + s.regs.get .rdi)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i23,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i26Step {s : Cpu} (h : s.ms = none) :
    X86.step i26 s =
      (s.setReg .q .rsi ((s.mem.readSize .q (s.regs.get .rsi + addr 0)))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i26,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i36Step {s : Cpu} (h : s.ms = none) :
    X86.step i36 s =
      ((s.setFlags (Flags.add .q (s.regs.get .r8) (s.regs.get .r10) s.flags)).setReg .q .r8 (s.regs.get .r8 + s.regs.get .r10)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i36,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i45Step {s : Cpu} (h : s.ms = none) :
    X86.step i45 s =
      (s.setReg .q .rsi ((s.mem.readSize .q (s.regs.get .r8 + addr 80)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i45,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i55Step {s : Cpu} (h : s.ms = none) :
    X86.step i55 s =
      (s.setReg .d .rax (33#64)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i55,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i113Step {s : Cpu} (h : s.ms = none) :
    X86.step zeroStatus s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,zeroStatus,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i39Step {s : Cpu} (h : s.ms = none) :
    X86.step i39 s =
      (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.get .r8 + addr 64)) (s.regs.get .r9) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i39,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,trunc_q]
  <;> rfl

private theorem i49Step {s : Cpu} (h : s.ms = none) :
    X86.step i49 s =
      (s.setFlags (Flags.sub .q (s.regs.get .rsi) (-1#64) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i49,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,trunc_q]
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
private theorem i29Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i29 p) s) :
    At e b (i+7) mem ∧ b.regs.get .r8 = s.regs.get .rsi * addr p.bytes ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i29,step_imulr .q .r8 _ (some (addr p.bytes)) (show Live s from h.live) rfl rfl]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Cpu.readOperand,getReg_q,Value.writeView,Regs.get_set_same,mulExact,trunc_q]
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i16Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i16 s) :
    At e b (i+7) mem ∧ b.regs.get .r10 = ((s.mem.readSize .q (s.regs.get .rdi + addr 264))) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i16Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i23Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i23 s) :
    At e b (i+3) mem ∧ b.regs.get .r10 = (s.regs.get .r10 + s.regs.get .rdi) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i23Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i26Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i26 s) :
    At e b (i+3) mem ∧ b.regs.get .rsi = ((s.mem.readSize .q (s.regs.get .rsi + addr 0))) ∧
      ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  rw [hb,i26Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi
    cases g <;> first | rfl | exact (hrsi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i36Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i36 s) :
    At e b (i+3) mem ∧ b.regs.get .r8 = (s.regs.get .r8 + s.regs.get .r10) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i36Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i45Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i45 s) :
    At e b (i+4) mem ∧ b.regs.get .rsi = ((s.mem.readSize .q (s.regs.get .r8 + addr 80))) ∧
      ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  rw [hb,i45Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi
    cases g <;> first | rfl | exact (hrsi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i55Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i55 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (33#64) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i55Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i113Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = (0) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i113Step h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i39Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i39 s) :
    At e b (i+4) mem ∧ Cc.eval .be b.flags = decide ((s.mem.readSize .q (s.regs.get .r8 + addr 64)).toNat ≤ (s.regs.get .r9).toNat) ∧ b.regs = s.regs := by
  rw [hb,i39Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  simp only [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,Flags.fromResult,Value.isZero,
    Flags.subResult,trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp
  bv_omega

private theorem i49Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i49 s) :
    At e b (i+4) mem ∧ Cc.eval .ne b.flags = decide (s.regs.get .rsi ≠ -1#64) ∧ b.regs = s.regs := by
  rw [hb,i49Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  simp only [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,Flags.fromResult,Value.isZero,
    Flags.subResult,trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp
  bv_omega

private theorem jump43 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 43 e.cpu.mem) (ht : t = step i43 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .be s.flags = decide P) :
    At e t (if P then 67 else 45) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 45 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (22) = e.base + addr 67 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (22)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨67,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 67 else e.base+addr 45} := by
    rw [ht,i43,step_jcc .be _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump53 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 53 e.cpu.mem) (ht : t = step i53 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 29 else 55) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 55 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (-26) = e.base + addr 29 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-26)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨29,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 29 else e.base+addr 55} := by
    rw [ht,i53,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


private theorem jump14 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 14 e.cpu.mem) (ht : t = step i14 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 61 else 16) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 16 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (45) = e.base + addr 61 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (45)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨61,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 61 else e.base+addr 16} := by
    rw [ht,i14,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


def returnData (e : Env) : List DataAccess := [⟨false,e.cpu.regs.get .rsp,8⟩]
private theorem i110Step {s : Cpu} (h : s.ms = none) :
    X86.step i110 s = (s.writeMem .q (s.regs.get .rcx) (s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i110,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

def errLog33 (e : Env) : Log := [(e.base+addr 55,i55),(e.base+addr 60,returnInstr)]

private theorem err33 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) {b : Cpu} (B : At e b 55 e.cpu.mem) (h : ref m a = (33,none)) :
    Runs e m a b (errLog33 e) (returnData e) := by
  obtain ⟨c,hc⟩ : ∃ c, c = step i55 b := ⟨_,rfl⟩
  obtain ⟨C,v,_⟩ := i55Write B hc
  have last := done he ha 60 rfl (by decide) c C (ha.1.loaded ▸ ha.2.loaded) (by
    rw [v,show e.cpu.mem.read = m from funext ha.2.memory]
    exact postError he h)
  exact prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl (items := []) rfl last

private theorem i61Step {s : Cpu} (h : s.ms = none) :
    X86.step i61 s =
      (s.setReg .d .rax (4#64)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i61,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i61Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i61 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (4#64) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i61Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hrsi
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

def errLog4 (e : Env) : Log := [(e.base+addr 61,i61),(e.base+addr 66,returnInstr)]

private theorem err4 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) {b : Cpu} (B : At e b 61 e.cpu.mem) (h : ref m a = (4,none)) :
    Runs e m a b (errLog4 e) (returnData e) := by
  obtain ⟨c,hc⟩ : ∃ c, c = step i61 b := ⟨_,rfl⟩
  obtain ⟨C,v,_⟩ := i61Write B hc
  have last := done he ha 66 rfl (by decide) c C (ha.1.loaded ▸ ha.2.loaded) (by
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
    step (i6 p) s = shifted s .shl .r9 (amount p) (s.regs.get .r9 <<< amount p) := by
  have hc : Flags.shiftCount .q (BitVec.ofNat 8 (amount p)) = amount p := by cases p <;> decide
  have hn : Flags.shiftCount .q (BitVec.ofNat 8 (amount p)) ≠ 0 := by cases p <;> decide
  rw [i6, step_shift_reg_nonzero .shl .q .r9 _ h hn]
  simp only [hc, getReg_q, trunc_q, Value.writeView]
  rfl

theorem limitStep (p : Shape) (s : Cpu) (h : Live s) :
    step (i10 p) s =
    shifted s .shr .rax (64 - amount p) (s.regs.get .rax >>> (64 - amount p)) := by
  have hc : Flags.shiftCount .q (BitVec.ofNat 8 (64 - amount p)) = 64 - amount p := by cases p <;> decide
  have hn : Flags.shiftCount .q (BitVec.ofNat 8 (64 - amount p)) ≠ 0 := by cases p <;> decide
  rw [i10, step_shift_reg_nonzero .shr .q .rax _ h hn]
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
  · intro g hrax hr9 hrdi hr8 hr10 hrsi
    rw [← same]
    rcases notSaved with rfl|rfl|rfl|rfl <;> cases g <;> first | rfl | contradiction
  · cases dst <;> rfl
  · intro g hg
    rw [← same]
    rcases notSaved with rfl|rfl|rfl|rfl <;> cases g <;> first | rfl | contradiction

private theorem i0Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i0 s) :
    At e b (i+3) mem ∧ b.regs.get .r9 = s.mem.readSize .q (s.regs.get .rdx + addr 0) ∧
      (∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g) := by
  exact setResult (b := b) (dst := .r9) h 3 (s.mem.readSize .q (s.regs.get .rdx + addr 0)) (by decide) s
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)

private theorem i3Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i3 s) :
    At e b (i+3) mem ∧ b.regs.get .rax = s.regs.get .r9 ∧
      (∀ g, g ≠ .rax → b.regs.get g = s.regs.get g) := by
  exact setResult (b := b) (dst := .rax) h 3 (s.regs.get .r9) (by decide) s
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i3,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)

private theorem i67Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i67 s) :
    At e b (i+3) mem ∧ b.regs.get .rsi = s.mem.readSize .q (s.regs.get .r8 + addr 0) ∧
      (∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g) := by
  exact setResult (b := b) (dst := .rsi) h 3 (s.mem.readSize .q (s.regs.get .r8 + addr 0)) (by decide) s
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i67,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)

private theorem i70Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i70 s) :
    At e b (i+4) mem ∧ b.regs.get .rsi = s.regs.get .rsi ^^^ s.mem.readSize .q (s.regs.get .rdx + addr 8) ∧
      (∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g) := by
  exact setResult (b := b) (dst := .rsi) h 4 (s.regs.get .rsi ^^^ s.mem.readSize .q (s.regs.get .rdx + addr 8)) (by decide) (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rsi ^^^ s.mem.readSize .q (s.regs.get .rdx + addr 8)) s.undefBit.1 s.flags))
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i70,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)

private theorem i74Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i74 s) :
    At e b (i+4) mem ∧ b.regs.get .rdi = s.mem.readSize .q (s.regs.get .r8 + addr 8) ∧
      (∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g) := by
  exact setResult (b := b) (dst := .rdi) h 4 (s.mem.readSize .q (s.regs.get .r8 + addr 8)) (by decide) s
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i74,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)

private theorem i78Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i78 s) :
    At e b (i+4) mem ∧ b.regs.get .rdi = s.regs.get .rdi ^^^ s.mem.readSize .q (s.regs.get .rdx + addr 16) ∧
      (∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g) := by
  exact setResult (b := b) (dst := .rdi) h 4 (s.regs.get .rdi ^^^ s.mem.readSize .q (s.regs.get .rdx + addr 16)) (by decide) (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rdi ^^^ s.mem.readSize .q (s.regs.get .rdx + addr 16)) s.undefBit.1 s.flags))
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i78,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)

private theorem i82Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i82 s) :
    At e b (i+3) mem ∧ b.regs.get .rsi = s.regs.get .rsi ||| s.regs.get .rdi ∧
      (∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g) ∧ Cc.eval .e b.flags = (s.regs.get .rsi ||| s.regs.get .rdi == 0) := by
  have fact := setResult (b := b) (dst := .rsi) h 3 (s.regs.get .rsi ||| s.regs.get .rdi) (by decide) (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rsi ||| s.regs.get .rdi) s.undefBit.1 s.flags))
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i82,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)
  refine ⟨fact.1,fact.2.1,fact.2.2,?_⟩
  rw [hb]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  simp [X86.step,i82,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.setFlags,Cpu.setReg,Cpu.setRip,Cc.eval,Flags.logic,
    Flags.fromResult,Value.isZero, trunc_q]

private theorem i85Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i85 s) :
    At e b (i+4) mem ∧ b.regs.get .rdi = s.mem.readSize .q (s.regs.get .r8 + addr 16) ∧
      (∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g) := by
  exact setResult (b := b) (dst := .rdi) h 4 (s.mem.readSize .q (s.regs.get .r8 + addr 16)) (by decide) s
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i85,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)

private theorem i89Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i89 s) :
    At e b (i+4) mem ∧ b.regs.get .rdi = s.regs.get .rdi ^^^ s.mem.readSize .q (s.regs.get .rdx + addr 24) ∧
      (∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g) := by
  exact setResult (b := b) (dst := .rdi) h 4 (s.regs.get .rdi ^^^ s.mem.readSize .q (s.regs.get .rdx + addr 24)) (by decide) (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rdi ^^^ s.mem.readSize .q (s.regs.get .rdx + addr 24)) s.undefBit.1 s.flags))
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i89,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)

private theorem i93Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i93 s) :
    At e b (i+3) mem ∧ b.regs.get .rsi = s.regs.get .rsi ||| s.regs.get .rdi ∧
      (∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g) ∧ Cc.eval .e b.flags = (s.regs.get .rsi ||| s.regs.get .rdi == 0) := by
  have fact := setResult (b := b) (dst := .rsi) h 3 (s.regs.get .rsi ||| s.regs.get .rdi) (by decide) (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rsi ||| s.regs.get .rdi) s.undefBit.1 s.flags))
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i93,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)
  refine ⟨fact.1,fact.2.1,fact.2.2,?_⟩
  rw [hb]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  simp [X86.step,i93,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.setFlags,Cpu.setReg,Cpu.setRip,Cc.eval,Flags.logic,
    Flags.fromResult,Value.isZero, trunc_q]

private theorem i96Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i96 s) :
    At e b (i+4) mem ∧ b.regs.get .rdi = s.mem.readSize .q (s.regs.get .r8 + addr 24) ∧
      (∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g) := by
  exact setResult (b := b) (dst := .rdi) h 4 (s.mem.readSize .q (s.regs.get .r8 + addr 24)) (by decide) s
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i96,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)

private theorem i100Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i100 s) :
    At e b (i+4) mem ∧ b.regs.get .rdi = s.regs.get .rdi ^^^ s.mem.readSize .q (s.regs.get .rdx + addr 32) ∧
      (∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g) := by
  exact setResult (b := b) (dst := .rdi) h 4 (s.regs.get .rdi ^^^ s.mem.readSize .q (s.regs.get .rdx + addr 32)) (by decide) (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rdi ^^^ s.mem.readSize .q (s.regs.get .rdx + addr 32)) s.undefBit.1 s.flags))
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i100,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)

private theorem i104Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i104 s) :
    At e b (i+3) mem ∧ b.regs.get .rsi = s.regs.get .rsi ||| s.regs.get .rdi ∧
      (∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g) ∧ Cc.eval .e b.flags = (s.regs.get .rsi ||| s.regs.get .rdi == 0) := by
  have fact := setResult (b := b) (dst := .rsi) h 3 (s.regs.get .rsi ||| s.regs.get .rdi) (by decide) (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rsi ||| s.regs.get .rdi) s.undefBit.1 s.flags))
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i104,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)
  refine ⟨fact.1,fact.2.1,fact.2.2,?_⟩
  rw [hb]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  simp [X86.step,i104,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.setFlags,Cpu.setReg,Cpu.setRip,Cc.eval,Flags.logic,
    Flags.fromResult,Value.isZero, trunc_q]

private theorem i6Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i6 p) s) :
    At e b (i+4) mem ∧ b.regs.get .r9 = s.regs.get .r9 <<< amount p ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,scaleStep p _ h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi
    cases g <;> first | rfl | contradiction
  · intro g hg; cases g <;> first | rfl | contradiction

private theorem i10Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i10 p) s) :
    At e b (i+4) mem ∧ b.regs.get .rax = s.regs.get .rax >>> (64 - amount p) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,limitStep p _ h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi
    cases g <;> first | rfl | contradiction
  · intro g hg; cases g <;> first | rfl | contradiction


private theorem mark {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i107 s) (zero : s.regs.get .rax = 0) :
    At e b (i+3) mem ∧ b.regs.get .rax = (if Cc.e.eval s.flags then 1 else 0) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  apply setResult (dst := .rax) h 3 _ (by decide) s rfl rfl rfl rfl rfl
  rw [hb,i107,step_setcc_reg .e .rax h.live,zero]
  cases Cc.e.eval s.flags <;> rfl

def finishLog (e : Env) : Log :=
  [(e.base+addr 67,i67),
   (e.base+addr 70,i70),
   (e.base+addr 74,i74),
   (e.base+addr 78,i78),
   (e.base+addr 82,i82),
   (e.base+addr 85,i85),
   (e.base+addr 89,i89),
   (e.base+addr 93,i93),
   (e.base+addr 96,i96),
   (e.base+addr 100,i100),
   (e.base+addr 104,i104),
   (e.base+addr 107,i107),
   (e.base+addr 110,i110),
   (e.base+addr 113,zeroStatus),
   (e.base+addr 115,returnInstr)]


def exitData (e : Env) (a : Args) (i : Nat) : List DataAccess :=
  [⟨false,addr (row a i),8⟩,⟨false,addr (a.slot+8),8⟩,
   ⟨false,addr (row a i+8),8⟩,⟨false,addr (a.slot+16),8⟩,
   ⟨false,addr (row a i+16),8⟩,⟨false,addr (a.slot+24),8⟩,
   ⟨false,addr (row a i+24),8⟩,⟨false,addr (a.slot+32),8⟩,
   ⟨true,addr a.out,8⟩,⟨false,e.cpu.regs.get .rsp,8⟩]

private theorem writeFlag {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {b : Cpu} (B : At e b 110 e.cpu.mem) (i : Nat)
    (value : b.regs.get .rax = addr (matchesRoot m a i))
    (hit : ref m a = (0,some (matchesRoot m a i))) :
    Runs e m a b [(e.base+addr 110,i110),(e.base+addr 113,zeroStatus),(e.base+addr 115,returnInstr)]
      [⟨true,addr a.out,8⟩,⟨false,e.cpu.regs.get .rsp,8⟩] := by
  obtain ⟨c,hc⟩ : ∃ c, c = step i110 b := ⟨_,rfl⟩
  obtain ⟨f,hf⟩ : ∃ f, f = step zeroStatus c := ⟨_,rfl⟩
  have out : b.regs.get .rcx = addr a.out :=
    (B.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.argValues 3 (by simp [argsList]))
  let first := e.cpu.mem.writeSize .q (addr a.out) (addr (matchesRoot m a i))
  have C : At e c 113 first := by
    rw [hc,i110Step B.live,out,value]
    exact ⟨B.live,by rw [Cpu.setRip_rip,B.pc,BitVec.add_assoc];rfl,
      by change b.mem.writeSize _ _ _ = _;rw [B.memory] <;> rfl,B.regs,B.direction,B.fp⟩
  obtain ⟨img,w⟩ := write ha (old := e.cpu.mem) (ha.1.loaded ▸ ha.2.loaded) a.out (matchesRoot m a i)
    he.outFits (by have := flagBound m a i;omega) (fun _ h => h)
  obtain ⟨F,v,_⟩ := i113Write C hf
  have last := done he ha 115 rfl (by decide) f F img (by
    rw [v]
    rw [show e.cpu.mem.read = m from funext ha.2.memory] at w
    exact postHit he hit w)
  have clear := prepend ha C (C.memory.symm ▸ img) rfl (by decide) hf rfl rfl rfl (items := []) rfl last
  have w1 : accessOf i110 b = [⟨true,addr a.out,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i110,Ea.addr,Ea.offset,out]
  exact prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl w1 clear

private theorem finishExit {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {s67 : Cpu} (H67 : At e s67 67 e.cpu.mem) (i : Nat) (live : i < a.size)
    (ptr : s67.regs.get .r8 = addr (row a i)) (zero : s67.regs.get .rax = 0)
    (hit : ref m a = (0,some (matchesRoot m a i))) : Runs e m a s67 (finishLog e) (exitData e a i) := by
  have fit := bounds he live
  obtain ⟨s70,eq67⟩ : ∃ b, b = step i67 s67 := ⟨_,rfl⟩
  obtain ⟨H70,set67,keep67⟩ := i67Write H67 eq67
  have loc67 : s67.regs.get .r8 + addr 0 = addr (row a i+0) := by
    rw [ptr,← BitVec.ofNat_add]
  have load67 : s67.mem.readSize .q (s67.regs.get .r8 + addr 0) = addr (u64At m (row a i+0)) := by
    rw [loc67,H67.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (row a i+0) 8 by
      have hf := he.storeFit;unfold Fits at hf ⊢;unfold row;omega)
  have obs67 : accessOf i67 s67 = [⟨false,addr (row a i+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i67,Ea.addr,Ea.offset] <;> simpa [addr] using loc67
  obtain ⟨s74,eq70⟩ : ∃ b, b = step i70 s70 := ⟨_,rfl⟩
  obtain ⟨H74,set70,keep70⟩ := i70Write H70 eq70
  have cp70 : s70.regs.get .rdx = addr a.slot :=
    (H70.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.argValues 2 (by simp [argsList]))
  have loc70 : s70.regs.get .rdx + addr 8 = addr (a.slot+8) := by
    rw [cp70,← BitVec.ofNat_add]
  have load70 : s70.mem.readSize .q (s70.regs.get .rdx + addr 8) = addr (u64At m (a.slot+8)) := by
    rw [loc70,H70.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.slot+8) 8 by
      have hf := he.slotFit;unfold Fits at hf ⊢;omega)
  have obs70 : accessOf i70 s70 = [⟨false,addr (a.slot+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i70,Ea.addr,Ea.offset] <;> simpa [addr] using loc70
  have v70 : s74.regs.get .rsi = diff m a i 0 := by
    rw [set70,set67,load67,load70]; rfl
  obtain ⟨s78,eq74⟩ : ∃ b, b = step i74 s74 := ⟨_,rfl⟩
  obtain ⟨H78,set74,keep74⟩ := i74Write H74 eq74
  have loc74 : s74.regs.get .r8 + addr 8 = addr (row a i+8) := by
    rw [keep70 .r8 (by decide),keep67 .r8 (by decide),ptr,← BitVec.ofNat_add]
  have load74 : s74.mem.readSize .q (s74.regs.get .r8 + addr 8) = addr (u64At m (row a i+8)) := by
    rw [loc74,H74.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (row a i+8) 8 by
      have hf := he.storeFit;unfold Fits at hf ⊢;unfold row;omega)
  have obs74 : accessOf i74 s74 = [⟨false,addr (row a i+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i74,Ea.addr,Ea.offset] <;> simpa [addr] using loc74
  obtain ⟨s82,eq78⟩ : ∃ b, b = step i78 s78 := ⟨_,rfl⟩
  obtain ⟨H82,set78,keep78⟩ := i78Write H78 eq78
  have cp78 : s78.regs.get .rdx = addr a.slot :=
    (H78.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.argValues 2 (by simp [argsList]))
  have loc78 : s78.regs.get .rdx + addr 16 = addr (a.slot+16) := by
    rw [cp78,← BitVec.ofNat_add]
  have load78 : s78.mem.readSize .q (s78.regs.get .rdx + addr 16) = addr (u64At m (a.slot+16)) := by
    rw [loc78,H78.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.slot+16) 8 by
      have hf := he.slotFit;unfold Fits at hf ⊢;omega)
  have obs78 : accessOf i78 s78 = [⟨false,addr (a.slot+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i78,Ea.addr,Ea.offset] <;> simpa [addr] using loc78
  have v78 : s82.regs.get .rdi = diff m a i 8 := by
    rw [set78,set74,load74,load78]; rfl
  obtain ⟨s85,eq82⟩ : ∃ b, b = step i82 s82 := ⟨_,rfl⟩
  obtain ⟨H85,set82,keep82,flag82⟩ := i82Write H82 eq82
  have v82 : s85.regs.get .rsi = diff m a i 0 ||| diff m a i 8 := by
    rw [set82,keep78 .rsi (by decide),keep74 .rsi (by decide),v70,v78]
  obtain ⟨s89,eq85⟩ : ∃ b, b = step i85 s85 := ⟨_,rfl⟩
  obtain ⟨H89,set85,keep85⟩ := i85Write H85 eq85
  have loc85 : s85.regs.get .r8 + addr 16 = addr (row a i+16) := by
    rw [keep82 .r8 (by decide),keep78 .r8 (by decide),keep74 .r8 (by decide),keep70 .r8 (by decide),keep67 .r8 (by decide),ptr,← BitVec.ofNat_add]
  have load85 : s85.mem.readSize .q (s85.regs.get .r8 + addr 16) = addr (u64At m (row a i+16)) := by
    rw [loc85,H85.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (row a i+16) 8 by
      have hf := he.storeFit;unfold Fits at hf ⊢;unfold row;omega)
  have obs85 : accessOf i85 s85 = [⟨false,addr (row a i+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i85,Ea.addr,Ea.offset] <;> simpa [addr] using loc85
  obtain ⟨s93,eq89⟩ : ∃ b, b = step i89 s89 := ⟨_,rfl⟩
  obtain ⟨H93,set89,keep89⟩ := i89Write H89 eq89
  have cp89 : s89.regs.get .rdx = addr a.slot :=
    (H89.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.argValues 2 (by simp [argsList]))
  have loc89 : s89.regs.get .rdx + addr 24 = addr (a.slot+24) := by
    rw [cp89,← BitVec.ofNat_add]
  have load89 : s89.mem.readSize .q (s89.regs.get .rdx + addr 24) = addr (u64At m (a.slot+24)) := by
    rw [loc89,H89.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.slot+24) 8 by
      have hf := he.slotFit;unfold Fits at hf ⊢;omega)
  have obs89 : accessOf i89 s89 = [⟨false,addr (a.slot+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i89,Ea.addr,Ea.offset] <;> simpa [addr] using loc89
  have v89 : s93.regs.get .rdi = diff m a i 16 := by
    rw [set89,set85,load85,load89]; rfl
  obtain ⟨s96,eq93⟩ : ∃ b, b = step i93 s93 := ⟨_,rfl⟩
  obtain ⟨H96,set93,keep93,flag93⟩ := i93Write H93 eq93
  have v93 : s96.regs.get .rsi = diff m a i 0 ||| diff m a i 8 ||| diff m a i 16 := by
    rw [set93,keep89 .rsi (by decide),keep85 .rsi (by decide),v82,v89]
  obtain ⟨s100,eq96⟩ : ∃ b, b = step i96 s96 := ⟨_,rfl⟩
  obtain ⟨H100,set96,keep96⟩ := i96Write H96 eq96
  have loc96 : s96.regs.get .r8 + addr 24 = addr (row a i+24) := by
    rw [keep93 .r8 (by decide),keep89 .r8 (by decide),keep85 .r8 (by decide),keep82 .r8 (by decide),keep78 .r8 (by decide),keep74 .r8 (by decide),keep70 .r8 (by decide),keep67 .r8 (by decide),ptr,← BitVec.ofNat_add]
  have load96 : s96.mem.readSize .q (s96.regs.get .r8 + addr 24) = addr (u64At m (row a i+24)) := by
    rw [loc96,H96.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (row a i+24) 8 by
      have hf := he.storeFit;unfold Fits at hf ⊢;unfold row;omega)
  have obs96 : accessOf i96 s96 = [⟨false,addr (row a i+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i96,Ea.addr,Ea.offset] <;> simpa [addr] using loc96
  obtain ⟨s104,eq100⟩ : ∃ b, b = step i100 s100 := ⟨_,rfl⟩
  obtain ⟨H104,set100,keep100⟩ := i100Write H100 eq100
  have cp100 : s100.regs.get .rdx = addr a.slot :=
    (H100.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.argValues 2 (by simp [argsList]))
  have loc100 : s100.regs.get .rdx + addr 32 = addr (a.slot+32) := by
    rw [cp100,← BitVec.ofNat_add]
  have load100 : s100.mem.readSize .q (s100.regs.get .rdx + addr 32) = addr (u64At m (a.slot+32)) := by
    rw [loc100,H100.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.slot+32) 8 by
      have hf := he.slotFit;unfold Fits at hf ⊢;omega)
  have obs100 : accessOf i100 s100 = [⟨false,addr (a.slot+32),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i100,Ea.addr,Ea.offset] <;> simpa [addr] using loc100
  have v100 : s104.regs.get .rdi = diff m a i 24 := by
    rw [set100,set96,load96,load100]; rfl
  obtain ⟨s107,eq104⟩ : ∃ b, b = step i104 s104 := ⟨_,rfl⟩
  obtain ⟨H107,set104,keep104,flag104⟩ := i104Write H104 eq104
  have v104 : s107.regs.get .rsi = diff m a i 0 ||| diff m a i 8 ||| diff m a i 16 ||| diff m a i 24 := by
    rw [set104,keep100 .rsi (by decide),keep96 .rsi (by decide),v93,v100]

  have z : s107.regs.get .rax = 0 := by
    rw [keep104 .rax (by decide),keep100 .rax (by decide),keep96 .rax (by decide),keep93 .rax (by decide),keep89 .rax (by decide),keep85 .rax (by decide),keep82 .rax (by decide),keep78 .rax (by decide),keep74 .rax (by decide),keep70 .rax (by decide),keep67 .rax (by decide),zero]
  obtain ⟨s110,eq107⟩ : ∃ b, b = step i107 s107 := ⟨_,rfl⟩
  obtain ⟨H110,set107,_⟩ := mark H107 eq107 z
  have eq : Cc.eval .e s107.flags = (mask m a i == 0) := by
    rw [flag104,← set104,v104];rfl
  have val : s110.regs.get .rax = addr (matchesRoot m a i) := by
    rw [set107,eq]
    simp only [beq_iff_eq]
    exact flag ..
  have rest := writeFlag he ha H110 i val hit
  have run107 := prepend ha H107 (loaded ha H107) (op := i107) rfl (by change 107 + 3 ≤ 116; decide) eq107 rfl rfl rfl (items := []) rfl rest
  have run104 := prepend ha H104 (loaded ha H104) (op := i104) rfl (by change 104 + 3 ≤ 116; decide) eq104 rfl rfl rfl (items := []) rfl run107
  have run100 := prepend ha H100 (loaded ha H100) (op := i100) rfl (by change 100 + 4 ≤ 116; decide) eq100 rfl rfl rfl obs100 run104
  have run96 := prepend ha H96 (loaded ha H96) (op := i96) rfl (by change 96 + 4 ≤ 116; decide) eq96 rfl rfl rfl obs96 run100
  have run93 := prepend ha H93 (loaded ha H93) (op := i93) rfl (by change 93 + 3 ≤ 116; decide) eq93 rfl rfl rfl (items := []) rfl run96
  have run89 := prepend ha H89 (loaded ha H89) (op := i89) rfl (by change 89 + 4 ≤ 116; decide) eq89 rfl rfl rfl obs89 run93
  have run85 := prepend ha H85 (loaded ha H85) (op := i85) rfl (by change 85 + 4 ≤ 116; decide) eq85 rfl rfl rfl obs85 run89
  have run82 := prepend ha H82 (loaded ha H82) (op := i82) rfl (by change 82 + 3 ≤ 116; decide) eq82 rfl rfl rfl (items := []) rfl run85
  have run78 := prepend ha H78 (loaded ha H78) (op := i78) rfl (by change 78 + 4 ≤ 116; decide) eq78 rfl rfl rfl obs78 run82
  have run74 := prepend ha H74 (loaded ha H74) (op := i74) rfl (by change 74 + 4 ≤ 116; decide) eq74 rfl rfl rfl obs74 run78
  have run70 := prepend ha H70 (loaded ha H70) (op := i70) rfl (by change 70 + 4 ≤ 116; decide) eq70 rfl rfl rfl obs70 run74
  have run67 := prepend ha H67 (loaded ha H67) (op := i67) rfl (by change 67 + 3 ≤ 116; decide) eq67 rfl rfl rfl obs67 run70
  exact run67

def pathRest (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : Log) :=
  (e.base+addr 45,i45) :: (e.base+addr 49,i49) :: (e.base+addr 53,i53) ::
      (if parent m a i = missing then errLog33 e else tail)

def path (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → Log
  | 0, _ => []
  | fuel+1, i => (e.base+addr 29,(i29 a.shape)) :: (e.base+addr 36,i36) :: (e.base+addr 39,i39) ::
      (e.base+addr 43,i43) :: (if height m a i ≤ scaled m a then finishLog e
      else pathRest e m a i (path e m a fuel (parent m a i)))


def trace (e : Env) (m : Memory) (a : Args) :=
  (e.base+addr 0,i0) :: (e.base+addr 3,i3) :: (e.base+addr 6,i6 a.shape) ::
    (e.base+addr 10,i10 a.shape) :: (e.base+addr 14,i14) ::
    (if high m a ≠ 0 then errLog4 e else
      (e.base+addr 16,i16) :: (e.base+addr 23,i23) :: (e.base+addr 26,i26) ::
      path e m a a.size (index m a))

def itemsRest (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List DataAccess) :=
  ⟨false,addr (row a i+80),8⟩ :: (if parent m a i = missing then returnData e else tail)

def items (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List DataAccess
  | 0, _ => []
  | fuel+1, i => ⟨false,addr (row a i+64),8⟩ :: (if height m a i ≤ scaled m a then exitData e a i
      else itemsRest e m a i (items e m a fuel (parent m a i)))


def accesses (e : Env) (m : Memory) (a : Args) :=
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
  ∀ {s : Cpu}, At e s 29 e.cpu.mem →
    s.regs.get .rsi = addr i → s.regs.get .rax = 0 →
    s.regs.get .r9 = addr (scaled m a) → s.regs.get .r10 = addr (a.store+start) →
    Runs e m a s (path e m a fuel i) (items e m a fuel i)

private theorem descend {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (fuel i : Nat) (live : i < a.size)
    (go : parent m a i ≠ missing → Chain e m a fuel (parent m a i))
    (bad : parent m a i = missing → ref m a = (33,none))
    {s45 : Cpu} (H45 : At e s45 45 e.cpu.mem) (ptr : s45.regs.get .r8 = addr (row a i))
    (slot : s45.regs.get .r9 = addr (scaled m a)) (base : s45.regs.get .r10 = addr (a.store+start))
    (zero : s45.regs.get .rax = 0) :
    Runs e m a s45 (pathRest e m a i (path e m a fuel (parent m a i)))
      (itemsRest e m a i (items e m a fuel (parent m a i))) := by
  have fit := bounds he live
  unfold pathRest itemsRest
  obtain ⟨s49,eq45⟩ : ∃ b, b = step i45 s45 := ⟨_,rfl⟩
  obtain ⟨H49,set45,keep45⟩ := i45Write H45 eq45
  have loc45 : s45.regs.get .r8 + addr 80 = addr (row a i+80) := by
    rw [ptr,← BitVec.ofNat_add]
  have load45 : s45.mem.readSize .q (s45.regs.get .r8 + addr 80) = addr (u64At m (row a i+80)) := by
    rw [loc45,H45.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (row a i+80) 8 by
      have hf := he.storeFit;unfold Fits at hf ⊢;unfold row;omega)
  have obs45 : accessOf i45 s45 = [⟨false,addr (row a i+80),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i45,Ea.addr,Ea.offset]
    simpa [addr] using loc45
  have val45 : s49.regs.get .rsi = addr (parent m a i) := by
    rw [set45,load45] <;> rfl
  obtain ⟨s53,eq49⟩ : ∃ b, b = step i49 s49 := ⟨_,rfl⟩
  obtain ⟨H53,set49,regs49⟩ := i49Write H49 eq49
  obtain ⟨s55,eq53⟩ : ∃ b, b = step i53 s53 := ⟨_,rfl⟩
  obtain ⟨H55,regs53⟩ := jump53 ha H53 eq53 (parent m a i ≠ missing) (by
    rw [set49,val45];simp only [ne_eq,parentEq])
  by_cases lost : parent m a i = missing
  case pos =>
    rw [ite_eq_right (fun h => h lost)] at H55
    simp only [ite_eq_left lost]
    have rest := err33 he ha H55 (bad lost)
    have run53 := prepend ha H53 (loaded ha H53) (op := i53) rfl (by change 53 + 2 ≤ 116; decide) eq53 rfl rfl rfl (items := []) rfl rest
    have run49 := prepend ha H49 (loaded ha H49) (op := i49) rfl (by change 49 + 4 ≤ 116; decide) eq49 rfl rfl rfl (items := []) rfl run53
    have run45 := prepend ha H45 (loaded ha H45) (op := i45) rfl (by change 45 + 4 ≤ 116; decide) eq45 rfl rfl rfl obs45 run49
    exact run45

  rw [ite_eq_left lost] at H55
  simp only [ite_eq_right lost]
  have rest := go lost H55
      (by rw [regs53,regs49,val45] <;> rfl) (by rw [regs53,regs49,keep45 .rax (by decide),zero] <;> rfl)
      (by rw [regs53,regs49,keep45 .r9 (by decide),slot] <;> rfl) (by rw [regs53,regs49,keep45 .r10 (by decide),base] <;> rfl)
  have run53 := prepend ha H53 (loaded ha H53) (op := i53) rfl (by change 53 + 2 ≤ 116; decide) eq53 rfl rfl rfl (items := []) rfl rest
  have run49 := prepend ha H49 (loaded ha H49) (op := i49) rfl (by change 49 + 4 ≤ 116; decide) eq49 rfl rfl rfl (items := []) rfl run53
  have run45 := prepend ha H45 (loaded ha H45) (op := i45) rfl (by change 45 + 4 ≤ 116; decide) eq45 rfl rfl rfl obs45 run49
  exact run45

private theorem inspect {e : Env} {m : Memory} {a : Args} (ok : high m a = 0) (he : Entry m a) (ha : admitted e m a) (fuel i : Nat) (live : i < a.size)
    (correct : answer m a = walk m a (fuel+1) i)
    (go : ¬ height m a i ≤ scaled m a → parent m a i ≠ missing → Chain e m a fuel (parent m a i)) :
    Chain e m a (fuel+1) i := by
  intro s29 H29 idx status slot base
  have fit := bounds he live
  rw [walk] at correct
  rw [path,items]
  obtain ⟨s36,eq29⟩ : ∃ b, b = step (i29 a.shape) s29 := ⟨_,rfl⟩
  obtain ⟨H36,set29,keep29⟩ := i29Write a.shape H29 eq29
  have val29 : s36.regs.get .r8 = addr i * addr a.shape.bytes := by
    rw [set29,idx] <;> rfl
  obtain ⟨s39,eq36⟩ : ∃ b, b = step i36 s36 := ⟨_,rfl⟩
  obtain ⟨H39,set36,keep36⟩ := i36Write H36 eq36
  have val36 : s39.regs.get .r8 = addr (row a i) := by
    rw [set36,val29,keep29 .r10 (by decide),base,BitVec.add_comm,rowAddr] <;> rfl
  obtain ⟨s43,eq39⟩ : ∃ b, b = step i39 s39 := ⟨_,rfl⟩
  obtain ⟨H43,set39,regs39⟩ := i39Write H39 eq39
  have loc39 : s39.regs.get .r8 + addr 64 = addr (row a i+64) := by
    rw [val36,← BitVec.ofNat_add]
  have load39 : s39.mem.readSize .q (s39.regs.get .r8 + addr 64) = addr (u64At m (row a i+64)) := by
    rw [loc39,H39.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (row a i+64) 8 by
      have hf := he.storeFit;unfold Fits at hf ⊢;unfold row;omega)
  have obs39 : accessOf i39 s39 = [⟨false,addr (row a i+64),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i39,Ea.addr,Ea.offset]
    simpa [addr] using loc39
  obtain ⟨s45,eq43⟩ : ∃ b, b = step i43 s43 := ⟨_,rfl⟩
  obtain ⟨H45,regs43⟩ := jump43 ha H43 eq43 (height m a i ≤ scaled m a) (by
    rw [set39,load39,keep36 .r9 (by decide),keep29 .r9 (by decide),slot,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (CheckpointBlock.lowLt ok)];rfl)
  by_cases stop : height m a i ≤ scaled m a
  case pos =>
    rw [ite_eq_left stop] at H45
    simp only [ite_eq_left stop] at correct ⊢
    have rest := finishExit he ha H45 i live (by rw [regs43,regs39,val36])
      (by rw [regs43,regs39,keep36 .rax (by decide),keep29 .rax (by decide),status])
      (by rw [success ok,correct])
    have run43 := prepend ha H43 (loaded ha H43) (op := i43) rfl (by change 43 + 2 ≤ 116; decide) eq43 rfl rfl rfl (items := []) rfl rest
    have run39 := prepend ha H39 (loaded ha H39) (op := i39) rfl (by change 39 + 4 ≤ 116; decide) eq39 rfl rfl rfl obs39 run43
    have run36 := prepend ha H36 (loaded ha H36) (op := i36) rfl (by change 36 + 3 ≤ 116; decide) eq36 rfl rfl rfl (items := []) rfl run39
    have run29 := prepend ha H29 (loaded ha H29) (op := (i29 a.shape)) rfl (by change 29 + 7 ≤ 116; decide) eq29 rfl rfl rfl (items := []) rfl run36
    exact run29

  rw [ite_eq_right stop] at H45
  simp only [ite_eq_right stop] at correct ⊢
  have rest := descend he ha fuel i live (go stop) (fun h => by rw [success ok,correct,ite_eq_left h]) H45
      (by rw [regs43,regs39,val36] <;> rfl) (by rw [regs43,regs39,keep36 .r9 (by decide),keep29 .r9 (by decide),slot] <;> rfl) (by rw [regs43,regs39,keep36 .r10 (by decide),keep29 .r10 (by decide),base] <;> rfl)
      (by rw [regs43,regs39,keep36 .rax (by decide),keep29 .rax (by decide),status])
  have run43 := prepend ha H43 (loaded ha H43) (op := i43) rfl (by change 43 + 2 ≤ 116; decide) eq43 rfl rfl rfl (items := []) rfl rest
  have run39 := prepend ha H39 (loaded ha H39) (op := i39) rfl (by change 39 + 4 ≤ 116; decide) eq39 rfl rfl rfl obs39 run43
  have run36 := prepend ha H36 (loaded ha H36) (op := i36) rfl (by change 36 + 3 ≤ 116; decide) eq36 rfl rfl rfl (items := []) rfl run39
  have run29 := prepend ha H29 (loaded ha H29) (op := (i29 a.shape)) rfl (by change 29 + 7 ≤ 116; decide) eq29 rfl rfl rfl (items := []) rfl run36
  exact run29

private theorem loop {e : Env} {m : Memory} {a : Args} (ok : high m a = 0) (he : Entry m a) (ha : admitted e m a) (fuel i : Nat) (live : i < a.size) (enough : i < fuel)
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

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  let s0 := e.cpu
  have fit := bounds he he.current
  unfold offset start at fit
  obtain ⟨s3,eq0⟩ : ∃ b, b = step i0 s0 := ⟨_,rfl⟩
  obtain ⟨H3,set0,keep0⟩ := i0Write H0 eq0

  have arg0 : s0.regs.get .rdx = addr a.slot := ha.2.argValues 2 (by simp [argsList])
  have loc0 : s0.regs.get .rdx + addr 0 = addr (a.slot+0) := by
    rw [arg0,← BitVec.ofNat_add]
  have load0 : s0.mem.readSize .q (s0.regs.get .rdx + addr 0) = addr (u64At m (a.slot+0)) := by
    rw [loc0,H0.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.slot+0) 8 by
      have hf := he.slotFit;unfold Fits at hf ⊢;omega)
  have obs0 : accessOf i0 s0 = [⟨false,addr (a.slot+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset] <;> simpa [addr] using loc0
  obtain ⟨s6,eq3⟩ : ∃ b, b = step i3 s3 := ⟨_,rfl⟩
  obtain ⟨H6,set3,keep3⟩ := i3Write H3 eq3
  obtain ⟨s10,eq6⟩ : ∃ b, b = step (i6 a.shape) s6 := ⟨_,rfl⟩
  obtain ⟨H10,set6,keep6⟩ := i6Write a.shape H6 eq6
  obtain ⟨s14,eq10⟩ : ∃ b, b = step (i10 a.shape) s10 := ⟨_,rfl⟩
  obtain ⟨H14,set10,keep10⟩ := i10Write a.shape H10 eq10

  have word0 : s6.regs.get .r9 = addr (target m a) := by rw [keep3 .r9 (by decide),set0,load0];rfl
  have lo : s10.regs.get .r9 = addr (scaled m a) := by
    rw [set6,word0,amountEq]
    apply BitVec.eq_of_toNat_eq
    simp only [CheckpointBlock.scaled,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,target,
      Nat.mod_eq_of_lt (SeenSize.u64At_lt m a.slot)]
  have hi : high m a < 2^64 := Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) (SeenSize.u64At_lt m a.slot)
  have hiVal : s14.regs.get .rax = addr (high m a) := by
    rw [set10,keep6 .rax (by decide),set3,set0,load0,amountEq,
      ← BitVec.toNat_inj,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt (SeenSize.u64At_lt m _)]
    rfl
  obtain ⟨s16,eq14⟩ : ∃ b, b = step i14 s14 := ⟨_,rfl⟩
  obtain ⟨H16,regs14⟩ := jump14 ha H14 eq14 (high m a ≠ 0) (by
    have z : s14.flags.zf = (s14.regs.get .rax == 0) := by
      rw [set10,eq10,limitStep _ _ H10.live,limitZF]
    rw [Cc.eval,z,hiVal]
    apply Bool.eq_iff_iff.mpr
    simp [← BitVec.toNat_inj,addr,Nat.mod_eq_of_lt hi])
  unfold trace accesses
  by_cases ok : high m a = 0
  case neg =>
    rw [ite_eq_left ok] at H16
    simp only [ite_eq_left ok]
    have rest := err4 he ha H16 (overflow ok)
    have run14 := prepend ha H14 (loaded ha H14) (op := i14) rfl (by change 14 + 2 ≤ 116; decide) eq14 rfl rfl rfl (items := []) rfl rest
    have run10 := prepend ha H10 (loaded ha H10) (op := (i10 a.shape)) rfl (by change 10 + 4 ≤ 116; decide) eq10 rfl rfl rfl (items := []) rfl run14
    have run6 := prepend ha H6 (loaded ha H6) (op := (i6 a.shape)) rfl (by change 6 + 4 ≤ 116; decide) eq6 rfl rfl rfl (items := []) rfl run10
    have run3 := prepend ha H3 (loaded ha H3) (op := i3) rfl (by change 3 + 3 ≤ 116; decide) eq3 rfl rfl rfl (items := []) rfl run6
    have run0 := prepend ha H0 (loaded ha H0) (op := i0) rfl (by change 0 + 3 ≤ 116; decide) eq0 rfl rfl rfl obs0 run3
    exact run0

  rw [ite_eq_right (fun h => h ok)] at H16
  simp only [ite_eq_right (show ¬high m a ≠ 0 from fun h => h ok)]
  have zero : s16.regs.get .rax = 0 := by rw [regs14,hiVal,ok];rfl
  have store : s16.regs.get .rdi = addr a.store := by
    rw [regs14,keep10 .rdi (by decide),keep6 .rdi (by decide),keep3 .rdi (by decide),keep0 .rdi (by decide)]
    exact ha.2.argValues 0 (by simp [argsList])
  obtain ⟨s23,eq16⟩ : ∃ b, b = step i16 s16 := ⟨_,rfl⟩
  obtain ⟨H23,set16,keep16⟩ := i16Write H16 eq16
  have loc16 : s16.regs.get .rdi + addr 264 = addr (a.store+264) := by
    rw [store,← BitVec.ofNat_add]
  have load16 : s16.mem.readSize .q (s16.regs.get .rdi + addr 264) = addr (u64At m (a.store+264)) := by
    rw [loc16,H16.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.store+264) 8 by
      have hf := he.storeFit;unfold Fits at hf ⊢;omega)
  have obs16 : accessOf i16 s16 = [⟨false,addr (a.store+264),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i16,Ea.addr,Ea.offset] <;> simpa [addr] using loc16
  obtain ⟨s26,eq23⟩ : ∃ b, b = step i23 s23 := ⟨_,rfl⟩
  obtain ⟨H26,set23,keep23⟩ := i23Write H23 eq23
  obtain ⟨s29,eq26⟩ : ∃ b, b = step i26 s26 := ⟨_,rfl⟩
  obtain ⟨H29,set26,keep26⟩ := i26Write H26 eq26

  have node : s26.regs.get .rsi = addr a.node := by
    rw [keep23 .rsi (by decide),keep16 .rsi (by decide),regs14,keep10 .rsi (by decide),
      keep6 .rsi (by decide),keep3 .rsi (by decide),keep0 .rsi (by decide)]
    exact ha.2.argValues 1 (by simp [argsList])
  have loc26 : s26.regs.get .rsi + addr 0 = addr (a.node+0) := by
    rw [node,← BitVec.ofNat_add]
  have load26 : s26.mem.readSize .q (s26.regs.get .rsi + addr 0) = addr (u64At m (a.node+0)) := by
    rw [loc26,H26.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.node+0) 8 by
      have hf := he.nodeFit;unfold Fits at hf ⊢;omega)
  have obs26 : accessOf i26 s26 = [⟨false,addr (a.node+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i26,Ea.addr,Ea.offset] <;> simpa [addr] using loc26

  have rest := loop ok he ha a.size _ he.current he.current rfl H29
    (by rw [set26,load26];rfl)
    (by rw [keep26 .rax (by decide),keep23 .rax (by decide),keep16 .rax (by decide),zero])
    (by rw [keep26 .r9 (by decide),keep23 .r9 (by decide),keep16 .r9 (by decide),regs14,keep10 .r9 (by decide),lo])
    (by rw [keep26 .r10 (by decide),set23,set16,load16,he.blocks,keep16 .rdi (by decide),store,BitVec.add_comm,← BitVec.ofNat_add])
  have run26 := prepend ha H26 (loaded ha H26) (op := i26) rfl (by change 26 + 3 ≤ 116; decide) eq26 rfl rfl rfl obs26 rest
  have run23 := prepend ha H23 (loaded ha H23) (op := i23) rfl (by change 23 + 3 ≤ 116; decide) eq23 rfl rfl rfl (items := []) rfl run26
  have run16 := prepend ha H16 (loaded ha H16) (op := i16) rfl (by change 16 + 7 ≤ 116; decide) eq16 rfl rfl rfl obs16 run23
  have run14 := prepend ha H14 (loaded ha H14) (op := i14) rfl (by change 14 + 2 ≤ 116; decide) eq14 rfl rfl rfl (items := []) rfl run16
  have run10 := prepend ha H10 (loaded ha H10) (op := (i10 a.shape)) rfl (by change 10 + 4 ≤ 116; decide) eq10 rfl rfl rfl (items := []) rfl run14
  have run6 := prepend ha H6 (loaded ha H6) (op := (i6 a.shape)) rfl (by change 6 + 4 ≤ 116; decide) eq6 rfl rfl rfl (items := []) rfl run10
  have run3 := prepend ha H3 (loaded ha H3) (op := i3) rfl (by change 3 + 3 ≤ 116; decide) eq3 rfl rfl rfl (items := []) rfl run6
  have run0 := prepend ha H0 (loaded ha H0) (op := i0) rfl (by change 0 + 3 ≤ 116; decide) eq0 rfl rfl rfl obs0 run3
  exact run0

private theorem fieldWithin {p n off i : Nat} (hf : Fits p n) (ho : off + 8 ≤ n) (hi : i < 8) :
    Within p n (addr (p + off) + addr i) := by
  have hin : off + i < n := by omega
  simpa only [← BitVec.ofNat_add, Nat.add_assoc] using within_of_add hf hin

def okAccess (e : Env) (a : Args) (x : DataAccess) : Prop :=
    x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ (∃ d, d+8 ≤ 8 ∧ x = ⟨true,addr (a.out+d),8⟩) ∨
      (∃ d, d+8 ≤ a.extent ∧ x = ⟨false,addr (a.store+d),8⟩) ∨
      (∃ d, d+8 ≤ 8 ∧ x = ⟨false,addr (a.node+d),8⟩) ∨
      (∃ d, d+8 ≤ 40 ∧ x = ⟨false,addr (a.slot+d),8⟩)

theorem allowed (e : Env) (m : Memory) (a : Args) (he : Entry m a) (x : DataAccess)
    (h : x ∈ accesses e m a) : okAccess e a x := by
  have ret (hx : x ∈ returnData e) : okAccess e a x := Or.inl (by simpa [returnData] using hx)

  have st (d : Nat) (hd : d+8 ≤ a.extent) (hx : x = ⟨false,addr (a.store+d),8⟩) :
      okAccess e a x := Or.inr (Or.inr (Or.inl ⟨d,hd,hx⟩))
  have cp (d : Nat) (hd : d+8 ≤ 40) (hx : x = ⟨false,addr (a.slot+d),8⟩) :
      okAccess e a x := Or.inr (Or.inr (Or.inr (Or.inr ⟨d,hd,hx⟩)))
  have exit (i : Nat) (live : i < a.size) (hx : x ∈ exitData e a i) : okAccess e a x := by
    have fit := bounds he live
    simp only [exitData,row,Nat.add_assoc,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with h|h|h|h|h|h|h|h|h|h
    · exact st _ (by omega) h
    · exact cp _ (by decide) h
    · exact st _ (by omega) h
    · exact cp _ (by decide) h
    · exact st _ (by omega) h
    · exact cp _ (by decide) h
    · exact st _ (by omega) h
    · exact cp _ (by decide) h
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

  rw [accesses] at h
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


  rcases allowed e m a he x hraw with rfl | ⟨d,fit,rfl⟩ | ⟨d,fit,rfl⟩ | ⟨d,fit,rfl⟩ | ⟨d,fit,rfl⟩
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
    exact Or.inr (Or.inr (fieldWithin he.slotFit fit (List.mem_range.mp hj)))

private theorem pathSize (e : Env) (m : Memory) (a : Args) (fuel i : Nat) :
    (path e m a fuel i).length ≤ 7*fuel+15 := by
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
    simp only [trace,stepBound,List.length_cons]
    split <;> simp only [errLog4,List.length_cons,List.length_nil] <;> omega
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
    (tgt : target m₁ a = target m₂ a) (idx : index m₁ a = index m₂ a) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a := by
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
    simp only [trace,CheckpointBlock.high,tgt,errLog4,← idx,first,errLog33,finishLog,hb]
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
    simp only [accesses,CheckpointBlock.high,tgt,← idx,first,returnData,exitData,hs]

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
    exact Or.inr (Or.inr (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.slotFit (by omega : d+j < 40)))
  have tgt : target m₁ a = target m₂ a := sl 0 (by decide)
  have idx : index m₁ a = index m₂ a := nd 0 (by decide)
  exact pathByWords he hp.1 hp.2.2.2.2.2.1 st tgt idx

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

abbrev ControlTrace : Prop := Lantern.Reference.CheckpointIs.ControlTrace machine controlExecution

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
  let args : Args := ⟨.minimal, .gloas, 0x20038, 0x24000, 0x28000, 0x30000, 2552, 1⟩
  let mem : Mem := (((((((((((((((mkCodeMem base (imageBytes .minimalG)).write 0x20038 248).write 0x20039 9).write 0x20140 176).write 0x20141 8).write 0x20148 1).write 0x20150 248).write 0x20151 9).write 0x20938 255).write 0x20939 255).write 0x2093a 255).write 0x2093b 255).write 0x2093c 255).write 0x2093d 255).write 0x2093e 255).write 0x2093f 255
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((((Regs.set default .rdi (addr args.store)).set .rsi (addr args.node)).set .rdx
      (addr args.slot)).set .rcx (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .minimalG).size, fetchAt (imageBytes .minimalG) (instrAt .minimalG) base, bytesLoaded (imageBytes .minimalG) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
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
      · change ¬(Within 0x20038 2552 p ∨ Within 0x24000 8 p ∨ Within 0x28000 40 p)
        unfold Within
        omega
      · change ¬Within 0x30000 8 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimalG).size)
      rw [bodySize]; bv_omega

end Lantern.Proofs.X86_64.lantern_checkpoint_is

namespace Lantern.X86_64.lantern_checkpoint_is

abbrev machine := Lantern.Proofs.X86_64.lantern_checkpoint_is.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_checkpoint_is.stepBound

theorem equal : Lantern.Reference.CheckpointIs.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_checkpoint_is.equal

theorem publicTrace : Lantern.Reference.CheckpointIs.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_checkpoint_is.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.CheckpointIs.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_checkpoint_is.nonVacuity

theorem controlTrace : Lantern.Proofs.X86_64.lantern_checkpoint_is.ControlTrace :=
  Lantern.Proofs.X86_64.lantern_checkpoint_is.controlTrace

end Lantern.X86_64.lantern_checkpoint_is
