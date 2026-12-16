import LanternReference.Ancestor
import LanternModels.X86_64.lantern_ancestorImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.Ancestor

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.Ancestor Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000


def imageBytes (p : Shape) := match p with
  | .mainnet => lantern_ancestor.bytes0
  | .mainnetG => lantern_ancestor.bytes1
  | .minimal => lantern_ancestor.bytes2
  | .minimalG => lantern_ancestor.bytes3


abbrev stepBound (_m : Memory) (a : Args) : Nat := 8*a.size+9

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev contract := spec
private def i0 : Instr := ⟨.mov .q (.reg .r10) (.mem { base := some .rdi, disp := 264 }), 7⟩
private def i7 : Instr := ⟨.bin .add .q (.reg .r10) (.reg .rdi), 3⟩
private def i10 : Instr := ⟨.mov .q (.reg .r9) (.mem { base := some .rsi, disp := 8 }), 4⟩
private def i14 : Instr := ⟨.mov .q (.reg .rsi) (.mem { base := some .rsi, disp := 0 }), 3⟩
private def i17 : Instr := ⟨.mov .q (.reg .rdx) (.mem { base := some .rdx, disp := 0 }), 3⟩
private def i20 (p : Shape) : Instr := ⟨.imulr .q .r8 (.reg .rsi) (some (addr p.bytes)), 7⟩
private def i27 : Instr := ⟨.bin .add .q (.reg .r8) (.reg .r10), 3⟩
private def i30 : Instr := ⟨.bin .cmp .q (.mem { base := some .r8, disp := 64 }) (.reg .rdx), 4⟩
private def i34 : Instr := ⟨.jcc .be (23), 2⟩
private def i36 (p : Shape) : Instr := ⟨if p.gloas then .mov .q (.reg .r9) (.mem { base := some .r8, disp := 256 }) else .mov .q (.reg .r9) (.imm 2), 7⟩
private def i43 : Instr := ⟨.mov .q (.reg .rsi) (.mem { base := some .r8, disp := 80 }), 4⟩
private def i47 : Instr := ⟨.bin .cmp .q (.reg .rsi) (.imm (-1)), 4⟩
private def i51 : Instr := ⟨.jcc .ne (-33), 2⟩
private def i53 : Instr := ⟨.mov .d (.reg .rax) (.imm (33)), 5⟩
private def i59 : Instr := ⟨.mov .q (.mem { base := some .rcx }) (.reg .rsi), 3⟩
private def i62 : Instr := ⟨.mov .q (.mem { base := some .rcx, disp := 8 }) (.reg .r9), 4⟩

def program (p : Shape) : List (Nat × Instr × List UInt8) :=
  [(0, i0, [0x4c, 0x8b, 0x97, 0x08, 0x01, 0x00, 0x00]),
   (7, i7, [0x49, 0x01, 0xfa]),
   (10, i10, [0x4c, 0x8b, 0x4e, 0x08]),
   (14, i14, [0x48, 0x8b, 0x36]),
   (17, i17, [0x48, 0x8b, 0x12]),
   (20, (i20 p), if p.bytes = 576 then [0x4c, 0x69, 0xc6, 0x40, 0x02, 0x00, 0x00] else [0x4c, 0x69, 0xc6, 0x48, 0x01, 0x00, 0x00]),
   (27, i27, [0x4d, 0x01, 0xd0]),
   (30, i30, [0x49, 0x39, 0x50, 0x40]),
   (34, i34, [0x76, 0x17]),
   (36, (i36 p), if p.gloas then [0x4d, 0x8b, 0x88, 0x00, 0x01, 0x00, 0x00] else [0x49, 0xc7, 0xc1, 0x02, 0x00, 0x00, 0x00]),
   (43, i43, [0x49, 0x8b, 0x70, 0x50]),
   (47, i47, [0x48, 0x83, 0xfe, 0xff]),
   (51, i51, [0x75, 0xdf]),
   (53, i53, [0xb8, 0x21, 0x00, 0x00, 0x00]),
   (58, returnInstr, [0xc3]),
   (59, i59, [0x48, 0x89, 0x31]),
   (62, i62, [0x4c, 0x89, 0x49, 0x08]),
   (66, zeroStatus, [0x31, 0xc0]),
   (68, returnInstr, [0xc3])]

theorem encodingMatches (p : Shape) : (program p).flatMap (·.2.2) = (imageBytes p).data.toList := by cases p <;> decide

def instrAt (p : Shape) (offset : Nat) : Option Instr :=
  ((program p).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize (p : Shape) : (imageBytes p).size = 69 := by cases p <;> decide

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
  regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdx → g ≠ .r8 → g ≠ .r10 → g ≠ .rsi → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdx → g ≠ .r8 → g ≠ .r10 → g ≠ .rsi → t.regs.get g = s.regs.get g)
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
    (fits : i + op.len ≤ 69) (ht : t = step op s)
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
    (i : Nat) (op : instrAt a.shape i = some returnInstr) (bound : i+1 ≤ 69)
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

private theorem i0Step {s : Cpu} (h : s.ms = none) :
    X86.step i0 s =
      (s.setReg .q .r10 ((s.mem.readSize .q (s.regs.get .rdi + addr 264)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,Shape.gloas,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i7Step {s : Cpu} (h : s.ms = none) :
    X86.step i7 s =
      ((s.setFlags (Flags.add .q (s.regs.get .r10) (s.regs.get .rdi) s.flags)).setReg .q .r10 (s.regs.get .r10 + s.regs.get .rdi)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i7,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,Shape.gloas,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i10Step {s : Cpu} (h : s.ms = none) :
    X86.step i10 s =
      (s.setReg .q .r9 ((s.mem.readSize .q (s.regs.get .rsi + addr 8)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i10,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,Shape.gloas,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i14Step {s : Cpu} (h : s.ms = none) :
    X86.step i14 s =
      (s.setReg .q .rsi ((s.mem.readSize .q (s.regs.get .rsi + addr 0)))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i14,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,Shape.gloas,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i17Step {s : Cpu} (h : s.ms = none) :
    X86.step i17 s =
      (s.setReg .q .rdx ((s.mem.readSize .q (s.regs.get .rdx + addr 0)))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i17,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,Shape.gloas,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i27Step {s : Cpu} (h : s.ms = none) :
    X86.step i27 s =
      ((s.setFlags (Flags.add .q (s.regs.get .r8) (s.regs.get .r10) s.flags)).setReg .q .r8 (s.regs.get .r8 + s.regs.get .r10)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i27,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,Shape.gloas,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i36Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i36 p) s =
      (s.setReg .q .r9 ((if p.gloas then s.mem.readSize .q (s.regs.get .r8 + addr 256) else 2#64))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  cases p <;> simp [X86.step,i36,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,Shape.gloas,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i43Step {s : Cpu} (h : s.ms = none) :
    X86.step i43 s =
      (s.setReg .q .rsi ((s.mem.readSize .q (s.regs.get .r8 + addr 80)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i43,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,Shape.gloas,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i53Step {s : Cpu} (h : s.ms = none) :
    X86.step i53 s =
      (s.setReg .d .rax (33#64)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i53,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,Shape.gloas,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i66Step {s : Cpu} (h : s.ms = none) :
    X86.step zeroStatus s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,zeroStatus,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,Shape.gloas,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i30Step {s : Cpu} (h : s.ms = none) :
    X86.step i30 s =
      (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.get .r8 + addr 64)) (s.regs.get .rdx) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i30,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,trunc_q]
  <;> rfl

private theorem i47Step {s : Cpu} (h : s.ms = none) :
    X86.step i47 s =
      (s.setFlags (Flags.sub .q (s.regs.get .rsi) (-1#64) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i47,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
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
private theorem i20Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i20 p) s) :
    At e b (i+7) mem ∧ b.regs.get .r8 = s.regs.get .rsi * addr p.bytes ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i20,step_imulr .q .r8 _ (some (addr p.bytes)) (show Live s from h.live) rfl rfl]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Cpu.readOperand,getReg_q,Value.writeView,Regs.get_set_same,mulExact,trunc_q]
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i0Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i0 s) :
    At e b (i+7) mem ∧ b.regs.get .r10 = ((s.mem.readSize .q (s.regs.get .rdi + addr 264))) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i0Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hrsi
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i7Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i7 s) :
    At e b (i+3) mem ∧ b.regs.get .r10 = (s.regs.get .r10 + s.regs.get .rdi) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i7Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hrsi
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i10Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i10 s) :
    At e b (i+4) mem ∧ b.regs.get .r9 = ((s.mem.readSize .q (s.regs.get .rsi + addr 8))) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i10Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hrsi
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i14Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i14 s) :
    At e b (i+3) mem ∧ b.regs.get .rsi = ((s.mem.readSize .q (s.regs.get .rsi + addr 0))) ∧
      ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  rw [hb,i14Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hrsi
    cases g <;> first | rfl | exact (hrsi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i17Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i17 s) :
    At e b (i+3) mem ∧ b.regs.get .rdx = ((s.mem.readSize .q (s.regs.get .rdx + addr 0))) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i17Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hrsi
    cases g <;> first | rfl | exact (hrdx rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i27Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i27 s) :
    At e b (i+3) mem ∧ b.regs.get .r8 = (s.regs.get .r8 + s.regs.get .r10) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i27Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hrsi
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i36Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i36 p) s) :
    At e b (i+7) mem ∧ b.regs.get .r9 = ((if p.gloas then s.mem.readSize .q (s.regs.get .r8 + addr 256) else 2#64)) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i36Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hrsi
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · cases p <;> rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i43Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i43 s) :
    At e b (i+4) mem ∧ b.regs.get .rsi = ((s.mem.readSize .q (s.regs.get .r8 + addr 80))) ∧
      ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  rw [hb,i43Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hrsi
    cases g <;> first | rfl | exact (hrsi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i53Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i53 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (33#64) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i53Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hrsi
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i66Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = (0) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i66Step h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hrsi
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i30Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i30 s) :
    At e b (i+4) mem ∧ Cc.eval .be b.flags = decide ((s.mem.readSize .q (s.regs.get .r8 + addr 64)).toNat ≤ (s.regs.get .rdx).toNat) ∧ b.regs = s.regs := by
  rw [hb,i30Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  simp only [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,Flags.fromResult,Value.isZero,
    Flags.subResult,trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp
  bv_omega

private theorem i47Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i47 s) :
    At e b (i+4) mem ∧ Cc.eval .ne b.flags = decide (s.regs.get .rsi ≠ -1#64) ∧ b.regs = s.regs := by
  rw [hb,i47Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  simp only [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,Flags.fromResult,Value.isZero,
    Flags.subResult,trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp
  bv_omega

private theorem jump34 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 34 e.cpu.mem) (ht : t = step i34 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .be s.flags = decide P) :
    At e t (if P then 59 else 36) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 36 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (23) = e.base + addr 59 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (23)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨59,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 59 else e.base+addr 36} := by
    rw [ht,i34,step_jcc .be _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump51 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 51 e.cpu.mem) (ht : t = step i51 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 20 else 53) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 53 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (-33) = e.base + addr 20 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-33)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨20,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 20 else e.base+addr 53} := by
    rw [ht,i51,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


def returnData (e : Env) : List DataAccess := [⟨false,e.cpu.regs.get .rsp,8⟩]
def exitData (e : Env) (a : Args) :=
  ⟨true,addr a.out,8⟩ :: ⟨true,addr (a.out+8),8⟩ :: returnData e

private theorem i59Step {s : Cpu} (h : s.ms = none) :
    X86.step i59 s = (s.writeMem .q (s.regs.get .rcx) (s.regs.get .rsi)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i59,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i62Step {s : Cpu} (h : s.ms = none) :
    X86.step i62 s = (s.writeMem .q (s.regs.get .rcx + addr 8) (s.regs.get .r9)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i62,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

def finishLog (e : Env) : Log := (e.base+addr 59,i59) :: (e.base+addr 62,i62) :: (e.base+addr 66,zeroStatus) ::
      (e.base+addr 68,returnInstr) :: []
def missLog (e : Env) : Log := (e.base+addr 53,i53) :: (e.base+addr 58,returnInstr) :: []

private theorem missExit {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) {b : Cpu} (B : At e b 53 e.cpu.mem) (h : ref m a = none) :
    Runs e m a b (missLog e) (returnData e) := by
  obtain ⟨c,hc⟩ : ∃ c, c = step i53 b := ⟨_,rfl⟩
  obtain ⟨C,v,_⟩ := i53Write B hc
  have last := done he ha 58 rfl (by decide) c C (ha.1.loaded ▸ ha.2.loaded) (by
    rw [v,show e.cpu.mem.read = m from funext ha.2.memory]
    exact postMiss he h)
  exact prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl (items := []) rfl last

private theorem finishExit {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) {b : Cpu} (B : At e b 59 e.cpu.mem)
    (i p : Nat) (index : b.regs.get .rsi = addr i) (payload : b.regs.get .r9 = addr p)
    (hit : ref m a = some (i,p)) : Runs e m a b (finishLog e) (exitData e a) := by
  obtain ⟨c,hc⟩ : ∃ c, c = step i59 b := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ : ∃ d, d = step i62 c := ⟨_,rfl⟩
  obtain ⟨f,hf⟩ : ∃ f, f = step zeroStatus d := ⟨_,rfl⟩
  have out : b.regs.get .rcx = addr a.out :=
    (B.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.argValues 3 (by simp [argsList]))
  have fit := he.outFits
  unfold Fits at fit
  have valid := validAnswer he _ _ _ he.current he.valid hit
  let first := e.cpu.mem.writeSize .q (addr a.out) (addr i)
  have C : At e c 62 first := by
    rw [hc,i59Step B.live,out,index]
    exact ⟨B.live,by rw [Cpu.setRip_rip,B.pc,BitVec.add_assoc];rfl,
      by change b.mem.writeSize _ _ _ = _;rw [B.memory] <;> rfl,B.regs,B.direction,B.fp⟩
  obtain ⟨img1,w⟩ := write ha (old := e.cpu.mem) (ha.1.loaded ▸ ha.2.loaded) a.out i
    (by unfold Fits;omega) (Nat.lt_trans valid.1 (sizeBound he)) (by unfold Writable Within;intros;omega)
  have regs : c.regs = b.regs := by rw [hc,i59Step B.live];rfl
  have ptr : c.regs.get .rcx + addr 8 = addr (a.out+8) := by
    rw [regs,out]; exact (BitVec.ofNat_add ..).symm
  have D : At e d 66 (first.writeSize .q (addr (a.out+8)) (addr p)) := by
    rw [hd,i62Step C.live,ptr,regs,payload]
    exact ⟨C.live,by rw [Cpu.setRip_rip,C.pc,BitVec.add_assoc];rfl,
      by change c.mem.writeSize _ _ _ = _;rw [C.memory],C.regs,C.direction,C.fp⟩
  obtain ⟨img2,z⟩ := write ha (old := first) img1 (a.out+8) p
    (by unfold Fits;omega) (by omega) (by unfold Writable Within;intros;omega)
  obtain ⟨F,v,_⟩ := i66Write D hf
  have last := done he ha 68 rfl (by decide) f F img2 (by
    rw [v]
    rw [show e.cpu.mem.read = m from funext ha.2.memory] at w
    exact postHit he hit w z)
  have clear := prepend ha D (D.memory.symm ▸ img2) rfl (by decide) hf rfl rfl rfl (items := []) rfl last
  have w2 : accessOf i62 c = [⟨true,addr (a.out+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i62,Ea.addr,Ea.offset]
    simpa [addr] using ptr
  have w1 : accessOf i59 b = [⟨true,addr a.out,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i59,Ea.addr,Ea.offset,out]
  have tail := prepend ha C (C.memory.symm ▸ img1) rfl (by decide) hd rfl rfl rfl w2 clear
  exact prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl w1 tail


def pathRest (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : Log) :=
  (e.base+addr 43,i43) :: (e.base+addr 47,i47) :: (e.base+addr 51,i51) ::
      (if parent m a i = missing then missLog e else tail)

def path (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → Log
  | 0, _ => []
  | fuel+1, i => (e.base+addr 20,(i20 a.shape)) :: (e.base+addr 27,i27) :: (e.base+addr 30,i30) ::
      (e.base+addr 34,i34) :: (if height m a i ≤ target m a then finishLog e
      else (e.base+addr 36,(i36 a.shape)) :: pathRest e m a i (path e m a fuel (parent m a i)))

def trace (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  (e.base+addr 0,i0) :: (e.base+addr 7,i7) :: (e.base+addr 10,i10) ::
      (e.base+addr 14,i14) :: (e.base+addr 17,i17) :: path e m a a.size (index m a)


def itemsRest (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List DataAccess) :=
  ⟨false,addr (row a i+80),8⟩ :: (if parent m a i = missing then returnData e else tail)

def items (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List DataAccess
  | 0, _ => []
  | fuel+1, i => ⟨false,addr (row a i+64),8⟩ :: (if height m a i ≤ target m a then exitData e a
      else (if a.shape.gloas then [⟨false,addr (row a i+256),8⟩] else []) ++ itemsRest e m a i (items e m a fuel (parent m a i)))

def accesses (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  ⟨false,addr (a.store+264),8⟩ :: ⟨false,addr (a.node+8),8⟩ :: ⟨false,addr (a.node),8⟩ ::
      ⟨false,addr (a.slot),8⟩ :: items e m a a.size (index m a)


private theorem word (m : Lantern.Reference.Memory) (p : Nat) :
    (addr (u64At m p)).toNat = u64At m p := Nat.mod_eq_of_lt (SeenSize.u64At_lt ..)

private theorem parentEq (m : Lantern.Reference.Memory) (a : Args) (i : Nat) :
    addr (parent m a i) = -1#64 ↔ parent m a i = missing := by
  rw [← BitVec.toNat_inj,parent,word]
  rfl

private theorem rowAddr (a : Args) (i : Nat) :
    addr (a.store + start) + addr i * addr a.shape.bytes = addr (row a i) := by
  rw [shapeBytes,← BitVec.ofNat_mul,← BitVec.ofNat_add,row,offset,Nat.add_assoc]


private def Chain (e : Env) (m : Memory) (a : Args) (fuel i p : Nat) :=
  ∀ {s : Cpu}, At e s 20 e.cpu.mem →
    s.regs.get .rsi = addr i → s.regs.get .r9 = addr p →
    s.regs.get .rdx = addr (target m a) → s.regs.get .r10 = addr (a.store+start) →
    Runs e m a s (path e m a fuel i) (items e m a fuel i)

private theorem descend {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) (fuel i : Nat) (live : i < a.size)
    (go : parent m a i ≠ missing → Chain e m a fuel (parent m a i) (inherited m a i))
    (bad : parent m a i = missing → ref m a = none)
    {s36 : Cpu} (H36 : At e s36 36 e.cpu.mem) (ptr : s36.regs.get .r8 = addr (row a i))
    (slot : s36.regs.get .rdx = addr (target m a)) (base : s36.regs.get .r10 = addr (a.store+start)) :
    Runs e m a s36 ((e.base+addr 36,(i36 a.shape)) :: pathRest e m a i (path e m a fuel (parent m a i)))
      ((if a.shape.gloas then [⟨false,addr (row a i+256),8⟩] else []) ++
        itemsRest e m a i (items e m a fuel (parent m a i))) := by
  have fit := bounds he live
  unfold pathRest itemsRest
  obtain ⟨s43,eq36⟩ : ∃ b, b = step (i36 a.shape) s36 := ⟨_,rfl⟩
  obtain ⟨H43,set36,keep36⟩ := i36Write a.shape H36 eq36
  have loc36 : s36.regs.get .r8 + addr 256 = addr (row a i+256) := by
    rw [ptr,← BitVec.ofNat_add]
  have load36 : s36.mem.readSize .q (s36.regs.get .r8 + addr 256) = addr (u64At m (row a i+256)) := by
    rw [loc36,H36.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (row a i+256) 8 by
      have hf := he.storeFit;unfold Fits at hf ⊢;unfold row;omega)
  have obs36 : accessOf (i36 a.shape) s36 =
      (if a.shape.gloas then [⟨false,addr (row a i+256),8⟩] else []) := by
    cases a.shape <;> simp [accessOf,dataAccesses,operandAccess,i36,Shape.gloas,Ea.addr,Ea.offset] <;>
      simpa [addr] using loc36
  have val36 : s43.regs.get .r9 = addr (inherited m a i) := by
    rw [set36,load36];simp only [shapeFork,inherited] <;> split <;> rfl
  obtain ⟨s47,eq43⟩ : ∃ b, b = step i43 s43 := ⟨_,rfl⟩
  obtain ⟨H47,set43,keep43⟩ := i43Write H43 eq43
  have loc43 : s43.regs.get .r8 + addr 80 = addr (row a i+80) := by
    rw [keep36 .r8 (by decide),ptr,← BitVec.ofNat_add]
  have load43 : s43.mem.readSize .q (s43.regs.get .r8 + addr 80) = addr (u64At m (row a i+80)) := by
    rw [loc43,H43.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (row a i+80) 8 by
      have hf := he.storeFit;unfold Fits at hf ⊢;unfold row;omega)
  have obs43 : accessOf i43 s43 = [⟨false,addr (row a i+80),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i43,Ea.addr,Ea.offset]
    simpa [addr] using loc43
  have val43 : s47.regs.get .rsi = addr (parent m a i) := by
    rw [set43,load43] <;> rfl
  obtain ⟨s51,eq47⟩ : ∃ b, b = step i47 s47 := ⟨_,rfl⟩
  obtain ⟨H51,set47,regs47⟩ := i47Write H47 eq47
  obtain ⟨s53,eq51⟩ : ∃ b, b = step i51 s51 := ⟨_,rfl⟩
  obtain ⟨H53,regs51⟩ := jump51 ha H51 eq51 (parent m a i ≠ missing) (by
    rw [set47,val43];simp only [ne_eq,parentEq])
  by_cases lost : parent m a i = missing
  case pos =>
    rw [ite_eq_right (fun h => h lost)] at H53
    simp only [ite_eq_left lost]
    have rest := missExit he ha H53 (bad lost)
    have run51 := prepend ha H51 (loaded ha H51) (op := i51) rfl (by change 51 + 2 ≤ 69; decide) eq51 rfl rfl rfl (items := []) rfl rest
    have run47 := prepend ha H47 (loaded ha H47) (op := i47) rfl (by change 47 + 4 ≤ 69; decide) eq47 rfl rfl rfl (items := []) rfl run51
    have run43 := prepend ha H43 (loaded ha H43) (op := i43) rfl (by change 43 + 4 ≤ 69; decide) eq43 rfl rfl rfl obs43 run47
    have run36 := prepend ha H36 (loaded ha H36) (op := (i36 a.shape)) rfl (by change 36 + 7 ≤ 69; decide) eq36 (by cases a.shape <;> rfl) (by cases a.shape <;> rfl) (by cases a.shape <;> rfl) obs36 run43
    exact run36

  rw [ite_eq_left lost] at H53
  simp only [ite_eq_right lost]
  have rest := go lost H53
      (by rw [regs51,regs47,val43] <;> rfl) (by rw [regs51,regs47,keep43 .r9 (by decide),val36] <;> rfl)
      (by rw [regs51,regs47,keep43 .rdx (by decide),keep36 .rdx (by decide),slot] <;> rfl) (by rw [regs51,regs47,keep43 .r10 (by decide),keep36 .r10 (by decide),base] <;> rfl)
  have run51 := prepend ha H51 (loaded ha H51) (op := i51) rfl (by change 51 + 2 ≤ 69; decide) eq51 rfl rfl rfl (items := []) rfl rest
  have run47 := prepend ha H47 (loaded ha H47) (op := i47) rfl (by change 47 + 4 ≤ 69; decide) eq47 rfl rfl rfl (items := []) rfl run51
  have run43 := prepend ha H43 (loaded ha H43) (op := i43) rfl (by change 43 + 4 ≤ 69; decide) eq43 rfl rfl rfl obs43 run47
  have run36 := prepend ha H36 (loaded ha H36) (op := (i36 a.shape)) rfl (by change 36 + 7 ≤ 69; decide) eq36 (by cases a.shape <;> rfl) (by cases a.shape <;> rfl) (by cases a.shape <;> rfl) obs36 run43
  exact run36

private theorem inspect {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) (fuel i p : Nat) (live : i < a.size)
    (correct : ref m a = walk m a (fuel+1) i p)
    (go : ¬ height m a i ≤ target m a → parent m a i ≠ missing → Chain e m a fuel (parent m a i) (inherited m a i)) :
    Chain e m a (fuel+1) i p := by
  intro s20 H20 idx status slot base
  have fit := bounds he live
  rw [walk] at correct
  rw [path,items]
  obtain ⟨s27,eq20⟩ : ∃ b, b = step (i20 a.shape) s20 := ⟨_,rfl⟩
  obtain ⟨H27,set20,keep20⟩ := i20Write a.shape H20 eq20
  have val20 : s27.regs.get .r8 = addr i * addr a.shape.bytes := by
    rw [set20,idx] <;> rfl
  obtain ⟨s30,eq27⟩ : ∃ b, b = step i27 s27 := ⟨_,rfl⟩
  obtain ⟨H30,set27,keep27⟩ := i27Write H27 eq27
  have val27 : s30.regs.get .r8 = addr (row a i) := by
    rw [set27,val20,keep20 .r10 (by decide),base,BitVec.add_comm,rowAddr] <;> rfl
  obtain ⟨s34,eq30⟩ : ∃ b, b = step i30 s30 := ⟨_,rfl⟩
  obtain ⟨H34,set30,regs30⟩ := i30Write H30 eq30
  have loc30 : s30.regs.get .r8 + addr 64 = addr (row a i+64) := by
    rw [val27,← BitVec.ofNat_add]
  have load30 : s30.mem.readSize .q (s30.regs.get .r8 + addr 64) = addr (u64At m (row a i+64)) := by
    rw [loc30,H30.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (row a i+64) 8 by
      have hf := he.storeFit;unfold Fits at hf ⊢;unfold row;omega)
  have obs30 : accessOf i30 s30 = [⟨false,addr (row a i+64),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i30,Ea.addr,Ea.offset]
    simpa [addr] using loc30
  obtain ⟨s36,eq34⟩ : ∃ b, b = step i34 s34 := ⟨_,rfl⟩
  obtain ⟨H36,regs34⟩ := jump34 ha H34 eq34 (height m a i ≤ target m a) (by
    rw [set30,load30,keep27 .rdx (by decide),keep20 .rdx (by decide),slot,target,word,word];rfl)
  by_cases stop : height m a i ≤ target m a
  case pos =>
    rw [ite_eq_left stop] at H36
    simp only [ite_eq_left stop] at correct ⊢
    have rest := finishExit he ha H36 i p (by rw [regs34,regs30,keep27 .rsi (by decide),keep20 .rsi (by decide),idx] <;> rfl) (by rw [regs34,regs30,keep27 .r9 (by decide),keep20 .r9 (by decide),status] <;> rfl) correct
    have run34 := prepend ha H34 (loaded ha H34) (op := i34) rfl (by change 34 + 2 ≤ 69; decide) eq34 rfl rfl rfl (items := []) rfl rest
    have run30 := prepend ha H30 (loaded ha H30) (op := i30) rfl (by change 30 + 4 ≤ 69; decide) eq30 rfl rfl rfl obs30 run34
    have run27 := prepend ha H27 (loaded ha H27) (op := i27) rfl (by change 27 + 3 ≤ 69; decide) eq27 rfl rfl rfl (items := []) rfl run30
    have run20 := prepend ha H20 (loaded ha H20) (op := (i20 a.shape)) rfl (by change 20 + 7 ≤ 69; decide) eq20 rfl rfl rfl (items := []) rfl run27
    exact run20

  rw [ite_eq_right stop] at H36
  simp only [ite_eq_right stop] at correct ⊢
  have rest := descend he ha fuel i live (go stop) (fun h => by rw [correct,ite_eq_left h]) H36
      (by rw [regs34,regs30,val27] <;> rfl) (by rw [regs34,regs30,keep27 .rdx (by decide),keep20 .rdx (by decide),slot] <;> rfl) (by rw [regs34,regs30,keep27 .r10 (by decide),keep20 .r10 (by decide),base] <;> rfl)
  have run34 := prepend ha H34 (loaded ha H34) (op := i34) rfl (by change 34 + 2 ≤ 69; decide) eq34 rfl rfl rfl (items := []) rfl rest
  have run30 := prepend ha H30 (loaded ha H30) (op := i30) rfl (by change 30 + 4 ≤ 69; decide) eq30 rfl rfl rfl obs30 run34
  have run27 := prepend ha H27 (loaded ha H27) (op := i27) rfl (by change 27 + 3 ≤ 69; decide) eq27 rfl rfl rfl (items := []) rfl run30
  have run20 := prepend ha H20 (loaded ha H20) (op := (i20 a.shape)) rfl (by change 20 + 7 ≤ 69; decide) eq20 rfl rfl rfl (items := []) rfl run27
  exact run20

private theorem loop {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) (fuel i p : Nat) (live : i < a.size) (enough : i < fuel)
    (correct : ref m a = walk m a fuel i p) :
    Chain e m a fuel i p := by
  induction fuel generalizing i p with
  | zero => omega
  | succ fuel ih =>
    apply inspect he ha fuel i p live correct
    intro stop present
    have lt := (he.order i live).resolve_left present
    intro s hs
    exact ih (parent m a i) (inherited m a i) (by omega) (by omega) (by rw [correct,walk,ite_eq_right stop,ite_eq_right present]) hs

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  let s0 := e.cpu
  have fit := bounds he he.current
  unfold offset start at fit
  obtain ⟨s7,eq0⟩ : ∃ b, b = step i0 s0 := ⟨_,rfl⟩
  obtain ⟨H7,set0,keep0⟩ := i0Write H0 eq0
  have arg0 : s0.regs.get .rdi = addr a.store := by
    exact ha.2.argValues 0 (by simp [argsList])
  have loc0 : s0.regs.get .rdi + addr 264 = addr (a.store+264) := by
    rw [arg0,← BitVec.ofNat_add]
  have load0 : s0.mem.readSize .q (s0.regs.get .rdi + addr 264) = addr (u64At m (a.store+264)) := by
    rw [loc0,H0.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.store+264) 8 by
      have hf := he.storeFit;unfold Fits at hf ⊢;omega)
  have obs0 : accessOf i0 s0 = [⟨false,addr (a.store+264),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset]
    simpa [addr] using loc0
  have val0 : s7.regs.get .r10 = addr start := by
    rw [set0,load0,he.blocks] <;> rfl
  obtain ⟨s10,eq7⟩ : ∃ b, b = step i7 s7 := ⟨_,rfl⟩
  obtain ⟨H10,set7,keep7⟩ := i7Write H7 eq7
  have val7 : s10.regs.get .r10 = addr (a.store+start) := by
    rw [set7,val0,keep0 .rdi (by decide),arg0,BitVec.add_comm,← BitVec.ofNat_add] <;> rfl
  obtain ⟨s14,eq10⟩ : ∃ b, b = step i10 s10 := ⟨_,rfl⟩
  obtain ⟨H14,set10,keep10⟩ := i10Write H10 eq10
  have arg10 : s10.regs.get .rsi = addr a.node := by
    rw [keep7 .rsi (by decide),keep0 .rsi (by decide)]
    exact ha.2.argValues 1 (by simp [argsList])
  have loc10 : s10.regs.get .rsi + addr 8 = addr (a.node+8) := by
    rw [arg10,← BitVec.ofNat_add]
  have load10 : s10.mem.readSize .q (s10.regs.get .rsi + addr 8) = addr (u64At m (a.node+8)) := by
    rw [loc10,H10.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.node+8) 8 by
      have hf := he.nodeFit;unfold Fits at hf ⊢;omega)
  have obs10 : accessOf i10 s10 = [⟨false,addr (a.node+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i10,Ea.addr,Ea.offset]
    simpa [addr] using loc10
  have val10 : s14.regs.get .r9 = addr (payload m a) := by
    rw [set10,load10] <;> rfl
  obtain ⟨s17,eq14⟩ : ∃ b, b = step i14 s14 := ⟨_,rfl⟩
  obtain ⟨H17,set14,keep14⟩ := i14Write H14 eq14
  have arg14 : s14.regs.get .rsi = addr a.node := by
    rw [keep10 .rsi (by decide),keep7 .rsi (by decide),keep0 .rsi (by decide)]
    exact ha.2.argValues 1 (by simp [argsList])
  have loc14 : s14.regs.get .rsi + addr 0 = addr (a.node) := by
    rw [arg14,BitVec.add_zero]
  have load14 : s14.mem.readSize .q (s14.regs.get .rsi + addr 0) = addr (u64At m (a.node)) := by
    rw [loc14,H14.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.node) 8 by
      have hf := he.nodeFit;unfold Fits at hf ⊢;omega)
  have obs14 : accessOf i14 s14 = [⟨false,addr (a.node),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i14,Ea.addr,Ea.offset]
    simpa [addr] using loc14
  have val14 : s17.regs.get .rsi = addr (index m a) := by
    rw [set14,load14] <;> rfl
  obtain ⟨s20,eq17⟩ : ∃ b, b = step i17 s17 := ⟨_,rfl⟩
  obtain ⟨H20,set17,keep17⟩ := i17Write H17 eq17
  have arg17 : s17.regs.get .rdx = addr a.slot := by
    rw [keep14 .rdx (by decide),keep10 .rdx (by decide),keep7 .rdx (by decide),keep0 .rdx (by decide)]
    exact ha.2.argValues 2 (by simp [argsList])
  have loc17 : s17.regs.get .rdx + addr 0 = addr (a.slot) := by
    rw [arg17,BitVec.add_zero]
  have load17 : s17.mem.readSize .q (s17.regs.get .rdx + addr 0) = addr (u64At m (a.slot)) := by
    rw [loc17,H17.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.slot) 8 by
      have hf := he.slotFit;unfold Fits at hf ⊢;omega)
  have obs17 : accessOf i17 s17 = [⟨false,addr (a.slot),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i17,Ea.addr,Ea.offset]
    simpa [addr] using loc17
  have val17 : s20.regs.get .rdx = addr (target m a) := by
    rw [set17,load17] <;> rfl
  have rest := loop he ha a.size _ _ he.current he.current rfl H20
      (by rw [keep17 .rsi (by decide),val14] <;> rfl) (by rw [keep17 .r9 (by decide),keep14 .r9 (by decide),val10] <;> rfl) (by rw [val17] <;> rfl) (by rw [keep17 .r10 (by decide),keep14 .r10 (by decide),keep10 .r10 (by decide),val7] <;> rfl)
  have run17 := prepend ha H17 (loaded ha H17) (op := i17) rfl (by change 17 + 3 ≤ 69; decide) eq17 rfl rfl rfl obs17 rest
  have run14 := prepend ha H14 (loaded ha H14) (op := i14) rfl (by change 14 + 3 ≤ 69; decide) eq14 rfl rfl rfl obs14 run17
  have run10 := prepend ha H10 (loaded ha H10) (op := i10) rfl (by change 10 + 4 ≤ 69; decide) eq10 rfl rfl rfl obs10 run14
  have run7 := prepend ha H7 (loaded ha H7) (op := i7) rfl (by change 7 + 3 ≤ 69; decide) eq7 rfl rfl rfl (items := []) rfl run10
  have run0 := prepend ha H0 (loaded ha H0) (op := i0) rfl (by change 0 + 7 ≤ 69; decide) eq0 rfl rfl rfl obs0 run7
  exact run0

private theorem fieldWithin {p n off i : Nat} (hf : Fits p n) (ho : off + 8 ≤ n) (hi : i < 8) :
    Within p n (addr (p + off) + addr i) := by
  have hin : off + i < n := by omega
  simpa only [← BitVec.ofNat_add, Nat.add_assoc] using within_of_add hf hin

def okAccess (e : Env) (a : Args) (x : DataAccess) : Prop :=
    x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ (∃ d, d+8 ≤ 16 ∧ x = ⟨true,addr (a.out+d),8⟩) ∨
      (∃ d, d+8 ≤ a.extent ∧ x = ⟨false,addr (a.store+d),8⟩) ∨
      (∃ d, d+8 ≤ 16 ∧ x = ⟨false,addr (a.node+d),8⟩) ∨
      (∃ d, d+8 ≤ 8 ∧ x = ⟨false,addr (a.slot+d),8⟩)

theorem allowed (e : Env) (m : Memory) (a : Args) (he : Entry m a) (x : DataAccess)
    (h : x ∈ accesses e m a) : okAccess e a x := by
  have ret (hx : x ∈ returnData e) : okAccess e a x := Or.inl (by simpa [returnData] using hx)
  have exit (hx : x ∈ exitData e a) : okAccess e a x := by
    rcases List.mem_cons.mp hx with eq | hx
    · exact Or.inr (Or.inl ⟨0,by decide,eq⟩)
    exact (List.mem_cons.mp hx).elim (fun eq => Or.inr (Or.inl ⟨8,by decide,eq⟩)) ret
  have st (d : Nat) (hd : d+8 ≤ a.extent) (hx : x = ⟨false,addr (a.store+d),8⟩) :
      okAccess e a x := Or.inr (Or.inr (Or.inl ⟨d,hd,hx⟩))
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
      · exact exit hx
      obtain hg | hx := List.mem_append.mp hx
      · split at hg
        · rw [row,Nat.add_assoc] at hg
          exact st _ (by omega) (List.mem_singleton.mp hg)
        · contradiction
      obtain eq | hx := List.mem_cons.mp hx
      · rw [row,Nat.add_assoc] at eq
        exact st _ (by omega) eq
      split at hx
      · exact ret hx
      next h => exact ih _ (Nat.lt_trans ((he.order i live).resolve_left h) live) hx
  have fit := bounds he he.current
  unfold offset start at fit
  simp only [accesses,List.mem_cons] at h
  rcases h with p | p | p | p | h
  · exact st 264 (by omega) p
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨8,by decide,p⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0,by decide,p⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨0,by decide,p⟩)))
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
    (path e m a fuel i).length ≤ 8*fuel+4 := by
  induction fuel generalizing i with
  | zero => simp [path]
  | succ fuel ih =>
    have rest := ih (parent m a i)
    rw [path]
    split
    · simp only [finishLog,List.length_cons,List.length_nil];omega
    unfold pathRest
    split <;> simp only [missLog,List.length_cons,List.length_nil] <;> omega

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
    omega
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
        · simp only [path,pathRest,← par,hgt,tgt,ite_eq_left lost,missLog,finishLog,hb]
        have step := ih _ (Nat.lt_trans ((he.order i live).resolve_left lost) live)
        simp only [path,pathRest,← par,hgt,tgt,ite_eq_right lost,step,missLog,finishLog,hb]
    have first := aux a.size _ he.current
    simp only [trace,← idx,first,missLog,finishLog,hb]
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
        · simp only [items,itemsRest,← par,hgt,tgt,ite_eq_left lost,returnData,exitData,hs]
        have step := ih _ (Nat.lt_trans ((he.order i live).resolve_left lost) live)
        simp only [items,itemsRest,← par,hgt,tgt,ite_eq_right lost,step,returnData,exitData,hs]
    have first := aux a.size _ he.current
    simp only [accesses,← idx,first,returnData,exitData,hs]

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
  have nd (d : Nat) (hd : d+8 ≤ 16) :
      u64At m₁ (a.node+d) = u64At m₂ (a.node+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.node+d+j) = addr (a.node+d) + addr j from BitVec.ofNat_add ..]
    exact Or.inr (Or.inl (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.nodeFit (by omega : d+j < 16)))
  have sl (d : Nat) (hd : d+8 ≤ 8) :
      u64At m₁ (a.slot+d) = u64At m₂ (a.slot+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.slot+d+j) = addr (a.slot+d) + addr j from BitVec.ofNat_add ..]
    exact Or.inr (Or.inr (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.slotFit (by omega : d+j < 8)))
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

abbrev ControlTrace : Prop := Lantern.Reference.Ancestor.ControlTrace machine controlExecution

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
      · change ¬(Within 0x20038 2552 p ∨ Within 0x24000 16 p ∨ Within 0x28000 8 p)
        unfold Within
        omega
      · change ¬Within 0x30000 16 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 16 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimalG).size)
      rw [bodySize]; bv_omega

end Lantern.X86_64.Ancestor
