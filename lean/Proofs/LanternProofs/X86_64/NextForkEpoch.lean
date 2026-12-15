import LanternReference.GetMaxPayloadGasLimit
import LanternReference.NextForkEpoch
import LanternModels.X86_64.lantern_next_fork_epochImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.NextForkEpoch

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NextForkEpoch Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000


def imageBytes (p : Fork) := match p with
  | .phase0 => lantern_next_fork_epoch.bytes0
  | .altair => lantern_next_fork_epoch.bytes1
  | .bellatrix => lantern_next_fork_epoch.bytes2
  | .capella => lantern_next_fork_epoch.bytes3
  | .deneb => lantern_next_fork_epoch.bytes4
  | .electra => lantern_next_fork_epoch.bytes5
  | .fulu => lantern_next_fork_epoch.bytes6
  | .gloas => lantern_next_fork_epoch.bytes7


abbrev stepBound (m : Memory) (a : Args) : Nat := 12*(count m a+a.fork.number)+25

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev contract := spec
private def i0 : Instr := ⟨.mov .q (.reg .rdi) (.mem { base := some .rdi, disp := 0 }), 3⟩
private def i3 : Instr := ⟨.mov .q (.reg .rax) (.imm (-1)), 7⟩
private def i10 (p : Fork) : Instr := ⟨.mov .d (.reg .r8) (.imm (addr p.number)), 6⟩
private def i16 : Instr := ⟨.mov .q (.reg .r9) (.mem { base := some .rsi, disp := 96 }), 4⟩
private def i20 : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rsi, disp := 400 }), 7⟩
private def i27 (p : Fork) : Instr := ⟨.mov .d (.reg .r11) (.imm (addr (limit p))), 6⟩
private def i33 : Instr := ⟨.bin .cmp .q (.reg .rcx) (.reg .r11), 3⟩
private def i36 : Instr := ⟨.cmov .a .q .rcx (.reg .r11), 4⟩
private def i40 : Instr := ⟨.lea .q .r10 { base := some .rsi, disp := 408 }, 7⟩
private def i47 : Instr := ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
private def i50 : Instr := ⟨.jcc .e (29), 2⟩
private def i52 : Instr := ⟨.mov .q (.reg .r11) (.mem { base := some .r10, disp := 0 }), 3⟩
private def i55 : Instr := ⟨.bin .cmp .q (.reg .r11) (.reg .r9), 3⟩
private def i58 : Instr := ⟨.jcc .b (12), 2⟩
private def i60 : Instr := ⟨.bin .cmp .q (.reg .r11) (.reg .rdi), 3⟩
private def i63 : Instr := ⟨.jcc .be (7), 2⟩
private def i65 : Instr := ⟨.bin .cmp .q (.reg .r11) (.reg .rax), 3⟩
private def i68 : Instr := ⟨.cmov .b .q .rax (.reg .r11), 4⟩
private def i72 : Instr := ⟨.bin .add .q (.reg .r10) (.imm (16)), 4⟩
private def i76 : Instr := ⟨.un .dec .q (.reg .rcx), 3⟩
private def i79 : Instr := ⟨.jmp (.rel (-34)), 2⟩
private def i81 : Instr := ⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩
private def i84 : Instr := ⟨.jcc .e (15), 2⟩
private def i86 : Instr := ⟨.mov .q (.reg .rcx) (.reg .r8), 3⟩
private def i89 : Instr := ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩
private def i92 : Instr := ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩
private def i95 : Instr := ⟨.lea .q .r10 { base := some .rsi, disp := 16 }, 4⟩
private def i99 : Instr := ⟨.jmp (.rel (-54)), 2⟩
private def publish : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.reg .rax), 3⟩

def program (p : Fork) : List (Nat × Instr × List UInt8) :=
  [(0, i0, [0x48, 0x8b, 0x3f]),
   (3, i3, [0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff]),
   (10, (i10 p), [0x41, 0xb8, UInt8.ofNat p.number, 0x00, 0x00, 0x00]),
   (16, i16, [0x4c, 0x8b, 0x4e, 0x60]),
   (20, i20, [0x48, 0x8b, 0x8e, 0x90, 0x01, 0x00, 0x00]),
   (27, (i27 p), [0x41, 0xbb, UInt8.ofNat (limit p), 0x00, 0x00, 0x00]),
   (33, i33, [0x4c, 0x39, 0xd9]),
   (36, i36, [0x49, 0x0f, 0x47, 0xcb]),
   (40, i40, [0x4c, 0x8d, 0x96, 0x98, 0x01, 0x00, 0x00]),
   (47, i47, [0x48, 0x85, 0xc9]),
   (50, i50, [0x74, 0x1d]),
   (52, i52, [0x4d, 0x8b, 0x1a]),
   (55, i55, [0x4d, 0x39, 0xcb]),
   (58, i58, [0x72, 0x0c]),
   (60, i60, [0x49, 0x39, 0xfb]),
   (63, i63, [0x76, 0x07]),
   (65, i65, [0x49, 0x39, 0xc3]),
   (68, i68, [0x49, 0x0f, 0x42, 0xc3]),
   (72, i72, [0x49, 0x83, 0xc2, 0x10]),
   (76, i76, [0x48, 0xff, 0xc9]),
   (79, i79, [0xeb, 0xde]),
   (81, i81, [0x4d, 0x85, 0xc0]),
   (84, i84, [0x74, 0x0f]),
   (86, i86, [0x4c, 0x89, 0xc1]),
   (89, i89, [0x45, 0x31, 0xc0]),
   (92, i92, [0x45, 0x31, 0xc9]),
   (95, i95, [0x4c, 0x8d, 0x56, 0x10]),
   (99, i99, [0xeb, 0xca]),
   (101, publish, [0x48, 0x89, 0x02]),
   (104, zeroStatus, [0x31, 0xc0]),
   (106, returnInstr, [0xc3])]

theorem encodingMatches (p : Fork) : (program p).flatMap (·.2.2) = (imageBytes p).data.toList := by cases p <;> decide

def instrAt (p : Fork) (offset : Nat) : Option Instr :=
  ((program p).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize (p : Fork) : (imageBytes p).size = 107 := by cases p <;> decide

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (e : Env) (p : Fork) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = (imageBytes p).size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt (imageBytes p) (instrAt p) e.base
  loaded : e.loaded = bytesLoaded (imageBytes p) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image e a.fork ∧ Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m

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
  regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rcx → g ≠ .r8 → g ≠ .r10 → g ≠ .r11 → g ≠ .rdi → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rcx → g ≠ .r8 → g ≠ .r10 → g ≠ .r11 → g ≠ .rdi → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd he8 h10 h11 hd1 => (regs g hg hc hd he8 h10 h11 hd1).trans (h.regs g hg hc hd he8 h10 h11 hd1),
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
    {p : Fork} (h : Image e p) (hl : bytesLoaded (imageBytes p) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : (instrAt p) off = some i)
    (fits : off + i.len ≤ (imageBytes p).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded (imageBytes p) (instrAt p) e.base s off i hl pc hi fits (by have := bodySize p; omega)

private theorem codeRetAddr (e : Env) {p : Fork} (h : Image e p) (j : Nat) (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp + addr j) := by
  unfold stack stackLow
  rw [h.bound]
  change ((e.cpu.regs.get .rsp + addr j) - (e.cpu.regs.get .rsp + 8#64 - 8#64)).toNat < 8
  rw [BitVec.add_sub_cancel, BitVec.add_comm (e.cpu.regs.get .rsp), BitVec.add_sub_cancel]
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] using hj


abbrev Log := List (Val × Instr)

private def Runs (e : Env) (m : Memory) (a : Args) (s : Cpu) (tr : Log) (acc : List DataAccess) : Prop :=
  ∃ f, Run e.fetch s tr f ∧ closes 0 tr = true ∧
    Post m a (f.regs.get .rax).toNat f.mem.read ∧
    machine.returned e f ∧ accessList (observe s (tr.map Prod.snd)) = acc ∧
    calls e (observe s (tr.map Prod.snd)) = [] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp)

private theorem loaded {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) :
    bytesLoaded (imageBytes a.fork) e.base s.mem := by
  rw [h.memory, ← ha.1.loaded]
  exact ha.2.loaded

private theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)


private theorem write {a : Args} {e : Env} {m : Memory} (ha : admitted e m a)
    {old : Mem} (codeOK : bytesLoaded (imageBytes a.fork) e.base old) (p v : Nat) (hf : Fits p 8) (hv : v < 2^64)
    (allow : ∀ q, Within p 8 q → Writable a q) :
    let post := old.writeSize .q (addr p) (addr v)
    bytesLoaded (imageBytes a.fork) e.base post ∧ Write old.read p v post.read := by
  intro post
  have outside : ∀ q, ¬Within p 8 q → post.read q = old.read q :=
    writeSize_q_unchanged _ _ _ hf
  refine ⟨⟨codeOK.1,fun j => ⟨(codeOK.2 j).1,?_⟩⟩,
    ⟨⟨hv,(readLE_write8 old p (addr v) hf).trans (Nat.mod_eq_of_lt hv)⟩,outside⟩⟩
  have inCode : code e (e.base + addr j.val) := by
    unfold code
    rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have : j.val < (imageBytes a.fork).size := j.isLt; have := bodySize a.fork; omega)]
    exact j.isLt
  rw [outside _ (fun hw => ha.2.dataApart _ (allow _ hw) inCode)]
  exact (codeOK.2 j).2

private theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) (bytes : bytesLoaded (imageBytes a.fork) e.base s.mem)
    {op : Instr} (found : instrAt a.fork i = some op)
    (fits : i + op.len ≤ 107) (ht : t = step op s)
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
    (i : Nat) (op : instrAt a.fork i = some returnInstr) (bound : i+1 ≤ 107)
    (s : Cpu) {mem : Mem} (p : At e s i mem) (bytes : bytesLoaded (imageBytes a.fork) e.base mem)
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
  obtain ⟨_,mf,pcf,dff,spf,gf⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 s p.live can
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
  refine ⟨f,?_,rfl,post,⟨preserved,(returnFP p.live can).trans p.fp⟩,?_,rfl,?_⟩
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
      (s.setReg .q .rdi ((s.mem.readSize .q (s.regs.get .rdi + addr 0)))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i3Step {s : Cpu} (h : s.ms = none) :
    X86.step i3 s =
      (s.setReg .q .rax ((-1))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i3,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i10Step (p : Fork) {s : Cpu} (h : s.ms = none) :
    X86.step (i10 p) s =
      (s.setReg .d .r8 (addr p.number)).setRip (s.rip + 6) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  cases p <;> simp [X86.step,i10,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i16Step {s : Cpu} (h : s.ms = none) :
    X86.step i16 s =
      (s.setReg .q .r9 ((s.mem.readSize .q (s.regs.get .rsi + addr 96)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i16,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i20Step {s : Cpu} (h : s.ms = none) :
    X86.step i20 s =
      (s.setReg .q .rcx ((s.mem.readSize .q (s.regs.get .rsi + addr 400)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i20,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i27Step (p : Fork) {s : Cpu} (h : s.ms = none) :
    X86.step (i27 p) s =
      (s.setReg .d .r11 (addr (limit p))).setRip (s.rip + 6) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  cases p <;> simp [X86.step,i27,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i40Step {s : Cpu} (h : s.ms = none) :
    X86.step i40 s =
      (s.setReg .q .r10 (s.regs.get .rsi + addr 408)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i40,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i52Step {s : Cpu} (h : s.ms = none) :
    X86.step i52 s =
      (s.setReg .q .r11 ((s.mem.readSize .q (s.regs.get .r10 + addr 0)))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i52,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i72Step {s : Cpu} (h : s.ms = none) :
    X86.step i72 s =
      ((s.setFlags (Flags.add .q (s.regs.get .r10) (16#64) s.flags)).setReg .q .r10 (s.regs.get .r10 + 16#64)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i72,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i86Step {s : Cpu} (h : s.ms = none) :
    X86.step i86 s =
      (s.setReg .q .rcx (s.regs.get .r8)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i86,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i89Step {s : Cpu} (h : s.ms = none) :
    X86.step i89 s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .r8 (0)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i89,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i92Step {s : Cpu} (h : s.ms = none) :
    X86.step i92 s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .r9 (0)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i92,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i95Step {s : Cpu} (h : s.ms = none) :
    X86.step i95 s =
      (s.setReg .q .r10 (s.regs.get .rsi + addr 16)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i95,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i104Step {s : Cpu} (h : s.ms = none) :
    X86.step zeroStatus s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,zeroStatus,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i47Step {s : Cpu} (h : s.ms = none) :
    X86.step i47 s =
      (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rcx) s.undefBit.1 s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i47,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,trunc_q]

private theorem i81Step {s : Cpu} (h : s.ms = none) :
    X86.step i81 s =
      (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r8) s.undefBit.1 s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i81,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,trunc_q]

private theorem i33Step {s : Cpu} (h : s.ms = none) :
    X86.step i33 s =
      (s.setFlags (Flags.sub .q (s.regs.get .rcx) (s.regs.get .r11) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i33,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,trunc_q]
  <;> rfl

private theorem i55Step {s : Cpu} (h : s.ms = none) :
    X86.step i55 s =
      (s.setFlags (Flags.sub .q (s.regs.get .r11) (s.regs.get .r9) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i55,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,trunc_q]
  <;> rfl

private theorem i60Step {s : Cpu} (h : s.ms = none) :
    X86.step i60 s =
      (s.setFlags (Flags.sub .q (s.regs.get .r11) (s.regs.get .rdi) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i60,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,trunc_q]
  <;> rfl

private theorem i65Step {s : Cpu} (h : s.ms = none) :
    X86.step i65 s =
      (s.setFlags (Flags.sub .q (s.regs.get .r11) (s.regs.get .rax) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i65,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,trunc_q]
  <;> rfl


private theorem i76Step {s : Cpu} (h : s.ms = none) :
    X86.step i76 s =
      ((s.setFlags {Flags.sub .q (s.regs.get .rcx) 1 s.flags with cf := s.flags.cf}).setReg .q .rcx
        (s.regs.get .rcx - 1)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i76,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.subResult] <;> rfl

private theorem i36Step {s : Cpu} (h : s.ms = none) :
    X86.step i36 s =
      (s.setReg .q .rcx (if Cc.eval .a s.flags then s.regs.get .r11 else s.regs.get .rcx)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i36,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,trunc_q]
  <;> split <;> rfl

private theorem i68Step {s : Cpu} (h : s.ms = none) :
    X86.step i68 s =
      (s.setReg .q .rax (if Cc.eval .b s.flags then s.regs.get .r11 else s.regs.get .rax)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i68,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,trunc_q]
  <;> split <;> rfl

private theorem i0Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i0 s) :
    At e b (i+3) mem ∧ b.regs.get .rdi = ((s.mem.readSize .q (s.regs.get .rdi + addr 0))) ∧
      ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  rw [hb,i0Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrcx hr8 hr10 hr11 hrdi
    cases g <;> first | rfl | exact (hrdi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i3Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i3 s) :
    At e b (i+7) mem ∧ b.regs.get .rax = ((-1)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i3Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrcx hr8 hr10 hr11 hrdi
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i10Write (p : Fork) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i10 p) s) :
    At e b (i+6) mem ∧ b.regs.get .r8 = (addr p.number) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i10Step p h.live]
  refine ⟨h.same (len := 6) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrcx hr8 hr10 hr11 hrdi
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · cases p <;> rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i16Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i16 s) :
    At e b (i+4) mem ∧ b.regs.get .r9 = ((s.mem.readSize .q (s.regs.get .rsi + addr 96))) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i16Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrcx hr8 hr10 hr11 hrdi
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i20Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i20 s) :
    At e b (i+7) mem ∧ b.regs.get .rcx = ((s.mem.readSize .q (s.regs.get .rsi + addr 400))) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i20Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrcx hr8 hr10 hr11 hrdi
    cases g <;> first | rfl | exact (hrcx rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i27Write (p : Fork) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i27 p) s) :
    At e b (i+6) mem ∧ b.regs.get .r11 = (addr (limit p)) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i27Step p h.live]
  refine ⟨h.same (len := 6) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrcx hr8 hr10 hr11 hrdi
    cases g <;> first | rfl | exact (hr11 rfl).elim
  · cases p <;> rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i40Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i40 s) :
    At e b (i+7) mem ∧ b.regs.get .r10 = (s.regs.get .rsi + addr 408) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i40Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrcx hr8 hr10 hr11 hrdi
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i52Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i52 s) :
    At e b (i+3) mem ∧ b.regs.get .r11 = ((s.mem.readSize .q (s.regs.get .r10 + addr 0))) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i52Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrcx hr8 hr10 hr11 hrdi
    cases g <;> first | rfl | exact (hr11 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i72Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i72 s) :
    At e b (i+4) mem ∧ b.regs.get .r10 = (s.regs.get .r10 + 16#64) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i72Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrcx hr8 hr10 hr11 hrdi
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i86Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i86 s) :
    At e b (i+3) mem ∧ b.regs.get .rcx = (s.regs.get .r8) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i86Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrcx hr8 hr10 hr11 hrdi
    cases g <;> first | rfl | exact (hrcx rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i89Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i89 s) :
    At e b (i+3) mem ∧ b.regs.get .r8 = (0) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i89Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrcx hr8 hr10 hr11 hrdi
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i92Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i92 s) :
    At e b (i+3) mem ∧ b.regs.get .r9 = (0) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i92Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrcx hr8 hr10 hr11 hrdi
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i95Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i95 s) :
    At e b (i+4) mem ∧ b.regs.get .r10 = (s.regs.get .rsi + addr 16) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i95Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrcx hr8 hr10 hr11 hrdi
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i104Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = (0) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i104Step h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrcx hr8 hr10 hr11 hrdi
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i33Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i33 s) :
    At e b (i+3) mem ∧ Cc.eval .a b.flags = decide ((s.regs.get .r11).toNat < (s.regs.get .rcx).toNat) ∧ b.regs = s.regs := by
  rw [hb,i33Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  simp only [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,Flags.fromResult,Value.isZero,
    Flags.subResult,trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp
  bv_omega

private theorem i55Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i55 s) :
    At e b (i+3) mem ∧ Cc.eval .b b.flags = decide ((s.regs.get .r11).toNat < (s.regs.get .r9).toNat) ∧ b.regs = s.regs := by
  rw [hb,i55Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  exact ccBelow ..

private theorem i60Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i60 s) :
    At e b (i+3) mem ∧ Cc.eval .be b.flags = decide ((s.regs.get .r11).toNat ≤ (s.regs.get .rdi).toNat) ∧ b.regs = s.regs := by
  rw [hb,i60Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  simp only [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,Flags.fromResult,Value.isZero,
    Flags.subResult,trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp
  bv_omega

private theorem i65Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i65 s) :
    At e b (i+3) mem ∧ Cc.eval .b b.flags = decide ((s.regs.get .r11).toNat < (s.regs.get .rax).toNat) ∧ b.regs = s.regs := by
  rw [hb,i65Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  exact ccBelow ..

private theorem i47Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i47 s) :
    At e b (i+3) mem ∧ Cc.eval .e b.flags = decide (s.regs.get .rcx = 0#64) ∧ b.regs = s.regs := by
  rw [hb,i47Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  simp [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero]
  exact Bool.eq_iff_iff.mpr (by simp)

private theorem i81Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i81 s) :
    At e b (i+3) mem ∧ Cc.eval .e b.flags = decide (s.regs.get .r8 = 0#64) ∧ b.regs = s.regs := by
  rw [hb,i81Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  simp [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero]
  exact Bool.eq_iff_iff.mpr (by simp)

private theorem i76Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i76 s) :
    At e b (i+3) mem ∧ b.regs.get .rcx = (s.regs.get .rcx - 1) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i76Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrcx hr8 hr10 hr11 hrdi
    cases g <;> first | rfl | exact (hrcx rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i36Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i36 s) :
    At e b (i+4) mem ∧ b.regs.get .rcx = (if Cc.eval .a s.flags then s.regs.get .r11 else s.regs.get .rcx) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i36Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrcx hr8 hr10 hr11 hrdi
    cases g <;> first | rfl | exact (hrcx rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i68Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i68 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (if Cc.eval .b s.flags then s.regs.get .r11 else s.regs.get .rax) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i68Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrcx hr8 hr10 hr11 hrdi
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem jump79 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 79 e.cpu.mem) (ht : t = step i79 s) :
    At e t 47 e.cpu.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-34) = e.base + addr 47 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-34)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨47,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,i79,step_jmp_rel (-34) live canon]
  refine ⟨⟨h.live,jump,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp



private theorem jump99 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 99 e.cpu.mem) (ht : t = step i99 s) :
    At e t 47 e.cpu.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-54) = e.base + addr 47 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-54)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨47,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,i99,step_jmp_rel (-54) live canon]
  refine ⟨⟨h.live,jump,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp



private theorem jump50 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 50 e.cpu.mem) (ht : t = step i50 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .e s.flags = decide P) :
    At e t (if P then 81 else 52) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 52 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (29) = e.base + addr 81 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (29)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨81,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 81 else e.base+addr 52} := by
    rw [ht,i50,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump58 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 58 e.cpu.mem) (ht : t = step i58 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .b s.flags = decide P) :
    At e t (if P then 72 else 60) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 60 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (12) = e.base + addr 72 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (12)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨72,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 72 else e.base+addr 60} := by
    rw [ht,i58,step_jcc .b _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump63 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 63 e.cpu.mem) (ht : t = step i63 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .be s.flags = decide P) :
    At e t (if P then 72 else 65) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 65 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (7) = e.base + addr 72 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (7)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨72,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 72 else e.base+addr 65} := by
    rw [ht,i63,step_jcc .be _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump84 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 84 e.cpu.mem) (ht : t = step i84 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .e s.flags = decide P) :
    At e t (if P then 101 else 86) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 86 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (15) = e.base + addr 101 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (15)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨101,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 101 else e.base+addr 86} := by
    rw [ht,i84,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


def returnData (e : Env) : List DataAccess := [⟨false,e.cpu.regs.get .rsp,8⟩]
def exitData (e : Env) (a : Args) := ⟨true,addr a.out,8⟩ :: returnData e

private theorem outPtr {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) : s.regs.get .rdx = addr a.out :=
  (h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    (ha.2.argValues 2 (by simp [argsList,ComputeForkVersion.argsList]))

private theorem configPtr {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) : s.regs.get .rsi = addr a.config :=
  (h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    (ha.2.argValues 1 (by simp [argsList,ComputeForkVersion.argsList]))

private theorem publishStep {s : Cpu} (h : s.ms = none) :
    X86.step publish s = (s.writeMem .q (s.regs.get .rdx) (s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,publish,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

def finishLog (e : Env) : Log := (e.base+addr 101,publish) :: (e.base+addr 104,zeroStatus) :: (e.base+addr 106,returnInstr) ::
      []

private theorem finishExit {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) {b : Cpu} (B : At e b 101 e.cpu.mem)
    (v : Nat) (bound : v < 2^64) (val : b.regs.get .rax = addr v)
    (correct : v = ref m a) : Runs e m a b (finishLog e) (exitData e a) := by
  obtain ⟨c,hc⟩ : ∃ c, c = step publish b := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ : ∃ d, d = step zeroStatus c := ⟨_,rfl⟩
  have out := outPtr ha B
  have C : At e c 104 (e.cpu.mem.writeSize .q (addr a.out) (addr v)) := by
    rw [hc,publishStep B.live,out,val]
    exact ⟨B.live,by rw [Cpu.setRip_rip,B.pc,BitVec.add_assoc];rfl,
      by change b.mem.writeSize _ _ _ = _;rw [B.memory] <;> rfl,B.regs,B.direction,B.fp⟩
  obtain ⟨image,word⟩ := write ha (old := e.cpu.mem) (ha.1.loaded ▸ ha.2.loaded) a.out v
    he.outFits bound (fun _ h => h)
  obtain ⟨D,z,_⟩ := i104Write C hd
  have last := done he ha 106 rfl (by decide) d D image (by
    rw [z]
    unfold Post result
    rw [← correct]
    exact ⟨⟨rfl,word.holds⟩,fun p hp => (word.frame p hp).trans (ha.2.memory p)⟩)
  have clear := prepend ha C (C.memory.symm ▸ image) rfl (by decide) hd rfl rfl rfl (items := []) rfl last
  have w : accessOf publish b = [⟨true,addr a.out,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,publish,Ea.addr,Ea.offset,out]
  exact prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl w clear


def pathEnd (e : Env) (_a : Args) := (e.base+addr 81,i81) :: (e.base+addr 84,i84) :: finishLog e

def pathBody (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (floor d _b : Nat) (tail : Log) :=
  (e.base+addr 52,i52) :: (e.base+addr 55,i55) :: (e.base+addr 58,i58) ::
      (if value m a d < floor then tail else (e.base+addr 60,i60) :: (e.base+addr 63,i63) :: (if epoch m a < value m a d then
    (e.base+addr 65,i65) :: (e.base+addr 68,i68) :: tail else tail))

def path (e : Env) (m : Lantern.Reference.Memory) (a : Args) (floor : Nat)
    (tail : Log) : Nat → Nat → Nat → Log
  | _, 0, _ => (e.base+addr 47,i47) :: (e.base+addr 50,i50) :: tail
  | d, n+1, b => (e.base+addr 47,i47) :: (e.base+addr 50,i50) :: pathBody e m a floor d b ((e.base+addr 72,i72) :: (e.base+addr 76,i76) :: (e.base+addr 79,i79) ::
      path e m a floor tail (d+16) n
      (improve (epoch m a) floor (value m a d) b))

def pathResume (e : Env) (m : Lantern.Reference.Memory) (a : Args) (b : Nat) :=
  (e.base+addr 81,i81) :: (e.base+addr 84,i84) :: (if a.fork.number = 0 then finishLog e else (e.base+addr 86,i86) :: (e.base+addr 89,i89) :: (e.base+addr 92,i92) ::
      (e.base+addr 95,i95) :: (e.base+addr 99,i99) :: path e m a 0 (pathEnd e a) 16 a.fork.number b)

def trace (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  (e.base+addr 0,i0) :: (e.base+addr 3,i3) :: (e.base+addr 10,(i10 a.fork)) ::
      (e.base+addr 16,i16) :: (e.base+addr 20,i20) :: (e.base+addr 27,(i27 a.fork)) ::
      (e.base+addr 33,i33) :: (e.base+addr 36,i36) :: (e.base+addr 40,i40) ::
      path e m a (fulu m a)
    (pathResume e m a (scan m a (fulu m a) 408 (count m a) future)) 408 (count m a) future


def itemsEnd (e : Env) (a : Args) := exitData e a

def itemsBody (_e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (floor d _b : Nat) (tail : List DataAccess) :=
  ⟨false,addr (a.config+d),8⟩ :: (if value m a d < floor then tail else (if epoch m a < value m a d then
    tail else tail))

def items (e : Env) (m : Lantern.Reference.Memory) (a : Args) (floor : Nat)
    (tail : List DataAccess) : Nat → Nat → Nat → List DataAccess
  | _, 0, _ => tail
  | d, n+1, b => itemsBody e m a floor d b (items e m a floor tail (d+16) n
      (improve (epoch m a) floor (value m a d) b))

def itemsResume (e : Env) (m : Lantern.Reference.Memory) (a : Args) (b : Nat) :=
  (if a.fork.number = 0 then exitData e a else items e m a 0 (itemsEnd e a) 16 a.fork.number b)

def accesses (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  ⟨false,addr (a.epoch),8⟩ :: ⟨false,addr (a.config+96),8⟩ :: ⟨false,addr (a.config+400),8⟩ ::
      items e m a (fulu m a)
    (itemsResume e m a (scan m a (fulu m a) 408 (count m a) future)) 408 (count m a) future


private def Chain (e : Env) (m : Memory) (a : Args) (floor second : Nat)
    (tail : Log) (data : List DataAccess) (d n b : Nat) :=
  ∀ {s : Cpu}, At e s 47 e.cpu.mem →
    s.regs.get .rdi = addr (epoch m a) → s.regs.get .rax = addr b → s.regs.get .r8 = addr second →
    s.regs.get .r9 = addr floor → s.regs.get .rcx = addr n → s.regs.get .r10 = addr (a.config+d) →
    Runs e m a s (path e m a floor tail d n b) (items e m a floor data d n b)

private theorem advance {e : Env} {m : Memory} {a : Args} (_he : Entry m a) (ha : admitted e m a) (floor second d n b : Nat) (tail : Log) (data : List DataAccess)
    (next : Chain e m a floor second tail data (d+16) n b)
    {s72 : Cpu} (H72 : At e s72 72 e.cpu.mem)
    (ep : s72.regs.get .rdi = addr (epoch m a)) (best : s72.regs.get .rax = addr b)
    (mode : s72.regs.get .r8 = addr second) (low : s72.regs.get .r9 = addr floor)
    (left : s72.regs.get .rcx = addr (n+1)) (ptr : s72.regs.get .r10 = addr (a.config+d)) :
    Runs e m a s72 ((e.base+addr 72,i72) :: (e.base+addr 76,i76) :: (e.base+addr 79,i79) ::
      path e m a floor tail (d+16) n b) (items e m a floor data (d+16) n b) := by
  obtain ⟨s76,eq72⟩ : ∃ b, b = step i72 s72 := ⟨_,rfl⟩
  obtain ⟨H76,set72,keep72⟩ := i72Write H72 eq72
  have val72 : s76.regs.get .r10 = addr (a.config+(d+16)) := by
    rw [set72,ptr]
    rw [show addr (a.config+d) + 16#64 = addr (a.config+d+16) from (BitVec.ofNat_add ..).symm,
      Nat.add_assoc]
    <;> rfl
  obtain ⟨s79,eq76⟩ : ∃ b, b = step i76 s76 := ⟨_,rfl⟩
  obtain ⟨H79,set76,keep76⟩ := i76Write H76 eq76
  have val76 : s79.regs.get .rcx = addr n := by
    rw [set76,keep72 .rcx (by decide),left]
    rw [show addr (n+1) = addr n + 1#64 from BitVec.ofNat_add ..]
    bv_omega
  obtain ⟨s81,eq79⟩ : ∃ b, b = step i79 s79 := ⟨_,rfl⟩
  obtain ⟨H47,regs79⟩ := jump79 ha H79 eq79
  have rest := next H47
      (by rw [regs79,keep76 .rdi (by decide),keep72 .rdi (by decide),ep] <;> rfl)
      (by rw [regs79,keep76 .rax (by decide),keep72 .rax (by decide),best] <;> rfl)
      (by rw [regs79,keep76 .r8 (by decide),keep72 .r8 (by decide),mode] <;> rfl)
      (by rw [regs79,keep76 .r9 (by decide),keep72 .r9 (by decide),low] <;> rfl)
      (by rw [regs79,val76] <;> rfl)
      (by rw [regs79,keep76 .r10 (by decide),val72] <;> rfl)
  have run79 := prepend ha H79 (loaded ha H79) (op := i79) rfl (by change 79 + 2 ≤ 107; decide) eq79 rfl rfl rfl (items := []) rfl rest
  have run76 := prepend ha H76 (loaded ha H76) (op := i76) rfl (by change 76 + 3 ≤ 107; decide) eq76 rfl rfl rfl (items := []) rfl run79
  have run72 := prepend ha H72 (loaded ha H72) (op := i72) rfl (by change 72 + 4 ≤ 107; decide) eq72 rfl rfl rfl (items := []) rfl run76
  exact run72

private theorem inspect {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) (floor second d n b : Nat) (tail : Log) (data : List DataAccess)
    (fit : d+16*(n+1) ≤ 1928) (fl : floor < 2^64) (bound : b < 2^64)
    (next : Chain e m a floor second tail data (d+16) n (improve (epoch m a) floor (value m a d) b))
    {s52 : Cpu} (H52 : At e s52 52 e.cpu.mem)
    (ep : s52.regs.get .rdi = addr (epoch m a)) (best : s52.regs.get .rax = addr b)
    (mode : s52.regs.get .r8 = addr second) (low : s52.regs.get .r9 = addr floor)
    (left : s52.regs.get .rcx = addr (n+1)) (ptr : s52.regs.get .r10 = addr (a.config+d)) :
    Runs e m a s52 (pathBody e m a floor d b ((e.base+addr 72,i72) :: (e.base+addr 76,i76) :: (e.base+addr 79,i79) ::
      path e m a floor tail (d+16) n (improve (epoch m a) floor (value m a d) b))) (itemsBody e m a floor d b (items e m a floor data (d+16) n (improve (epoch m a) floor (value m a d) b))) := by
  have fnat : (addr floor).toNat = floor := Nat.mod_eq_of_lt fl
  have bn : (addr b).toNat = b := Nat.mod_eq_of_lt bound
  have vn : (addr (value m a d)).toNat = value m a d := NodeWindow.word ..
  have en : (addr (epoch m a)).toNat = epoch m a := NodeWindow.word ..
  unfold pathBody itemsBody
  unfold improve at next ⊢
  obtain ⟨s55,eq52⟩ : ∃ b, b = step i52 s52 := ⟨_,rfl⟩
  obtain ⟨H55,set52,keep52⟩ := i52Write H52 eq52
  have ptr52 : s52.regs.get .r10 + addr 0 = addr (a.config+d) := by
    rw [ptr,BitVec.add_zero] <;> rfl
  have read52 : s52.mem.readSize .q (s52.regs.get .r10 + addr 0) = addr (u64At m (a.config+d)) := by
    rw [ptr52,H52.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.config+d) 8 by
      have hf := he.configFit;unfold Fits at hf ⊢;omega)
  have obs52 : accessOf i52 s52 = [⟨false,addr (a.config+d),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i52,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
    simpa [addr] using ptr52
  have val52 : s55.regs.get .r11 = addr (value m a d) := by
    rw [set52,read52]
    <;> rfl
  obtain ⟨s58,eq55⟩ : ∃ b, b = step i55 s55 := ⟨_,rfl⟩
  obtain ⟨H58,set55,regs55⟩ := i55Write H55 eq55
  obtain ⟨s60,eq58⟩ : ∃ b, b = step i58 s58 := ⟨_,rfl⟩
  obtain ⟨H60,regs58⟩ := jump58 ha H58 eq58 (value m a d < floor) (by
    rw [set55,val52,vn,keep52 .r9 (by decide),low,fnat])
  by_cases lo : value m a d < floor
  case pos =>
    rw [ite_eq_left lo] at H60
    simp only [ite_eq_left lo] at next ⊢
    have rest := advance he ha floor second d n _ tail data next H60
        (by rw [regs58,regs55,keep52 .rdi (by decide),ep] <;> rfl)
        (by rw [regs58,regs55,keep52 .rax (by decide),best] <;> rfl)
        (by rw [regs58,regs55,keep52 .r8 (by decide),mode] <;> rfl)
        (by rw [regs58,regs55,keep52 .r9 (by decide),low] <;> rfl)
        (by rw [regs58,regs55,keep52 .rcx (by decide),left] <;> rfl)
        (by rw [regs58,regs55,keep52 .r10 (by decide),ptr] <;> rfl)
    have run58 := prepend ha H58 (loaded ha H58) (op := i58) rfl (by change 58 + 2 ≤ 107; decide) eq58 rfl rfl rfl (items := []) rfl rest
    have run55 := prepend ha H55 (loaded ha H55) (op := i55) rfl (by change 55 + 3 ≤ 107; decide) eq55 rfl rfl rfl (items := []) rfl run58
    have run52 := prepend ha H52 (loaded ha H52) (op := i52) rfl (by change 52 + 3 ≤ 107; decide) eq52 rfl rfl rfl obs52 run55
    exact run52

  rw [ite_eq_right lo] at H60
  simp only [ite_eq_right lo] at next ⊢
  obtain ⟨s63,eq60⟩ : ∃ b, b = step i60 s60 := ⟨_,rfl⟩
  obtain ⟨H63,set60,regs60⟩ := i60Write H60 eq60
  obtain ⟨s65,eq63⟩ : ∃ b, b = step i63 s63 := ⟨_,rfl⟩
  obtain ⟨H65,regs63⟩ := jump63 ha H63 eq63 (¬ epoch m a < value m a d) (by
    rw [set60,regs58,regs55,val52,vn,keep52 .rdi (by decide),ep,en];simp only [Nat.not_lt])
  by_cases later : epoch m a < value m a d
  case neg =>
    rw [ite_eq_left later] at H65
    simp only [ite_eq_right later] at next ⊢
    have rest := advance he ha floor second d n _ tail data next H65
        (by rw [regs63,regs60,regs58,regs55,keep52 .rdi (by decide),ep] <;> rfl)
        (by rw [regs63,regs60,regs58,regs55,keep52 .rax (by decide),best] <;> rfl)
        (by rw [regs63,regs60,regs58,regs55,keep52 .r8 (by decide),mode] <;> rfl)
        (by rw [regs63,regs60,regs58,regs55,keep52 .r9 (by decide),low] <;> rfl)
        (by rw [regs63,regs60,regs58,regs55,keep52 .rcx (by decide),left] <;> rfl)
        (by rw [regs63,regs60,regs58,regs55,keep52 .r10 (by decide),ptr] <;> rfl)
    have run63 := prepend ha H63 (loaded ha H63) (op := i63) rfl (by change 63 + 2 ≤ 107; decide) eq63 rfl rfl rfl (items := []) rfl rest
    have run60 := prepend ha H60 (loaded ha H60) (op := i60) rfl (by change 60 + 3 ≤ 107; decide) eq60 rfl rfl rfl (items := []) rfl run63
    have run58 := prepend ha H58 (loaded ha H58) (op := i58) rfl (by change 58 + 2 ≤ 107; decide) eq58 rfl rfl rfl (items := []) rfl run60
    have run55 := prepend ha H55 (loaded ha H55) (op := i55) rfl (by change 55 + 3 ≤ 107; decide) eq55 rfl rfl rfl (items := []) rfl run58
    have run52 := prepend ha H52 (loaded ha H52) (op := i52) rfl (by change 52 + 3 ≤ 107; decide) eq52 rfl rfl rfl obs52 run55
    exact run52

  rw [ite_eq_right (fun h => h later)] at H65
  simp only [ite_eq_left later] at next ⊢
  obtain ⟨s68,eq65⟩ : ∃ b, b = step i65 s65 := ⟨_,rfl⟩
  obtain ⟨H68,set65,regs65⟩ := i65Write H65 eq65
  obtain ⟨s72,eq68⟩ : ∃ b, b = step i68 s68 := ⟨_,rfl⟩
  obtain ⟨H72,set68,keep68⟩ := i68Write H68 eq68
  have val68 : s72.regs.get .rax = addr (min b (value m a d)) := by
    rw [set68]
    rw [set65,regs65,regs63,regs60,regs58,regs55,val52,vn,keep52 .rax (by decide),best,bn]
    simp only [decide_eq_true_eq,← Nat.not_le,ite_not,Nat.min_def]
    split
    <;> rfl
  have rest := advance he ha floor second d n _ tail data next H72
      (by rw [keep68 .rdi (by decide),regs65,regs63,regs60,regs58,regs55,keep52 .rdi (by decide),ep] <;> rfl)
      (by rw [val68] <;> rfl)
      (by rw [keep68 .r8 (by decide),regs65,regs63,regs60,regs58,regs55,keep52 .r8 (by decide),mode] <;> rfl)
      (by rw [keep68 .r9 (by decide),regs65,regs63,regs60,regs58,regs55,keep52 .r9 (by decide),low] <;> rfl)
      (by rw [keep68 .rcx (by decide),regs65,regs63,regs60,regs58,regs55,keep52 .rcx (by decide),left] <;> rfl)
      (by rw [keep68 .r10 (by decide),regs65,regs63,regs60,regs58,regs55,keep52 .r10 (by decide),ptr] <;> rfl)
  have run68 := prepend ha H68 (loaded ha H68) (op := i68) rfl (by change 68 + 4 ≤ 107; decide) eq68 rfl rfl rfl (items := []) rfl rest
  have run65 := prepend ha H65 (loaded ha H65) (op := i65) rfl (by change 65 + 3 ≤ 107; decide) eq65 rfl rfl rfl (items := []) rfl run68
  have run63 := prepend ha H63 (loaded ha H63) (op := i63) rfl (by change 63 + 2 ≤ 107; decide) eq63 rfl rfl rfl (items := []) rfl run65
  have run60 := prepend ha H60 (loaded ha H60) (op := i60) rfl (by change 60 + 3 ≤ 107; decide) eq60 rfl rfl rfl (items := []) rfl run63
  have run58 := prepend ha H58 (loaded ha H58) (op := i58) rfl (by change 58 + 2 ≤ 107; decide) eq58 rfl rfl rfl (items := []) rfl run60
  have run55 := prepend ha H55 (loaded ha H55) (op := i55) rfl (by change 55 + 3 ≤ 107; decide) eq55 rfl rfl rfl (items := []) rfl run58
  have run52 := prepend ha H52 (loaded ha H52) (op := i52) rfl (by change 52 + 3 ≤ 107; decide) eq52 rfl rfl rfl obs52 run55
  exact run52


private def Exit (e : Env) (m : Memory) (a : Args) (second : Nat) (tail : Log) (data : List DataAccess) (b : Nat) :=
  ∀ {s : Cpu}, At e s 81 e.cpu.mem → s.regs.get .rdi = addr (epoch m a) → s.regs.get .rax = addr b → s.regs.get .r8 = addr second →
    Runs e m a s tail data

private theorem loop {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) (floor second d n b : Nat) (tail : Log) (data : List DataAccess)
    (fit : d+16*n ≤ 1928) (fl : floor < 2^64) (bound : b < 2^64)
    (done : Exit e m a second tail data (scan m a floor d n b)) : Chain e m a floor second tail data d n b := by
  induction n generalizing d b with
  | zero =>
    intro s47 H47 ep best mode low left ptr
    rw [path,items]
    obtain ⟨s50,eq47⟩ : ∃ b, b = step i47 s47 := ⟨_,rfl⟩
    obtain ⟨H50,set47,regs47⟩ := i47Write H47 eq47
    obtain ⟨s52,eq50⟩ : ∃ b, b = step i50 s50 := ⟨_,rfl⟩
    obtain ⟨H52,regs50⟩ := jump50 ha H50 eq50 (True) (by
      rw [set47,left];decide)
    have rest := done H52 (by rw [regs50,regs47,ep] <;> rfl) (by rw [regs50,regs47,best] <;> rfl) (by rw [regs50,regs47,mode] <;> rfl)
    have run50 := prepend ha H50 (loaded ha H50) (op := i50) rfl (by change 50 + 2 ≤ 107; decide) eq50 rfl rfl rfl (items := []) rfl rest
    have run47 := prepend ha H47 (loaded ha H47) (op := i47) rfl (by change 47 + 3 ≤ 107; decide) eq47 rfl rfl rfl (items := []) rfl run50
    exact run47

  | succ n ih =>
    intro s47 H47 ep best mode low left ptr
    have small : n+1 < 2^64 := by omega
    rw [path,items]
    rw [scan] at done
    have go : Chain e m a floor second tail data (d+16) n
        (improve (epoch m a) floor (value m a d) b) :=
      ih (d+16) _ (by omega) (improveBound bound ..) done
    obtain ⟨s50,eq47⟩ : ∃ b, b = step i47 s47 := ⟨_,rfl⟩
    obtain ⟨H50,set47,regs47⟩ := i47Write H47 eq47
    obtain ⟨s52,eq50⟩ : ∃ b, b = step i50 s50 := ⟨_,rfl⟩
    obtain ⟨H52,regs50⟩ := jump50 ha H50 eq50 (False) (by
      rw [set47,left]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,← BitVec.toNat_inj,show (addr (n+1)).toNat = n+1 from Nat.mod_eq_of_lt small]
      change (n+1=0) ↔ False
      simp)
    have rest := inspect he ha floor second d n b tail data fit fl bound go H52
        (by rw [regs50,regs47,ep] <;> rfl)
        (by rw [regs50,regs47,best] <;> rfl)
        (by rw [regs50,regs47,mode] <;> rfl)
        (by rw [regs50,regs47,low] <;> rfl)
        (by rw [regs50,regs47,left] <;> rfl)
        (by rw [regs50,regs47,ptr] <;> rfl)
    have run50 := prepend ha H50 (loaded ha H50) (op := i50) rfl (by change 50 + 2 ≤ 107; decide) eq50 rfl rfl rfl (items := []) rfl rest
    have run47 := prepend ha H47 (loaded ha H47) (op := i47) rfl (by change 47 + 3 ≤ 107; decide) eq47 rfl rfl rfl (items := []) rfl run50
    exact run47

private theorem last {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) : Exit e m a 0 (pathEnd e a) (itemsEnd e a) (ref m a) := by
  intro s81 H81 _ best mode
  obtain ⟨s84,eq81⟩ : ∃ b, b = step i81 s81 := ⟨_,rfl⟩
  obtain ⟨H84,set81,regs81⟩ := i81Write H81 eq81
  obtain ⟨s86,eq84⟩ : ∃ b, b = step i84 s84 := ⟨_,rfl⟩
  obtain ⟨H86,regs84⟩ := jump84 ha H84 eq84 (True) (by
    rw [set81,mode];decide)
  have rest := finishExit he ha H86 _ (refBound ..) (by rw [regs84,regs81,best] <;> rfl) rfl
  have run84 := prepend ha H84 (loaded ha H84) (op := i84) rfl (by change 84 + 2 ≤ 107; decide) eq84 rfl rfl rfl (items := []) rfl rest
  have run81 := prepend ha H81 (loaded ha H81) (op := i81) rfl (by change 81 + 3 ≤ 107; decide) eq81 rfl rfl rfl (items := []) rfl run84
  exact run81

private theorem resume {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) (b : Nat) (bound : b < 2^64)
    (correct : scan m a 0 16 a.fork.number b = ref m a) :
    Exit e m a a.fork.number (pathResume e m a b) (itemsResume e m a b) b := by
  intro s81 H81 ep best mode
  have boundFork := forkBound a.fork
  have fnat : (addr a.fork.number).toNat = a.fork.number := Nat.mod_eq_of_lt (by omega)
  unfold pathResume itemsResume
  obtain ⟨s84,eq81⟩ : ∃ b, b = step i81 s81 := ⟨_,rfl⟩
  obtain ⟨H84,set81,regs81⟩ := i81Write H81 eq81
  obtain ⟨s86,eq84⟩ : ∃ b, b = step i84 s84 := ⟨_,rfl⟩
  obtain ⟨H86,regs84⟩ := jump84 ha H84 eq84 (a.fork.number = 0) (by
    rw [set81,mode];apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq,← BitVec.toNat_inj,fnat];rfl)
  by_cases z : a.fork.number = 0
  case pos =>
    rw [z,scan] at correct
    simp only [ite_eq_left z]
    rw [ite_eq_left z] at H86
    have rest := finishExit he ha H86 b bound (by rw [regs84,regs81,best] <;> rfl) correct
    have run84 := prepend ha H84 (loaded ha H84) (op := i84) rfl (by change 84 + 2 ≤ 107; decide) eq84 rfl rfl rfl (items := []) rfl rest
    have run81 := prepend ha H81 (loaded ha H81) (op := i81) rfl (by change 81 + 3 ≤ 107; decide) eq81 rfl rfl rfl (items := []) rfl run84
    exact run81

  simp only [ite_eq_right z]
  have next : Chain e m a 0 0 (pathEnd e a) (itemsEnd e a) 16 a.fork.number b :=
    loop he ha 0 0 16 _ b (pathEnd e a) (itemsEnd e a) (by omega) (by decide) bound
      (by rw [correct]; exact last he ha)
  rw [ite_eq_right z] at H86
  obtain ⟨s89,eq86⟩ : ∃ b, b = step i86 s86 := ⟨_,rfl⟩
  obtain ⟨H89,set86,keep86⟩ := i86Write H86 eq86
  have val86 : s89.regs.get .rcx = addr a.fork.number := by
    rw [set86]
    rw [regs84,regs81,mode]
    <;> rfl
  obtain ⟨s92,eq89⟩ : ∃ b, b = step i89 s89 := ⟨_,rfl⟩
  obtain ⟨H92,set89,keep89⟩ := i89Write H89 eq89
  have val89 : s92.regs.get .r8 = 0 := by
    rw [set89]
    <;> rfl
  obtain ⟨s95,eq92⟩ : ∃ b, b = step i92 s92 := ⟨_,rfl⟩
  obtain ⟨H95,set92,keep92⟩ := i92Write H92 eq92
  have val92 : s95.regs.get .r9 = 0 := by
    rw [set92]
    <;> rfl
  obtain ⟨s99,eq95⟩ : ∃ b, b = step i95 s95 := ⟨_,rfl⟩
  obtain ⟨H99,set95,keep95⟩ := i95Write H95 eq95
  have val95 : s99.regs.get .r10 = addr (a.config+16) := by
    rw [set95]
    rw [configPtr ha H95,← BitVec.ofNat_add]
    <;> rfl
  obtain ⟨s101,eq99⟩ : ∃ b, b = step i99 s99 := ⟨_,rfl⟩
  obtain ⟨H47,regs99⟩ := jump99 ha H99 eq99
  have rest := next H47
      (by rw [regs99,keep95 .rdi (by decide),keep92 .rdi (by decide),keep89 .rdi (by decide),keep86 .rdi (by decide),regs84,regs81,ep] <;> rfl)
      (by rw [regs99,keep95 .rax (by decide),keep92 .rax (by decide),keep89 .rax (by decide),keep86 .rax (by decide),regs84,regs81,best] <;> rfl)
      (by rw [regs99,keep95 .r8 (by decide),keep92 .r8 (by decide),val89] <;> rfl)
      (by rw [regs99,keep95 .r9 (by decide),val92] <;> rfl)
      (by rw [regs99,keep95 .rcx (by decide),keep92 .rcx (by decide),keep89 .rcx (by decide),val86] <;> rfl)
      (by rw [regs99,val95] <;> rfl)
  have run99 := prepend ha H99 (loaded ha H99) (op := i99) rfl (by change 99 + 2 ≤ 107; decide) eq99 rfl rfl rfl (items := []) rfl rest
  have run95 := prepend ha H95 (loaded ha H95) (op := i95) rfl (by change 95 + 4 ≤ 107; decide) eq95 rfl rfl rfl (items := []) rfl run99
  have run92 := prepend ha H92 (loaded ha H92) (op := i92) rfl (by change 92 + 3 ≤ 107; decide) eq92 rfl rfl rfl (items := []) rfl run95
  have run89 := prepend ha H89 (loaded ha H89) (op := i89) rfl (by change 89 + 3 ≤ 107; decide) eq89 rfl rfl rfl (items := []) rfl run92
  have run86 := prepend ha H86 (loaded ha H86) (op := i86) rfl (by change 86 + 3 ≤ 107; decide) eq86 rfl rfl rfl (items := []) rfl run89
  have run84 := prepend ha H84 (loaded ha H84) (op := i84) rfl (by change 84 + 2 ≤ 107; decide) eq84 rfl rfl rfl (items := []) rfl run86
  have run81 := prepend ha H81 (loaded ha H81) (op := i81) rfl (by change 81 + 3 ≤ 107; decide) eq81 rfl rfl rfl (items := []) rfl run84
  exact run81

attribute [local irreducible] items path

private theorem kickoff {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) {s27 : Cpu} (H27 : At e s27 27 e.cpu.mem)
    (ep : s27.regs.get .rdi = addr (epoch m a)) (best : s27.regs.get .rax = addr future)
    (mode : s27.regs.get .r8 = addr a.fork.number) (low : s27.regs.get .r9 = addr (fulu m a))
    (left : s27.regs.get .rcx = addr (u64At m (a.config+400))) :
    Runs e m a s27 ((e.base+addr 27,(i27 a.fork)) :: (e.base+addr 33,i33) :: (e.base+addr 36,i36) ::
      (e.base+addr 40,i40) :: path e m a (fulu m a) (pathResume e m a (scan m a (fulu m a) 408 (count m a) future)) 408 (count m a) future)
      (items e m a (fulu m a) (itemsResume e m a (scan m a (fulu m a) 408 (count m a) future)) 408 (count m a) future) := by
  let v := scan m a (fulu m a) 408 (count m a) future
  have cv : scan m a 0 16 a.fork.number v = ref m a := (ref_eq m a).symm
  have vb : v < 2^64 := scanBound _ _ _ _ _ _ (by decide)
  have fit := countBound m a
  have start : Chain e m a (fulu m a) a.fork.number (pathResume e m a v) (itemsResume e m a v) 408 (count m a) future :=
    loop he ha _ _ _ _ _ (pathResume e m a v) (itemsResume e m a v) (by omega)
      (SeenSize.u64At_lt ..) (by decide) (resume he ha v vb cv)
  have lnat : (addr (limit a.fork)).toNat = limit a.fork := by cases a.fork <;> decide
  obtain ⟨s33,eq27⟩ : ∃ b, b = step (i27 a.fork) s27 := ⟨_,rfl⟩
  obtain ⟨H33,set27,keep27⟩ := i27Write a.fork H27 eq27
  have val27 : s33.regs.get .r11 = addr (limit a.fork) := by
    rw [set27]
    <;> rfl
  obtain ⟨s36,eq33⟩ : ∃ b, b = step i33 s33 := ⟨_,rfl⟩
  obtain ⟨H36,set33,regs33⟩ := i33Write H33 eq33
  obtain ⟨s40,eq36⟩ : ∃ b, b = step i36 s36 := ⟨_,rfl⟩
  obtain ⟨H40,set36,keep36⟩ := i36Write H36 eq36
  have val36 : s40.regs.get .rcx = addr (count m a) := by
    rw [set36]
    rw [set33,regs33,val27,keep27 .rcx (by decide),left,lnat,NodeWindow.word]
    simp only [decide_eq_true_eq,← Nat.not_le,ite_not,count,Nat.min_def]
    split
    <;> rfl
  obtain ⟨s47,eq40⟩ : ∃ b, b = step i40 s40 := ⟨_,rfl⟩
  obtain ⟨H47,set40,keep40⟩ := i40Write H40 eq40
  have val40 : s47.regs.get .r10 = addr (a.config+408) := by
    rw [set40]
    rw [configPtr ha H40,← BitVec.ofNat_add]
    <;> rfl
  have rest := start H47
      (by rw [keep40 .rdi (by decide),keep36 .rdi (by decide),regs33,keep27 .rdi (by decide),ep] <;> rfl)
      (by rw [keep40 .rax (by decide),keep36 .rax (by decide),regs33,keep27 .rax (by decide),best] <;> rfl)
      (by rw [keep40 .r8 (by decide),keep36 .r8 (by decide),regs33,keep27 .r8 (by decide),mode] <;> rfl)
      (by rw [keep40 .r9 (by decide),keep36 .r9 (by decide),regs33,keep27 .r9 (by decide),low] <;> rfl)
      (by rw [keep40 .rcx (by decide),val36] <;> rfl)
      (by rw [val40] <;> rfl)
  have run40 := prepend ha H40 (loaded ha H40) (op := i40) rfl (by change 40 + 7 ≤ 107; decide) eq40 rfl rfl rfl (items := []) rfl rest
  have run36 := prepend ha H36 (loaded ha H36) (op := i36) rfl (by change 36 + 4 ≤ 107; decide) eq36 rfl rfl rfl (items := []) rfl run40
  have run33 := prepend ha H33 (loaded ha H33) (op := i33) rfl (by change 33 + 3 ≤ 107; decide) eq33 rfl rfl rfl (items := []) rfl run36
  have run27 := prepend ha H27 (loaded ha H27) (op := (i27 a.fork)) rfl (by change 27 + 6 ≤ 107; decide) eq27 rfl rfl rfl (items := []) rfl run33
  simp only [List.nil_append] at run27
  exact run27

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  let s0 := e.cpu
  have base : s0.regs.get .rdi = addr a.epoch := ha.2.argValues 0 (by simp [argsList,ComputeForkVersion.argsList])
  obtain ⟨s3,eq0⟩ : ∃ b, b = step i0 s0 := ⟨_,rfl⟩
  obtain ⟨H3,set0,keep0⟩ := i0Write H0 eq0
  have ptr0 : s0.regs.get .rdi + addr 0 = addr (a.epoch) := by
    rw [base,BitVec.add_zero] <;> rfl
  have read0 : s0.mem.readSize .q (s0.regs.get .rdi + addr 0) = addr (u64At m (a.epoch)) := by
    rw [ptr0,H0.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.epoch) 8 by
      have hf := he.epochFit;unfold Fits at hf ⊢;omega)
  have obs0 : accessOf i0 s0 = [⟨false,addr (a.epoch),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
    simpa [addr] using ptr0
  have val0 : s3.regs.get .rdi = addr (u64At m (a.epoch)) := by
    rw [set0,read0]
    <;> rfl
  obtain ⟨s10,eq3⟩ : ∃ b, b = step i3 s3 := ⟨_,rfl⟩
  obtain ⟨H10,set3,keep3⟩ := i3Write H3 eq3
  have val3 : s10.regs.get .rax = addr future := by
    rw [set3]
    <;> rfl
  obtain ⟨s16,eq10⟩ : ∃ b, b = step (i10 a.fork) s10 := ⟨_,rfl⟩
  obtain ⟨H16,set10,keep10⟩ := i10Write a.fork H10 eq10
  have val10 : s16.regs.get .r8 = addr a.fork.number := by
    rw [set10]
    <;> rfl
  obtain ⟨s20,eq16⟩ : ∃ b, b = step i16 s16 := ⟨_,rfl⟩
  obtain ⟨H20,set16,keep16⟩ := i16Write H16 eq16
  have ptr16 : s16.regs.get .rsi + addr 96 = addr (a.config+96) := by
    rw [configPtr ha H16,← BitVec.ofNat_add] <;> rfl
  have read16 : s16.mem.readSize .q (s16.regs.get .rsi + addr 96) = addr (u64At m (a.config+96)) := by
    rw [ptr16,H16.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.config+96) 8 by
      have hf := he.configFit;unfold Fits at hf ⊢;omega)
  have obs16 : accessOf i16 s16 = [⟨false,addr (a.config+96),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i16,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
    simpa [addr] using ptr16
  have val16 : s20.regs.get .r9 = addr (u64At m (a.config+96)) := by
    rw [set16,read16]
    <;> rfl
  obtain ⟨s27,eq20⟩ : ∃ b, b = step i20 s20 := ⟨_,rfl⟩
  obtain ⟨H27,set20,keep20⟩ := i20Write H20 eq20
  have ptr20 : s20.regs.get .rsi + addr 400 = addr (a.config+400) := by
    rw [configPtr ha H20,← BitVec.ofNat_add] <;> rfl
  have read20 : s20.mem.readSize .q (s20.regs.get .rsi + addr 400) = addr (u64At m (a.config+400)) := by
    rw [ptr20,H20.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.config+400) 8 by
      have hf := he.configFit;unfold Fits at hf ⊢;omega)
  have obs20 : accessOf i20 s20 = [⟨false,addr (a.config+400),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i20,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
    simpa [addr] using ptr20
  have val20 : s27.regs.get .rcx = addr (u64At m (a.config+400)) := by
    rw [set20,read20]
    <;> rfl
  have rest := kickoff he ha H27
      (by rw [keep20 .rdi (by decide),keep16 .rdi (by decide),keep10 .rdi (by decide),keep3 .rdi (by decide),val0] <;> rfl)
      (by rw [keep20 .rax (by decide),keep16 .rax (by decide),keep10 .rax (by decide),val3] <;> rfl)
      (by rw [keep20 .r8 (by decide),keep16 .r8 (by decide),val10] <;> rfl)
      (by rw [keep20 .r9 (by decide),val16] <;> rfl)
      (by rw [val20] <;> rfl)
  have run20 := prepend ha H20 (loaded ha H20) (op := i20) rfl (by change 20 + 7 ≤ 107; decide) eq20 rfl rfl rfl obs20 rest
  have run16 := prepend ha H16 (loaded ha H16) (op := i16) rfl (by change 16 + 4 ≤ 107; decide) eq16 rfl rfl rfl obs16 run20
  have run10 := prepend ha H10 (loaded ha H10) (op := (i10 a.fork)) rfl (by change 10 + 6 ≤ 107; decide) eq10 rfl rfl rfl (items := []) rfl run16
  have run3 := prepend ha H3 (loaded ha H3) (op := i3) rfl (by change 3 + 7 ≤ 107; decide) eq3 rfl rfl rfl (items := []) rfl run10
  have run0 := prepend ha H0 (loaded ha H0) (op := i0) rfl (by change 0 + 3 ≤ 107; decide) eq0 rfl rfl rfl obs0 run3
  simp only [List.cons_append,List.nil_append] at run0
  exact run0

private theorem fieldWithin {p n off i : Nat} (hf : Fits p n) (ho : off + 8 ≤ n) (hi : i < 8) :
    Within p n (addr (p + off) + addr i) := by
  have hin : off + i < n := by omega
  simpa only [← BitVec.ofNat_add, Nat.add_assoc] using within_of_add hf hin

private theorem writeAccess {a : Args} {m : Memory} (he : Entry m a) {q : Val}
    (hq : q ∈ (DataAccess.mk true (addr a.out) 8).addresses) : spec.writable m a q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  exact within_of_add he.outFits (List.mem_range.mp hj)

private def okAccess (e : Env) (a : Args) (x : DataAccess) : Prop :=
    x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ x = ⟨true,addr a.out,8⟩ ∨
      (∃ j, j+8 ≤ 8 ∧ x = ⟨false,addr (a.epoch+j),8⟩) ∨
      (∃ j, j+8 ≤ 1928 ∧ x = ⟨false,addr (a.config+j),8⟩)

private theorem allowed (e : Env) (m : Memory) (a : Args) (_he : Entry m a) (x : DataAccess)
    (h : x ∈ accesses e m a) : okAccess e a x := by
  have ret (hx : x ∈ returnData e) : okAccess e a x := Or.inl (by simpa [returnData] using hx)
  have exit (hx : x ∈ exitData e a) : okAccess e a x := by
    exact (List.mem_cons.mp hx).elim (fun h => Or.inr (Or.inl h)) ret
  have cfg (d : Nat) (hd : d+8 ≤ 1928) (hx : x = ⟨false,addr (a.config+d),8⟩) :
      okAccess e a x := Or.inr (Or.inr (Or.inr ⟨d,hd,hx⟩))
  have f := forkBound a.fork
  have c := countBound m a
  have pass (floor d n b : Nat) (tail : List DataAccess) (valid : x ∈ tail → okAccess e a x)
      (fit : d+16*n ≤ 1928) (hx : x ∈ items e m a floor tail d n b) : okAccess e a x := by
    induction n generalizing d b with
    | zero => rw [items] at hx; exact valid hx
    | succ n ih =>
      rw [items,itemsBody] at hx
      obtain hx | hx := List.mem_cons.mp hx
      · exact cfg d (by omega) hx
      simp only [ite_self] at hx
      exact ih _ _ (by omega) hx
  simp only [accesses,List.mem_cons] at h
  rcases h with p | p | p | h
  · exact Or.inr (Or.inr (Or.inl ⟨0,by decide,p⟩))
  · exact cfg 96 (by decide) p
  · exact cfg 400 (by decide) p
  refine pass _ _ _ _ _ ?_ (by omega) h
  unfold itemsResume
  split
  · exact exit
  · exact pass _ _ _ _ _ exit (by omega)

private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e a.fork) (he : Entry m a) (hacc : accessList obs = accesses e m a)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then contract.writable m a q else contract.readable m a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hraw := (List.mem_filter.mp hx).1
  clear hx hq


  rcases allowed e m a he x hraw with rfl | rfl | ⟨d,fit,rfl⟩ | ⟨d,fit,rfl⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside
  · rw [← hwrite]; exact writeAccess he hp
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have bound : j < 8 := List.mem_range.mp hj
    exact Or.inl (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.epochFit (by omega : d+j < 8))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have bound : j < 8 := List.mem_range.mp hj
    exact Or.inr (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.configFit (by omega : d+j < 1928))


private theorem pathSize (e : Env) (m : Memory) (a : Args) (floor d n b : Nat) (tail : Log) :
    (path e m a floor tail d n b).length ≤ 12*n+2+tail.length := by
  induction n generalizing d b with
  | zero => simp only [path,List.length_cons];omega
  | succ n ih =>
    have rest := ih (d+16) (improve (epoch m a) floor (value m a d) b)
    rw [path,pathBody]
    split
    · simp only [List.length_cons];omega
    split <;> simp only [List.length_cons] <;> omega

private theorem resumeSize (e : Env) (m : Memory) (a : Args) (b : Nat) :
    (pathResume e m a b).length ≤ 12*a.fork.number+14 := by
  have rest := pathSize e m a 0 16 a.fork.number b (pathEnd e a)
  simp only [pathEnd,finishLog,List.length_cons,List.length_nil] at rest
  unfold pathResume
  split <;> simp only [pathEnd,finishLog,List.length_cons,List.length_nil] <;> omega

private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn

private theorem short (e : Env) (m : Memory) (a : Args) :
    (trace e m a).length ≤ stepBound m a ∧ observe e.cpu ((trace e m a).map Prod.snd) ≠ [] := by
  constructor
  · let v := scan m a (fulu m a) 408 (count m a) future
    have h := pathSize e m a (fulu m a) 408 (count m a) future (pathResume e m a v)
    have r := resumeSize e m a v
    dsimp only [v] at h r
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
    fun q hq _ _ => hs.2 q hq, fun _ _ hh => hh.elim, fun _ => rfl, ?_, Nat.le_of_eq hh, hlen,rfl⟩,habi⟩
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
  simp only [stack, stackLow, code, base, text, bound, sp]
  rfl
private theorem samePath {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a := by
  have hepoch (d : Nat) (hd : d+8 ≤ 8) :
      u64At m₁ (a.epoch+d) = u64At m₂ (a.epoch+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.epoch+d+j) = addr (a.epoch+d) + addr j from BitVec.ofNat_add ..]
    exact Or.inl (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.epochFit (by omega : d+j < 8))
  have hc (d : Nat) (hd : d+8 ≤ 1928) :
      u64At m₁ (a.config+d) = u64At m₂ (a.config+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.config+d+j) = addr (a.config+d) + addr j from BitVec.ofNat_add ..]
    exact Or.inr (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.configFit (by omega : d+j < 1928))
  have epEq : epoch m₁ a = epoch m₂ a := hepoch 0 (by decide)
  have fuluEq : fulu m₁ a = fulu m₂ a := hc 96 (by decide)
  have rawEq := hc 400 (by decide)
  have countEq : count m₁ a = count m₂ a := by unfold count;rw [rawEq]
  have valEq (d : Nat) (h : d+8 ≤ 1928) : value m₁ a d = value m₂ a d := hc d h
  have sc (floor d n b : Nat) (fit : d+16*n ≤ 1928) :
      scan m₁ a floor d n b = scan m₂ a floor d n b := by
    induction n generalizing d b with
    | zero => rfl
    | succ n ih =>
      rw [scan,scan,epEq,valEq d (by omega),ih _ _ (by omega)]
  have f := forkBound a.fork
  have cap := countBound m₂ a
  constructor
  · have aux (floor d n b : Nat) (l : Log) (fit : d+16*n ≤ 1928) :
        path e₁ m₁ a floor l d n b = path e₂ m₂ a floor l d n b := by
      induction n generalizing d b with
      | zero => simp only [path,hp.1,finishLog]
      | succ n ih =>
        have agree (b : Nat) := ih (d+16) b (by omega)
        rw [path,path]
        simp only [pathBody,epEq,valEq d (by omega),agree,hp.1,finishLog]
    have later (b : Nat) : pathResume e₁ m₁ a b = pathResume e₂ m₂ a b := by
      have second (l : Log) := aux 0 16 a.fork.number b l (by omega)
      simp only [pathResume,second,pathEnd,hp.1,finishLog]
    have first (l : Log) := aux (fulu m₂ a) 408 (count m₂ a) future l (by omega)
    have eqScan := sc (fulu m₂ a) 408 (count m₂ a) future (by omega)
    simp only [trace,fuluEq,countEq,rawEq,eqScan,later,first,hp.1,finishLog]

  · have aux (floor d n b : Nat) (l : List DataAccess) (fit : d+16*n ≤ 1928) :
        items e₁ m₁ a floor l d n b = items e₂ m₂ a floor l d n b := by
      induction n generalizing d b with
      | zero => simp only [items,exitData,returnData,hp.2.2.2.2.2.1]
      | succ n ih =>
        have agree (b : Nat) := ih (d+16) b (by omega)
        rw [items,items]
        simp only [itemsBody,epEq,valEq d (by omega),agree,exitData,returnData,hp.2.2.2.2.2.1]
    have later (b : Nat) : itemsResume e₁ m₁ a b = itemsResume e₂ m₂ a b := by
      have second (l : List DataAccess) := aux 0 16 a.fork.number b l (by omega)
      simp only [itemsResume,second,itemsEnd,exitData,returnData,hp.2.2.2.2.2.1]
    have first (l : List DataAccess) := aux (fulu m₂ a) 408 (count m₂ a) future l (by omega)
    have eqScan := sc (fulu m₂ a) 408 (count m₂ a) future (by omega)
    simp only [accesses,fuluEq,countEq,rawEq,eqScan,later,first,exitData,returnData,hp.2.2.2.2.2.1]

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

abbrev ControlTrace : Prop := Lantern.Reference.NextForkEpoch.ControlTrace machine controlExecution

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
  let args : Args := ⟨.mainnet, .gloas, 0x20038, 0x20080, 0x30000⟩
  let mem : Mem := mkCodeMem base (imageBytes .gloas)
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((Regs.set default .rdi (addr args.epoch)).set .rsi (addr args.config)).set .rdx
      (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .gloas).size, fetchAt (imageBytes .gloas) (instrAt .gloas) base, bytesLoaded (imageBytes .gloas) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | decide | (decide +kernel)
  have hload : bytesLoaded (imageBytes .gloas) base mem := by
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
    · intro i hi; simp only [argsList, ComputeForkVersion.argsList, args, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 ∨ i = 2 := by change i < 3 at hi; omega
      rcases h with rfl | rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes .gloas).size)
        rw [bodySize]; bv_omega
      · change ¬(Within 0x20038 8 p ∨ Within 0x20080 1928 p)
        unfold Within
        omega
      · change ¬Within 0x30000 8 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes .gloas).size)
      rw [bodySize]; bv_omega

end Lantern.X86_64.NextForkEpoch
