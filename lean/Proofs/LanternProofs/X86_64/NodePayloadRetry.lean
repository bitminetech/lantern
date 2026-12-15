import LanternReference.NodePayloadRetry
import LanternModels.X86_64.lantern_node_payload_retryImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.NodePayloadRetry

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodePayloadRetry Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def imageBytes (_p : Preset) := lantern_node_payload_retry.bytes0
abbrev stepBound (_m : Memory) (_a : Args) : Nat := 13

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev contract := spec

private def getWord (i n : Nat) : Instr :=
  ⟨.mov .q (.reg .rax) (.mem {base := some .rsi,disp := addr i}),n⟩
private def setWord (i n : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some .rsi,disp := addr i}) (.reg .rax),n⟩

private def takeSlot : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi}),3⟩
private def compareWord (n : Val) : Instr := ⟨.bin .sub .q (.reg .rax) (.imm n),4⟩
private def increment : Instr := ⟨.bin .add .q (.reg .rax) (.imm 1),4⟩
private def putValue (v : Val) : Instr := ⟨.mov .d (.reg .rax) (.imm v),5⟩
private def branch : Instr := ⟨.jcc .ne 26,2⟩
abbrev length (_p : Preset) := 78
private theorem small (p : Preset) : length p ≤ 78 := Nat.le_refl _

def program (_p : Preset) : List (Nat × Instr × List UInt8) :=
  [(0, getWord 88 4, [0x48, 0x8b, 0x46, 0x58]),
   (4, compareWord 8, [0x48, 0x83, 0xe8, 0x8]),
   (8, branch, [0x75, 0x1a]),
   (10, putValue 7, [0xb8, 0x7, 0x0, 0x0, 0x0]),
   (15, setWord 88 4, [0x48, 0x89, 0x46, 0x58]),
   (19, takeSlot, [0x48, 0x8b, 0x7]),
   (22, increment, [0x48, 0x83, 0xc0, 0x1]),
   (26, setWord 128 7, [0x48, 0x89, 0x86, 0x80, 0x0, 0x0, 0x0]),
   (33, zeroStatus, [0x31, 0xc0]),
   (35, returnInstr, [0xc3]),
   (36, getWord 224 7, [0x48, 0x8b, 0x86, 0xe0, 0x0, 0x0, 0x0]),
   (43, compareWord 4, [0x48, 0x83, 0xe8, 0x4]),
   (47, branch, [0x75, 0x1a]),
   (49, putValue 3, [0xb8, 0x3, 0x0, 0x0, 0x0]),
   (54, setWord 224 7, [0x48, 0x89, 0x86, 0xe0, 0x0, 0x0, 0x0]),
   (61, takeSlot, [0x48, 0x8b, 0x7]),
   (64, increment, [0x48, 0x83, 0xc0, 0x1]),
   (68, setWord 128 7, [0x48, 0x89, 0x86, 0x80, 0x0, 0x0, 0x0]),
   (75, zeroStatus, [0x31, 0xc0]),
   (77, returnInstr, [0xc3])]

theorem encodingMatches (p : Preset) : (program p).flatMap (·.2.2) = (imageBytes p).data.toList := by cases p <;> decide

def instrAt (p : Preset) (offset : Nat) : Option Instr :=
  ((program p).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize (p : Preset) : (imageBytes p).size = length p := by cases p <;> decide

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (e : Env) (p : Preset) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = (imageBytes p).size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt (imageBytes p) (instrAt p) e.base
  loaded : e.loaded = bytesLoaded (imageBytes p) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image e a.preset ∧ Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m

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
  regs : ∀ g, g ≠ .rax → g ≠ .rdx → g ≠ .rcx → g ≠ .r8 → g ≠ .r10 → g ≠ .r11 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .rdx → g ≠ .rcx → g ≠ .r8 → g ≠ .r10 → g ≠ .r11 → t.regs.get g = s.regs.get g)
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
    {p : Preset} (h : Image e p) (hl : bytesLoaded (imageBytes p) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : (instrAt p) off = some i)
    (fits : off + i.len ≤ (imageBytes p).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded (imageBytes p) (instrAt p) e.base s off i hl pc hi fits (by have z := bodySize p;have := small p;omega)

private theorem codeRetAddr (e : Env) {p : Preset} (h : Image e p) (j : Nat) (hj : j < 8) :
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
    bytesLoaded (imageBytes a.preset) e.base s.mem := by
  rw [h.memory, ← ha.1.loaded]
  exact ha.2.loaded

private theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem write {a : Args} {e : Env} {m : Memory} (ha : admitted e m a)
    {old : Mem} (codeOK : bytesLoaded (imageBytes a.preset) e.base old) (p v : Nat) (hf : Fits p 8) (hv : v < 2^64)
    (allow : ∀ q, Within p 8 q → Writable a q) :
    let post := old.writeSize .q (addr p) (addr v)
    bytesLoaded (imageBytes a.preset) e.base post ∧ Write old.read p v post.read := by
  intro post
  have outside : ∀ q, ¬Within p 8 q → post.read q = old.read q :=
    writeSize_q_unchanged _ _ _ hf
  refine ⟨⟨codeOK.1,fun j => ⟨(codeOK.2 j).1,?_⟩⟩,
    ⟨⟨hv,(readLE_write8 old p (addr v) hf).trans (Nat.mod_eq_of_lt hv)⟩,outside⟩⟩
  have inCode : Lantern.Proofs.X86_64.Contract.code e (e.base + addr j.val) := by
    unfold Lantern.Proofs.X86_64.Contract.code
    rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have : j.val < (imageBytes a.preset).size := j.isLt; have := bodySize a.preset;have := small a.preset;omega)]
    exact j.isLt
  rw [outside _ (fun hw => ha.2.dataApart _ (allow _ hw) inCode)]
  exact (codeOK.2 j).2

private theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) (bytes : bytesLoaded (imageBytes a.preset) e.base s.mem)
    {op : Instr} (found : instrAt a.preset i = some op)
    (fits : i + op.len ≤ length a.preset) (ht : t = step op s)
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
    (i : Nat) (op : instrAt a.preset i = some returnInstr) (bound : i+1 ≤ length a.preset)
    (s : Cpu) {mem : Mem} (p : At e s i mem) (bytes : bytesLoaded (imageBytes a.preset) e.base mem)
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

private theorem i66Step {s : Cpu} (h : s.ms = none) :
    X86.step zeroStatus s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,zeroStatus,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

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

private theorem loadStep {s : Cpu} (i n : Nat) (h : s.ms = none) :
    step (getWord i n) s =
      (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi + addr (i)))).setRip (s.rip + addr n) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,getWord,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]

private theorem storeStep {s : Cpu} (i n : Nat) (h : s.ms = none) :
    step (setWord i n) s =
      (s.writeMem .q (s.regs.get .rsi + addr i) (s.regs.get .rax)).setRip (s.rip + addr n) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,setWord,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]

private theorem setReady {e : Env} {s : Cpu} {pc : Nat} (h : At e s pc s.mem) (v : Val) (n : Nat) :
    At e ((s.setReg .q .rax v).setRip (s.rip+addr n)) (pc+n) s.mem := by
  refine h.same (len := n) h.live rfl rfl ?_ rfl rfl
  intro g hrax _ _ _ _ _
  cases g <;> first | rfl | exact (hrax rfl).elim

private theorem writtenRax (s : Cpu) (v : Val) (n : Nat) :
    ((s.setReg .q .rax v).setRip (s.rip+addr n)).regs.get .rax = v := rfl

private theorem jump {e : Env} {s t : Cpu} {i j : Nat} {p : Preset}
    (h : At e s i s.mem) (code : bytesLoaded (imageBytes p) e.base s.mem)
    (cc : Cc) (off : Val) (ht : t = step ⟨.jcc cc off,2⟩ s)
    (P : Prop) [Decidable P] (flag : Cc.eval cc s.flags = decide P)
    (dist : addr (i+2) + off = addr j) (bound : j < length p) :
    At e t (if P then j else i+2) s.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr (i+2) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have dest : s.rip + addr 2 + off = e.base + addr j := by rw [fall,BitVec.add_assoc,dist]
  have canon : canonical (s.rip + addr 2 + off) = true := by
    rw [dest]
    exact (code.2 ⟨j,by rw [bodySize];exact bound⟩).1
  have eq : t = {s with rip := if P then e.base+addr j else e.base+addr (i+2)} := by
    rw [ht,step_jcc cc _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [dest,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem At.self {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    At e s i s.mem := by rw [h.memory];exact h

private theorem readSlot {e : Env} {s b : Cpu} {mem : Mem}
    {i : Nat} (h : At e s i mem) (hb : b = step (takeSlot) s)
    (loc v : Nat) (ptr : s.regs.get .rdi + addr 0 = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b (i+3) mem ∧ b.regs.get .rax = addr v ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have hh : step (takeSlot) s = (s.setReg .q .rax (s.mem.readSize .q
      (s.regs.get .rdi + addr 0))).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,takeSlot,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q]
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hg _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem subStep (n : Val) {s : Cpu} (h : s.ms = none) :
    X86.step (compareWord n) s =
      ((s.setFlags (Flags.sub .q (s.regs.get .rax) n s.flags)).setReg .q .rax
        (s.regs.get .rax - n)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,compareWord,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.subResult]

private theorem subWrite {e : Env} {s b : Cpu} {mem : Mem} {i : Nat} (n : Val)
    (h : At e s i mem) (hb : b = step (compareWord n) s) :
    At e b (i+4) mem ∧ Cc.eval .ne b.flags = decide (s.regs.get .rax - n ≠ 0#64) := by
  rw [hb,subStep _ h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_⟩
  · intro g hg _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Cpu.setRip,Cpu.setReg,Cpu.setFlags,Cc.eval,Flags.sub,Flags.subResult,Flags.fromResult,Value.isZero,trunc_q]
    apply Bool.eq_iff_iff.mpr; simp

private theorem incWrite {e : Env} {s b : Cpu} {mem : Mem} {i : Nat}
    (h : At e s i mem) (hb : b = step increment s) :
    At e b (i+4) mem ∧ b.regs.get .rax = s.regs.get .rax + 1#64 := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  have eq : b = ((s.setFlags (Flags.add .q (s.regs.get .rax) 1 s.flags)).setReg .q .rax
      (s.regs.get .rax + 1)).setRip (s.rip+4) := by
    simp [hb,step,increment,live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
      Cpu.writeOperand,getReg_q,trunc_q,Flags.addResult]
  rw [eq]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl⟩
  intro g hg _ _ _ _ _
  cases g <;> first | rfl | exact (hg rfl).elim

private theorem immediate {e : Env} {s b : Cpu} {mem : Mem} {i : Nat}
    (h : At e s i mem) (v : Nat) (hv : v = 7 ∨ v = 3) (hb : b = step (putValue (addr v)) s) :
    At e b (i+5) mem ∧ b.regs.get .rax = addr v := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  have eq : b = (s.setReg .d .rax (addr v)).setRip (s.rip+5) := by
    rcases hv with rfl|rfl <;>
      simp [hb,step,putValue,live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
        Cpu.writeOperand,getReg_q,trunc_q] <;> rfl
  rw [eq]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_⟩
  · intro g hg _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · rcases hv with rfl|rfl <;> rfl

private theorem arg {e : Env} {s : Cpu} {mem : Mem} {i : Nat} {a : Args} {m : Memory}
    (ha : admitted e m a) (h : At e s i mem) :
    s.regs.get .rsi = addr a.block ∧ s.regs.get .rdi = addr a.slot :=
  ⟨(h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.argValues 1 (by simp [argsList])),
   (h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.argValues 0 (by simp [argsList]))⟩

private theorem store {e : Env} {s b : Cpu} {a : Args} {m : Memory} {i : Nat}
    (he : Entry m a) (ha : admitted e m a) (h : At e s i s.mem)
    (code : bytesLoaded (imageBytes a.preset) e.base s.mem) (d n v : Nat)
    (val : s.regs.get .rax = addr v) (hv : v < 2^64) (hd : d+8 ≤ 248)
    (hb : b = step (setWord d n) s) :
    At e b (i+n) b.mem ∧ bytesLoaded (imageBytes a.preset) e.base b.mem ∧
    Write s.mem.read (a.block+d) v b.mem.read ∧
    accessOf (setWord d n) s = [⟨true,addr (a.block+d),8⟩] := by
  have ptr := (arg ha h).1
  have bm : b.mem = s.mem.writeSize .q (addr (a.block+d)) (addr v) := by
    rw [hb,storeStep _ _ h.live,ptr,val,← BitVec.ofNat_add];rfl
  obtain ⟨img,w⟩ := write ha code (a.block+d) v (fitAt he hd) hv (allow hd)
  refine ⟨?_,by rw [bm];exact img,by rw [bm];exact w,?_⟩
  · rw [hb,storeStep _ _ h.live]
    exact ⟨h.live,by rw [Cpu.setRip_rip,h.pc,BitVec.add_assoc];exact congrArg _ (BitVec.ofNat_add ..).symm,
      rfl,h.regs,h.direction,h.fp⟩
  · simp [accessOf,dataAccesses,operandAccess,setWord,Ea.addr,Ea.offset,ptr,BitVec.ofNat_add]

private theorem finish {e : Env} {s : Cpu} {a : Args} {m : Memory} {i : Nat}
    (he : Entry m a) (ha : admitted e m a) (h : At e s i s.mem)
    (code : bytesLoaded (imageBytes a.preset) e.base s.mem)
    (ok : Post m a 0 s.mem.read) (z : instrAt a.preset i = some zeroStatus)
    (ret : instrAt a.preset (i+2) = some returnInstr) (bound : i+3 ≤ length a.preset) :
    Runs e m a s [(e.base+addr i,zeroStatus),(e.base+addr (i+2),returnInstr)]
      [⟨false,e.cpu.regs.get .rsp,8⟩] := by
  obtain ⟨b,hb⟩ : ∃ b, b = step zeroStatus s := ⟨_,rfl⟩
  obtain ⟨t,v,_⟩ := i66Write h hb
  have tail := done he ha (i+2) ret bound b t code (by rw [v];exact ok)
  exact prepend ha h code z (by change i+2 ≤ _;omega) hb rfl rfl rfl (items := []) rfl tail

private def check0 (e : Env) : Log := [
    (e.base+addr 0,getWord 88 4),
    (e.base+addr 4,compareWord 8),
    (e.base+addr 8,branch)]

private def update0 (e : Env) : Log := [
    (e.base+addr 10,putValue 7),
    (e.base+addr 15,setWord 88 4),
    (e.base+addr 19,takeSlot),
    (e.base+addr 22,increment),
    (e.base+addr 26,setWord 128 7),
    (e.base+addr 33,zeroStatus),
    (e.base+addr 35,returnInstr)]

private def check10 (e : Env) : Log := [
    (e.base+addr 36,getWord 224 7),
    (e.base+addr 43,compareWord 4),
    (e.base+addr 47,branch)]

private def update10 (e : Env) : Log := [
    (e.base+addr 49,putValue 3),
    (e.base+addr 54,setWord 224 7),
    (e.base+addr 61,takeSlot),
    (e.base+addr 64,increment),
    (e.base+addr 68,setWord 128 7),
    (e.base+addr 75,zeroStatus),
    (e.base+addr 77,returnInstr)]

private def endLog (e : Env) : Log := [
    (e.base+addr 75,zeroStatus),
    (e.base+addr 77,returnInstr)]

private def retryData (e : Env) (a : Args) (d : Nat) : List DataAccess :=
  [⟨true,addr (a.block+d),8⟩,⟨false,addr a.slot,8⟩,⟨true,addr (a.block+128),8⟩,
   ⟨false,e.cpu.regs.get .rsp,8⟩]

private def envelopeLog (e : Env) (a : Args) :=
  check10 e ++ if a.envelope = 4 then update10 e else endLog e

private def envelopeAccess (e : Env) (a : Args) : List DataAccess :=
  ⟨false,addr (a.block+224),8⟩ ::
    if a.envelope = 4 then retryData e a 224 else [⟨false,e.cpu.regs.get .rsp,8⟩]

def trace (e : Env) (_m : Memory) (a : Args) :=
  check0 e ++ if a.status = 8 then update0 e else envelopeLog e a

def accesses (e : Env) (_m : Memory) (a : Args) : List DataAccess :=
  ⟨false,addr (a.block+88),8⟩ ::
    if a.status = 8 then retryData e a 88 else envelopeAccess e a

private theorem publish0 {e : Env} {s : Cpu} {a : Args} {m : Memory}
    (he : Entry m a) (ha : admitted e m a) (h : At e s 10 s.mem)
    (code : bytesLoaded (imageBytes a.preset) e.base s.mem) (mem : s.mem.read = m)
    (chosen : ref m a = some (88,7,nextSlot m a)) :
    Runs e m a s (update0 e) (retryData e a 88) := by
  obtain ⟨t,et⟩ : ∃ t, t = step (putValue (addr 7)) s := ⟨_,rfl⟩
  obtain ⟨ht,val⟩ := immediate h 7 (by decide) et
  obtain ⟨b,eb⟩ : ∃ b, b = step (setWord 88 4) t := ⟨_,rfl⟩
  have img : bytesLoaded (imageBytes a.preset) e.base t.mem := ht.memory.symm ▸ code
  obtain ⟨hb,loaded,w,acc1⟩ := store he ha ht.self img 88 4 7 val (by decide) (by decide) eb
  have w' : Write m (a.block+88) 7 b.mem.read := by rw [ht.memory,mem] at w;exact w
  obtain ⟨c,ec⟩ : ∃ c, c = step takeSlot b := ⟨_,rfl⟩
  have ptr := (arg ha hb).2
  obtain ⟨hc,word,_⟩ := readSlot hb ec a.slot (u64At m a.slot) (by rw [ptr];exact BitVec.add_zero _)
    he.slotFit (slotPreserved he (by decide) w')
  have acc2 : accessOf takeSlot b = [⟨false,addr a.slot,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,takeSlot,Ea.addr,Ea.offset,ptr]
  obtain ⟨z,ez⟩ : ∃ z, z = step increment c := ⟨_,rfl⟩
  obtain ⟨hz,inc⟩ := incWrite hc ez
  rw [word,retryEq] at inc
  obtain ⟨y,ey⟩ : ∃ y, y = step (setWord 128 7) z := ⟨_,rfl⟩
  have img' : bytesLoaded (imageBytes a.preset) e.base z.mem := hz.memory.symm ▸ loaded
  obtain ⟨hy,bytes,w2,acc4⟩ := store he ha hz.self img' 128 7 (nextSlot m a).toNat
    inc (nextSlot m a).toBitVec.isLt (by decide) ey
  rw [hz.memory] at w2
  refine prepend ha h code (i := 10) (op := putValue 7) (by cases a.preset <;> decide) (by unfold length;decide)
    et rfl rfl rfl (items := []) rfl ?_
  refine prepend ha ht img (i := 15) (op := setWord 88 4) (by cases a.preset <;> decide) (by unfold length;decide)
    eb rfl rfl rfl acc1 ?_
  refine prepend ha hb loaded (i := 19) (op := takeSlot) (by cases a.preset <;> decide) (by unfold length;decide)
    ec rfl rfl rfl acc2 ?_
  refine prepend ha hc (hc.memory.symm ▸ loaded) (i := 22) (op := increment) (by cases a.preset <;> decide) (by unfold length;decide)
    ez rfl rfl rfl (items := []) rfl ?_
  refine prepend ha hz img' (i := 26) (op := setWord 128 7) (by cases a.preset <;> decide) (by unfold length;decide)
    ey rfl rfl rfl acc4 ?_
  exact finish (i := 33) he ha hy bytes (updated he (by decide) chosen w' w2)
    (by cases a.preset <;> decide) (by cases a.preset <;> decide) (by unfold length;decide)

private theorem publish10 {e : Env} {s : Cpu} {a : Args} {m : Memory}
    (he : Entry m a) (ha : admitted e m a) (h : At e s 49 s.mem)
    (code : bytesLoaded (imageBytes a.preset) e.base s.mem) (mem : s.mem.read = m)
    (chosen : ref m a = some (224,3,nextSlot m a)) :
    Runs e m a s (update10 e) (retryData e a 224) := by
  obtain ⟨t,et⟩ : ∃ t, t = step (putValue (addr 3)) s := ⟨_,rfl⟩
  obtain ⟨ht,val⟩ := immediate h 3 (by decide) et
  obtain ⟨b,eb⟩ : ∃ b, b = step (setWord 224 7) t := ⟨_,rfl⟩
  have img : bytesLoaded (imageBytes a.preset) e.base t.mem := ht.memory.symm ▸ code
  obtain ⟨hb,loaded,w,acc1⟩ := store he ha ht.self img 224 7 3 val (by decide) (by decide) eb
  have w' : Write m (a.block+224) 3 b.mem.read := by rw [ht.memory,mem] at w;exact w
  obtain ⟨c,ec⟩ : ∃ c, c = step takeSlot b := ⟨_,rfl⟩
  have ptr := (arg ha hb).2
  obtain ⟨hc,word,_⟩ := readSlot hb ec a.slot (u64At m a.slot) (by rw [ptr];exact BitVec.add_zero _)
    he.slotFit (slotPreserved he (by decide) w')
  have acc2 : accessOf takeSlot b = [⟨false,addr a.slot,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,takeSlot,Ea.addr,Ea.offset,ptr]
  obtain ⟨z,ez⟩ : ∃ z, z = step increment c := ⟨_,rfl⟩
  obtain ⟨hz,inc⟩ := incWrite hc ez
  rw [word,retryEq] at inc
  obtain ⟨y,ey⟩ : ∃ y, y = step (setWord 128 7) z := ⟨_,rfl⟩
  have img' : bytesLoaded (imageBytes a.preset) e.base z.mem := hz.memory.symm ▸ loaded
  obtain ⟨hy,bytes,w2,acc4⟩ := store he ha hz.self img' 128 7 (nextSlot m a).toNat
    inc (nextSlot m a).toBitVec.isLt (by decide) ey
  rw [hz.memory] at w2
  refine prepend ha h code (i := 49) (op := putValue 3) (by cases a.preset <;> decide) (by unfold length;decide)
    et rfl rfl rfl (items := []) rfl ?_
  refine prepend ha ht img (i := 54) (op := setWord 224 7) (by cases a.preset <;> decide) (by unfold length;decide)
    eb rfl rfl rfl acc1 ?_
  refine prepend ha hb loaded (i := 61) (op := takeSlot) (by cases a.preset <;> decide) (by unfold length;decide)
    ec rfl rfl rfl acc2 ?_
  refine prepend ha hc (hc.memory.symm ▸ loaded) (i := 64) (op := increment) (by cases a.preset <;> decide) (by unfold length;decide)
    ez rfl rfl rfl (items := []) rfl ?_
  refine prepend ha hz img' (i := 68) (op := setWord 128 7) (by cases a.preset <;> decide) (by unfold length;decide)
    ey rfl rfl rfl acc4 ?_
  exact finish (i := 75) he ha hy bytes (updated he (by decide) chosen w' w2)
    (by cases a.preset <;> decide) (by cases a.preset <;> decide) (by unfold length;decide)

private theorem stage10 {e : Env} {s : Cpu} {a : Args} {m : Memory}
    (he : Entry m a) (ha : admitted e m a) (hb : a.status ≠ 8) (h : At e s 36 s.mem)
    (code : bytesLoaded (imageBytes a.preset) e.base s.mem) (mem : s.mem.read = m) :
    Runs e m a s (envelopeLog e a) (envelopeAccess e a) := by
  have ptr := (arg ha h).1
  have val : s.mem.readSize .q (s.regs.get .rsi + addr 224) = addr a.envelope := by
    rw [ptr,← BitVec.ofNat_add,readSize_q_eq_ofNat_u64At _ m _ (congrFun mem)
      (fitAt he (by decide)),he.envelopeEq]
  obtain ⟨t,et⟩ : ∃ t, t = step (getWord 224 7) s := ⟨_,rfl⟩
  have st : t = (s.setReg .q .rax (addr a.envelope)).setRip (s.rip+addr 7) := by
    rw [et,loadStep _ _ h.live,val]
  have ht : At e t 43 s.mem := by rw [st];exact setReady h _ 7
  have vt : t.regs.get .rax = addr a.envelope := by rw [st];exact writtenRax _ _ 7
  have access : accessOf (getWord 224 7) s = [⟨false,addr (a.block+224),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,getWord,Ea.addr,Ea.offset,ptr,BitVec.ofNat_add]
  obtain ⟨b,eb⟩ : ∃ b, b = step (compareWord 4) t := ⟨_,rfl⟩
  obtain ⟨bh,flag⟩ := subWrite _ ht eb
  have test : Cc.eval .ne b.flags = decide (a.envelope ≠ 4) := by
    rw [flag,vt]
    exact decide_eq_decide.mpr (not_congr (envelopeEq he))
  obtain ⟨c,ec⟩ : ∃ c, c = step branch b := ⟨_,rfl⟩
  have img : bytesLoaded (imageBytes a.preset) e.base b.mem := bh.memory.symm ▸ code
  obtain ⟨hc,_⟩ := jump (j := 75) bh.self img .ne 26 ec (a.envelope ≠ 4) test rfl (by unfold length;decide)
  have cm := hc.memory.trans bh.memory
  have img' : bytesLoaded (imageBytes a.preset) e.base c.mem := cm.symm ▸ code
  refine prepend ha h code (i := 36) (op := getWord 224 7) (by cases a.preset <;> decide) (by unfold length;decide)
    et rfl rfl rfl access ?_
  refine prepend ha ht (ht.memory.symm ▸ code) (i := 43) (op := compareWord 4) (by cases a.preset <;> decide) (by unfold length;decide)
    eb rfl rfl rfl (items := []) rfl ?_
  refine prepend ha bh img (i := 47) (op := branch) (by cases a.preset <;> decide) (by unfold length;decide)
    ec rfl rfl rfl (items := []) rfl ?_
  have memory : c.mem.read = m := by rw [cm,mem]
  change Runs e m a c (if a.envelope = 4 then update10 e else endLog e)
    (if a.envelope = 4 then retryData e a 224 else [⟨false,e.cpu.regs.get .rsp,8⟩])
  by_cases hit : a.envelope = 4
  · simp only [hit,ne_eq,not_true_eq_false,ite_false,ite_true] at hc ⊢
    exact publish10 he ha hc.self img' memory (by rw [casesEq he,ite_eq_right hb,ite_eq_left hit])
  · simp only [ne_eq,ite_eq_left hit,ite_eq_right hit] at hc ⊢

    exact finish (i := 75) he ha hc.self img' (by rw [memory];exact unchanged he hb hit)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide) (by unfold length;decide)

private theorem stage0 {e : Env} {s : Cpu} {a : Args} {m : Memory}
    (he : Entry m a) (ha : admitted e m a) (h : At e s 0 s.mem)
    (code : bytesLoaded (imageBytes a.preset) e.base s.mem) (mem : s.mem.read = m) :
    Runs e m a s (trace e m a) (accesses e m a) := by
  have ptr := (arg ha h).1
  have val : s.mem.readSize .q (s.regs.get .rsi + addr 88) = addr a.status := by
    rw [ptr,← BitVec.ofNat_add,readSize_q_eq_ofNat_u64At _ m _ (congrFun mem)
      (fitAt he (by decide)),he.statusEq]
  obtain ⟨t,et⟩ : ∃ t, t = step (getWord 88 4) s := ⟨_,rfl⟩
  have st : t = (s.setReg .q .rax (addr a.status)).setRip (s.rip+addr 4) := by
    rw [et,loadStep _ _ h.live,val]
  have ht : At e t 4 s.mem := by rw [st];exact setReady h _ 4
  have vt : t.regs.get .rax = addr a.status := by rw [st];exact writtenRax _ _ 4
  have access : accessOf (getWord 88 4) s = [⟨false,addr (a.block+88),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,getWord,Ea.addr,Ea.offset,ptr,BitVec.ofNat_add]
  obtain ⟨b,eb⟩ : ∃ b, b = step (compareWord 8) t := ⟨_,rfl⟩
  obtain ⟨bh,flag⟩ := subWrite _ ht eb
  have test : Cc.eval .ne b.flags = decide (a.status ≠ 8) := by
    rw [flag,vt]
    exact decide_eq_decide.mpr (not_congr (blockEq he))
  obtain ⟨c,ec⟩ : ∃ c, c = step branch b := ⟨_,rfl⟩
  have img : bytesLoaded (imageBytes a.preset) e.base b.mem := bh.memory.symm ▸ code
  obtain ⟨hc,_⟩ := jump (j := 36) bh.self img .ne 26 ec (a.status ≠ 8) test rfl (by unfold length;decide)
  have cm := hc.memory.trans bh.memory
  have img' : bytesLoaded (imageBytes a.preset) e.base c.mem := cm.symm ▸ code
  refine prepend ha h code (i := 0) (op := getWord 88 4) (by cases a.preset <;> decide) (by unfold length;decide)
    et rfl rfl rfl access ?_
  refine prepend ha ht (ht.memory.symm ▸ code) (i := 4) (op := compareWord 8) (by cases a.preset <;> decide) (by unfold length;decide)
    eb rfl rfl rfl (items := []) rfl ?_
  refine prepend ha bh img (i := 8) (op := branch) (by cases a.preset <;> decide) (by unfold length;decide)
    ec rfl rfl rfl (items := []) rfl ?_
  have memory : c.mem.read = m := by rw [cm,mem]
  change Runs e m a c (if a.status = 8 then update0 e else envelopeLog e a)
    (if a.status = 8 then retryData e a 88 else envelopeAccess e a)
  by_cases hit : a.status = 8
  · simp only [hit,ne_eq,not_true_eq_false,ite_false,ite_true] at hc ⊢
    exact publish0 he ha hc.self img' memory (by rw [casesEq he,ite_eq_left hit])
  · simp only [ne_eq,ite_eq_left hit,ite_eq_right hit] at hc ⊢

    exact stage10 he ha hit hc.self img' memory

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset];exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  have code : bytesLoaded (imageBytes a.preset) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  have mem : e.cpu.mem.read = m := funext ha.2.memory
  exact stage0 he ha H0 code mem

private theorem fieldWithin {p n off i : Nat} (hf : Fits p n) (ho : off + 8 ≤ n) (hi : i < 8) :
    Within p n (addr (p + off) + addr i) := by
  have hin : off + i < n := by omega
  simpa only [← BitVec.ofNat_add, Nat.add_assoc] using within_of_add hf hin

private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e a.preset) (he : Entry m a) (hacc : accessList obs = accesses e m a)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then contract.writable m a q else contract.readable m a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hraw := (List.mem_filter.mp hx).1
  clear hx hq

  by_cases hb : a.status = 8
  · simp only [accesses,envelopeAccess,retryData,hb,ite_true,ite_false,List.mem_cons,List.not_mem_nil,or_false] at hraw
    rcases hraw with rfl | rfl | rfl | rfl | rfl
    · rw [← hwrite]
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
      exact Or.inr (fieldWithin he.blockFit (by decide : 88+8 ≤ 248) (List.mem_range.mp hj))
    · rw [← hwrite]
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
      exact fieldWithin he.blockFit (by decide : 88+8 ≤ 248) (List.mem_range.mp hj)
    · rw [← hwrite]
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
      exact Or.inl (within_of_add he.slotFit (List.mem_range.mp hj))
    · rw [← hwrite]
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
      exact fieldWithin he.blockFit (by decide : 128+8 ≤ 248) (List.mem_range.mp hj)
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
      have hstack := codeRetAddr e him j (List.mem_range.mp hj)
      simp [hstack] at outside
  · by_cases hen : a.envelope = 4
    · simp only [accesses,envelopeAccess,retryData,hb,hen,ite_true,ite_false,List.mem_cons,List.not_mem_nil,or_false] at hraw
      rcases hraw with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [← hwrite]
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
        exact Or.inr (fieldWithin he.blockFit (by decide : 88+8 ≤ 248) (List.mem_range.mp hj))
      · rw [← hwrite]
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
        exact Or.inr (fieldWithin he.blockFit (by decide : 224+8 ≤ 248) (List.mem_range.mp hj))
      · rw [← hwrite]
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
        exact fieldWithin he.blockFit (by decide : 224+8 ≤ 248) (List.mem_range.mp hj)
      · rw [← hwrite]
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
        exact Or.inl (within_of_add he.slotFit (List.mem_range.mp hj))
      · rw [← hwrite]
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
        exact fieldWithin he.blockFit (by decide : 128+8 ≤ 248) (List.mem_range.mp hj)
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
        have hstack := codeRetAddr e him j (List.mem_range.mp hj)
        simp [hstack] at outside
    · simp only [accesses,envelopeAccess,retryData,hb,hen,ite_true,ite_false,List.mem_cons,List.not_mem_nil,or_false] at hraw
      rcases hraw with rfl | rfl | rfl
      · rw [← hwrite]
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
        exact Or.inr (fieldWithin he.blockFit (by decide : 88+8 ≤ 248) (List.mem_range.mp hj))
      · rw [← hwrite]
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
        exact Or.inr (fieldWithin he.blockFit (by decide : 224+8 ≤ 248) (List.mem_range.mp hj))
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
        have hstack := codeRetAddr e him j (List.mem_range.mp hj)
        simp [hstack] at outside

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
  · unfold trace envelopeLog
    split <;> first | (split <;> simp [check0,check10,update0,update10,endLog,stepBound])
                    | simp [check0,update0,stepBound]
  · simp [trace,check0,observe]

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
  have ok : Post m a (project e f tr).status (project e f tr).after := hs
  refine ⟨⟨ok.1,fun q hq => Or.inl (w q hq),fun q hq => Or.inl (r q hq),
    fun q hq _ _ => ok.2 q hq, fun bad _ _ => (bad ok.1.1).elim, fun _ => rfl, ?_, Nat.le_of_eq hh, hlen,rfl⟩,habi⟩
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
    (_he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (_hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a := by
  simp only [trace,accesses,envelopeLog,envelopeAccess,check0,check10,update0,update10,endLog,retryData,hp.1,hp.2.2.2.2.2.1,and_self]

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

abbrev ControlTrace : Prop := Lantern.Reference.NodePayloadRetry.ControlTrace machine controlExecution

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
  let args : Args := ⟨.minimal, 0x20038, 0x30000, 0, 0⟩
  let mem : Mem := mkCodeMem base (imageBytes .minimal)
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((Regs.set default .rdi (addr args.slot)).set .rsi (addr args.block)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .minimal).size, fetchAt (imageBytes .minimal) (instrAt .minimal) base, bytesLoaded (imageBytes .minimal) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (decide +kernel)
  have hload : bytesLoaded (imageBytes .minimal) base mem := by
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
      rcases hi with rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
      rcases h with rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
        rw [bodySize,show length .minimal = 78 from rfl]; bv_omega
      · change ¬(Within 0x20038 8 p ∨ Within 0x30000 248 p)
        unfold Within
        omega
      · change ¬Within 0x30000 248 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 248 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
      rw [bodySize,show length .minimal = 78 from rfl]; bv_omega

end Lantern.X86_64.NodePayloadRetry
