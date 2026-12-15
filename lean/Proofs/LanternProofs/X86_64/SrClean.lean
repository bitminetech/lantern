import LanternReference.GetMaxPayloadGasLimit
import LanternReference.SrClean
import LanternModels.X86_64.lantern_sr_cleanImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.SrClean

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SrClean Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 750000
set_option maxRecDepth 8192

private abbrev contract := spec


abbrev imageBytes := lantern_sr_clean.bytes0

abbrev stepBound (_ : Memory) (a : Args) : Nat := 8*a.leaves + 8*bitmapWords a.leaves + 18



private def readCap : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rdi }), 3⟩
private def lastCmp : Instr := ⟨.bin .cmp .q (.reg .r8) (.imm 1), 4⟩
private def lastJump : Instr := ⟨.jcc .be 20, 2⟩
private def roundUp : Instr := ⟨.lea .q .r9 { base := some .r8, disp := 63 }, 4⟩
private def div64 : Instr := ⟨.shift .shr .q (.reg .r9) (.imm8 6), 4⟩
private def accum : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r9), 3⟩
private def roundPair : Instr := ⟨.bin .add .q (.reg .r8) (.imm 1), 4⟩
private def div2 : Instr := ⟨.shift .shr .q (.reg .r8) (.imm8 1), 3⟩
private def again : Instr := ⟨.jmp (.rel (-26)), 2⟩
private def top : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r8), 3⟩
private def clearCount : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.imm 0), 7⟩
private def clearOld : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.imm 0), 7⟩
private def testCount : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
private def finished : Instr := ⟨.jcc .e 17, 2⟩
private def clearWord : Instr := ⟨.mov .q (.mem { base := some .rcx }) (.imm 0), 7⟩
private def advancePtr : Instr := ⟨.bin .add .q (.reg .rcx) (.imm 8), 4⟩
private def decrease : Instr := ⟨.bin .sub .q (.reg .rax) (.imm 1), 4⟩
private def nextWord : Instr := ⟨.jmp (.rel (-22)), 2⟩
private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

def program : List (Nat × Instr × List UInt8) :=
  [(0, readCap, [0x4c, 0x8b, 0x07]),
   (3, zeroStatus, [0x31, 0xc0]),
   (5, lastCmp, [0x49, 0x83, 0xf8, 0x01]),
   (9, lastJump, [0x76, 0x14]),
   (11, roundUp, [0x4d, 0x8d, 0x48, 0x3f]),
   (15, div64, [0x49, 0xc1, 0xe9, 0x06]),
   (19, accum, [0x4c, 0x01, 0xc8]),
   (22, roundPair, [0x49, 0x83, 0xc0, 0x01]),
   (26, div2, [0x49, 0xd1, 0xe8]),
   (29, again, [0xeb, 0xe6]),
   (31, top, [0x4c, 0x01, 0xc0]),
   (34, clearCount, [0x48, 0xc7, 0x06, 0x00, 0x00, 0x00, 0x00]),
   (41, clearOld, [0x48, 0xc7, 0x02, 0x00, 0x00, 0x00, 0x00]),
   (48, testCount, [0x48, 0x85, 0xc0]),
   (51, finished, [0x74, 0x11]),
   (53, clearWord, [0x48, 0xc7, 0x01, 0x00, 0x00, 0x00, 0x00]),
   (60, advancePtr, [0x48, 0x83, 0xc1, 0x08]),
   (64, decrease, [0x48, 0x83, 0xe8, 0x01]),
   (68, nextWord, [0xeb, 0xea]),
   (70, returnInstr, [0xc3])]

theorem encodingMatches : (program).flatMap (·.2.2) = (imageBytes).data.toList := by decide

def instrAt (offset : Nat) : Option Instr :=
  ((program).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize : (imageBytes).size = 71 := by decide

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
  regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rcx → g ≠ .r8 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rcx → g ≠ .r8 → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd he8 => (regs g hg hc hd he8).trans (h.regs g hg hc hd he8),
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
    (h : Image e) (hl : bytesLoaded (imageBytes) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : (instrAt) off = some i)
    (fits : off + i.len ≤ (imageBytes).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded (imageBytes) (instrAt) e.base s off i hl pc hi fits (by have := bodySize; omega)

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

private theorem codeRetAddr (e : Env) (h : Image e) (j : Nat) (hj : j < 8) :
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
    bytesLoaded imageBytes e.base s.mem := by
  rw [h.memory, ← ha.1.loaded]
  exact ha.2.loaded

private theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide)


private theorem write {a : Args} {e : Env} {m : Memory} (ha : admitted e m a)
    {old : Mem} (codeOK : bytesLoaded imageBytes e.base old) (p v : Nat) (hf : Fits p 8) (hv : v < 2^64)
    (allow : ∀ q, Within p 8 q → Writable a q) :
    let post := old.writeSize .q (addr p) (addr v)
    bytesLoaded imageBytes e.base post ∧ Write old.read p v post.read := by
  intro post
  have outside : ∀ q, ¬Within p 8 q → post.read q = old.read q :=
    writeSize_q_unchanged _ _ _ hf
  refine ⟨⟨codeOK.1,fun j => ⟨(codeOK.2 j).1,?_⟩⟩,
    ⟨⟨hv,(readLE_write8 old p (addr v) hf).trans (Nat.mod_eq_of_lt hv)⟩,outside⟩⟩
  have inCode : code e (e.base + addr j.val) := by
    unfold code
    rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have : j.val < imageBytes.size := j.isLt; have := bodySize; omega)]
    exact j.isLt
  rw [outside _ (fun hw => ha.2.dataApart _ (allow _ hw) inCode)]
  exact (codeOK.2 j).2

private theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) (bytes : bytesLoaded imageBytes e.base s.mem)
    {op : Instr} (found : instrAt i = some op)
    (fits : i + op.len ≤ 71) (ht : t = step op s)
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
    (i : Nat) (op : instrAt i = some returnInstr) (bound : i+1 ≤ 71)
    (s : Cpu) {mem : Mem} (p : At e s i mem) (bytes : bytesLoaded imageBytes e.base mem)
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
    have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .r9 ∧ g ≠ .rcx ∧ g ≠ .r8 := by
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (gf g hr.1).trans (p.regs g hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2)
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

private theorem zeroed {e : Env} {s b : Cpu} {mem : Mem} {i : Nat}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = 0 := by
  obtain ⟨l,m,pc,df,v,g⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i34 s h.live
  rw [hb]
  exact ⟨h.same (len := 2) l pc m (fun x hx _ _ _ => g x hx) df (zeroFP h.live),v⟩


private theorem readCapStep {s : Cpu} (h : s.ms = none) :
    X86.step readCap s = (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rdi))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,readCap,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]

private theorem lastCmpStep {s : Cpu} (h : s.ms = none) :
    X86.step lastCmp s = (s.setFlags (Flags.sub .q (s.regs.get .r8) 1 s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,lastCmp,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem roundUpStep {s : Cpu} (h : s.ms = none) :
    X86.step roundUp s = (s.setReg .q .r9 (s.regs.get .r8 + 63)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,roundUp,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem accumStep {s : Cpu} (h : s.ms = none) :
    X86.step accum s = ((s.setFlags (Flags.add .q (s.regs.get .rax) (s.regs.get .r9) s.flags)).setReg .q .rax (s.regs.get .rax + (s.regs.get .r9))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,accum,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem roundPairStep {s : Cpu} (h : s.ms = none) :
    X86.step roundPair s = ((s.setFlags (Flags.add .q (s.regs.get .r8) 1 s.flags)).setReg .q .r8 (s.regs.get .r8 + 1)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,roundPair,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem topStep {s : Cpu} (h : s.ms = none) :
    X86.step top s = ((s.setFlags (Flags.add .q (s.regs.get .rax) (s.regs.get .r8) s.flags)).setReg .q .rax (s.regs.get .rax + (s.regs.get .r8))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,top,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem advancePtrStep {s : Cpu} (h : s.ms = none) :
    X86.step advancePtr s = ((s.setFlags (Flags.add .q (s.regs.get .rcx) 8 s.flags)).setReg .q .rcx (s.regs.get .rcx + 8)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,advancePtr,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem decreaseStep {s : Cpu} (h : s.ms = none) :
    X86.step decrease s = ((s.setFlags (Flags.sub .q (s.regs.get .rax) 1 s.flags)).setReg .q .rax (s.regs.get .rax - 1)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,decrease,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem clearCountStep {s : Cpu} (h : s.ms = none) :
    X86.step clearCount s = (s.writeMem .q (s.regs.get .rsi) 0).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,clearCount,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem clearOldStep {s : Cpu} (h : s.ms = none) :
    X86.step clearOld s = (s.writeMem .q (s.regs.get .rdx) 0).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,clearOld,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem clearWordStep {s : Cpu} (h : s.ms = none) :
    X86.step clearWord s = (s.writeMem .q (s.regs.get .rcx) 0).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,clearWord,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem back29 {e : Env} {s t : Cpu}
    {mem : Mem} (codeOK : bytesLoaded imageBytes e.base mem) (h : At e s 29 mem) (ht : t = step again s) :
    At e t 5 mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-26) = e.base + addr 5 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-26)) = true := by
    rw [jump]
    exact (codeOK.2 ⟨5,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,again,step_jmp_rel (-26) live canon]
  refine ⟨⟨h.live,jump,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp


private theorem back68 {e : Env} {s t : Cpu}
    {mem : Mem} (codeOK : bytesLoaded imageBytes e.base mem) (h : At e s 68 mem) (ht : t = step nextWord s) :
    At e t 48 mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-22) = e.base + addr 48 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-22)) = true := by
    rw [jump]
    exact (codeOK.2 ⟨48,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,nextWord,step_jmp_rel (-22) live canon]
  refine ⟨⟨h.live,jump,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp


private theorem compare5 {e : Env} {mem : Mem} (codeOK : bytesLoaded imageBytes e.base mem)
    (n : Nat) (bound : n < 2^64) (s b t : Cpu) (h : At e s 5 mem) (ix : s.regs.get .r8 = addr n)
    (hb : b = step lastCmp s) (ht : t = step lastJump b) :
    At e b 9 mem ∧ At e t (if n < 2 then 31 else 11) mem ∧ t.regs = s.regs := by
  have B : At e b 9 mem := by
    rw [hb,lastCmpStep h.live]
    exact h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ => rfl) rfl rfl
  have flag : Cc.be.eval b.flags = decide (n < 2) := by
    rw [hb,lastCmpStep h.live]
    change (Cc.b.eval (Flags.sub .q _ _ _) || Cc.e.eval (Flags.sub .q _ _ _)) = _
    rw [ccBelow,cc_eq,ix]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,decide_eq_true_eq,BitVec.lt_def,← BitVec.toNat_inj,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt bound, show (1 : Val).toNat = 1 from rfl]
    omega
  have fall : b.rip + addr 2 = e.base + addr 11 := by rw [B.pc,BitVec.add_assoc]; rfl
  have jump : b.rip + addr 2 + 20 = e.base + addr 31 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (b.rip + addr 2 + 20) = true := by
    rw [jump]
    exact (codeOK.2 ⟨31,by rw [bodySize]; decide⟩).1
  have eq : t = {b with rip := if n < 2 then e.base+addr 31 else e.base+addr 11} := by
    rw [ht,lastJump,step_jcc .be _ B.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  have T : At e t (if n < 2 then 31 else 11) mem := by
    rw [eq]
    refine ⟨B.live,?_,B.memory,B.regs,B.direction,?_⟩
    · split <;> rfl
    · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
      exact B.fp
  refine ⟨B,T,?_⟩
  rw [eq,hb,lastCmpStep h.live];rfl

private theorem compare48 {e : Env} {mem : Mem} (codeOK : bytesLoaded imageBytes e.base mem)
    (n : Nat) (bound : n < 2^64) (s b t : Cpu) (h : At e s 48 mem) (ix : s.regs.get .rax = addr n)
    (hb : b = step testCount s) (ht : t = step finished b) :
    At e b 51 mem ∧ At e t (if n = 0 then 70 else 53) mem ∧ t.regs = s.regs := by
  have testCountStep := step_test_reg_reg .q .rax .rax (s := s) (len := 3) (show Live s from h.live)
  change step testCount s = _ at testCountStep
  have B : At e b 51 mem := by
    rw [hb,testCountStep]
    exact h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ => rfl) rfl rfl
  have flag : Cc.e.eval b.flags = decide (n = 0) := by
    rw [hb,testCountStep]
    simp only [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,getReg_q,trunc_q,BitVec.and_self,ix]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,decide_eq_true_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
    rfl
  have fall : b.rip + addr 2 = e.base + addr 53 := by rw [B.pc,BitVec.add_assoc]; rfl
  have jump : b.rip + addr 2 + 17 = e.base + addr 70 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (b.rip + addr 2 + 17) = true := by
    rw [jump]
    exact (codeOK.2 ⟨70,by rw [bodySize]; decide⟩).1
  have eq : t = {b with rip := if n = 0 then e.base+addr 70 else e.base+addr 53} := by
    rw [ht,finished,step_jcc .e _ B.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  have T : At e t (if n = 0 then 70 else 53) mem := by
    rw [eq]
    refine ⟨B.live,?_,B.memory,B.regs,B.direction,?_⟩
    · split <;> rfl
    · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
      exact B.fp
  refine ⟨B,T,?_⟩
  rw [eq,hb,testCountStep]

private def clearLog (e : Env) : Nat → Log
  | 0 => [(e.base+addr 48,testCount), (e.base+addr 51,finished), (e.base+addr 70,returnInstr)]
  | n+1 => (e.base+addr 48,testCount) :: (e.base+addr 51,finished) :: (e.base+addr 53,clearWord) :: (e.base+addr 60,advancePtr) :: (e.base+addr 64,decrease) :: (e.base+addr 68,nextWord) :: clearLog e n

private def clearData (e : Env) (a : Args) : Nat → Nat → List DataAccess
  | _,0 => [⟨false,e.cpu.regs.get .rsp,8⟩]
  | j,n+1 => ⟨true,addr (atWord a j),8⟩ :: clearData e a (j+1) n

private def levels (e : Env) (a : Args) (n : Nat) : Log :=
  (e.base+addr 5,lastCmp) :: (e.base+addr 9,lastJump) ::
    (if n < 2 then (e.base+addr 31,top) :: (e.base+addr 34,clearCount) :: (e.base+addr 41,clearOld) :: clearLog e (bitmapWords a.leaves)
     else (e.base+addr 11,roundUp) :: (e.base+addr 15,div64) :: (e.base+addr 19,accum) :: (e.base+addr 22,roundPair) :: (e.base+addr 26,div2) :: (e.base+addr 29,again) :: levels e a ((n+1)/2))
termination_by n
decreasing_by omega

private def writes (e : Env) (a : Args) :=
  (⟨true,addr a.count,8⟩ : DataAccess) :: ⟨true,addr a.old,8⟩ :: clearData e a 0 (bitmapWords a.leaves)


private theorem clear {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (n j : Nat) (total : j+n = bitmapWords a.leaves)
    (s : Cpu) (mem : Mem) (h : At e s 48 mem) (codeOK : bytesLoaded imageBytes e.base mem)
    (len : s.regs.get .rax = addr n) (ptr : s.regs.get .rcx = addr (atWord a j))
    (cleared : Cleared m a j mem.read) :
    Runs e m a s (clearLog e n) (clearData e a j n) := by
  induction n generalizing j s mem with
  | _ =>
    have bound := wordBound he
    obtain ⟨b,hb⟩ : ∃ b, b = step testCount s := ⟨_,rfl⟩
    obtain ⟨c,hc⟩ : ∃ c, c = step finished b := ⟨_,rfl⟩
    obtain ⟨B,C,regs⟩ := compare48 codeOK _ (by omega) s b c h len hb hc
    rw [clearLog,clearData]
    first
    | (simp only [ite_true] at C
       have post : Post m a (c.regs.get .rax).toNat mem.read := by
         rw [regs,len]
         rw [Nat.add_zero] at total
         rw [total] at cleared
         exact ⟨cleared.done he,cleared.frame⟩
       have last := done he ha 70 rfl (by decide) c C codeOK post
       have rest51 := prepend ha B ((B.memory.symm ▸ codeOK)) rfl (by decide) hc rfl rfl rfl (items := []) rfl last
       have rest48 := prepend ha h ((h.memory.symm ▸ codeOK)) rfl (by decide) hb rfl rfl rfl (items := []) rfl rest51
       exact rest48)
    | (rename_i n ih
       simp only [Nat.succ_ne_zero,ite_false] at C
       have lt : j < bitmapWords a.leaves := by omega
       obtain ⟨codeD,w⟩ := write ha codeOK (atWord a j) 0 (fitsWord he lt) (by decide) (allowWord lt)
       let post := mem.writeSize .q (addr (atWord a j)) (addr 0)
       obtain ⟨d,hd⟩ : ∃ d, d = step clearWord c := ⟨_,rfl⟩
       obtain ⟨f,hf⟩ : ∃ f, f = step advancePtr d := ⟨_,rfl⟩
       obtain ⟨g,hg⟩ : ∃ g, g = step decrease f := ⟨_,rfl⟩
       obtain ⟨t,ht⟩ : ∃ t, t = step nextWord g := ⟨_,rfl⟩

       have loc : c.regs.get .rcx = addr (atWord a j) := by rw [regs,ptr]
       have D : At e d 60 post := by
         rw [hd,clearWordStep C.live]
         refine ⟨C.live,?_,?_,C.regs,C.direction,C.fp⟩
         · change c.rip + addr 7 = _
           rw [C.pc,BitVec.add_assoc,← BitVec.ofNat_add]
         · change c.mem.writeSize .q _ _ = _
           rw [C.memory,loc];rfl
       have o : accessOf clearWord c = [⟨true,addr (atWord a j),8⟩] := by
         simp [accessOf,dataAccesses,operandAccess,clearWord,Ea.addr,Ea.offset,loc]
       have F : At e f 64 post := by
         rw [hf,advancePtrStep D.live]
         refine D.same (len := 4) D.live rfl rfl ?_ rfl rfl
         intro g _ _ hg _
         cases g <;> first | rfl | exact (hg rfl).elim
       have G : At e g 68 post := by
         rw [hg,decreaseStep F.live]
         refine F.same (len := 4) F.live rfl rfl ?_ rfl rfl
         intro g hg _ _ _
         cases g <;> first | rfl | exact (hg rfl).elim

       obtain ⟨T,backRegs⟩ := back68 codeD G ht
       have size : t.regs.get .rax = addr n := by
         rw [backRegs,hg,decreaseStep F.live,Cpu.setRip_regs,setReg_q_same]
         have eq : f.regs.get .rax = addr (n+1) := by
           rw [hf,advancePtrStep D.live,hd,clearWordStep C.live]
           change c.regs.get .rax = _
           rw [regs,len]
         rw [eq,show addr (n+1) = addr n + 1 from BitVec.ofNat_add ..,BitVec.add_sub_cancel]
       have next : t.regs.get .rcx = addr (atWord a (j+1)) := by
         rw [backRegs,hg,decreaseStep F.live]
         change f.regs.get .rcx = _
         rw [hf,advancePtrStep D.live,Cpu.setRip_regs,setReg_q_same,hd,clearWordStep C.live]
         change c.regs.get .rcx + addr 8 = _
         rw [loc,← BitVec.ofNat_add,atNext]
       have last := ih (j+1) (by omega) t post T codeD size next (cleared.next he lt w)
       have rest68 := prepend ha G ((G.memory.symm ▸ codeD)) rfl (by decide) ht rfl rfl rfl (items := []) rfl last
       have rest64 := prepend ha F ((F.memory.symm ▸ codeD)) rfl (by decide) hg rfl rfl rfl (items := []) rfl rest68
       have rest60 := prepend ha D ((D.memory.symm ▸ codeD)) rfl (by decide) hf rfl rfl rfl (items := []) rfl rest64
       have rest53 := prepend ha C ((C.memory.symm ▸ codeOK)) rfl (by decide) hd rfl rfl rfl o rest60
       have rest51 := prepend ha B ((B.memory.symm ▸ codeOK)) rfl (by decide) hc rfl rfl rfl (items := []) rfl rest53
       have rest48 := prepend ha h ((h.memory.symm ▸ codeOK)) rfl (by decide) hb rfl rfl rfl (items := []) rfl rest51
       exact rest48)


private theorem reset {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s : Cpu) (h : At e s 31 e.cpu.mem)
    (sum : s.regs.get .rax + s.regs.get .r8 = addr (bitmapWords a.leaves))
    (ptr : s.regs.get .rcx = addr a.dirty) :
    Runs e m a s ((e.base+addr 31,top) :: (e.base+addr 34,clearCount) :: (e.base+addr 41,clearOld) :: clearLog e (bitmapWords a.leaves)) (writes e a) := by
  have codeOK : bytesLoaded imageBytes e.base e.cpu.mem := by rw [← ha.1.loaded];exact ha.2.loaded
  obtain ⟨codeC,w⟩ := write ha codeOK a.count 0 he.countFit (by decide) (fun _ hq => Or.inl hq)
  obtain ⟨codeD,v⟩ := write ha codeC a.old 0 he.oldFit (by decide) (fun _ hq => Or.inr (Or.inl hq))
  let fst := e.cpu.mem.writeSize .q (addr a.count) (addr 0)
  let snd := fst.writeSize .q (addr a.old) (addr 0)
  obtain ⟨b,hb⟩ : ∃ b, b = step top s := ⟨_,rfl⟩
  obtain ⟨c,hc⟩ : ∃ c, c = step clearCount b := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ : ∃ d, d = step clearOld c := ⟨_,rfl⟩
  have B : At e b 34 e.cpu.mem := by
    rw [hb,topStep h.live]
    refine h.same (len := 3) h.live rfl rfl ?_ rfl rfl
    intro g hg _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim

  have count : b.regs.get .rsi = addr a.count :=
    (B.regs .rsi (by decide) (by decide) (by decide) (by decide)).trans (ha.2.argValues 1 (by simp [argsList]))
  have C : At e c 41 fst := by
    rw [hc,clearCountStep B.live]
    refine ⟨B.live,?_,?_,B.regs,B.direction,B.fp⟩
    · change b.rip + addr 7 = _
      rw [B.pc,BitVec.add_assoc,← BitVec.ofNat_add]
    · change b.mem.writeSize .q _ _ = _
      rw [B.memory,count];rfl
  have old : c.regs.get .rdx = addr a.old :=
    (C.regs .rdx (by decide) (by decide) (by decide) (by decide)).trans (ha.2.argValues 2 (by simp [argsList]))
  have D : At e d 48 snd := by
    rw [hd,clearOldStep C.live]
    refine ⟨C.live,?_,?_,C.regs,C.direction,C.fp⟩
    · change c.rip + addr 7 = _
      rw [C.pc,BitVec.add_assoc,← BitVec.ofNat_add]
    · change c.mem.writeSize .q _ _ = _
      rw [C.memory,old];rfl
  have o1 : accessOf clearCount b = [⟨true,addr a.count,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,clearCount,Ea.addr,Ea.offset,count]
  have o2 : accessOf clearOld c = [⟨true,addr a.old,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,clearOld,Ea.addr,Ea.offset,old]
  have len : d.regs.get .rax = addr (bitmapWords a.leaves) := by
    rw [hd,clearOldStep C.live,hc,clearCountStep B.live,hb,topStep h.live]
    exact sum
  have loc : d.regs.get .rcx = addr (atWord a 0) := by
    rw [hd,clearOldStep C.live,hc,clearCountStep B.live,hb,topStep h.live]
    exact ptr
  have w' : Write m a.count 0 fst.read := by rw [← funext ha.2.memory];exact w
  have last := clear he ha (bitmapWords a.leaves) 0 (Nat.zero_add _) d snd D codeD len loc (start he w' v)
  have rest41 := prepend ha C ((C.memory.symm ▸ codeC)) rfl (by decide) hd rfl rfl rfl o2 last
  have rest34 := prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl o1 rest41
  have rest31 := prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl (items := []) rfl rest34
  exact rest31


private theorem visit {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (n acc : Nat) (le : n ≤ a.leaves) (total : acc + bitmapWords n = bitmapWords a.leaves)
    (s : Cpu) (h : At e s 5 e.cpu.mem)
    (cur : s.regs.get .r8 = addr n) (sum : s.regs.get .rax = addr acc) (ptr : s.regs.get .rcx = addr a.dirty) :
    Runs e m a s (levels e a n) (writes e a) := by
  induction n using Nat.strongRecOn generalizing acc s with
  | ind n ih =>
  have bound := leafBound he
  have codeOK : bytesLoaded imageBytes e.base e.cpu.mem := by rw [← ha.1.loaded];exact ha.2.loaded
  obtain ⟨b,hb⟩ : ∃ b, b = step lastCmp s := ⟨_,rfl⟩
  obtain ⟨c,hc⟩ : ∃ c, c = step lastJump b := ⟨_,rfl⟩

  obtain ⟨B,C,regs⟩ := compare5 codeOK n (by omega) s b c h cur hb hc
  rw [levels]
  by_cases small : n < 2
  · rw [ite_eq_left small] at C ⊢
    rw [lastLevel n small] at total
    have final : c.regs.get .rax + c.regs.get .r8 = addr (bitmapWords a.leaves) := by
      rw [regs,sum,cur,← BitVec.ofNat_add,total]
    have last := reset he ha c C final (by rw [regs,ptr])
    have rest9 := prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl (items := []) rfl last
    have rest5 := prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl (items := []) rfl rest9
    exact rest5


  rw [ite_eq_right small] at C ⊢
  obtain ⟨d,hd⟩ : ∃ d, d = step roundUp c := ⟨_,rfl⟩
  obtain ⟨f,hf⟩ : ∃ f, f = step div64 d := ⟨_,rfl⟩
  obtain ⟨g,hg⟩ : ∃ g, g = step accum f := ⟨_,rfl⟩
  obtain ⟨j,hj⟩ : ∃ j, j = step roundPair g := ⟨_,rfl⟩
  obtain ⟨k,hk⟩ : ∃ k, k = step div2 j := ⟨_,rfl⟩
  obtain ⟨t,ht⟩ : ∃ t, t = step again k := ⟨_,rfl⟩
  have D : At e d 15 e.cpu.mem := by
    rw [hd,roundUpStep C.live]
    refine C.same (len := 4) C.live rfl rfl ?_ rfl rfl
    intro g _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  have div64Step := step_shift_reg_nonzero .shr .q .r9 6#8 (s := d) (len := 4) (show Live d from D.live) (by decide)
  change step div64 d = _ at div64Step
  have F : At e f 19 e.cpu.mem := by
    rw [hf,div64Step]
    refine D.same (len := 4) D.live rfl rfl ?_ rfl rfl
    intro g _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  have G : At e g 22 e.cpu.mem := by
    rw [hg,accumStep F.live]
    refine F.same (len := 3) F.live rfl rfl ?_ rfl rfl
    intro g hg _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  have J : At e j 26 e.cpu.mem := by
    rw [hj,roundPairStep G.live]
    refine G.same (len := 4) G.live rfl rfl ?_ rfl rfl
    intro g _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim
  have div2Step := step_shift_reg_nonzero .shr .q .r8 1#8 (s := j) (len := 3) (show Live j from J.live) (by decide)
  change step div2 j = _ at div2Step
  have K : At e k 29 e.cpu.mem := by
    rw [hk,div2Step]
    refine J.same (len := 3) J.live rfl rfl ?_ rfl rfl
    intro g _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim

  obtain ⟨T,backRegs⟩ := back29 codeOK K ht
  have raw : d.regs.get .r9 = addr (n+63) := by
    rw [hd,roundUpStep C.live,Cpu.setRip_regs,setReg_q_same,regs,cur]
    exact (BitVec.ofNat_add ..).symm
  have term : f.regs.get .r9 = addr ((n+63)/64) := by
    rw [hf,div64Step]
    simp [show Flags.shiftCount .q 6#8 = 6 from rfl,Value.writeView,trunc_q,getReg_q,Regs.get_set_same,raw]
    exact shr _ 6 (by omega)
  have prev : f.regs.get .rax = addr acc := by
    rw [hf,div64Step,hd,roundUpStep C.live]
    change c.regs.get .rax = _
    rw [regs,sum]
  have size : g.regs.get .r8 = addr n := by
    rw [hg,accumStep F.live,hf,div64Step,hd,roundUpStep C.live]
    change c.regs.get .r8 = _
    rw [regs,cur]
  have pair : j.regs.get .r8 = addr (n+1) := by
    rw [hj,roundPairStep G.live,Cpu.setRip_regs,setReg_q_same,size]
    exact (BitVec.ofNat_add ..).symm
  have next : t.regs.get .r8 = addr ((n+1)/2) := by
    rw [backRegs,hk,div2Step]
    simp [show Flags.shiftCount .q 1#8 = 1 from rfl,Value.writeView,trunc_q,getReg_q,Regs.get_set_same,pair]
    exact shr _ 1 (by omega)
  have value : t.regs.get .rax = addr (acc+(n+63)/64) := by
    rw [backRegs,hk,div2Step,hj,roundPairStep G.live]
    change g.regs.get .rax = _
    rw [hg,accumStep F.live,Cpu.setRip_regs,setReg_q_same,prev,term,← BitVec.ofNat_add]
  have loc : t.regs.get .rcx = addr a.dirty := by
    rw [backRegs,hk,div2Step,hj,roundPairStep G.live,hg,accumStep F.live,hf,div64Step,hd,roundUpStep C.live]
    change c.regs.get .rcx = _
    rw [regs,ptr]
  rw [moreLevels n (by omega)] at total
  have last := ih ((n+1)/2) (by omega) (acc+(n+63)/64) (by omega) (by omega) t T next value loc
  have rest29 := prepend ha K (loaded ha K) rfl (by decide) ht rfl rfl rfl (items := []) rfl last
  have rest26 := prepend ha J (loaded ha J) rfl (by decide) hk rfl rfl rfl (items := []) rfl rest29
  have rest22 := prepend ha G (loaded ha G) rfl (by decide) hj rfl rfl rfl (items := []) rfl rest26
  have rest19 := prepend ha F (loaded ha F) rfl (by decide) hg rfl rfl rfl (items := []) rfl rest22
  have rest15 := prepend ha D (loaded ha D) rfl (by decide) hf rfl rfl rfl (items := []) rfl rest19
  have rest11 := prepend ha C (loaded ha C) rfl (by decide) hd rfl rfl rfl (items := []) rfl rest15
  have rest9 := prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl (items := []) rfl rest11
  have rest5 := prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl (items := []) rfl rest9
  exact rest5


def trace (e : Env) (a : Args) := (e.base+addr 0,readCap) :: (e.base+addr 3,zeroStatus) :: levels e a a.leaves

def accesses (e : Env) (a : Args) := (⟨false,addr a.capacity,8⟩ : DataAccess) :: writes e a

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e a) (accesses e a) := by
  have h : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ => rfl, ha.2.direction, rfl⟩

  obtain ⟨b,hb⟩ : ∃ b, b = step readCap e.cpu := ⟨_,rfl⟩
  obtain ⟨c,hc⟩ : ∃ c, c = step zeroStatus b := ⟨_,rfl⟩
  have B : At e b 3 e.cpu.mem := by
    rw [hb,readCapStep h.live]
    refine h.same (len := 3) h.live rfl rfl ?_ rfl rfl
    intro g _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim

  obtain ⟨C,zero⟩ := zeroed B hc
  obtain ⟨_,_,_,_,_,regs⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i34 b B.live
  have cap : e.cpu.regs.get .rdi = addr a.capacity := ha.2.argValues 0 (by simp [argsList])
  have len : c.regs.get .r8 = addr a.leaves := by
    rw [hc,show (step zeroStatus b).regs.get .r8 = b.regs.get .r8 from regs .r8 (by decide),
      hb,readCapStep h.live,Cpu.setRip_regs,setReg_q_same,cap,← he.capEq]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory he.capFit
  have ptr : c.regs.get .rcx = addr a.dirty := by
    rw [hc,show (step zeroStatus b).regs.get .rcx = b.regs.get .rcx from regs .rcx (by decide),
      hb,readCapStep h.live]
    exact ha.2.argValues 3 (by simp [argsList])
  have o : accessOf readCap e.cpu = [⟨false,addr a.capacity,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readCap,Ea.addr,Ea.offset,cap]
  have last := visit he ha a.leaves 0 (by omega) (Nat.zero_add _) c C len zero ptr
  have rest3 := prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl (items := []) rfl last
  have rest0 := prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl o rest3
  exact rest0


private inductive Allowed (a : Args) : DataAccess → Prop
  | capacity : Allowed a ⟨false,addr a.capacity,8⟩
  | count : Allowed a ⟨true,addr a.count,8⟩
  | old : Allowed a ⟨true,addr a.old,8⟩
  | dirty (j : Nat) (lt : j < bitmapWords a.leaves) : Allowed a ⟨true,addr (atWord a j),8⟩

private theorem allowed (e : Env) (a : Args) (x : DataAccess) (h : x ∈ accesses e a) :
    x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ Allowed a x := by
  have aux (j n : Nat) (total : j+n = bitmapWords a.leaves) (hx : x ∈ clearData e a j n) :
      x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ Allowed a x := by
    induction n generalizing j with
    | zero => exact Or.inl (List.mem_singleton.mp hx)
    | succ n ih =>
      rw [clearData,List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Or.inr (.dirty j (by omega))
      exact ih (j+1) (by omega) hx
  simp only [accesses,writes,List.mem_cons] at h
  rcases h with rfl | rfl | rfl | h
  · exact Or.inr .capacity
  · exact Or.inr .count
  · exact Or.inr .old
  exact aux 0 _ (Nat.zero_add _) h

private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e) (he : Entry m a) (hacc : accessList obs = accesses e a)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then contract.writable m a q else contract.readable m a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hraw := (List.mem_filter.mp hx).1
  clear hx hq


  rcases allowed e a x hraw with rfl | ok
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside
  rw [← hwrite]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  cases ok with

  | capacity => exact within_of_add he.capFit (List.mem_range.mp hj)
  | count => exact Or.inl (within_of_add he.countFit (List.mem_range.mp hj))
  | old => exact Or.inr (Or.inl (within_of_add he.oldFit (List.mem_range.mp hj)))
  | dirty i lt => exact allowWord lt _ (within_of_add (fitsWord he lt) (List.mem_range.mp hj))

private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn





private theorem pathSize (e : Env) (m : Memory) (a : Args) : (trace e a).length ≤ stepBound m a := by
  have tail (n : Nat) : (clearLog e n).length ≤ 6*n+3 := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih => rw [clearLog];simp only [List.length_cons];omega
  have bound (n : Nat) : (levels e a n).length ≤ 8*n + 8*bitmapWords a.leaves + 12 := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rw [levels]
      split
      · have := tail (bitmapWords a.leaves)
        simp only [List.length_cons];omega
      · have := ih ((n+1)/2) (by omega)
        simp only [List.length_cons];omega
  have := bound a.leaves
  simp only [trace,List.length_cons,stepBound]
  omega

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha

  have hrun := execution e m a he ha
  have len : (trace e a).length ≤ stepBound m a := pathSize e m a
  have live : (trace e a).map Prod.snd ≠ [] := by
    simp [trace]
  generalize trace e a = tr at hrun len live
  obtain ⟨f,hr,hcl,hs,habi,hacc,hc,hsp⟩ := hrun
  refine ⟨⟨f,project e f tr,⟨tr,hr,hcl,rfl⟩⟩,?_⟩
  intro f' run ⟨tr',hr',hcl',hrun'⟩
  obtain ⟨rfl,rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun']

  refine ⟨{ result := hs.1
            writes := fun q hq => Or.inl (dataAllowed ha.1 he hacc true q hq)
            reads := fun q hq => Or.inl (dataAllowed ha.1 he hacc false q hq)
            unchanged := fun q hq _ _ => hs.2 q hq
            rollback := fun bad => (bad hs.1.1).elim
            noFailedEffects := fun _ => rfl
            calls := by change ∀ _, _ ∈ calls e _ → _; rw [hc]; simp
            effects := rfl
            stack := ?_
            steps := ?_ }, habi⟩
  · change stackUse e _ ≤ 8
    rw [stackExact hsp]; exact Nat.le_refl _
    cases ht : tr.map Prod.snd with
    | nil => contradiction
    | cons => simp [observe]
  · exact len

private theorem sameData {e₁ e₂ : Env} {l₁ l₂ : List (Cpu × Instr)}
    (hpub : SamePublic e₁ e₂) (hacc : accessList l₁ = accessList l₂) (w : Bool) :
    dataBytes e₁ w l₁ = dataBytes e₂ w l₂ := by
  obtain ⟨base, text, _, bound, _, sp, _⟩ := hpub
  unfold dataBytes
  rw [hacc]
  simp only [stack, stackLow, code, base, text, bound, sp]
  rfl


private theorem samePath {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (_he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (_hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ a = trace e₂ a ∧ accesses e₁ a = accesses e₂ a := by

  have tail (n : Nat) : clearLog e₁ n = clearLog e₂ n := by
    induction n with
    | zero => simp only [clearLog,hp.1]
    | succ n ih => simp only [clearLog,hp.1,ih]
  have data (j n : Nat) : clearData e₁ a j n = clearData e₂ a j n := by
    induction n generalizing j with
    | zero => simp only [clearData,hp.2.2.2.2.2.1]
    | succ n ih => simp only [clearData,ih]
  have same (n : Nat) : levels e₁ a n = levels e₂ a n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      conv => lhs;rw [levels]
      conv => rhs;rw [levels]
      split
      · simp only [hp.1,tail]
      · simp only [hp.1,ih ((n+1)/2) (by omega)]
  exact ⟨by simp only [trace,hp.1,same],by simp only [accesses,writes,data]⟩

theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂

  have u := execution e₁ m₁ a he₁ ha₁
  have v := execution e₂ m₂ a he₂ ha₂
  obtain ⟨ht,hd⟩ := samePath he₁ hpub hm
  generalize trace e₁ a = t₁ at u ht
  generalize trace e₂ a = t₂ at v ht
  generalize accesses e₁ a = x₁ at u hd
  generalize accesses e₂ a = x₂ at v hd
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

abbrev ControlTrace : Prop := Lantern.Reference.SrClean.ControlTrace machine controlExecution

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
theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000
  let args : Args := ⟨.mainnet, 0x20038, 0x24000, 0x25000, 0x30000, 0⟩
  let mem : Mem := (mkCodeMem base imageBytes).writeSize .q (addr 0x24000) 1
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((((Regs.set default .rdi (addr args.capacity)).set .rsi (addr args.count)).set .rdx (addr args.old)).set .rcx (addr args.dirty)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes).size, fetchAt (imageBytes) (instrAt) base, bytesLoaded (imageBytes) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have noWords : extent args = 0 := by
    change bitmapWords 0 * 8 = 0
    rw [lastLevel _ (by decide)]
  have ent : Entry mem.read args := by
    constructor
    all_goals try rw [noWords]
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | decide | (decide +kernel)
  have hload : bytesLoaded (imageBytes) base mem := by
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
      · change ¬((p - 0x1000#64).toNat < (imageBytes).size)
        rw [bodySize]; bv_omega
      · change ¬Within 0x20038 8 p;unfold Within;omega
      · change ¬Writable args p
        unfold Writable
        rw [noWords]
        change ¬(Within 0x24000 8 p ∨ Within 0x25000 8 p ∨ Within 0x30000 0 p)
        unfold Within;omega
    · intro p hp
      change Writable args p at hp
      unfold Writable at hp
      rw [noWords] at hp
      change Within 0x24000 8 p ∨ Within 0x25000 8 p ∨ Within 0x30000 0 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; bv_omega


end Lantern.X86_64.SrClean
