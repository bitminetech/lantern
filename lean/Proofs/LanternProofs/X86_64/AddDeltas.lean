import LanternReference.GetMaxPayloadGasLimit
import LanternReference.AddDeltas
import LanternModels.X86_64.lantern_add_deltasImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.AddDeltas

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AddDeltas Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

private abbrev contract := spec


abbrev imageBytes := lantern_add_deltas.bytes0

abbrev stepBound (_ : Memory) (a : Args) : Nat := 26*a.count+22

private def zeroMode : Instr := ⟨.bin .xor .d (.reg .r10) (.reg .r10), 3⟩
private def loadCount : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rdx }), 3⟩
private def dstPtr : Instr := ⟨.lea .q .r8 {base := some .rdi, disp := 24}, 4⟩
private def srcPtr : Instr := ⟨.lea .q .r9 {base := some .rsi, disp := 24}, 4⟩
private def checkSize : Instr := ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
private def atEnd : Instr := ⟨.jcc .e 29, 2⟩
private def loadDst : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .r8 }), 3⟩
private def addSrc : Instr := ⟨.bin .add .q (.reg .rax) (.mem { base := some .r9 }), 3⟩
private def onOverflow : Instr := ⟨.jcc .b 37, 2⟩
private def checkMode : Instr := ⟨.bin .test .q (.reg .r10) (.reg .r10), 3⟩
private def skipWrite : Instr := ⟨.jcc .e 3, 2⟩
private def writeDst : Instr := ⟨.mov .q (.mem { base := some .r8 }) (.reg .rax), 3⟩
private def bumpDst : Instr := ⟨.bin .add .q (.reg .r8) (.imm 8), 4⟩
private def bumpSrc : Instr := ⟨.bin .add .q (.reg .r9) (.imm 8), 4⟩
private def decCount : Instr := ⟨.un .dec .q (.reg .rcx), 3⟩
private def again : Instr := ⟨.jmp (.rel (-34)), 2⟩
private def finished : Instr := ⟨.jcc .ne 8, 2⟩
private def setMode : Instr := ⟨.mov .d (.reg .r10) (.imm 1), 6⟩
private def restart : Instr := ⟨.jmp (.rel (-58)), 2⟩
private def overflowStatus : Instr := ⟨.mov .d (.reg .rax) (.imm 4), 5⟩
private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

def program : List (Nat × Instr × List UInt8) :=
  [(0, zeroMode, [0x45, 0x31, 0xd2]),
   (3, loadCount, [0x48, 0x8b, 0x0a]),
   (6, dstPtr, [0x4c, 0x8d, 0x47, 0x18]),
   (10, srcPtr, [0x4c, 0x8d, 0x4e, 0x18]),
   (14, checkSize, [0x48, 0x85, 0xc9]),
   (17, atEnd, [0x74, 0x1d]),
   (19, loadDst, [0x49, 0x8b, 0x00]),
   (22, addSrc, [0x49, 0x03, 0x01]),
   (25, onOverflow, [0x72, 0x25]),
   (27, checkMode, [0x4d, 0x85, 0xd2]),
   (30, skipWrite, [0x74, 0x03]),
   (32, writeDst, [0x49, 0x89, 0x00]),
   (35, bumpDst, [0x49, 0x83, 0xc0, 0x08]),
   (39, bumpSrc, [0x49, 0x83, 0xc1, 0x08]),
   (43, decCount, [0x48, 0xff, 0xc9]),
   (46, again, [0xeb, 0xde]),
   (48, checkMode, [0x4d, 0x85, 0xd2]),
   (51, finished, [0x75, 0x08]),
   (53, setMode, [0x41, 0xba, 0x01, 0x00, 0x00, 0x00]),
   (59, restart, [0xeb, 0xc6]),
   (61, zeroStatus, [0x31, 0xc0]),
   (63, returnInstr, [0xc3]),
   (64, overflowStatus, [0xb8, 0x04, 0x00, 0x00, 0x00]),
   (69, returnInstr, [0xc3])]

theorem encodingMatches : (program).flatMap (·.2.2) = (imageBytes).data.toList := by decide

def instrAt (offset : Nat) : Option Instr :=
  ((program).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize : (imageBytes).size = 70 := by decide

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
  regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rcx → g ≠ .r8 → g ≠ .r10 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rcx → g ≠ .r8 → g ≠ .r10 → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd he8 ht => (regs g hg hc hd he8 ht).trans (h.regs g hg hc hd he8 ht),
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
    machine.returned e f ∧ (spec.result m a (f.regs.get .rax).toNat f.mem.read ∧
    (∀ q, ¬spec.writable m a q → f.mem.read q = m q)) ∧ accessList (observe s (tr.map Prod.snd)) = acc ∧
    calls e (observe s (tr.map Prod.snd)) = [] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp)

private theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide)


private theorem afterStore {e : Env} {a : Args} {m : Memory} (ha : admitted e m a)
    {mem : Mem} (unchanged : ∀ p, ¬Within a.dst a.extent p → mem.read p = m p) :
    bytesLoaded imageBytes e.base mem := by
  have hcode : bytesLoaded imageBytes e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  refine ⟨hcode.1,fun j => ⟨(hcode.2 j).1,?_⟩⟩
  have inCode : code e (e.base + addr j.val) := by
    unfold code
    rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have : j.val < imageBytes.size := j.isLt; have := bodySize; omega)]
    exact j.isLt
  rw [unchanged _ (fun hw => ha.2.dataApart _ hw inCode),← ha.2.memory]
  exact (hcode.2 j).2

private theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) (bytes : bytesLoaded imageBytes e.base s.mem)
    {op : Instr} (found : instrAt i = some op)
    (fits : i + op.len ≤ 70) (ht : t = step op s)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    {items : List DataAccess} (acc : accessOf op s = items)
    {rest : Log} {remaining : List DataAccess}
    (tail : Runs e m a t rest remaining) :
    Runs e m a s ((e.base+addr i,op)::rest) (items ++ remaining) := by
  obtain ⟨f,walk,closed,abi,frame,data,callsTail,sp⟩ := tail
  have obs : observe s (((e.base+addr i,op)::rest).map Prod.snd) =
      (s,op)::observe t (rest.map Prod.snd) := by
    rw [ht]; rfl
  refine ⟨f,?_,?_,abi,frame,?_,?_,?_⟩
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


private theorem done {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    (i : Nat) (op : instrAt i = some returnInstr) (bound : i+1 ≤ 70)
    (s : Cpu) {mem : Mem} (p : At e s i mem) (status : Nat) (lt : status < 2^64) (zero : s.regs.get .rax = addr status)
    (ok : result m a status mem.read ∧ (∀ q, ¬Within a.dst a.extent q → mem.read q = m q)) :
    Runs e m a s [(e.base + addr i,returnInstr)] [⟨false,e.cpu.regs.get .rsp,8⟩] := by
  have returnWord : s.mem.readSize .q (s.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [p.memory,p.sp]
    unfold Mem.readSize
    apply Mem.readN_congr
    intro j hj
    rw [ok.2 _ (fun hw => (ha.2.stackApart _ (codeRetAddr e ha.1 j hj)).2.2 hw),ha.2.memory]
  have can : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true := returnWord.symm ▸ ha.2.returnCanonical
  let f := step returnInstr s
  obtain ⟨_,mf,pcf,dff,spf,gf⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 s p.live can
  have preserved : Returned e f := by
    refine ⟨pcf.trans returnWord,spf.trans (congrArg (· + 8) p.sp),?_,dff.trans p.direction⟩
    intro g hg
    simp [sysvCalleeSaved] at hg
    have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .r9 ∧ g ≠ .rcx ∧ g ≠ .r8 ∧ g ≠ .r10 := by
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl  <;> decide
    exact (gf g hr.1).trans (p.regs g hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2)
  have post : (f.regs.get .rax).toNat = status :=
    (congrArg BitVec.toNat ((gf .rax (by decide)).trans zero)).trans (Nat.mod_eq_of_lt lt)
  refine ⟨f,?_,rfl,⟨preserved,(returnFP p.live can).trans p.fp⟩,?_,?_,rfl,?_⟩
  · rw [← p.pc]
    exact .step p.live (encodedFetch ha.1 (p.memory.symm ▸ afterStore ha ok.2) p.pc op
      (by rw [bodySize]; exact bound)) (.nil _)
  · rw [post,show f.mem = mem from mf.trans p.memory]
    exact ok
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
  exact ⟨h.same (len := 2) l pc m (fun x hx _ _ _ _ => g x hx) df (zeroFP h.live),v⟩

private def writeWord (base src : GPR) (d len : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some base,disp := addr d}) (.reg src),len⟩

private theorem writeStep {s : Cpu} (h : s.ms = none) (base src : GPR) (d len : Nat) :
    step (writeWord base src d len) s = (s.writeMem .q (s.regs.get base + addr d)
      (s.regs.get src)).setRip (s.rip + addr len) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,writeWord,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,getReg_q]
  <;> rfl

private theorem write {e : Env} {a : Args} {m : Memory} (ha : admitted e m a)
    {s : Cpu} {i : Nat} (h : At e s i s.mem) (frame : ∀ q, ¬Within a.dst a.extent q → s.mem.read q = m q)
    (base src : GPR) (d len p v : Nat) (fit : Fits p 8) (bound : v < 2^64)
    (ptr : s.regs.get base + addr d = addr p) (val : s.regs.get src = addr v)
    (op : instrAt i = some (writeWord base src d len)) (room : i+len ≤ 70)
    {rest : Log} {remaining : List DataAccess}
    (next : ∀ t : Cpu, At e t (i+len) t.mem → t.regs = s.regs →
      Lantern.Reference.AddDeltas.Store s.mem.read t.mem.read p v → Runs e m a t rest remaining) :
    Runs e m a s ((e.base+addr i,writeWord base src d len)::rest)
      (⟨true,addr p,8⟩::remaining) := by
  obtain ⟨t,ht⟩ : ∃ t, t = step (writeWord base src d len) s := ⟨_,rfl⟩
  have T : At e t (i+len) t.mem := by
    rw [ht,writeStep h.live]
    refine ⟨h.live,?_,rfl,h.regs,h.direction,h.fp⟩
    change s.rip + addr len = _
    rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have eq : t.mem = s.mem.writeSize .q (addr p) (addr v) := by
    rw [ht,writeStep h.live,ptr,val]; rfl
  have tail := next t T (by rw [ht,writeStep h.live];rfl) (by
    rw [eq]
    exact ⟨⟨bound,(readLE_write8 s.mem p (addr v) fit).trans (Nat.mod_eq_of_lt bound)⟩,
      writeSize_q_unchanged s.mem _ _ fit⟩)
  refine prepend ha h (afterStore ha frame) op room ht rfl rfl rfl
    (items := [⟨true,addr p,8⟩]) ?_ tail
  simp [accessOf,dataAccesses,operandAccess,writeWord,Ea.addr,Ea.offset,ptr]



variable {e : Env} {m : Memory} {a : Args} {i n : Nat} {mem : Mem}
  {tail : Log} {data : List DataAccess} {w : Bool}

private def Frame (m : Memory) (a : Args) (mem : Mem) :=
  ∀ q, ¬Within a.dst a.extent q → mem.read q = m q

private theorem loaded {s : Cpu} (ha : admitted e m a) (h : At e s i mem) (fr : Frame m a mem) :
    bytesLoaded imageBytes e.base s.mem := by
  rw [h.memory]
  exact afterStore ha fr

private theorem loadCountStep {s : Cpu} (h : s.ms = none) :
    step loadCount s =
      (s.setReg .q .rcx (s.mem.readSize .q (s.regs.get .rdx))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,loadCount,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult]
  <;> rfl

private theorem dstPtrStep {s : Cpu} (h : s.ms = none) :
    step dstPtr s =
      (s.setReg .q .r8 (s.regs.get .rdi + 24)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,dstPtr,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult]
  <;> rfl

private theorem srcPtrStep {s : Cpu} (h : s.ms = none) :
    step srcPtr s =
      (s.setReg .q .r9 (s.regs.get .rsi + 24)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,srcPtr,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult]
  <;> rfl

private theorem loadDstStep {s : Cpu} (h : s.ms = none) :
    step loadDst s =
      (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .r8))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,loadDst,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult]
  <;> rfl

private theorem addSrcStep {s : Cpu} (h : s.ms = none) :
    step addSrc s =
      ((s.setFlags (Flags.add .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .r9)) s.flags)).setReg .q .rax
        (s.regs.get .rax + s.mem.readSize .q (s.regs.get .r9))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,addSrc,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult]
  <;> rfl

private theorem bumpDstStep {s : Cpu} (h : s.ms = none) :
    step bumpDst s =
      ((s.setFlags (Flags.add .q (s.regs.get .r8) (8) s.flags)).setReg .q .r8
        (s.regs.get .r8 + 8)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,bumpDst,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult]
  <;> rfl

private theorem bumpSrcStep {s : Cpu} (h : s.ms = none) :
    step bumpSrc s =
      ((s.setFlags (Flags.add .q (s.regs.get .r9) (8) s.flags)).setReg .q .r9
        (s.regs.get .r9 + 8)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,bumpSrc,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult]
  <;> rfl

private theorem setModeStep {s : Cpu} (h : s.ms = none) :
    step setMode s =
      (s.setReg .d .r10 (1)).setRip (s.rip + 6) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,setMode,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult]
  <;> rfl

private theorem overflowStatusStep {s : Cpu} (h : s.ms = none) :
    step overflowStatus s =
      (s.setReg .d .rax (4)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,overflowStatus,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult]
  <;> rfl

private theorem step0 (ha : admitted e m a) {s : Cpu} (h : At e s 0 mem) (fr : Frame m a mem)
    {tail : Log} {data : List DataAccess}
    (next : ∀ t, At e t 3 mem → t.regs.get .r10 = 0 →
      (∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g) → Runs e m a t tail data) :
    Runs e m a s ((e.base+addr 0,zeroMode) :: tail) (data) := by
  obtain ⟨t,w⟩ : ∃ t, t = step zeroMode s := ⟨_,rfl⟩
  refine prepend ha h (loaded ha h fr) rfl (by decide) w rfl rfl rfl (items := []) rfl ?_
  refine next t ?_ ?_ ?_
  · rw [w,zeroMode,step_xor_reg_reg .d .r10 .r10 (len := 3) h.live]
    refine h.same (len := 3) h.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5
    cases g <;> first | rfl | contradiction
  · rw [w,zeroMode,step_xor_reg_reg .d .r10 .r10 (len := 3) h.live]
    simp [Value.writeView,Value.trunc]
  · intro g hg
    rw [w,zeroMode,step_xor_reg_reg .d .r10 .r10 (len := 3) h.live]
    cases g <;> first | rfl | contradiction

private theorem step3 (ha : admitted e m a) {s : Cpu} (h : At e s 3 mem) (fr : Frame m a mem)
    (p : Nat) (ptr : s.regs.get .rdx = addr p) (fit : Fits p 8)
    {tail : Log} {data : List DataAccess}
    (next : ∀ t, At e t 6 mem → t.regs.get .rcx = addr (u64At mem.read p) →
      (∀ g, g ≠ .rcx → t.regs.get g = s.regs.get g) → Runs e m a t tail data) :
    Runs e m a s ((e.base+addr 3,loadCount) :: tail) (⟨false,addr p,8⟩ :: data) := by
  have eq : s.mem.readSize .q (s.regs.get .rdx) = addr (u64At mem.read p) := by
    rw [ptr,h.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) fit
  have obs : accessOf loadCount s = [⟨false,addr p,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,loadCount,Ea.addr,Ea.offset,ptr] <;> exact ptr
  obtain ⟨t,w⟩ : ∃ t, t = step loadCount s := ⟨_,rfl⟩
  refine prepend ha h (loaded ha h fr) rfl (by decide) w rfl rfl rfl obs ?_
  refine next t ?_ ?_ ?_
  · rw [w,loadCountStep h.live]
    refine h.same (len := 3) h.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5
    cases g <;> first | rfl | contradiction
  · rw [w,loadCountStep h.live,eq]
    rfl
  · intro g hg
    rw [w,loadCountStep h.live]
    cases g <;> first | rfl | contradiction

private theorem step6 (ha : admitted e m a) {s : Cpu} (h : At e s 6 mem) (fr : Frame m a mem)
    {tail : Log} {data : List DataAccess}
    (next : ∀ t, At e t 10 mem → t.regs.get .r8 = s.regs.get .rdi + 24 →
      (∀ g, g ≠ .r8 → t.regs.get g = s.regs.get g) → Runs e m a t tail data) :
    Runs e m a s ((e.base+addr 6,dstPtr) :: tail) (data) := by
  obtain ⟨t,w⟩ : ∃ t, t = step dstPtr s := ⟨_,rfl⟩
  refine prepend ha h (loaded ha h fr) rfl (by decide) w rfl rfl rfl (items := []) rfl ?_
  refine next t ?_ ?_ ?_
  · rw [w,dstPtrStep h.live]
    refine h.same (len := 4) h.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5
    cases g <;> first | rfl | contradiction
  · rw [w,dstPtrStep h.live]
    rfl
  · intro g hg
    rw [w,dstPtrStep h.live]
    cases g <;> first | rfl | contradiction

private theorem step10 (ha : admitted e m a) {s : Cpu} (h : At e s 10 mem) (fr : Frame m a mem)
    {tail : Log} {data : List DataAccess}
    (next : ∀ t, At e t 14 mem → t.regs.get .r9 = s.regs.get .rsi + 24 →
      (∀ g, g ≠ .r9 → t.regs.get g = s.regs.get g) → Runs e m a t tail data) :
    Runs e m a s ((e.base+addr 10,srcPtr) :: tail) (data) := by
  obtain ⟨t,w⟩ : ∃ t, t = step srcPtr s := ⟨_,rfl⟩
  refine prepend ha h (loaded ha h fr) rfl (by decide) w rfl rfl rfl (items := []) rfl ?_
  refine next t ?_ ?_ ?_
  · rw [w,srcPtrStep h.live]
    refine h.same (len := 4) h.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5
    cases g <;> first | rfl | contradiction
  · rw [w,srcPtrStep h.live]
    rfl
  · intro g hg
    rw [w,srcPtrStep h.live]
    cases g <;> first | rfl | contradiction

private theorem step19 (ha : admitted e m a) {s : Cpu} (h : At e s 19 mem) (fr : Frame m a mem)
    (p : Nat) (ptr : s.regs.get .r8 = addr p) (fit : Fits p 8)
    {tail : Log} {data : List DataAccess}
    (next : ∀ t, At e t 22 mem → t.regs.get .rax = addr (u64At mem.read p) →
      (∀ g, g ≠ .rax → t.regs.get g = s.regs.get g) → Runs e m a t tail data) :
    Runs e m a s ((e.base+addr 19,loadDst) :: tail) (⟨false,addr p,8⟩ :: data) := by
  have eq : s.mem.readSize .q (s.regs.get .r8) = addr (u64At mem.read p) := by
    rw [ptr,h.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) fit
  have obs : accessOf loadDst s = [⟨false,addr p,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,loadDst,Ea.addr,Ea.offset,ptr] <;> exact ptr
  obtain ⟨t,w⟩ : ∃ t, t = step loadDst s := ⟨_,rfl⟩
  refine prepend ha h (loaded ha h fr) rfl (by decide) w rfl rfl rfl obs ?_
  refine next t ?_ ?_ ?_
  · rw [w,loadDstStep h.live]
    refine h.same (len := 3) h.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5
    cases g <;> first | rfl | contradiction
  · rw [w,loadDstStep h.live,eq]
    rfl
  · intro g hg
    rw [w,loadDstStep h.live]
    cases g <;> first | rfl | contradiction

private theorem step35 (ha : admitted e m a) {s : Cpu} (h : At e s 35 mem) (fr : Frame m a mem)
    {tail : Log} {data : List DataAccess}
    (next : ∀ t, At e t 39 mem → t.regs.get .r8 = s.regs.get .r8 + 8 →
      (∀ g, g ≠ .r8 → t.regs.get g = s.regs.get g) → Runs e m a t tail data) :
    Runs e m a s ((e.base+addr 35,bumpDst) :: tail) (data) := by
  obtain ⟨t,w⟩ : ∃ t, t = step bumpDst s := ⟨_,rfl⟩
  refine prepend ha h (loaded ha h fr) rfl (by decide) w rfl rfl rfl (items := []) rfl ?_
  refine next t ?_ ?_ ?_
  · rw [w,bumpDstStep h.live]
    refine h.same (len := 4) h.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5
    cases g <;> first | rfl | contradiction
  · rw [w,bumpDstStep h.live]
    rfl
  · intro g hg
    rw [w,bumpDstStep h.live]
    cases g <;> first | rfl | contradiction

private theorem step39 (ha : admitted e m a) {s : Cpu} (h : At e s 39 mem) (fr : Frame m a mem)
    {tail : Log} {data : List DataAccess}
    (next : ∀ t, At e t 43 mem → t.regs.get .r9 = s.regs.get .r9 + 8 →
      (∀ g, g ≠ .r9 → t.regs.get g = s.regs.get g) → Runs e m a t tail data) :
    Runs e m a s ((e.base+addr 39,bumpSrc) :: tail) (data) := by
  obtain ⟨t,w⟩ : ∃ t, t = step bumpSrc s := ⟨_,rfl⟩
  refine prepend ha h (loaded ha h fr) rfl (by decide) w rfl rfl rfl (items := []) rfl ?_
  refine next t ?_ ?_ ?_
  · rw [w,bumpSrcStep h.live]
    refine h.same (len := 4) h.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5
    cases g <;> first | rfl | contradiction
  · rw [w,bumpSrcStep h.live]
    rfl
  · intro g hg
    rw [w,bumpSrcStep h.live]
    cases g <;> first | rfl | contradiction

private theorem step43 (ha : admitted e m a) {s : Cpu} (h : At e s 43 mem) (fr : Frame m a mem)
    {tail : Log} {data : List DataAccess}
    (next : ∀ t, At e t 46 mem → t.regs.get .rcx = s.regs.get .rcx - 1 →
      (∀ g, g ≠ .rcx → t.regs.get g = s.regs.get g) → Runs e m a t tail data) :
    Runs e m a s ((e.base+addr 43,decCount) :: tail) (data) := by
  obtain ⟨t,w⟩ : ∃ t, t = step decCount s := ⟨_,rfl⟩
  refine prepend ha h (loaded ha h fr) rfl (by decide) w rfl rfl rfl (items := []) rfl ?_
  refine next t ?_ ?_ ?_
  · rw [w,decCount,step_dec_reg .q .rcx (len := 3) h.live]
    refine h.same (len := 3) h.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5
    cases g <;> first | rfl | contradiction
  · rw [w,decCount,step_dec_reg .q .rcx (len := 3) h.live]
    simp [getReg_q,Value.writeView_q,Flags.subResult,trunc_q]
  · intro g hg
    rw [w,decCount,step_dec_reg .q .rcx (len := 3) h.live]
    cases g <;> first | rfl | contradiction

private theorem step53 (ha : admitted e m a) {s : Cpu} (h : At e s 53 mem) (fr : Frame m a mem)
    {tail : Log} {data : List DataAccess}
    (next : ∀ t, At e t 59 mem → t.regs.get .r10 = 1 →
      (∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g) → Runs e m a t tail data) :
    Runs e m a s ((e.base+addr 53,setMode) :: tail) (data) := by
  obtain ⟨t,w⟩ : ∃ t, t = step setMode s := ⟨_,rfl⟩
  refine prepend ha h (loaded ha h fr) rfl (by decide) w rfl rfl rfl (items := []) rfl ?_
  refine next t ?_ ?_ ?_
  · rw [w,setModeStep h.live]
    refine h.same (len := 6) h.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5
    cases g <;> first | rfl | contradiction
  · rw [w,setModeStep h.live]
    rfl
  · intro g hg
    rw [w,setModeStep h.live]
    cases g <;> first | rfl | contradiction

private theorem step64 (ha : admitted e m a) {s : Cpu} (h : At e s 64 mem) (fr : Frame m a mem)
    {tail : Log} {data : List DataAccess}
    (next : ∀ t, At e t 69 mem → t.regs.get .rax = 4 →
      (∀ g, g ≠ .rax → t.regs.get g = s.regs.get g) → Runs e m a t tail data) :
    Runs e m a s ((e.base+addr 64,overflowStatus) :: tail) (data) := by
  obtain ⟨t,w⟩ : ∃ t, t = step overflowStatus s := ⟨_,rfl⟩
  refine prepend ha h (loaded ha h fr) rfl (by decide) w rfl rfl rfl (items := []) rfl ?_
  refine next t ?_ ?_ ?_
  · rw [w,overflowStatusStep h.live]
    refine h.same (len := 5) h.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5
    cases g <;> first | rfl | contradiction
  · rw [w,overflowStatusStep h.live]
    rfl
  · intro g hg
    rw [w,overflowStatusStep h.live]
    cases g <;> first | rfl | contradiction

private theorem jump46 (ha : admitted e m a) {s : Cpu} (h : At e s 46 mem) (fr : Frame m a mem)
    {tail : Log} {data : List DataAccess}
    (next : ∀ t, At e t 14 mem → t.regs = s.regs → Runs e m a t tail data) :
    Runs e m a s ((e.base+addr 46,again) :: tail) data := by
  obtain ⟨t,ht⟩ : ∃ t, t = step again s := ⟨_,rfl⟩
  refine prepend ha h (loaded ha h fr) rfl (by decide) ht rfl rfl rfl (items := []) rfl ?_
  have jump : s.rip + addr 2 + (-34) = e.base + addr 14 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-34)) = true := by
    rw [jump]
    exact ((loaded ha h fr).2 ⟨14,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,again,step_jmp_rel (-34) live canon]
  refine next _ ⟨h.live,jump,h.memory,h.regs,h.direction,?_⟩ rfl
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp

private theorem jump59 (ha : admitted e m a) {s : Cpu} (h : At e s 59 mem) (fr : Frame m a mem)
    {tail : Log} {data : List DataAccess}
    (next : ∀ t, At e t 3 mem → t.regs = s.regs → Runs e m a t tail data) :
    Runs e m a s ((e.base+addr 59,restart) :: tail) data := by
  obtain ⟨t,ht⟩ : ∃ t, t = step restart s := ⟨_,rfl⟩
  refine prepend ha h (loaded ha h fr) rfl (by decide) ht rfl rfl rfl (items := []) rfl ?_
  have jump : s.rip + addr 2 + (-58) = e.base + addr 3 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-58)) = true := by
    rw [jump]
    exact ((loaded ha h fr).2 ⟨3,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,restart,step_jmp_rel (-58) live canon]
  refine next _ ⟨h.live,jump,h.memory,h.regs,h.direction,?_⟩ rfl
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp


private theorem keepAdd (s : Cpu) (f : Flags) (v pc : Val) (g : GPR) (hne : g ≠ .rax) :
    (((s.setFlags f).setReg .q .rax v).setRip pc).regs.get g = s.regs.get g := by
  cases g <;> first | rfl | contradiction

private theorem branch14 (ha : admitted e m a) {s : Cpu} (h : At e s 14 mem) (fr : Frame m a mem)
    {tail : Log} {data : List DataAccess}
    (next : ∀ t, At e t (if s.regs.get .rcx = 0 then 48 else 19) mem →
      t.regs = s.regs → Runs e m a t tail data) :
    Runs e m a s ((e.base+addr 14,checkSize) :: (e.base+addr 17,atEnd) :: tail) (data) := by
  obtain ⟨b,w⟩ : ∃ b, b = step checkSize s := ⟨_,rfl⟩
  refine prepend ha h (loaded ha h fr) rfl (by decide) w rfl rfl rfl (items := []) rfl ?_
  have stepTest := step_test_reg_reg .q .rcx .rcx (len := 3) (s := s) h.live
  have B : At e b 17 mem := by
    rw [w,checkSize,stepTest]
    exact h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ => rfl) rfl rfl
  have flag : Cc.e.eval b.flags = decide (s.regs.get .rcx = 0) := by
    rw [w,checkSize,stepTest]
    change ((Flags.logic .q _ _ _).zf) = _
    simp only [Flags.logic,Flags.fromResult,Value.isZero,getReg_q,trunc_q,BitVec.and_self]
    apply Bool.eq_iff_iff.mpr
    simp [beq_iff_eq]
  have regs : b.regs = s.regs := by rw [w,checkSize,stepTest]
  obtain ⟨t,v⟩ : ∃ t, t = step atEnd b := ⟨_,rfl⟩
  refine prepend ha B (loaded ha B fr) rfl (by decide) v rfl rfl rfl (items := []) rfl ?_
  have fall : b.rip + addr 2 = e.base + addr 19 := by rw [B.pc,BitVec.add_assoc]; rfl
  have jump : b.rip + addr 2 + 29 = e.base + addr 48 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (b.rip + addr 2 + 29) = true := by
    rw [jump]
    exact ((loaded ha B fr).2 ⟨48,by rw [bodySize]; decide⟩).1
  have stepEq : t = {b with rip := if s.regs.get .rcx = 0 then e.base+addr 48 else e.base+addr 19} := by
    rw [v,atEnd,step_jcc .e _ B.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [stepEq]
  refine next _ ⟨B.live,?_,B.memory,B.regs,B.direction,?_⟩ regs
  · split <;> rfl
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact B.fp

set_option maxHeartbeats 3200000 in
private theorem branch22 (ha : admitted e m a) {s : Cpu} (h : At e s 22 mem) (fr : Frame m a mem)
    (i : Nat) (dst : s.regs.get .rax = addr (left m a i))
    (src : s.regs.get .r9 = addr (cell a.src i)) (fit : Fits (cell a.src i) 8)
    (val : right mem.read a i = right m a i)
    {tail : Log} {data : List DataAccess}
    (next : ∀ t, At e t (if 2^64 ≤ total m a i then 64 else 27) mem →
      t.regs.get .rax = addr (total m a i) ∧ (∀ g, g ≠ .rax → t.regs.get g = s.regs.get g) → Runs e m a t tail data) :
    Runs e m a s ((e.base+addr 22,addSrc) :: (e.base+addr 25,onOverflow) :: tail) (⟨false,addr (cell a.src i),8⟩ :: data) := by
  have eq : s.mem.readSize .q (s.regs.get .r9) = addr (right m a i) := by
    rw [src,h.memory,← val]
    exact readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) fit
  have obs : accessOf addSrc s = [⟨false,addr (cell a.src i),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,addSrc,Ea.addr,Ea.offset,src]
  obtain ⟨b,w⟩ : ∃ b, b = step addSrc s := ⟨_,rfl⟩
  refine prepend ha h (loaded ha h fr) rfl (by decide) w rfl rfl rfl obs ?_
  have B : At e b 25 mem := by
    rw [w,addSrcStep h.live]
    refine h.same (len := 3) h.live rfl rfl ?_ rfl rfl
    intro g a1 a2 a3 a4 a5
    exact keepAdd _ _ _ _ g a1
  have flag : Cc.b.eval b.flags = decide (2^64 ≤ total m a i) := by
    rw [w,addSrcStep h.live,eq,dst]
    change Flags.addCF .q (addr (left m a i)) (addr (right m a i)) = _
    simp only [Flags.addCF,Value.uval,trunc_q,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show left m a i < 2^64 from SeenSize.u64At_lt m _),
      Nat.mod_eq_of_lt (show right m a i < 2^64 from SeenSize.u64At_lt m _)]
    rfl
  have regs : b.regs.get .rax = addr (total m a i) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
    rw [w,addSrcStep h.live]
    refine ⟨?_,?_⟩
    · rw [eq,dst];exact addrTotal m a i
    intro g hg
    exact keepAdd _ _ _ _ g hg
  obtain ⟨t,v⟩ : ∃ t, t = step onOverflow b := ⟨_,rfl⟩
  refine prepend ha B (loaded ha B fr) rfl (by decide) v rfl rfl rfl (items := []) rfl ?_
  have fall : b.rip + addr 2 = e.base + addr 27 := by rw [B.pc,BitVec.add_assoc]; rfl
  have jump : b.rip + addr 2 + 37 = e.base + addr 64 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (b.rip + addr 2 + 37) = true := by
    rw [jump]
    exact ((loaded ha B fr).2 ⟨64,by rw [bodySize]; decide⟩).1
  have stepEq : t = {b with rip := if 2^64 ≤ total m a i then e.base+addr 64 else e.base+addr 27} := by
    rw [v,onOverflow,step_jcc .b _ B.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [stepEq]
  refine next _ ⟨B.live,?_,B.memory,B.regs,B.direction,?_⟩ regs
  · split <;> rfl
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact B.fp

private theorem branch27 (ha : admitted e m a) {s : Cpu} (h : At e s 27 mem) (fr : Frame m a mem)
    {tail : Log} {data : List DataAccess}
    (next : ∀ t, At e t (if s.regs.get .r10 = 0 then 35 else 32) mem →
      t.regs = s.regs → Runs e m a t tail data) :
    Runs e m a s ((e.base+addr 27,checkMode) :: (e.base+addr 30,skipWrite) :: tail) (data) := by
  obtain ⟨b,w⟩ : ∃ b, b = step checkMode s := ⟨_,rfl⟩
  refine prepend ha h (loaded ha h fr) rfl (by decide) w rfl rfl rfl (items := []) rfl ?_
  have stepTest := step_test_reg_reg .q .r10 .r10 (len := 3) (s := s) h.live
  have B : At e b 30 mem := by
    rw [w,checkMode,stepTest]
    exact h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ => rfl) rfl rfl
  have flag : Cc.e.eval b.flags = decide (s.regs.get .r10 = 0) := by
    rw [w,checkMode,stepTest]
    change ((Flags.logic .q _ _ _).zf) = _
    simp only [Flags.logic,Flags.fromResult,Value.isZero,getReg_q,trunc_q,BitVec.and_self]
    apply Bool.eq_iff_iff.mpr
    simp [beq_iff_eq]
  have regs : b.regs = s.regs := by rw [w,checkMode,stepTest]
  obtain ⟨t,v⟩ : ∃ t, t = step skipWrite b := ⟨_,rfl⟩
  refine prepend ha B (loaded ha B fr) rfl (by decide) v rfl rfl rfl (items := []) rfl ?_
  have fall : b.rip + addr 2 = e.base + addr 32 := by rw [B.pc,BitVec.add_assoc]; rfl
  have jump : b.rip + addr 2 + 3 = e.base + addr 35 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (b.rip + addr 2 + 3) = true := by
    rw [jump]
    exact ((loaded ha B fr).2 ⟨35,by rw [bodySize]; decide⟩).1
  have stepEq : t = {b with rip := if s.regs.get .r10 = 0 then e.base+addr 35 else e.base+addr 32} := by
    rw [v,skipWrite,step_jcc .e _ B.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [stepEq]
  refine next _ ⟨B.live,?_,B.memory,B.regs,B.direction,?_⟩ regs
  · split <;> rfl
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact B.fp

private theorem branch48 (ha : admitted e m a) {s : Cpu} (h : At e s 48 mem) (fr : Frame m a mem)
    {tail : Log} {data : List DataAccess}
    (next : ∀ t, At e t (if s.regs.get .r10 ≠ 0 then 61 else 53) mem →
      t.regs = s.regs → Runs e m a t tail data) :
    Runs e m a s ((e.base+addr 48,checkMode) :: (e.base+addr 51,finished) :: tail) (data) := by
  obtain ⟨b,w⟩ : ∃ b, b = step checkMode s := ⟨_,rfl⟩
  refine prepend ha h (loaded ha h fr) rfl (by decide) w rfl rfl rfl (items := []) rfl ?_
  have stepTest := step_test_reg_reg .q .r10 .r10 (len := 3) (s := s) h.live
  have B : At e b 51 mem := by
    rw [w,checkMode,stepTest]
    exact h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ => rfl) rfl rfl
  have flag : Cc.ne.eval b.flags = decide (s.regs.get .r10 ≠ 0) := by
    rw [w,checkMode,stepTest]
    change (!(Flags.logic .q _ _ _).zf) = _
    simp only [Flags.logic,Flags.fromResult,Value.isZero,getReg_q,trunc_q,BitVec.and_self]
    apply Bool.eq_iff_iff.mpr
    simp [beq_iff_eq]
  have regs : b.regs = s.regs := by rw [w,checkMode,stepTest]
  obtain ⟨t,v⟩ : ∃ t, t = step finished b := ⟨_,rfl⟩
  refine prepend ha B (loaded ha B fr) rfl (by decide) v rfl rfl rfl (items := []) rfl ?_
  have fall : b.rip + addr 2 = e.base + addr 53 := by rw [B.pc,BitVec.add_assoc]; rfl
  have jump : b.rip + addr 2 + 8 = e.base + addr 61 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (b.rip + addr 2 + 8) = true := by
    rw [jump]
    exact ((loaded ha B fr).2 ⟨61,by rw [bodySize]; decide⟩).1
  have stepEq : t = {b with rip := if s.regs.get .r10 ≠ 0 then e.base+addr 61 else e.base+addr 53} := by
    rw [v,finished,step_jcc .ne _ B.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [stepEq]
  refine next _ ⟨B.live,?_,B.memory,B.regs,B.direction,?_⟩ regs
  · split <;> rfl
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact B.fp


private def startLog (e : Env) (tail : Log) : Log :=
  (e.base+addr 3,loadCount) :: (e.base+addr 6,dstPtr) :: (e.base+addr 10,srcPtr) :: tail

private def nextLog (e : Env) (tail : Log) : Log :=
  (e.base+addr 35,bumpDst) :: (e.base+addr 39,bumpSrc) :: (e.base+addr 43,decCount) :: (e.base+addr 46,again) :: tail

private def readLog (e : Env) (tail : Log) : Log :=
  (e.base+addr 14,checkSize) :: (e.base+addr 17,atEnd) :: (e.base+addr 19,loadDst) :: (e.base+addr 22,addSrc) :: (e.base+addr 25,onOverflow) :: tail

private def readData (a : Args) (i : Nat) (data : List DataAccess) :=
  (⟨false,addr (cell a.dst i),8⟩ : DataAccess) :: ⟨false,addr (cell a.src i),8⟩ :: data

private def path (e : Env) (w : Bool) (tail : Log) : Nat → Log
  | 0 => tail
  | n+1 => readLog e ((e.base+addr 27,checkMode) :: (e.base+addr 30,skipWrite) ::
      (if w then (e.base+addr 32,writeDst) :: nextLog e (path e w tail n)
       else nextLog e (path e w tail n)))

private def items (a : Args) (w : Bool) (data : List DataAccess) : Nat → Nat → List DataAccess
  | _, 0 => data
  | i, n+1 => readData a i (if w then ⟨true,addr (cell a.dst i),8⟩ :: items a w data (i+1) n
      else items a w data (i+1) n)

private def flag (w : Bool) : Val := if w then 1 else 0

private def Chain (e : Env) (m : Memory) (a : Args) (w : Bool) (i : Nat)
    (tail : Log) (data : List DataAccess) : Prop :=
  ∀ (mem : Mem) (s : Cpu), At e s 14 mem → Prefix m a (if w then i else 0) mem.read →
    s.regs.get .r8 = addr (cell a.dst i) → s.regs.get .r9 = addr (cell a.src i) →
    s.regs.get .rcx = addr (a.count-i) → s.regs.get .r10 = flag w → Runs e m a s tail data

private theorem inspect (ha : admitted e m a) (he : Entry m a) (lt : i < a.count)
    (next : ∀ (mem : Mem) (s : Cpu), At e s (if 2^64 ≤ total m a i then 64 else 27) mem →
      Prefix m a (if w then i else 0) mem.read →
      s.regs.get .r8 = addr (cell a.dst i) → s.regs.get .r9 = addr (cell a.src i) →
      s.regs.get .rcx = addr (a.count-i) → s.regs.get .r10 = flag w →
      s.regs.get .rax = addr (total m a i) → Runs e m a s tail data) :
    Chain e m a w i (readLog e tail) (readData a i data) := by
  intro mem s h pre dst src cnt mode
  have fr : Frame m a mem := pre.outside he (by split <;> omega)
  obtain ⟨l,rgt⟩ := pre.access he lt (by split <;> omega)
  refine branch14 ha h fr ?_
  intro t T keep
  have ne : s.regs.get .rcx ≠ 0 := by rw [cnt,ne_eq,he.remaining (Nat.le_of_lt lt)];omega
  rw [ite_eq_right ne] at T
  refine step19 ha T fr (cell a.dst i) (by rw [keep,dst]) (he.dstFit lt) ?_
  intro b B val kb
  refine branch22 ha B fr i (val.trans (congrArg addr l))
    (by rw [kb _ (by decide),keep,src]) (he.srcFit lt) rgt ?_
  rintro d D ⟨sum,kd⟩
  refine next mem d D pre ?_ ?_ ?_ ?_ sum
  all_goals rw [kd _ (by decide),kb _ (by decide),keep]; assumption

private theorem advance (ha : admitted e m a) (he : Entry m a) (lt : i < a.count)
    (next : Chain e m a w (i+1) tail data)
    {s : Cpu} (h : At e s 35 mem) (pre : Prefix m a (if w then i+1 else 0) mem.read)
    (dst : s.regs.get .r8 = addr (cell a.dst i)) (src : s.regs.get .r9 = addr (cell a.src i))
    (cnt : s.regs.get .rcx = addr (a.count-i)) (mode : s.regs.get .r10 = flag w) :
    Runs e m a s (nextLog e tail) data := by
  have fr : Frame m a mem := pre.outside he (by split <;> omega)
  refine step35 ha h fr ?_
  intro t T val kt
  refine step39 ha T fr ?_
  intro b B v kb
  refine step43 ha B fr ?_
  intro d D n kd
  refine jump46 ha D fr ?_
  intro f F kf
  refine next mem f F pre ?_ ?_ ?_ ?_
  · rw [kf,kd _ (by decide),kb _ (by decide),val,dst,nextCell]
  · rw [kf,kd _ (by decide),v,kt _ (by decide),src,nextCell]
  · rw [kf,n,kb _ (by decide),kt _ (by decide),cnt,pred lt]
  · rw [kf,kd _ (by decide),kb _ (by decide),kt _ (by decide),mode]

private theorem loop (ha : admitted e m a) (he : Entry m a) (n i : Nat)
    (le : i+n ≤ stop m a) (next : Chain e m a w (i+n) tail data) :
    Chain e m a w i (path e w tail n) (items a w data i n) := by
  induction n generalizing i with
  | zero => rw [path,items];exact next
  | succ n ih =>
    have lt : i < stop m a := by omega
    have l := Nat.lt_of_lt_of_le lt (bound m a)
    have ok := success m a lt
    rw [path,items]
    refine inspect ha he l ?_
    intro mem s h pre dst src cnt mode sum
    rw [ite_eq_right (Nat.not_le.mpr ok)] at h
    rw [show i+(n+1) = i+1+n by omega] at next
    have rest := ih (i+1) (by omega) next
    have fr : Frame m a mem := pre.outside he (by split <;> omega)
    refine branch27 ha h fr ?_
    intro t T kt
    rw [← kt] at dst src cnt mode sum
    rw [← kt,mode] at T
    cases w with
    | false =>
      exact advance ha he l rest T pre dst src cnt mode
    | true =>
      have H : At e t 32 t.mem := ⟨T.live,T.pc,rfl,T.regs,T.direction,T.fp⟩
      rw [← T.memory] at pre fr
      refine write ha H fr .r8 .rax 0 3 _ _ (he.dstFit l) ok
        (by rw [dst];exact BitVec.add_zero _) sum rfl (by decide) ?_
      intro b B kb store
      exact advance ha he l rest B (Prefix.next pre he l store)
        (by rw [kb,dst]) (by rw [kb,src]) (by rw [kb,cnt]) (by rw [kb,mode])


private def retData (e : Env) : List DataAccess := [⟨false,e.cpu.regs.get .rsp,8⟩]

private def successLog (e : Env) : Log :=
  (e.base+addr 14,checkSize) :: (e.base+addr 17,atEnd) :: (e.base+addr 48,checkMode) :: (e.base+addr 51,finished) :: (e.base+addr 61,zeroStatus) :: (e.base+addr 63,returnInstr) :: []

private def suffixLog (e : Env) (a : Args) (i : Nat) : Log :=
  if i = a.count then
    (e.base+addr 14,checkSize) :: (e.base+addr 17,atEnd) :: (e.base+addr 48,checkMode) :: (e.base+addr 51,finished) :: (e.base+addr 53,setMode) :: (e.base+addr 59,restart) ::
      startLog e (path e true (successLog e) a.count)
  else readLog e ((e.base+addr 64,overflowStatus) :: (e.base+addr 69,returnInstr) :: [])

private def suffixData (e : Env) (a : Args) (i : Nat) :=
  if i = a.count then (⟨false,addr a.query,8⟩ : DataAccess) :: items a true (retData e) 0 a.count
  else readData a i (retData e)

def trace (e : Env) (m : Memory) (a : Args) : Log :=
  (e.base+addr 0,zeroMode) :: startLog e (path e false (suffixLog e a (stop m a)) (stop m a))

def accesses (e : Env) (m : Memory) (a : Args) :=
  (⟨false,addr a.query,8⟩ : DataAccess) :: items a false (suffixData e a (stop m a)) 0 (stop m a)

private theorem start (ha : admitted e m a) (he : Entry m a)
    (next : Chain e m a w 0 tail data) {s : Cpu} (h : At e s 3 mem)
    (eq : mem.read = m) (mode : s.regs.get .r10 = flag w) :
    Runs e m a s (startLog e tail) (⟨false,addr a.query,8⟩ :: data) := by
  have fr : Frame m a mem := fun q _ => congrFun eq q
  have query : s.regs.get .rdx = addr a.query :=
    (h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.argValues 2 (by simp [argsList]))
  refine step3 ha h fr _ query he.queryFit ?_
  intro b B cnt kb
  have dst : b.regs.get .rdi = addr a.dst :=
    (B.regs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.argValues 0 (by simp [argsList]))
  refine step6 ha B fr ?_
  intro t T l kt
  have src : t.regs.get .rsi = addr a.src :=
    (T.regs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.argValues 1 (by simp [argsList]))
  refine step10 ha T fr ?_
  intro d D r kd
  refine next mem d D ?_ ?_ ?_ ?_ ?_
  · simp only [ite_self];exact empty (congrFun eq)
  · rw [kd _ (by decide),l,dst];exact (BitVec.ofNat_add ..).symm
  · rw [r,src];exact (BitVec.ofNat_add ..).symm
  · rw [kd _ (by decide),kt _ (by decide),cnt,eq,he.countEq,Nat.sub_zero]
  · rw [kd _ (by decide),kt _ (by decide),kb _ (by decide),mode]

private theorem finish (ha : admitted e m a) (he : Entry m a) (ok : stop m a = a.count) :
    Chain e m a true a.count (successLog e) (retData e) := by
  intro mem s h pre dst src cnt mode
  have fr : Frame m a mem := pre.outside he (Nat.le_refl _)
  refine branch14 ha h fr ?_
  intro t T kt
  have eq : s.regs.get .rcx = 0 := by rw [cnt,Nat.sub_self];rfl
  rw [ite_eq_left eq] at T
  refine branch48 ha T fr ?_
  intro b B _
  have ne : t.regs.get .r10 ≠ 0 := by rw [kt,mode];decide
  rw [ite_eq_left ne] at B
  obtain ⟨d,w⟩ : ∃ d, d = step zeroStatus b := ⟨_,rfl⟩
  obtain ⟨D,zero⟩ := zeroed B w
  refine prepend ha B (loaded ha B fr) rfl (by decide) w rfl rfl rfl (items := []) rfl ?_
  exact done ha 63 rfl (by decide) d D 0 (by decide) zero ⟨Prefix.done pre ok,fr⟩

private theorem suffix (ha : admitted e m a) (he : Entry m a) :
    Chain e m a false (stop m a) (suffixLog e a (stop m a)) (suffixData e a (stop m a)) := by
  unfold suffixLog suffixData
  by_cases ok : stop m a = a.count
  · rw [ite_eq_left ok,ite_eq_left ok,ok]
    intro mem s h pre dst src cnt mode
    have fr : Frame m a mem := fun q _ => Prefix.same pre q
    refine branch14 ha h fr ?_
    intro t T kt
    have eq : s.regs.get .rcx = 0 := by rw [cnt,Nat.sub_self];rfl
    rw [ite_eq_left eq] at T
    refine branch48 ha T fr ?_
    intro b B _
    have z : t.regs.get .r10 = 0 := by rw [kt,mode];rfl
    rw [ite_eq_right (fun h => h z)] at B
    refine step53 ha B fr ?_
    intro d D v _
    refine jump59 ha D fr ?_
    intro f F kf
    exact start ha he (loop ha he a.count 0 (by omega)
      (by rw [Nat.zero_add];exact finish ha he ok)) F (funext (Prefix.same pre)) (by rw [kf,v];rfl)
  rw [ite_eq_right ok,ite_eq_right ok]
  have lt := Nat.lt_of_le_of_ne (bound m a) ok
  refine inspect ha he lt ?_
  intro mem s h pre _ _ _ _ _
  rw [ite_eq_left (overflow m a lt)] at h
  have fr : Frame m a mem := fun q _ => Prefix.same pre q
  refine step64 ha h fr ?_
  intro t T v _
  exact done ha 69 rfl (by decide) t T 4 (by decide) v ⟨failResult lt (Prefix.same pre),fr⟩

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  have h0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩

  have fr : Frame m a e.cpu.mem := fun q _ => ha.2.memory q
  refine step0 ha h0 fr ?_
  intro s h mode _
  exact start ha he (loop ha he (stop m a) 0 (by omega)
    (by rw [Nat.zero_add];exact suffix ha he)) h (funext ha.2.memory) mode

private def allowed (e : Env) (_m : Memory) (a : Args) (x : DataAccess) : Prop :=
  x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ ∀ j, j < x.bytes →
    if x.write then Within a.dst a.extent (x.address+addr j) else Readable a (x.address+addr j)

private theorem accessOk (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    (x : DataAccess) (hx : x ∈ accesses e m a) : allowed e m a x := by

  have query : allowed e m a ⟨false,addr a.query,8⟩ :=
    .inr (fun j hj => .inr (.inr (within_of_add he.queryFit hj)))
  have ret (h : x ∈ retData e) : allowed e m a x :=
    .inl (List.mem_singleton.mp h)
  have pair (i : Nat) (lt : i < a.count) (t : List DataAccess)
      (rest : x ∈ t → allowed e m a x) (h : x ∈ readData a i t) : allowed e m a x := by
    simp only [readData,List.mem_cons] at h
    rcases h with rfl|rfl|h
    · exact .inr (fun j hj => .inl (he.dst lt _ (within_of_add (he.dstFit lt) hj)))
    · exact .inr (fun j hj => .inr (.inl (he.src lt _ (within_of_add (he.srcFit lt) hj))))
    · exact rest h
  have aux (w : Bool) (t : List DataAccess) (rest : x ∈ t → allowed e m a x)
      (n i : Nat) (le : i+n ≤ a.count) (h : x ∈ items a w t i n) : allowed e m a x := by
    induction n generalizing i with
    | zero => rw [items] at h;exact rest h
    | succ n ih =>
      have lt : i < a.count := by omega
      rw [items] at h
      refine pair i lt _ ?_ h
      split
      · intro hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact .inr (fun j hj => he.dst lt _ (within_of_add (he.dstFit lt) hj))
        exact ih (i+1) (by omega) hx
      · exact ih (i+1) (by omega)
  rcases List.mem_cons.mp hx with rfl|h
  · exact query
  have le := bound m a
  refine aux false _ ?_ (stop m a) 0 (by omega) h
  unfold suffixData
  split
  · intro hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact query
    exact aux true _ ret a.count 0 (by omega) hx
  · exact pair _ (by omega) _ ret

private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e) (he : Entry m a) (hacc : accessList obs = accesses e m a)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then contract.writable m a q else contract.readable m a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hraw := (List.mem_filter.mp hx).1
  clear hx hq
  rcases accessOk e m a he x hraw with rfl|ok
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact ok j (List.mem_range.mp hj)

private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn







private theorem pathSize (e : Env) (w : Bool) (tail : Log) (n : Nat) :
    (path e w tail n).length ≤ tail.length+13*n := by
  induction n with
  | zero => simp [path]
  | succ n ih =>
    rw [path,readLog]
    split <;> simp only [nextLog,List.length_cons] <;> omega

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha

  have hrun := execution e m a he ha
  have len : (trace e m a).length ≤ stepBound m a := by
    have first := pathSize e false (suffixLog e a (stop m a)) (stop m a)
    have second := pathSize e true (successLog e) a.count
    have le := bound m a
    simp only [trace,stepBound,startLog,List.length_cons]
    have limit : (suffixLog e a (stop m a)).length ≤ 13*a.count+15 := by
      unfold suffixLog
      split <;> simp only [startLog,readLog,successLog,List.length_cons,List.length_nil] at second ⊢ <;> omega
    omega
  have live : (trace e m a).map Prod.snd ≠ [] := by
    simp [trace]
  generalize trace e m a = tr at hrun len live
  obtain ⟨f,hr,hcl,habi,mem,hacc,hc,hsp⟩ := hrun
  refine ⟨⟨f,project e f tr,⟨tr,hr,hcl,rfl⟩⟩,?_⟩
  intro f' run ⟨tr',hr',hcl',hrun'⟩
  obtain ⟨rfl,rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun']

  refine ⟨{ result := mem.1
            writes := fun q hq => Or.inl (dataAllowed ha.1 he hacc true q hq)
            reads := fun q hq => Or.inl (dataAllowed ha.1 he hacc false q hq)
            unchanged := fun q hq _ _ => mem.2 q hq
            rollback := fun hn q _ => rollback mem.1 hn q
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
    (he : Entry m₁ a) (_he' : Entry m₂ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a := by

  have eq := stopAgree he (m' := m₂) (fun p h => hm p h (fun n => n))
  have l (w : Bool) (t : Log) (n : Nat) : path e₁ w t n = path e₂ w t n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [path,readLog,nextLog,hp.1,ih]
  have same (i : Nat) : suffixLog e₁ a i = suffixLog e₂ a i := by
    simp only [suffixLog,startLog,readLog,successLog,l,hp.1]
  exact ⟨by simp only [trace,startLog,l,same,eq,hp.1],
    by simp only [accesses,suffixData,retData,eq,hp.2.2.2.2.2.1]⟩

theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂

  have u := execution e₁ m₁ a he₁ ha₁
  have v := execution e₂ m₂ a he₂ ha₂
  obtain ⟨ht,hd⟩ := samePath he₁ he₂ hpub hm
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

abbrev ControlTrace : Prop := Lantern.Reference.AddDeltas.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨q₂, hw₂, hcl₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨l₁, hr₁, hclose₁, rfl⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, rfl⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  exact congrArg (List.map Prod.fst) (samePath he₁ he₂ hpub hm).1

set_option maxHeartbeats 7000000 in
theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000
  let args : Args := ⟨0x20000,0x30000,0x40000,24,24,0⟩
  let mem : Mem := ((((mkCodeMem base imageBytes).write 0x20000 24).write 0x20008 24).write
    0x30000 24).write 0x30008 24
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((Regs.set default .rdi (addr args.dst)).set .rsi (addr args.src)).set
      .rdx (addr args.query)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes).size, fetchAt (imageBytes) (instrAt) base, bytesLoaded (imageBytes) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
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
      rcases hi with rfl | rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 ∨ i = 2 := by change i < 3 at hi; omega
      rcases h with rfl | rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes).size)
        rw [bodySize]; bv_omega
      · change ¬Readable args p; simp only [Readable,args,Within]; omega
      · change ¬Within args.dst args.extent p
        simp only [args,Within];omega
    · intro p hp
      change Within args.dst args.extent p at hp
      simp only [args,Within] at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; bv_omega


end Lantern.X86_64.AddDeltas
