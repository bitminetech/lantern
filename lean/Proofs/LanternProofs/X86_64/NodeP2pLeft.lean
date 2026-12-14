import LanternReference.GetMaxPayloadGasLimit
import LanternReference.NodeP2pLeft
import LanternModels.X86_64.lantern_node_p2p_leftImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.NodeP2pLeft

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeP2pLeft Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

private abbrev contract := spec


abbrev imageBytes := lantern_node_p2p_left.bytes0

abbrev stepBound (_ : Memory) (a : Args) : Nat := 16*a.bytes+12

private def loadBytes : Instr := ⟨.mov .q (.reg .rsi) (.mem { base := some .rsi }), 3⟩
private def loadSkip : Instr := ⟨.mov .q (.reg .rdx) (.mem { base := some .rdx }), 3⟩
private def firstEnd : Instr := ⟨.mov .q (.reg .r8) (.reg .rsi), 3⟩
private def zeroTotal : Instr := ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩
private def cmpSize : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .rsi), 3⟩
private def atEnd : Instr := ⟨.jcc .e 38, 2⟩
private def getRecord : Instr := ⟨.lea .q .r10 { base := some .rdi, index := some .rax }, 4⟩
private def checkKind : Instr := ⟨.bin .cmp .q (.mem { base := some .r10, disp := 8 }) (.imm 8), 5⟩
private def notP2p : Instr := ⟨.jcc .ne 22, 2⟩
private def checkSkip : Instr := ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩
private def keepRecord : Instr := ⟨.jcc .e 5, 2⟩
private def decSkip : Instr := ⟨.un .dec .q (.reg .rdx), 3⟩
private def skipRecord : Instr := ⟨.jmp (.rel 12), 2⟩
private def cmpFirst : Instr := ⟨.bin .cmp .q (.reg .r8) (.reg .rsi), 3⟩
private def hasFirst : Instr := ⟨.jcc .ne 3, 2⟩
private def setFirst : Instr := ⟨.mov .q (.reg .r8) (.reg .rax), 3⟩
private def sumBytes : Instr := ⟨.bin .add .q (.reg .r9) (.mem { base := some .r10, disp := 16 }), 4⟩
private def bump : Instr := ⟨.bin .add .q (.reg .rax) (.mem { base := some .r10 }), 3⟩
private def again : Instr := ⟨.jmp (.rel (-43)), 2⟩
private def publishFirst : Instr := ⟨.mov .q (.mem { base := some .rcx }) (.reg .r8), 3⟩
private def publishTotal : Instr := ⟨.mov .q (.mem { base := some .rcx, disp := 8 }) (.reg .r9), 4⟩
private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

def program : List (Nat × Instr × List UInt8) :=
  [(0, loadBytes, [0x48, 0x8b, 0x36]),
   (3, loadSkip, [0x48, 0x8b, 0x12]),
   (6, zeroStatus, [0x31, 0xc0]),
   (8, firstEnd, [0x49, 0x89, 0xf0]),
   (11, zeroTotal, [0x45, 0x31, 0xc9]),
   (14, cmpSize, [0x48, 0x39, 0xf0]),
   (17, atEnd, [0x74, 0x26]),
   (19, getRecord, [0x4c, 0x8d, 0x14, 0x07]),
   (23, checkKind, [0x49, 0x83, 0x7a, 0x08, 0x08]),
   (28, notP2p, [0x75, 0x16]),
   (30, checkSkip, [0x48, 0x85, 0xd2]),
   (33, keepRecord, [0x74, 0x05]),
   (35, decSkip, [0x48, 0xff, 0xca]),
   (38, skipRecord, [0xeb, 0x0c]),
   (40, cmpFirst, [0x49, 0x39, 0xf0]),
   (43, hasFirst, [0x75, 0x03]),
   (45, setFirst, [0x49, 0x89, 0xc0]),
   (48, sumBytes, [0x4d, 0x03, 0x4a, 0x10]),
   (52, bump, [0x49, 0x03, 0x02]),
   (55, again, [0xeb, 0xd5]),
   (57, publishFirst, [0x4c, 0x89, 0x01]),
   (60, publishTotal, [0x4c, 0x89, 0x49, 0x08]),
   (64, zeroStatus, [0x31, 0xc0]),
   (66, returnInstr, [0xc3])]

theorem encodingMatches : (program).flatMap (·.2.2) = (imageBytes).data.toList := by decide

def instrAt (offset : Nat) : Option Instr :=
  ((program).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize : (imageBytes).size = 67 := by decide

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
  regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdx → g ≠ .r8 → g ≠ .rsi → g ≠ .r10 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdx → g ≠ .r8 → g ≠ .rsi → g ≠ .r10 → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd he8 hs ht => (regs g hg hc hd he8 hs ht).trans (h.regs g hg hc hd he8 hs ht),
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
  ∃ f, Run e.fetch s tr f ∧ closes 0 tr = true ∧ (f.regs.get .rax).toNat = Status.OK ∧
    machine.returned e f ∧ (spec.result m a (f.regs.get .rax).toNat f.mem.read ∧
    (∀ q, ¬spec.writable m a q → f.mem.read q = m q)) ∧ accessList (observe s (tr.map Prod.snd)) = acc ∧
    calls e (observe s (tr.map Prod.snd)) = [] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp)

private theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)


private theorem afterStore {e : Env} {a : Args} {m : Memory} (ha : admitted e m a)
    {mem : Mem} (unchanged : ∀ p, ¬Within a.out 16 p → mem.read p = m p) :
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
    (fits : i + op.len ≤ 67) (ht : t = step op s)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    {items : List DataAccess} (acc : accessOf op s = items)
    {rest : Log} {remaining : List DataAccess}
    (tail : Runs e m a t rest remaining) :
    Runs e m a s ((e.base+addr i,op)::rest) (items ++ remaining) := by
  obtain ⟨f,walk,closed,status,abi,frame,data,callsTail,sp⟩ := tail
  have obs : observe s (((e.base+addr i,op)::rest).map Prod.snd) =
      (s,op)::observe t (rest.map Prod.snd) := by
    rw [ht]; rfl
  refine ⟨f,?_,?_,status,abi,frame,?_,?_,?_⟩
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
    (i : Nat) (op : instrAt i = some returnInstr) (bound : i+1 ≤ 67)
    (s : Cpu) {mem : Mem} (p : At e s i mem) (zero : s.regs.get .rax = 0)
    (ok : result m a Status.OK mem.read ∧ (∀ q, ¬Within a.out 16 q → mem.read q = m q)) :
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
    have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .r9 ∧ g ≠ .rdx ∧ g ≠ .r8 ∧ g ≠ .rsi ∧ g ≠ .r10 := by
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (gf g hr.1).trans (p.regs g hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2)
  have post : (f.regs.get .rax).toNat = Status.OK :=
    congrArg BitVec.toNat ((gf .rax (by decide)).trans zero)
  refine ⟨f,?_,rfl,post,⟨preserved,(returnFP p.live can).trans p.fp⟩,?_,?_,rfl,?_⟩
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
  exact ⟨h.same (len := 2) l pc m (fun x hx _ _ _ _ _ => g x hx) df (zeroFP h.live),v⟩

private theorem loaded {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) :
    bytesLoaded imageBytes e.base s.mem := by
  rw [h.memory, ← ha.1.loaded]
  exact ha.2.loaded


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
    {s : Cpu} {i : Nat} (h : At e s i s.mem) (frame : ∀ q, ¬Within a.out 16 q → s.mem.read q = m q)
    (base src : GPR) (d len p v : Nat) (fit : Fits p 8) (bound : v < 2^64)
    (ptr : s.regs.get base + addr d = addr p) (val : s.regs.get src = addr v)
    (op : instrAt i = some (writeWord base src d len)) (room : i+len ≤ 67)
    {rest : Log} {remaining : List DataAccess}
    (next : ∀ t : Cpu, At e t (i+len) t.mem → t.regs = s.regs →
      Lantern.Reference.NodeP2pLeft.Store s.mem.read t.mem.read p v → Runs e m a t rest remaining) :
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


variable {e : Env} {m : Memory} {a : Args} {i n : Nat}

private def finishLog (e : Env) : Log :=
  [(e.base+addr 57,publishFirst),(e.base+addr 60,publishTotal),
    (e.base+addr 64,zeroStatus),(e.base+addr 66,returnInstr)]

private def finishData (e : Env) (a : Args) : List DataAccess :=
  [⟨true,addr a.out,8⟩,⟨true,addr (a.out+8),8⟩,⟨false,e.cpu.regs.get .rsp,8⟩]

private theorem finish (ha : admitted e m a) (he : Entry m a)
    {s : Cpu} (h : At e s 57 e.cpu.mem)
    (first : s.regs.get .r8 = addr (ref m a).first)
    (total : s.regs.get .r9 = addr (ref m a).total) :
    Runs e m a s (finishLog e) (finishData e a) := by
  have out : s.regs.get .rcx = addr a.out :=
    (h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.argValues 3 (by simp [argsList]))
  have eq : s.mem.read = m := by rw [h.memory];exact funext ha.2.memory
  have H : At e s 57 s.mem := ⟨h.live,h.pc,rfl,h.regs,h.direction,h.fp⟩
  refine write ha H (fun q _ => congrFun eq q) .rcx .r8 0 3 a.out (ref m a).first he.outFit
    (he.firstLt (Nat.le_refl _)) (by rw [out];exact BitVec.add_zero _) first rfl (by decide) ?_
  intro t T keep st
  rw [eq] at st
  have frame : ∀ q, ¬Within a.out 16 q → t.mem.read q = m q := by
    intro q hq
    exact st.outside q (by unfold Within at *;omega)
  refine write ha T frame .rcx .r9 8 4 (a.out+8) (ref m a).total he.outFit8
    (he.totalLt (Nat.le_refl _)) (by rw [keep,out];exact (BitVec.ofNat_add ..).symm)
    (by rw [keep,total]) rfl (by decide) ?_
  intro b B _ bt
  have frame2 : ∀ q, ¬Within a.out 16 q → b.mem.read q = m q :=
    fun q hq => (bt.outside q (by unfold Within at *;omega)).trans (frame q hq)
  obtain ⟨d,w⟩ : ∃ d, d = step zeroStatus b := ⟨_,rfl⟩
  obtain ⟨D,zero⟩ := zeroed B w
  refine prepend ha B (afterStore ha frame2) rfl (by decide) w rfl rfl rfl (items := []) rfl ?_
  exact done ha 66 rfl (by decide) d D zero ⟨publishBoth he st bt,frame2⟩

private theorem loadBytesStep {s : Cpu} (h : s.ms = none) :
    step loadBytes s =
      (s.setReg .q .rsi (s.mem.readSize .q (s.regs.get .rsi))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,loadBytes,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult]
  <;> rfl

private theorem loadSkipStep {s : Cpu} (h : s.ms = none) :
    step loadSkip s =
      (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rdx))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,loadSkip,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult]
  <;> rfl

private theorem firstEndStep {s : Cpu} (h : s.ms = none) :
    step firstEnd s =
      (s.setReg .q .r8 (s.regs.get .rsi)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,firstEnd,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult]
  <;> rfl

private theorem getRecordStep {s : Cpu} (h : s.ms = none) :
    step getRecord s =
      (s.setReg .q .r10 (s.regs.get .rdi + s.regs.get .rax)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,getRecord,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult]
  <;> rfl

private theorem setFirstStep {s : Cpu} (h : s.ms = none) :
    step setFirst s =
      (s.setReg .q .r8 (s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,setFirst,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult]
  <;> rfl

private theorem sumBytesStep {s : Cpu} (h : s.ms = none) :
    step sumBytes s =
      ((s.setFlags (Flags.add .q (s.regs.get .r9) (s.mem.readSize .q (s.regs.get .r10 + 16)) s.flags)).setReg .q .r9
        (s.regs.get .r9 + s.mem.readSize .q (s.regs.get .r10 + 16))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,sumBytes,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult]
  <;> rfl

private theorem bumpStep {s : Cpu} (h : s.ms = none) :
    step bump s =
      ((s.setFlags (Flags.add .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .r10)) s.flags)).setReg .q .rax
        (s.regs.get .rax + s.mem.readSize .q (s.regs.get .r10))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,bump,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,
    show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult]
  <;> rfl

private theorem compareStep {s : Cpu} (h : s.ms = none) :
    step cmpSize s =
      (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .rsi) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,cmpSize,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.readMem,Ea.addr,Ea.offset]

private theorem cmpFirstStep {s : Cpu} (h : s.ms = none) :
    step cmpFirst s =
      (s.setFlags (Flags.sub .q (s.regs.get .r8) (s.regs.get .rsi) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,cmpFirst,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.readMem,Ea.addr,Ea.offset]

private theorem checkKindStep {s : Cpu} (h : s.ms = none) :
    X86.step checkKind s =
      (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.get .r10 + 8)) 8 s.flags)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,checkKind,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.readMem,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_comm]


private theorem cc_ne (a b : Val) (f : Flags) :
    Cc.eval .ne (Flags.sub .q a b f) = decide (a ≠ b) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',beq_eq_false_iff_ne, decide_eq_true_eq]
  bv_omega



private def carry (e : Env) (m : Memory) (a : Args) (i : Nat) (tail : Log) :=
  (e.base+addr 40,cmpFirst) :: (e.base+addr 43,hasFirst) :: (if (progress m a i).first = a.bytes then
    (e.base+addr 45,setFirst) :: (e.base+addr 48,sumBytes) :: tail else (e.base+addr 48,sumBytes) :: tail)

private def picked (e : Env) (m : Memory) (a : Args) (i : Nat) (tail : Log) :=
  (e.base+addr 30,checkSkip) :: (e.base+addr 33,keepRecord) :: (if (progress m a i).skip = 0 then
    carry e m a i tail else (e.base+addr 35,decSkip) :: (e.base+addr 38,skipRecord) :: tail)

private def classify (e : Env) (m : Memory) (a : Args) (i : Nat) (tail : Log) :=
  (e.base+addr 19,getRecord) :: (e.base+addr 23,checkKind) :: (e.base+addr 28,notP2p) ::
    (if kind m a i = 8 then picked e m a i tail else tail)

private def path (e : Env) (m : Memory) (a : Args) : Nat → Nat → Log
  | _, 0 => (e.base+addr 14,cmpSize) :: (e.base+addr 17,atEnd) :: finishLog e
  | i, n+1 => (e.base+addr 14,cmpSize) :: (e.base+addr 17,atEnd) :: classify e m a i
      ((e.base+addr 52,bump) :: (e.base+addr 55,again) :: path e m a (i+1) n)

private def items (e : Env) (m : Memory) (a : Args) : Nat → Nat → List DataAccess
  | _, 0 => finishData e a
  | i, n+1 =>
      let rest := (⟨false,addr (atIndex m a i),8⟩ : DataAccess) :: items e m a (i+1) n
      ⟨false,addr (atIndex m a i+8),8⟩ ::
        (if kind m a i = 8 then
          if (progress m a i).skip = 0 then ⟨false,addr (atIndex m a i+16),8⟩ :: rest else rest
        else rest)

def trace (e : Env) (m : Memory) (a : Args) :=
  (e.base+addr 0,loadBytes) :: (e.base+addr 3,loadSkip) :: (e.base+addr 6,zeroStatus) :: (e.base+addr 8,firstEnd) :: (e.base+addr 11,zeroTotal) ::
    path e m a 0 (count m a)

def accesses (e : Env) (m : Memory) (a : Args) :=
  (⟨false,addr a.query,8⟩ : DataAccess) :: ⟨false,addr a.accepted,8⟩ :: items e m a 0 (count m a)

private theorem step0 (ha : admitted e m a) {s : Cpu} (h : At e s 0 e.cpu.mem)
    (p : Nat) (ptr : s.regs.get .rsi = addr p) (fit : Fits p 8)
    {tail : Log} {data : List DataAccess}
    (next : ∀ t, At e t 3 e.cpu.mem → t.regs.get .rsi = addr (u64At m p) →
      (∀ g, g ≠ .rsi → t.regs.get g = s.regs.get g) → Runs e m a t tail data) :
    Runs e m a s ((e.base+addr 0,loadBytes) :: tail) (⟨false,addr p,8⟩ :: data) := by
  have eq : s.mem.readSize .q (s.regs.get .rsi) = addr (u64At m p) := by
    rw [ptr,h.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory fit
  have obs : accessOf loadBytes s = [⟨false,addr p,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,loadBytes,Ea.addr,Ea.offset,ptr] <;> exact ptr
  obtain ⟨t,w⟩ : ∃ t, t = step loadBytes s := ⟨_,rfl⟩
  refine prepend ha h (loaded ha h) rfl (by decide) w rfl rfl rfl obs ?_
  refine next t ?_ ?_ ?_
  · rw [w,loadBytesStep h.live]
    refine h.same (len := 3) h.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5 v6
    cases g <;> first | rfl | contradiction
  · rw [w,loadBytesStep h.live,eq]
    rfl
  · intro g hg
    rw [w,loadBytesStep h.live]
    cases g <;> first | rfl | contradiction

private theorem step3 (ha : admitted e m a) {s : Cpu} (h : At e s 3 e.cpu.mem)
    (p : Nat) (ptr : s.regs.get .rdx = addr p) (fit : Fits p 8)
    {tail : Log} {data : List DataAccess}
    (next : ∀ t, At e t 6 e.cpu.mem → t.regs.get .rdx = addr (u64At m p) →
      (∀ g, g ≠ .rdx → t.regs.get g = s.regs.get g) → Runs e m a t tail data) :
    Runs e m a s ((e.base+addr 3,loadSkip) :: tail) (⟨false,addr p,8⟩ :: data) := by
  have eq : s.mem.readSize .q (s.regs.get .rdx) = addr (u64At m p) := by
    rw [ptr,h.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory fit
  have obs : accessOf loadSkip s = [⟨false,addr p,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,loadSkip,Ea.addr,Ea.offset,ptr] <;> exact ptr
  obtain ⟨t,w⟩ : ∃ t, t = step loadSkip s := ⟨_,rfl⟩
  refine prepend ha h (loaded ha h) rfl (by decide) w rfl rfl rfl obs ?_
  refine next t ?_ ?_ ?_
  · rw [w,loadSkipStep h.live]
    refine h.same (len := 3) h.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5 v6
    cases g <;> first | rfl | contradiction
  · rw [w,loadSkipStep h.live,eq]
    rfl
  · intro g hg
    rw [w,loadSkipStep h.live]
    cases g <;> first | rfl | contradiction

private theorem step6 (ha : admitted e m a) {s : Cpu} (h : At e s 6 e.cpu.mem)
    {tail : Log} {data : List DataAccess}
    (next : ∀ t, At e t 8 e.cpu.mem → t.regs.get .rax = 0 →
      (∀ g, g ≠ .rax → t.regs.get g = s.regs.get g) → Runs e m a t tail data) :
    Runs e m a s ((e.base+addr 6,zeroStatus) :: tail) (data) := by
  obtain ⟨t,w⟩ : ∃ t, t = step zeroStatus s := ⟨_,rfl⟩
  refine prepend ha h (loaded ha h) rfl (by decide) w rfl rfl rfl (items := []) rfl ?_
  refine next t ?_ ?_ ?_
  · rw [w,zeroStatus,step_xor_reg_reg .d .rax .rax (len := 2) h.live]
    refine h.same (len := 2) h.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5 v6
    cases g <;> first | rfl | contradiction
  · rw [w,zeroStatus,step_xor_reg_reg .d .rax .rax (len := 2) h.live]
    simp [Value.writeView,Value.trunc]
  · intro g hg
    rw [w,zeroStatus,step_xor_reg_reg .d .rax .rax (len := 2) h.live]
    cases g <;> first | rfl | contradiction

private theorem step8 (ha : admitted e m a) {s : Cpu} (h : At e s 8 e.cpu.mem)
    {tail : Log} {data : List DataAccess}
    (next : ∀ t, At e t 11 e.cpu.mem → t.regs.get .r8 = s.regs.get .rsi →
      (∀ g, g ≠ .r8 → t.regs.get g = s.regs.get g) → Runs e m a t tail data) :
    Runs e m a s ((e.base+addr 8,firstEnd) :: tail) (data) := by
  obtain ⟨t,w⟩ : ∃ t, t = step firstEnd s := ⟨_,rfl⟩
  refine prepend ha h (loaded ha h) rfl (by decide) w rfl rfl rfl (items := []) rfl ?_
  refine next t ?_ ?_ ?_
  · rw [w,firstEndStep h.live]
    refine h.same (len := 3) h.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5 v6
    cases g <;> first | rfl | contradiction
  · rw [w,firstEndStep h.live]
    rfl
  · intro g hg
    rw [w,firstEndStep h.live]
    cases g <;> first | rfl | contradiction

private theorem step11 (ha : admitted e m a) {s : Cpu} (h : At e s 11 e.cpu.mem)
    {tail : Log} {data : List DataAccess}
    (next : ∀ t, At e t 14 e.cpu.mem → t.regs.get .r9 = 0 →
      (∀ g, g ≠ .r9 → t.regs.get g = s.regs.get g) → Runs e m a t tail data) :
    Runs e m a s ((e.base+addr 11,zeroTotal) :: tail) (data) := by
  obtain ⟨t,w⟩ : ∃ t, t = step zeroTotal s := ⟨_,rfl⟩
  refine prepend ha h (loaded ha h) rfl (by decide) w rfl rfl rfl (items := []) rfl ?_
  refine next t ?_ ?_ ?_
  · rw [w,zeroTotal,step_xor_reg_reg .d .r9 .r9 (len := 3) h.live]
    refine h.same (len := 3) h.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5 v6
    cases g <;> first | rfl | contradiction
  · rw [w,zeroTotal,step_xor_reg_reg .d .r9 .r9 (len := 3) h.live]
    simp [Value.writeView,Value.trunc]
  · intro g hg
    rw [w,zeroTotal,step_xor_reg_reg .d .r9 .r9 (len := 3) h.live]
    cases g <;> first | rfl | contradiction

private theorem step19 (ha : admitted e m a) {s : Cpu} (h : At e s 19 e.cpu.mem)
    {tail : Log} {data : List DataAccess}
    (next : ∀ t, At e t 23 e.cpu.mem → t.regs.get .r10 = s.regs.get .rdi + s.regs.get .rax →
      (∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g) → Runs e m a t tail data) :
    Runs e m a s ((e.base+addr 19,getRecord) :: tail) (data) := by
  obtain ⟨t,w⟩ : ∃ t, t = step getRecord s := ⟨_,rfl⟩
  refine prepend ha h (loaded ha h) rfl (by decide) w rfl rfl rfl (items := []) rfl ?_
  refine next t ?_ ?_ ?_
  · rw [w,getRecordStep h.live]
    refine h.same (len := 4) h.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5 v6
    cases g <;> first | rfl | contradiction
  · rw [w,getRecordStep h.live]
    rfl
  · intro g hg
    rw [w,getRecordStep h.live]
    cases g <;> first | rfl | contradiction

private theorem step35 (ha : admitted e m a) {s : Cpu} (h : At e s 35 e.cpu.mem)
    {tail : Log} {data : List DataAccess}
    (next : ∀ t, At e t 38 e.cpu.mem → t.regs.get .rdx = s.regs.get .rdx - 1 →
      (∀ g, g ≠ .rdx → t.regs.get g = s.regs.get g) → Runs e m a t tail data) :
    Runs e m a s ((e.base+addr 35,decSkip) :: tail) (data) := by
  obtain ⟨t,w⟩ : ∃ t, t = step decSkip s := ⟨_,rfl⟩
  refine prepend ha h (loaded ha h) rfl (by decide) w rfl rfl rfl (items := []) rfl ?_
  refine next t ?_ ?_ ?_
  · rw [w,decSkip,step_dec_reg .q .rdx (len := 3) h.live]
    refine h.same (len := 3) h.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5 v6
    cases g <;> first | rfl | contradiction
  · rw [w,decSkip,step_dec_reg .q .rdx (len := 3) h.live]
    simp [getReg_q,Value.writeView_q,Flags.subResult,trunc_q]
  · intro g hg
    rw [w,decSkip,step_dec_reg .q .rdx (len := 3) h.live]
    cases g <;> first | rfl | contradiction

private theorem step45 (ha : admitted e m a) {s : Cpu} (h : At e s 45 e.cpu.mem)
    {tail : Log} {data : List DataAccess}
    (next : ∀ t, At e t 48 e.cpu.mem → t.regs.get .r8 = s.regs.get .rax →
      (∀ g, g ≠ .r8 → t.regs.get g = s.regs.get g) → Runs e m a t tail data) :
    Runs e m a s ((e.base+addr 45,setFirst) :: tail) (data) := by
  obtain ⟨t,w⟩ : ∃ t, t = step setFirst s := ⟨_,rfl⟩
  refine prepend ha h (loaded ha h) rfl (by decide) w rfl rfl rfl (items := []) rfl ?_
  refine next t ?_ ?_ ?_
  · rw [w,setFirstStep h.live]
    refine h.same (len := 3) h.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5 v6
    cases g <;> first | rfl | contradiction
  · rw [w,setFirstStep h.live]
    rfl
  · intro g hg
    rw [w,setFirstStep h.live]
    cases g <;> first | rfl | contradiction

private theorem step48 (ha : admitted e m a) {s : Cpu} (h : At e s 48 e.cpu.mem)
    (p : Nat) (ptr : s.regs.get .r10 + 16 = addr p) (fit : Fits p 8)
    {tail : Log} {data : List DataAccess}
    (next : ∀ t, At e t 52 e.cpu.mem → t.regs.get .r9 = s.regs.get .r9 + addr (u64At m p) →
      (∀ g, g ≠ .r9 → t.regs.get g = s.regs.get g) → Runs e m a t tail data) :
    Runs e m a s ((e.base+addr 48,sumBytes) :: tail) (⟨false,addr p,8⟩ :: data) := by
  have eq : s.mem.readSize .q (s.regs.get .r10 + 16) = addr (u64At m p) := by
    rw [ptr,h.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory fit
  have obs : accessOf sumBytes s = [⟨false,addr p,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,sumBytes,Ea.addr,Ea.offset,ptr] <;> exact ptr
  obtain ⟨t,w⟩ : ∃ t, t = step sumBytes s := ⟨_,rfl⟩
  refine prepend ha h (loaded ha h) rfl (by decide) w rfl rfl rfl obs ?_
  refine next t ?_ ?_ ?_
  · rw [w,sumBytesStep h.live]
    refine h.same (len := 4) h.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5 v6
    cases g <;> first | rfl | contradiction
  · rw [w,sumBytesStep h.live,eq]
    rfl
  · intro g hg
    rw [w,sumBytesStep h.live]
    cases g <;> first | rfl | contradiction

private theorem step52 (ha : admitted e m a) {s : Cpu} (h : At e s 52 e.cpu.mem)
    (p : Nat) (ptr : s.regs.get .r10 = addr p) (fit : Fits p 8)
    {tail : Log} {data : List DataAccess}
    (next : ∀ t, At e t 55 e.cpu.mem → t.regs.get .rax = s.regs.get .rax + addr (u64At m p) →
      (∀ g, g ≠ .rax → t.regs.get g = s.regs.get g) → Runs e m a t tail data) :
    Runs e m a s ((e.base+addr 52,bump) :: tail) (⟨false,addr p,8⟩ :: data) := by
  have eq : s.mem.readSize .q (s.regs.get .r10) = addr (u64At m p) := by
    rw [ptr,h.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory fit
  have obs : accessOf bump s = [⟨false,addr p,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,bump,Ea.addr,Ea.offset,ptr] <;> exact ptr
  obtain ⟨t,w⟩ : ∃ t, t = step bump s := ⟨_,rfl⟩
  refine prepend ha h (loaded ha h) rfl (by decide) w rfl rfl rfl obs ?_
  refine next t ?_ ?_ ?_
  · rw [w,bumpStep h.live]
    refine h.same (len := 3) h.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5 v6
    cases g <;> first | rfl | contradiction
  · rw [w,bumpStep h.live,eq]
    rfl
  · intro g hg
    rw [w,bumpStep h.live]
    cases g <;> first | rfl | contradiction

private theorem jump38 (ha : admitted e m a) {s : Cpu} (h : At e s 38 e.cpu.mem)
    {tail : Log} {data : List DataAccess}
    (next : ∀ t, At e t 52 e.cpu.mem → t.regs = s.regs → Runs e m a t tail data) :
    Runs e m a s ((e.base+addr 38,skipRecord) :: tail) data := by
  obtain ⟨t,ht⟩ : ∃ t, t = step skipRecord s := ⟨_,rfl⟩
  refine prepend ha h (loaded ha h) rfl (by decide) ht rfl rfl rfl (items := []) rfl ?_
  have jump : s.rip + addr 2 + (12) = e.base + addr 52 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (12)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨52,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,skipRecord,step_jmp_rel (12) live canon]
  refine next _ ⟨h.live,jump,h.memory,h.regs,h.direction,?_⟩ rfl
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp

private theorem jump55 (ha : admitted e m a) {s : Cpu} (h : At e s 55 e.cpu.mem)
    {tail : Log} {data : List DataAccess}
    (next : ∀ t, At e t 14 e.cpu.mem → t.regs = s.regs → Runs e m a t tail data) :
    Runs e m a s ((e.base+addr 55,again) :: tail) data := by
  obtain ⟨t,ht⟩ : ∃ t, t = step again s := ⟨_,rfl⟩
  refine prepend ha h (loaded ha h) rfl (by decide) ht rfl rfl rfl (items := []) rfl ?_
  have jump : s.rip + addr 2 + (-43) = e.base + addr 14 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-43)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨14,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,again,step_jmp_rel (-43) live canon]
  refine next _ ⟨h.live,jump,h.memory,h.regs,h.direction,?_⟩ rfl
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp

private theorem branch14 (ha : admitted e m a) {s : Cpu} (h : At e s 14 e.cpu.mem)
    {tail : Log} {data : List DataAccess}
    (next : ∀ t, At e t (if s.regs.get .rax = s.regs.get .rsi then 57 else 19) e.cpu.mem →
      t.regs = s.regs → Runs e m a t tail data) :
    Runs e m a s ((e.base+addr 14,cmpSize) :: (e.base+addr 17,atEnd) :: tail) (data) := by
  obtain ⟨b,w⟩ : ∃ b, b = step cmpSize s := ⟨_,rfl⟩
  refine prepend ha h (loaded ha h) rfl (by decide) w rfl rfl rfl (items := []) rfl ?_
  have B : At e b 17 e.cpu.mem := by
    rw [w,compareStep h.live]
    exact h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ => rfl) rfl rfl
  have flag : Cc.e.eval b.flags = decide (s.regs.get .rax = s.regs.get .rsi) := by
    rw [w,compareStep h.live]
    exact cc_eq _ _ _
  have regs : b.regs = s.regs := by rw [w,compareStep h.live];rfl
  obtain ⟨t,v⟩ : ∃ t, t = step atEnd b := ⟨_,rfl⟩
  refine prepend ha B (loaded ha B) rfl (by decide) v rfl rfl rfl (items := []) rfl ?_
  have fall : b.rip + addr 2 = e.base + addr 19 := by rw [B.pc,BitVec.add_assoc]; rfl
  have jump : b.rip + addr 2 + 38 = e.base + addr 57 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (b.rip + addr 2 + 38) = true := by
    rw [jump]
    exact ((loaded ha B).2 ⟨57,by rw [bodySize]; decide⟩).1
  have stepEq : t = {b with rip := if s.regs.get .rax = s.regs.get .rsi then e.base+addr 57 else e.base+addr 19} := by
    rw [v,atEnd,step_jcc .e _ B.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [stepEq]
  refine next _ ⟨B.live,?_,B.memory,B.regs,B.direction,B.fp⟩ regs
  split <;> rfl

private theorem branch23 (ha : admitted e m a) {s : Cpu} (h : At e s 23 e.cpu.mem)
    (p : Nat) (ptr : s.regs.get .r10 + 8 = addr p) (fit : Fits p 8)
    {tail : Log} {data : List DataAccess}
    (next : ∀ t, At e t (if addr (u64At m p) ≠ 8 then 52 else 30) e.cpu.mem →
      t.regs = s.regs → Runs e m a t tail data) :
    Runs e m a s ((e.base+addr 23,checkKind) :: (e.base+addr 28,notP2p) :: tail) (⟨false,addr p,8⟩ :: data) := by
  have eq : s.mem.readSize .q (s.regs.get .r10 + 8) = addr (u64At m p) := by
    rw [ptr,h.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory fit
  have obs : accessOf checkKind s = [⟨false,addr p,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,checkKind,Ea.addr,Ea.offset,ptr] <;> exact ptr
  obtain ⟨b,w⟩ : ∃ b, b = step checkKind s := ⟨_,rfl⟩
  refine prepend ha h (loaded ha h) rfl (by decide) w rfl rfl rfl obs ?_
  have B : At e b 28 e.cpu.mem := by
    rw [w,checkKindStep h.live]
    exact h.same (len := 5) h.live rfl rfl (fun _ _ _ _ _ _ _ => rfl) rfl rfl
  have flag : Cc.ne.eval b.flags = decide (addr (u64At m p) ≠ 8) := by
    rw [w,checkKindStep h.live,eq]
    exact cc_ne _ _ _
  have regs : b.regs = s.regs := by rw [w,checkKindStep h.live];rfl
  obtain ⟨t,v⟩ : ∃ t, t = step notP2p b := ⟨_,rfl⟩
  refine prepend ha B (loaded ha B) rfl (by decide) v rfl rfl rfl (items := []) rfl ?_
  have fall : b.rip + addr 2 = e.base + addr 30 := by rw [B.pc,BitVec.add_assoc]; rfl
  have jump : b.rip + addr 2 + 22 = e.base + addr 52 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (b.rip + addr 2 + 22) = true := by
    rw [jump]
    exact ((loaded ha B).2 ⟨52,by rw [bodySize]; decide⟩).1
  have stepEq : t = {b with rip := if addr (u64At m p) ≠ 8 then e.base+addr 52 else e.base+addr 30} := by
    rw [v,notP2p,step_jcc .ne _ B.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [stepEq]
  refine next _ ⟨B.live,?_,B.memory,B.regs,B.direction,B.fp⟩ regs
  split <;> rfl

private theorem branch30 (ha : admitted e m a) {s : Cpu} (h : At e s 30 e.cpu.mem)
    {tail : Log} {data : List DataAccess}
    (next : ∀ t, At e t (if s.regs.get .rdx = 0 then 40 else 35) e.cpu.mem →
      t.regs = s.regs → Runs e m a t tail data) :
    Runs e m a s ((e.base+addr 30,checkSkip) :: (e.base+addr 33,keepRecord) :: tail) (data) := by
  obtain ⟨b,w⟩ : ∃ b, b = step checkSkip s := ⟨_,rfl⟩
  refine prepend ha h (loaded ha h) rfl (by decide) w rfl rfl rfl (items := []) rfl ?_
  have stepTest := step_test_reg_reg .q .rdx .rdx (len := 3) (s := s) h.live
  have B : At e b 33 e.cpu.mem := by
    rw [w,checkSkip,stepTest]
    exact h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ => rfl) rfl rfl
  have flag : Cc.e.eval b.flags = decide (s.regs.get .rdx = 0) := by
    rw [w,checkSkip,stepTest]
    change (Flags.logic .q _ _ _).zf = _
    simp only [Flags.logic,Flags.fromResult,Value.isZero,getReg_q,trunc_q,BitVec.and_self]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,decide_eq_true_eq]
  have regs : b.regs = s.regs := by rw [w,checkSkip,stepTest]
  obtain ⟨t,v⟩ : ∃ t, t = step keepRecord b := ⟨_,rfl⟩
  refine prepend ha B (loaded ha B) rfl (by decide) v rfl rfl rfl (items := []) rfl ?_
  have fall : b.rip + addr 2 = e.base + addr 35 := by rw [B.pc,BitVec.add_assoc]; rfl
  have jump : b.rip + addr 2 + 5 = e.base + addr 40 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (b.rip + addr 2 + 5) = true := by
    rw [jump]
    exact ((loaded ha B).2 ⟨40,by rw [bodySize]; decide⟩).1
  have stepEq : t = {b with rip := if s.regs.get .rdx = 0 then e.base+addr 40 else e.base+addr 35} := by
    rw [v,keepRecord,step_jcc .e _ B.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [stepEq]
  refine next _ ⟨B.live,?_,B.memory,B.regs,B.direction,B.fp⟩ regs
  split <;> rfl

private theorem branch40 (ha : admitted e m a) {s : Cpu} (h : At e s 40 e.cpu.mem)
    {tail : Log} {data : List DataAccess}
    (next : ∀ t, At e t (if s.regs.get .r8 ≠ s.regs.get .rsi then 48 else 45) e.cpu.mem →
      t.regs = s.regs → Runs e m a t tail data) :
    Runs e m a s ((e.base+addr 40,cmpFirst) :: (e.base+addr 43,hasFirst) :: tail) (data) := by
  obtain ⟨b,w⟩ : ∃ b, b = step cmpFirst s := ⟨_,rfl⟩
  refine prepend ha h (loaded ha h) rfl (by decide) w rfl rfl rfl (items := []) rfl ?_
  have B : At e b 43 e.cpu.mem := by
    rw [w,cmpFirstStep h.live]
    exact h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ => rfl) rfl rfl
  have flag : Cc.ne.eval b.flags = decide (s.regs.get .r8 ≠ s.regs.get .rsi) := by
    rw [w,cmpFirstStep h.live]
    exact cc_ne _ _ _
  have regs : b.regs = s.regs := by rw [w,cmpFirstStep h.live];rfl
  obtain ⟨t,v⟩ : ∃ t, t = step hasFirst b := ⟨_,rfl⟩
  refine prepend ha B (loaded ha B) rfl (by decide) v rfl rfl rfl (items := []) rfl ?_
  have fall : b.rip + addr 2 = e.base + addr 45 := by rw [B.pc,BitVec.add_assoc]; rfl
  have jump : b.rip + addr 2 + 3 = e.base + addr 48 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (b.rip + addr 2 + 3) = true := by
    rw [jump]
    exact ((loaded ha B).2 ⟨48,by rw [bodySize]; decide⟩).1
  have stepEq : t = {b with rip := if s.regs.get .r8 ≠ s.regs.get .rsi then e.base+addr 48 else e.base+addr 45} := by
    rw [v,hasFirst,step_jcc .ne _ B.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [stepEq]
  refine next _ ⟨B.live,?_,B.memory,B.regs,B.direction,B.fp⟩ regs
  split <;> rfl


private def Chain (e : Env) (m : Memory) (a : Args) (i n : Nat) :=
  ∀ s, At e s 14 e.cpu.mem → s.regs.get .rax = addr (position m a i) →
    s.regs.get .rsi = addr a.bytes → s.regs.get .rdx = addr (progress m a i).skip →
    s.regs.get .r8 = addr (progress m a i).first → s.regs.get .r9 = addr (progress m a i).total →
    Runs e m a s (path e m a i n) (items e m a i n)

private def Continue (e : Env) (m : Memory) (a : Args) (i : Nat) (tail : Log) (data : List DataAccess) :=
  ∀ s, At e s 52 e.cpu.mem → s.regs.get .rax = addr (position m a i) →
    s.regs.get .rsi = addr a.bytes → s.regs.get .rdx = addr (progress m a (i+1)).skip →
    s.regs.get .r8 = addr (progress m a (i+1)).first → s.regs.get .r9 = addr (progress m a (i+1)).total →
    s.regs.get .r10 = addr (atIndex m a i) → Runs e m a s tail data

private theorem resume (ha : admitted e m a) (he : Entry m a) (lt : i < count m a)
    (ih : Chain e m a (i+1) n) : Continue e m a i
    ((e.base+addr 52,bump) :: (e.base+addr 55,again) :: path e m a (i+1) n) (⟨false,addr (atIndex m a i),8⟩ :: items e m a (i+1) n) := by
  intro s h pos size skip first total ptr
  have hd : 0+8 ≤ lengthAt m a i := by have := (he.valid lt).1;omega
  refine step52 ha h _ ptr (he.fit lt hd) ?_
  intro b B val keep
  refine jump55 ha B ?_
  intro t T regs
  exact ih t T
    (by rw [regs,val,pos,Lantern.Reference.NodeP2pLeft.next];exact (BitVec.ofNat_add ..).symm)
    (by rw [regs,keep _ (by decide),size]) (by rw [regs,keep _ (by decide),skip])
    (by rw [regs,keep _ (by decide),first]) (by rw [regs,keep _ (by decide),total])


private theorem addLength (ha : admitted e m a) (he : Entry m a) (lt : i < count m a)
    (k : kind m a i = 8) (z : (progress m a i).skip = 0)
    {tail : Log} {data : List DataAccess} (cont : Continue e m a i tail data)
    {s : Cpu} (h : At e s 48 e.cpu.mem)
    (pos : s.regs.get .rax = addr (position m a i)) (size : s.regs.get .rsi = addr a.bytes)
    (skip : s.regs.get .rdx = addr (progress m a i).skip)
    (first : s.regs.get .r8 = addr (progress m a (i+1)).first)
    (total : s.regs.get .r9 = addr (progress m a i).total) (ptr : s.regs.get .r10 = addr (atIndex m a i)) :
    Runs e m a s ((e.base+addr 48,sumBytes) :: tail) (⟨false,addr (atIndex m a i+16),8⟩ :: data) := by
  have hd : 16+8 ≤ lengthAt m a i := by have := (he.valid lt).2.2 k;omega
  refine step48 ha h _ (by rw [ptr];exact (BitVec.ofNat_add ..).symm) (he.fit lt hd) ?_
  intro t T val keep
  exact cont t T
    (by rw [keep _ (by decide),pos])
    (by rw [keep _ (by decide),size])
    (by rw [keep _ (by decide),skip,advance,ite_eq_left k,ite_eq_left z,z])
    (by rw [keep _ (by decide),first])
    (by rw [val,total,advance,ite_eq_left k,ite_eq_left z];exact (BitVec.ofNat_add ..).symm)
    (by rw [keep _ (by decide),ptr])

private theorem recordFirst (ha : admitted e m a) (he : Entry m a) (lt : i < count m a)
    (k : kind m a i = 8) (z : (progress m a i).skip = 0)
    {tail : Log} {data : List DataAccess} (cont : Continue e m a i tail data)
    {s : Cpu} (h : At e s 40 e.cpu.mem)
    (pos : s.regs.get .rax = addr (position m a i)) (size : s.regs.get .rsi = addr a.bytes)
    (skip : s.regs.get .rdx = addr (progress m a i).skip)
    (first : s.regs.get .r8 = addr (progress m a i).first)
    (total : s.regs.get .r9 = addr (progress m a i).total) (ptr : s.regs.get .r10 = addr (atIndex m a i)) :
    Runs e m a s (carry e m a i tail) (⟨false,addr (atIndex m a i+16),8⟩ :: data) := by
  unfold carry
  refine branch40 ha h ?_
  intro b B regs
  simp only [first,size,ne_eq,he.firstEq (Nat.le_of_lt lt)] at B
  by_cases f : (progress m a i).first = a.bytes
  · rw [ite_eq_right (fun h => h f)] at B
    rw [ite_eq_left f]
    refine step45 ha B ?_
    intro t T val keep
    exact addLength ha he lt k z cont T
      (by rw [keep _ (by decide),regs,pos])
      (by rw [keep _ (by decide),regs,size])
      (by rw [keep _ (by decide),regs,skip])
      (by rw [val,regs,pos,advance];simp only [k,z,f,ite_true])
      (by rw [keep _ (by decide),regs,total]) (by rw [keep _ (by decide),regs,ptr])
  rw [ite_eq_left f] at B
  rw [ite_eq_right f]
  exact addLength ha he lt k z cont B (by rw [regs,pos]) (by rw [regs,size]) (by rw [regs,skip])
    (by rw [regs,first,advance];simp only [k,z,f,ite_true,ite_false])
    (by rw [regs,total]) (by rw [regs,ptr])

private theorem consume (ha : admitted e m a) (he : Entry m a) (lt : i < count m a)
    (k : kind m a i = 8)
    {tail : Log} {data : List DataAccess} (cont : Continue e m a i tail data)
    {s : Cpu} (h : At e s 30 e.cpu.mem)
    (pos : s.regs.get .rax = addr (position m a i)) (size : s.regs.get .rsi = addr a.bytes)
    (skip : s.regs.get .rdx = addr (progress m a i).skip)
    (first : s.regs.get .r8 = addr (progress m a i).first)
    (total : s.regs.get .r9 = addr (progress m a i).total) (ptr : s.regs.get .r10 = addr (atIndex m a i)) :
    Runs e m a s (picked e m a i tail)
      (if (progress m a i).skip = 0 then ⟨false,addr (atIndex m a i+16),8⟩ :: data else data) := by
  unfold picked
  refine branch30 ha h ?_
  intro b B regs
  simp only [skip,he.skipZero (Nat.le_of_lt lt)] at B
  by_cases z : (progress m a i).skip = 0
  · rw [ite_eq_left z] at B
    simp only [z,ite_true]
    exact recordFirst ha he lt k z cont B
      (by rw [regs,pos])
      (by rw [regs,size])
      (by rw [regs,skip])
      (by rw [regs,first])
      (by rw [regs,total])
      (by rw [regs,ptr])
  rw [ite_eq_right z] at B
  simp only [z,ite_false]
  refine step35 ha B ?_
  intro c C val keep
  refine jump38 ha C ?_
  intro t T rt
  have pred : addr (progress m a i).skip - 1 = addr ((progress m a i).skip-1) := by
    have eq : (progress m a i).skip = (progress m a i).skip-1+1 := by omega
    conv => lhs;rw [eq]
    rw [show addr ((progress m a i).skip-1+1) = addr ((progress m a i).skip-1)+1 from BitVec.ofNat_add ..]
    bv_omega
  have upd : progress m a (i+1) =
      ⟨(progress m a i).skip-1,(progress m a i).first,(progress m a i).total⟩ := by
    rw [advance];simp only [k,z,ite_true,ite_false]
  exact cont t T
    (by rw [rt,keep _ (by decide),regs,pos])
    (by rw [rt,keep _ (by decide),regs,size])
    (by rw [rt,val,regs,skip,pred,upd])
    (by rw [rt,keep _ (by decide),regs,first,upd])
    (by rw [rt,keep _ (by decide),regs,total,upd])
    (by rw [rt,keep _ (by decide),regs,ptr])


private theorem inspect (ha : admitted e m a) (he : Entry m a) (lt : i < count m a)
    {tail : Log} {data : List DataAccess} (cont : Continue e m a i tail data)
    {s : Cpu} (h : At e s 19 e.cpu.mem)
    (pos : s.regs.get .rax = addr (position m a i)) (size : s.regs.get .rsi = addr a.bytes)
    (skip : s.regs.get .rdx = addr (progress m a i).skip)
    (first : s.regs.get .r8 = addr (progress m a i).first)
    (total : s.regs.get .r9 = addr (progress m a i).total) :
    Runs e m a s (classify e m a i tail) (⟨false,addr (atIndex m a i+8),8⟩ ::
      (if kind m a i = 8 then
        if (progress m a i).skip = 0 then ⟨false,addr (atIndex m a i+16),8⟩ :: data else data
      else data)) := by
  unfold classify
  refine step19 ha h ?_
  intro b B val keep
  have base : s.regs.get .rdi = addr a.table :=
    (h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.argValues 0 (by simp [argsList]))
  have ptr : b.regs.get .r10 = addr (atIndex m a i) := by
    rw [val,base,pos];exact (BitVec.ofNat_add ..).symm
  have hd : 8+8 ≤ lengthAt m a i := (he.valid lt).1
  refine branch23 ha B _ (by rw [ptr];exact (BitVec.ofNat_add ..).symm) (he.fit lt hd) ?_
  intro t T regs
  change At e t (if addr (kind m a i) ≠ 8 then 52 else 30) e.cpu.mem at T
  simp only [ne_eq,kindEq] at T
  by_cases k : kind m a i = 8
  · rw [ite_eq_right (fun h => h k)] at T
    simp only [k,ite_true]
    exact consume ha he lt k cont T
      (by rw [regs,keep _ (by decide),pos])
      (by rw [regs,keep _ (by decide),size])
      (by rw [regs,keep _ (by decide),skip])
      (by rw [regs,keep _ (by decide),first])
      (by rw [regs,keep _ (by decide),total])
      (by rw [regs,ptr])
  rw [ite_eq_left k] at T
  simp only [k,ite_false]
  have eq : progress m a (i+1) = progress m a i := by rw [advance];simp only [k,ite_false]
  exact cont t T
    (by rw [regs,keep _ (by decide),pos])
    (by rw [regs,keep _ (by decide),size])
    (by rw [regs,keep _ (by decide),skip,eq])
    (by rw [regs,keep _ (by decide),first,eq])
    (by rw [regs,keep _ (by decide),total,eq])
    (by rw [regs,ptr])

private theorem loop (ha : admitted e m a) (he : Entry m a) (n i : Nat) (sum : i+n = count m a) :
    Chain e m a i n := by
  induction n generalizing i with
  | zero =>
    have eq : i = count m a := by omega
    subst i
    intro s h pos size skip first total
    rw [path,items]
    refine branch14 ha h ?_
    intro t T regs
    have eq : s.regs.get .rax = s.regs.get .rsi := by rw [pos,size,he.last]
    rw [ite_eq_left eq] at T
    exact finish ha he T (by rw [regs,first];rfl) (by rw [regs,total];rfl)
  | succ n ih =>
    intro s h pos size skip first total
    have lt : i < count m a := by omega
    rw [path,items]
    refine branch14 ha h ?_
    intro t T regs
    have ne : s.regs.get .rax ≠ s.regs.get .rsi := by
      rw [pos,size,ne_eq,he.atEnd (Nat.le_of_lt lt)];omega
    rw [ite_eq_right ne] at T
    exact inspect ha he lt (resume ha he lt (ih (i+1) (by omega))) T
      (by rw [regs,pos]) (by rw [regs,size]) (by rw [regs,skip]) (by rw [regs,first]) (by rw [regs,total])

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  have h0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  have query : e.cpu.regs.get .rsi = addr a.query := ha.2.argValues 1 (by simp [argsList])
  have accepted : e.cpu.regs.get .rdx = addr a.accepted := ha.2.argValues 2 (by simp [argsList])
  unfold trace accesses
  refine step0 ha h0 _ query he.queryFit ?_
  intro s3 h3 val3 keep3
  refine step3 ha h3 _ (by rw [keep3 _ (by decide),accepted]) he.acceptedFit ?_
  intro s6 h6 val6 keep6
  refine step6 ha h6 ?_
  intro s8 h8 val8 keep8
  refine step8 ha h8 ?_
  intro s11 h11 val11 keep11
  refine step11 ha h11 ?_
  intro s14 h14 val14 keep14
  exact loop ha he (count m a) 0 (Nat.zero_add _) s14 h14
    (by rw [keep14 _ (by decide),keep11 _ (by decide),val8];rfl)
    (by rw [keep14 _ (by decide),keep11 _ (by decide),keep8 _ (by decide),keep6 _ (by decide),val3,he.bytesEq])
    (by rw [keep14 _ (by decide),keep11 _ (by decide),keep8 _ (by decide),val6,he.takenEq,start he])
    (by rw [keep14 _ (by decide),val11,keep8 _ (by decide),keep6 _ (by decide),val3,he.bytesEq,start he])
    (by rw [val14,start he];rfl)

private def allowed (e : Env) (_m : Memory) (a : Args) (x : DataAccess) : Prop :=
  x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ ∀ j, j < x.bytes →
    if x.write then Within a.out 16 (x.address+addr j) else Readable a (x.address+addr j)

private theorem accessOk (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    (x : DataAccess) (hx : x ∈ accesses e m a) : allowed e m a x := by

  have aux (n i : Nat) (le : i+n ≤ count m a) (h : x ∈ items e m a i n) : allowed e m a x := by
    induction n generalizing i with
    | zero =>
      simp only [items,finishData,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl
      · right;intro j hj
        have := within_of_add he.outFit (show j < 8 from hj)
        change Within a.out 16 (addr a.out + addr j)
        change Within a.out 8 (addr a.out + addr j) at this
        unfold Within at *;omega
      · right;intro j hj
        have := within_of_add he.outFit8 (show j < 8 from hj)
        change Within a.out 16 (addr (a.out+8) + addr j)
        change Within (a.out+8) 8 (addr (a.out+8) + addr j) at this
        unfold Within at *;omega
      · exact Or.inl rfl
    | succ n ih =>
      have lt : i < count m a := by omega
      have low := (he.valid lt).1
      have ok (d : Nat) (hd : d+8 ≤ lengthAt m a i) : allowed e m a ⟨false,addr (atIndex m a i+d),8⟩ :=
        Or.inr (fun _ hj => he.within lt hd _ (within_of_add (he.fit lt hd) hj))
      have rest (h : x ∈ (⟨false,addr (atIndex m a i),8⟩ : DataAccess) :: items e m a (i+1) n) :
          allowed e m a x := by
        rcases List.mem_cons.mp h with rfl|h
        · exact ok 0 (by omega)
        · exact ih _ (by omega) h
      rw [items] at h
      rcases List.mem_cons.mp h with rfl|h
      · exact ok 8 low
      by_cases k : kind m a i = 8
      · rw [ite_eq_left k] at h
        split at h
        · have := (he.valid lt).2.2 k
          rcases List.mem_cons.mp h with rfl|h
          · exact ok 16 (by omega)
          · exact rest h
        · exact rest h
      · rw [ite_eq_right k] at h;exact rest h
  simp only [accesses,List.mem_cons] at hx
  rcases hx with rfl|rfl|hx
  · exact Or.inr (fun _ hj => Or.inr (Or.inl (within_of_add he.queryFit hj)))
  · exact Or.inr (fun _ hj => Or.inr (Or.inr (within_of_add he.acceptedFit hj)))
  · exact aux _ _ (by omega) hx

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






private theorem pathSize (e : Env) (m : Memory) (a : Args) (i n : Nat) :
    (path e m a i n).length ≤ 16*n+6 := by
  induction n generalizing i with
  | zero => simp [path,finishLog]
  | succ n ih =>
    have := ih (i+1)
    rw [path,classify]
    by_cases k : kind m a i = 8
    · rw [ite_eq_left k,picked]
      by_cases z : (progress m a i).skip = 0
      · rw [ite_eq_left z,carry]
        split <;> simp only [List.length_cons] <;> omega
      · rw [ite_eq_right z];simp only [List.length_cons];omega
    · rw [ite_eq_right k];simp only [List.length_cons];omega

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha

  have hrun := execution e m a he ha
  have len : (trace e m a).length ≤ stepBound m a := by
    simp only [trace,stepBound,List.length_cons]
    have eq := pathSize e m a 0 (count m a)
    have le : count m a ≤ a.bytes := he.base.prefix.le
    omega
  have live : (trace e m a).map Prod.snd ≠ [] := by
    simp [trace]
  generalize trace e m a = tr at hrun len live
  obtain ⟨f,hr,hcl,hs,habi,mem,hacc,hc,hsp⟩ := hrun
  refine ⟨⟨f,project e f tr,⟨tr,hr,hcl,rfl⟩⟩,?_⟩
  intro f' run ⟨tr',hr',hcl',hrun'⟩
  obtain ⟨rfl,rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun']

  refine ⟨{ result := mem.1
            writes := fun q hq => Or.inl (dataAllowed ha.1 he hacc true q hq)
            reads := fun q hq => Or.inl (dataAllowed ha.1 he hacc false q hq)
            unchanged := fun q hq _ _ => mem.2 q hq
            rollback := fun hn _ _ => (hn hs).elim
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
    (he : Entry m₁ a) (he' : Entry m₂ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a := by
  obtain ⟨size,pos,k⟩ := positionsAgree he (m' := m₂) he' (fun p h => hm p h (fun n => n))
  have aux (n i : Nat) (le : i+n ≤ count m₁ a) :
      path e₁ m₁ a i n = path e₂ m₂ a i n ∧ items e₁ m₁ a i n = items e₂ m₂ a i n := by
    induction n generalizing i with
    | zero => simp only [path,items,finishLog,finishData,hp.1,hp.2.2.2.2.2.1,and_self]
    | succ n ih =>
      have lt : i < count m₁ a := by omega
      obtain ⟨p,g⟩ := pos i (by omega)
      obtain ⟨l,d⟩ := ih (i+1) (by omega)
      simp only [path,items,classify,picked,carry,p,g,k i lt,l,d,hp.1,and_self]
  obtain ⟨l,d⟩ := aux (count m₁ a) 0 (by omega)
  unfold trace accesses
  rw [l,d,size,hp.1]
  exact ⟨rfl,rfl⟩

theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂

  have u := execution e₁ m₁ a he₁ ha₁
  have v := execution e₂ m₂ a he₂ ha₂
  obtain ⟨ht,hd⟩ := samePath he₁ he₂ hpub hm
  generalize trace e₁ m₁ a = t₁ at u ht
  generalize trace e₂ m₂ a = t₂ at v ht
  generalize accesses e₁ m₁ a = x₁ at u hd
  generalize accesses e₂ m₂ a = x₂ at v hd
  obtain ⟨_,hw₁,hcl₁,_,_,_,hacc₁,hc₁,_⟩ := u
  obtain ⟨_,hw₂,hcl₂,_,_,_,hacc₂,hc₂,_⟩ := v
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

abbrev ControlTrace : Prop := Lantern.Reference.NodeP2pLeft.ControlTrace machine controlExecution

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
  let args : Args := ⟨.mainnet, 0x20038, 0x30000, 0x30008, 0x31000, 0, 0⟩
  let mem : Mem := mkCodeMem base imageBytes
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((((Regs.set default .rdi (addr args.table)).set .rsi (addr args.query)).set
      .rdx (addr args.accepted)).set .rcx (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes).size, fetchAt (imageBytes) (instrAt) base, bytesLoaded (imageBytes) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | decide | (decide +kernel) | exact ⟨0,⟨rfl,by intro i hi;omega⟩,by intro i hi;omega⟩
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
      · change ¬Readable args p; simp only [Readable,args,Within]; omega
      · change ¬Within args.out 16 p
        simp only [args,Within];omega
    · intro p hp
      change Within args.out 16 p at hp
      simp only [args,Within] at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; bv_omega


end Lantern.X86_64.NodeP2pLeft
