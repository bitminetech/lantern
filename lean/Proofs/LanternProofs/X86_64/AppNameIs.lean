import LanternProofs.X86_64.lantern_base64url.Steps
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.AppNameIs
import LanternModels.X86_64.lantern_app_name_isImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.AppNameIs

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppNameIs Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 750000
set_option maxRecDepth 8192

private abbrev contract := spec


abbrev imageBytes := lantern_app_name_is.bytes0

abbrev stepBound (_ : Memory) (a : Args) : Nat := 10*a.count+10



private def lenB : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rsi, disp := 8 }), 4⟩
private def lenA : Instr := ⟨.mov .q (.reg .rsi) (.mem { base := some .rsi }), 3⟩
private def cmpLen : Instr := ⟨.bin .cmp .q (.reg .rsi) (.reg .rax), 3⟩
private def unequal : Instr := ⟨.jcc .ne 31, 2⟩
private def checkLen : Instr := ⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩
private def atEnd : Instr := ⟨.jcc .e 33, 2⟩
private def readL : Instr := ⟨.movx .zero .d .b .rax (.mem { base := some .rdi }), 3⟩
private def readR : Instr := ⟨.movx .zero .d .b .r8 (.mem { base := some .rdx }), 4⟩
private def cmpByte : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r8), 3⟩
private def differ : Instr := ⟨.jcc .ne 14, 2⟩
private def incL : Instr := ⟨.bin .add .q (.reg .rdi) (.imm 1), 4⟩
private def incR : Instr := ⟨.bin .add .q (.reg .rdx) (.imm 1), 4⟩
private def decr : Instr := ⟨.bin .sub .q (.reg .rsi) (.imm 1), 4⟩
private def again : Instr := ⟨.jmp (.rel (-31)), 2⟩
private def absent : Instr := ⟨.mov .d (.reg .rax) (.imm 0), 5⟩
private def forward : Instr := ⟨.jmp (.rel 5), 2⟩
private def present : Instr := ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
private def publish : Instr := ⟨.mov .q (.mem { base := some .rcx }) (.reg .rax), 3⟩
private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

def program : List (Nat × Instr × List UInt8) :=
  [(0, lenB, [0x48, 0x8b, 0x46, 0x08]),
   (4, lenA, [0x48, 0x8b, 0x36]),
   (7, cmpLen, [0x48, 0x39, 0xc6]),
   (10, unequal, [0x75, 0x1f]),
   (12, checkLen, [0x48, 0x85, 0xf6]),
   (15, atEnd, [0x74, 0x21]),
   (17, readL, [0x0f, 0xb6, 0x07]),
   (20, readR, [0x44, 0x0f, 0xb6, 0x02]),
   (24, cmpByte, [0x4c, 0x39, 0xc0]),
   (27, differ, [0x75, 0x0e]),
   (29, incL, [0x48, 0x83, 0xc7, 0x01]),
   (33, incR, [0x48, 0x83, 0xc2, 0x01]),
   (37, decr, [0x48, 0x83, 0xee, 0x01]),
   (41, again, [0xeb, 0xe1]),
   (43, absent, [0xb8, 0x00, 0x00, 0x00, 0x00]),
   (48, forward, [0xeb, 0x05]),
   (50, present, [0xb8, 0x01, 0x00, 0x00, 0x00]),
   (55, publish, [0x48, 0x89, 0x01]),
   (58, zeroStatus, [0x31, 0xc0]),
   (60, returnInstr, [0xc3])]

theorem encodingMatches : (program).flatMap (·.2.2) = (imageBytes).data.toList := by decide

def instrAt (offset : Nat) : Option Instr :=
  ((program).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize : (imageBytes).size = 61 := by decide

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
  regs : ∀ g, g ≠ .rax → g ≠ .rsi → g ≠ .rdx → g ≠ .rdi → g ≠ .r8 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .rsi → g ≠ .rdx → g ≠ .rdi → g ≠ .r8 → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hx hd he8 => (regs g hg hc hx hd he8).trans (h.regs g hg hc hx hd he8),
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

private theorem storeStep {s : Cpu} (h : s.ms = none) :
    X86.step publish s =
      (s.writeMem .q (s.regs.get .rcx) (s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, publish, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset, getReg_q]

private theorem codeRetAddr (e : Env) (h : Image e) (j : Nat) (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp + addr j) := by
  unfold stack stackLow
  rw [h.bound]
  change ((e.cpu.regs.get .rsp + addr j) - (e.cpu.regs.get .rsp + 8#64 - 8#64)).toNat < 8
  rw [BitVec.add_sub_cancel, BitVec.add_comm (e.cpu.regs.get .rsp), BitVec.add_sub_cancel]
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] using hj


abbrev Log := List (Val × Instr)
private def output (e : Env) (a : Args) (v : Nat) :=
  e.cpu.mem.writeSize .q (addr a.out) (addr v)

private def Runs (e : Env) (a : Args) (s : Cpu) (v : Nat) (tr : Log) (acc : List DataAccess) : Prop :=
  ∃ f, Run e.fetch s tr f ∧ closes 0 tr = true ∧ (f.regs.get .rax).toNat = Status.OK ∧
    machine.returned e f ∧ f.mem = output e a v ∧ accessList (observe s (tr.map Prod.snd)) = acc ∧
    calls e (observe s (tr.map Prod.snd)) = [] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp)

private theorem loaded {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) :
    bytesLoaded imageBytes e.base s.mem := by
  rw [h.memory, ← ha.1.loaded]
  exact ha.2.loaded

private theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem unchanged {e : Env} {a : Args} {m : Memory} (he : Entry m a) {v : Nat}
    (q : Val) (hq : ¬Within a.out 8 q) : (output e a v).read q = e.cpu.mem.read q :=
  writeSize_q_unchanged _ _ _ he.outFits q hq

private theorem afterStore {e : Env} {a : Args} {m : Memory} (he : Entry m a)
    (ha : admitted e m a) (v : Nat) : bytesLoaded imageBytes e.base (output e a v) := by
  have hcode : bytesLoaded imageBytes e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  refine ⟨hcode.1,fun j => ⟨(hcode.2 j).1,?_⟩⟩
  have inCode : code e (e.base + addr j.val) := by
    unfold code
    rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have : j.val < imageBytes.size := j.isLt; have := bodySize; omega)]
    exact j.isLt
  rw [unchanged he _ (fun hw => ha.2.dataApart _ hw inCode)]
  exact (hcode.2 j).2

private theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) (bytes : bytesLoaded imageBytes e.base s.mem)
    {op : Instr} (found : instrAt i = some op)
    (fits : i + op.len ≤ 61) (ht : t = step op s)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    {items : List DataAccess} (acc : accessOf op s = items)
    {n : Nat} {rest : Log} {remaining : List DataAccess}
    (tail : Runs e a t n rest remaining) :
    Runs e a s n ((e.base+addr i,op)::rest) (items ++ remaining) := by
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


private theorem done {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (v i : Nat) (op : instrAt i = some returnInstr) (bound : i+1 ≤ 61)
    (s : Cpu) (p : At e s i (output e a v)) (zero : s.regs.get .rax = 0) :
    Runs e a s v [(e.base + addr i,returnInstr)] [⟨false,e.cpu.regs.get .rsp,8⟩] := by
  have mem : s.mem.readSize .q (s.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [p.memory,p.sp]
    unfold Mem.readSize
    apply Mem.readN_congr
    intro j hj
    exact unchanged he _ (fun hw => (ha.2.stackApart _ (codeRetAddr e ha.1 j hj)).2.2 hw)
  have can : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true := mem.symm ▸ ha.2.returnCanonical
  let f := step returnInstr s
  obtain ⟨_,mf,pcf,dff,spf,gf⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 s p.live can
  have preserved : Returned e f := by
    refine ⟨pcf.trans mem,spf.trans (congrArg (· + 8) p.sp),?_,dff.trans p.direction⟩
    intro g hg
    simp [sysvCalleeSaved] at hg
    have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .rsi ∧ g ≠ .rdx ∧ g ≠ .rdi ∧ g ≠ .r8 := by
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (gf g hr.1).trans (p.regs g hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2)
  have post : (f.regs.get .rax).toNat = Status.OK :=
    congrArg BitVec.toNat ((gf .rax (by decide)).trans zero)
  refine ⟨f,?_,rfl,post,⟨preserved,(returnFP p.live can).trans p.fp⟩,mf.trans p.memory,?_,rfl,?_⟩
  · rw [← p.pc]
    exact .step p.live (encodedFetch ha.1 (p.memory.symm ▸ afterStore he ha v) p.pc op
      (by rw [bodySize]; exact bound)) (.nil _)
  · rw [← p.sp]; rfl
  · intro x hx
    change x ∈ [(s,returnInstr)] at hx
    rw [List.mem_singleton.mp hx]
    exact p.sp

private theorem setFlag {e : Env} {a : Args} {m : Memory} (ha : admitted e m a)
    (i v : Nat) (s b : Cpu) (p : At e s i e.cpu.mem) (hb : b = step publish s)
    (val : s.regs.get .rax = addr v) :
    At e b (i+3) (output e a v) ∧ accessOf publish s = [⟨true,addr a.out,8⟩] := by
  have outArg : s.regs.get .rcx = addr a.out :=
    (p.regs .rcx (by decide) (by decide) (by decide) (by decide) (by decide)).trans (ha.2.argValues 3 (by simp [argsList]))
  rw [hb,storeStep p.live]
  refine ⟨⟨p.live,?_,?_,p.regs,p.direction,p.fp⟩,?_⟩
  · change s.rip + addr 3 = _
    rw [p.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  · change s.mem.writeSize .q _ _ = _
    rw [p.memory,outArg,val]; rfl
  · simp [accessOf,dataAccesses,operandAccess,publish,Ea.addr,Ea.offset,outArg]

private theorem zeroed {e : Env} {s b : Cpu} {mem : Mem} {i : Nat}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = 0 := by
  obtain ⟨l,m,pc,df,v,g⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i34 s h.live
  rw [hb]
  exact ⟨h.same (len := 2) l pc m (fun x hx _ _ _ _ => g x hx) df (zeroFP h.live),v⟩


private def exitData (e : Env) (a : Args) : List DataAccess :=
  [⟨true,addr a.out,8⟩,⟨false,e.cpu.regs.get .rsp,8⟩]


private def endLog (e : Env) : Log :=
  [(e.base+55,publish),(e.base+58,zeroStatus),(e.base+60,returnInstr)]

private theorem finish {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (b : Cpu) (B : At e b 55 e.cpu.mem)
    (v : Nat) (val : b.regs.get .rax = addr v) :
    Runs e a b v (endLog e) (exitData e a) := by
  obtain ⟨c,hc⟩ : ∃ c, c = step publish b := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ : ∃ d, d = step zeroStatus c := ⟨_,rfl⟩
  obtain ⟨C,w⟩ := setFlag ha 55 v b c B hc val
  obtain ⟨D,z⟩ := zeroed C hd
  have last := done he ha v 60 rfl (by decide) d D z
  have clear := prepend ha C (C.memory.symm ▸ afterStore he ha v) rfl (by decide) hd
    rfl rfl rfl (items := []) rfl last
  exact prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl w clear


private def failLog (e : Env) : Log := (e.base+43,absent)::(e.base+48,forward)::endLog e

private def path (e : Env) (m : Memory) (a : Args) : Nat → Nat → Log
  | _, 0 => (e.base+12,checkLen)::(e.base+15,atEnd)::(e.base+50,present)::endLog e
  | i, n+1 =>
    (e.base+12,checkLen)::(e.base+15,atEnd)::(e.base+17,readL)::
    (e.base+20,readR)::(e.base+24,cmpByte)::(e.base+27,differ)::
    (if hit m a i then (e.base+29,incL)::(e.base+33,incR)::(e.base+37,decr)::(e.base+41,again)::path e m a (i+1) n
     else failLog e)

private def items (e : Env) (m : Memory) (a : Args) : Nat → Nat → List DataAccess
  | _, 0 => exitData e a
  | i, n+1 =>
    ⟨false,addr (a.left+i),1⟩ :: ⟨false,addr (a.right+i),1⟩ ::
    (if hit m a i then items e m a (i+1) n else exitData e a)

def trace (e : Env) (m : Memory) (a : Args) :=
  (e.base+0,lenB)::(e.base+4,lenA)::(e.base+7,cmpLen)::(e.base+10,unequal)::
    (if a.count = a.other then path e m a 0 a.count else failLog e)

def accesses (e : Env) (m : Memory) (a : Args) :=
  ⟨false,addr (a.query+8),8⟩ :: ⟨false,addr a.query,8⟩ ::
    (if a.count = a.other then items e m a 0 a.count else exitData e a)

private def Chain (e : Env) (m : Memory) (a : Args) (i n : Nat) :=
  ∀ s, At e s 12 e.cpu.mem → s.regs.get .rdi = addr (a.left+i) →
    s.regs.get .rdx = addr (a.right+i) → s.regs.get .rsi = addr n →
    Runs e a s (search m a i n) (path e m a i n) (items e m a i n)

private theorem lenBStep {s : Cpu} (h : s.ms = none) :
    X86.step lenB s =
      (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi + 8))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,lenB,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem lenAStep {s : Cpu} (h : s.ms = none) :
    X86.step lenA s =
      (s.setReg .q .rsi (s.mem.readSize .q (s.regs.get .rsi))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,lenA,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem cmpLenStep {s : Cpu} (h : s.ms = none) :
    X86.step cmpLen s =
      (s.setFlags (Flags.sub .q (s.regs.get .rsi) (s.regs.get .rax) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,cmpLen,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem checkLenStep {s : Cpu} (h : s.ms = none) :
    X86.step checkLen s =
      (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rsi) s.undefBit.1 s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,checkLen,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem readLStep {s : Cpu} (h : s.ms = none) :
    X86.step readL s =
      (s.setReg .q .rax ((s.mem.read (s.regs.get .rdi)).setWidth 64)).setRip (s.rip + 3) := by
  have h' := Lantern.Proofs.X86_64.lantern_base64url.step_movzx_d_b s h .rax { base := some .rdi } 3 rfl
  rw [readL,h']
  simp [Ea.addr,Ea.offset,Cpu.setReg,Cpu.setRip,Value.writeView_q]

private theorem readRStep {s : Cpu} (h : s.ms = none) :
    X86.step readR s =
      (s.setReg .q .r8 ((s.mem.read (s.regs.get .rdx)).setWidth 64)).setRip (s.rip + 4) := by
  have h' := Lantern.Proofs.X86_64.lantern_base64url.step_movzx_d_b s h .r8 { base := some .rdx } 4 rfl
  rw [readR,h']
  simp [Ea.addr,Ea.offset,Cpu.setReg,Cpu.setRip,Value.writeView_q]

private theorem cmpByteStep {s : Cpu} (h : s.ms = none) :
    X86.step cmpByte s =
      (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .r8) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,cmpByte,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem incLStep {s : Cpu} (h : s.ms = none) :
    X86.step incL s =
      ((s.setFlags (Flags.add .q (s.regs.get .rdi) 1 s.flags)).setReg .q .rdi (s.regs.get .rdi + 1)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,incL,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem incRStep {s : Cpu} (h : s.ms = none) :
    X86.step incR s =
      ((s.setFlags (Flags.add .q (s.regs.get .rdx) 1 s.flags)).setReg .q .rdx (s.regs.get .rdx + 1)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,incR,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem decrStep {s : Cpu} (h : s.ms = none) :
    X86.step decr s =
      ((s.setFlags (Flags.sub .q (s.regs.get .rsi) 1 s.flags)).setReg .q .rsi (s.regs.get .rsi - 1)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,decr,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem absentStep {s : Cpu} (h : s.ms = none) :
    X86.step absent s =
      (s.setReg .q .rax (0)).setRip (s.rip + 5) := by
  rw [absent,step_mov_reg_imm .d .rax _ h]; rfl

private theorem presentStep {s : Cpu} (h : s.ms = none) :
    X86.step present s =
      (s.setReg .q .rax (1)).setRip (s.rip + 5) := by
  rw [present,step_mov_reg_imm .d .rax _ h]; rfl


private theorem miss {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s14 : Cpu) (h14 : At e s14 43 e.cpu.mem) :
    Runs e a s14 0 (failLog e) (exitData e a) := by
  obtain ⟨s15,w14⟩ : ∃ t, t = step absent s14 := ⟨_,rfl⟩
  have h15 : At e s15 48 e.cpu.mem := by
    rw [w14,absentStep h14.live]
    refine h14.same (len := 5) h14.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5
    cases g <;> first | rfl | contradiction
  obtain ⟨s16,w15⟩ : ∃ t, t = step forward s15 := ⟨_,rfl⟩
  have jump : s15.rip + addr 2 + (5) = e.base + addr 55 := by
    rw [h15.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s15.rip + addr 2 + (5)) = true := by
    rw [jump]
    exact ((loaded ha h15).2 ⟨55,by rw [bodySize]; decide⟩).1
  have jmp : At e s16 55 e.cpu.mem ∧ s16.regs = s15.regs := by
    rw [w15,forward,step_jmp_rel (5) h15.live canon]
    refine ⟨⟨h15.live,jump,h15.memory,h15.regs,h15.direction,?_⟩,rfl⟩
    rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h15.fp
  have val : s16.regs.get .rax = addr 0 := by rw [jmp.2,w14,absentStep h14.live]; rfl
  have tail := finish he ha s16 jmp.1 0 val
  have tail15 := prepend ha h15 (loaded ha h15) rfl (by decide) w15 rfl rfl rfl (items := []) rfl tail
  exact prepend ha h14 (loaded ha h14) rfl (by decide) w14 rfl rfl rfl (items := []) rfl tail15

private theorem success {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s16 : Cpu) (h16 : At e s16 50 e.cpu.mem) :
    Runs e a s16 1 ((e.base+50,present)::endLog e) (exitData e a) := by
  obtain ⟨s17,w16⟩ : ∃ t, t = step present s16 := ⟨_,rfl⟩
  have h17 : At e s17 55 e.cpu.mem := by
    rw [w16,presentStep h16.live]
    refine h16.same (len := 5) h16.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5
    cases g <;> first | rfl | contradiction
  have val : s17.regs.get .rax = addr 1 := by rw [w16,presentStep h16.live]; rfl
  have tail := finish he ha s17 h17 1 val
  exact prepend ha h16 (loaded ha h16) rfl (by decide) w16 rfl rfl rfl (items := []) rfl tail

private theorem advance {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    (i n : Nat) (next : Chain e m a (i+1) n)
    (s10 : Cpu) (h10 : At e s10 29 e.cpu.mem)
    (l : s10.regs.get .rdi = addr (a.left+i)) (r : s10.regs.get .rdx = addr (a.right+i))
    (c : s10.regs.get .rsi = addr (n+1)) :
    Runs e a s10 (search m a (i+1) n)
      ((e.base+29,incL)::(e.base+33,incR)::(e.base+37,decr)::(e.base+41,again)::path e m a (i+1) n) (items e m a (i+1) n) := by
  obtain ⟨s11,w10⟩ : ∃ t, t = step incL s10 := ⟨_,rfl⟩
  have h11 : At e s11 33 e.cpu.mem := by
    rw [w10,incLStep h10.live]
    refine h10.same (len := 4) h10.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5
    cases g <;> first | rfl | contradiction
  obtain ⟨s12,w11⟩ : ∃ t, t = step incR s11 := ⟨_,rfl⟩
  have h12 : At e s12 37 e.cpu.mem := by
    rw [w11,incRStep h11.live]
    refine h11.same (len := 4) h11.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5
    cases g <;> first | rfl | contradiction
  obtain ⟨s13,w12⟩ : ∃ t, t = step decr s12 := ⟨_,rfl⟩
  have h13 : At e s13 41 e.cpu.mem := by
    rw [w12,decrStep h12.live]
    refine h12.same (len := 4) h12.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5
    cases g <;> first | rfl | contradiction
  obtain ⟨s14,w13⟩ : ∃ t, t = step again s13 := ⟨_,rfl⟩
  have jump : s13.rip + addr 2 + (-31) = e.base + addr 12 := by
    rw [h13.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s13.rip + addr 2 + (-31)) = true := by
    rw [jump]
    exact ((loaded ha h13).2 ⟨12,by rw [bodySize]; decide⟩).1
  have jmp : At e s14 12 e.cpu.mem ∧ s14.regs = s13.regs := by
    rw [w13,again,step_jmp_rel (-31) h13.live canon]
    refine ⟨⟨h13.live,jump,h13.memory,h13.regs,h13.direction,?_⟩,rfl⟩
    rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h13.fp
  have tail := next s14 jmp.1
    (by rw [jmp.2,w12,decrStep h12.live,w11,incRStep h11.live,w10,incLStep h10.live]
        change s10.regs.get .rdi + 1 = _
        rw [l,← Nat.add_assoc];exact (BitVec.ofNat_add ..).symm)
    (by rw [jmp.2,w12,decrStep h12.live,w11,incRStep h11.live,w10,incLStep h10.live]
        change s10.regs.get .rdx + 1 = _
        rw [r,← Nat.add_assoc];exact (BitVec.ofNat_add ..).symm)
    (by rw [jmp.2,w12,decrStep h12.live,w11,incRStep h11.live,w10,incLStep h10.live]
        change s10.regs.get .rsi - 1 = _
        rw [c];unfold addr;rw [BitVec.ofNat_add];bv_omega)
  have tail13 := prepend ha h13 (loaded ha h13) rfl (by decide) w13 rfl rfl rfl (items := []) rfl tail
  have tail12 := prepend ha h12 (loaded ha h12) rfl (by decide) w12 rfl rfl rfl (items := []) rfl tail13
  have tail11 := prepend ha h11 (loaded ha h11) rfl (by decide) w11 rfl rfl rfl (items := []) rfl tail12
  exact prepend ha h10 (loaded ha h10) rfl (by decide) w10 rfl rfl rfl (items := []) rfl tail11

private theorem compare {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (i n : Nat) (next : Chain e m a (i+1) n)
    (s6 : Cpu) (h6 : At e s6 17 e.cpu.mem)
    (l : s6.regs.get .rdi = addr (a.left+i)) (r : s6.regs.get .rdx = addr (a.right+i))
    (c : s6.regs.get .rsi = addr (n+1)) :
    Runs e a s6 (search m a i (n+1))
      ((e.base+17,readL)::(e.base+20,readR)::(e.base+24,cmpByte)::(e.base+27,differ)::
        (if hit m a i then (e.base+29,incL)::(e.base+33,incR)::(e.base+37,decr)::(e.base+41,again)::path e m a (i+1) n else failLog e))
      (⟨false,addr (a.left+i),1⟩ :: ⟨false,addr (a.right+i),1⟩ ::
        (if hit m a i then items e m a (i+1) n else exitData e a)) := by
  obtain ⟨s7,w6⟩ : ∃ t, t = step readL s6 := ⟨_,rfl⟩
  have h7 : At e s7 20 e.cpu.mem := by
    rw [w6,readLStep h6.live]
    refine h6.same (len := 3) h6.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5
    cases g <;> first | rfl | contradiction
  obtain ⟨s8,w7⟩ : ∃ t, t = step readR s7 := ⟨_,rfl⟩
  have h8 : At e s8 24 e.cpu.mem := by
    rw [w7,readRStep h7.live]
    refine h7.same (len := 4) h7.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5
    cases g <;> first | rfl | contradiction
  obtain ⟨s9,w8⟩ : ∃ t, t = step cmpByte s8 := ⟨_,rfl⟩
  have h9 : At e s9 27 e.cpu.mem := by
    rw [w8,cmpByteStep h8.live]
    exact h8.same (len := 3) h8.live rfl rfl (fun _ _ _ _ _ _ => rfl) rfl rfl
  have r7 : s7.regs.get .rdx = addr (a.right+i) := by rw [w6,readLStep h6.live];exact r
  have obs6 : accessOf readL s6 = [⟨false,addr (a.left+i),1⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readL,Ea.addr,Ea.offset,l]
  have obs7 : accessOf readR s7 = [⟨false,addr (a.right+i),1⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readR,Ea.addr,Ea.offset,r7]
  have v : s8.regs.get .rax = (m (addr (a.left+i))).setWidth 64 := by
    rw [w7,readRStep h7.live,w6,readLStep h6.live]
    change (s6.mem.read (s6.regs.get .rdi)).setWidth 64 = _
    rw [l,h6.memory,ha.2.memory]
  have u : s8.regs.get .r8 = (m (addr (a.right+i))).setWidth 64 := by
    rw [w7,readRStep h7.live]
    change (s7.mem.read (s7.regs.get .rdx)).setWidth 64 = _
    rw [r7,h7.memory,ha.2.memory]
  have flag : Cc.ne.eval s9.flags = decide (¬hit m a i) := by
    rw [w8,cmpByteStep h8.live,v,u]
    change (!Cc.e.eval (Flags.sub .q _ _ _)) = _
    rw [cc_eq]
    have eq : (m (addr (a.left+i))).setWidth 64 = (m (addr (a.right+i))).setWidth 64 ↔ hit m a i := by
      unfold hit
      bv_omega
    simp only [eq,decide_not]
  obtain ⟨s10,w9⟩ : ∃ t, t = step differ s9 := ⟨_,rfl⟩
  have fall : s9.rip + addr 2 = e.base + addr 29 := by rw [h9.pc,BitVec.add_assoc]; rfl
  have jump : s9.rip + addr 2 + 14 = e.base + addr 43 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s9.rip + addr 2 + 14) = true := by
    rw [jump]
    exact ((loaded ha h9).2 ⟨43,by rw [bodySize]; decide⟩).1
  have eq : s10 = {s9 with rip := if ¬hit m a i then e.base+addr 43 else e.base+addr 29} := by
    rw [w9,differ,step_jcc .ne _ h9.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  have h10 : At e s10 (if ¬hit m a i then 43 else 29) e.cpu.mem := by
    rw [eq]
    refine ⟨h9.live,?_,h9.memory,h9.regs,h9.direction,h9.fp⟩
    split <;> rfl
  have regs : s10.regs = s9.regs := by rw [eq]
  rw [search]
  by_cases same : hit m a i
  · simp only [same,not_true_eq_false,↓reduceIte] at h10 ⊢
    have rg : s10.regs.get .rdi = s6.regs.get .rdi ∧ s10.regs.get .rdx = s6.regs.get .rdx ∧
        s10.regs.get .rsi = s6.regs.get .rsi := by
      rw [regs,w8,cmpByteStep h8.live,w7,readRStep h7.live,w6,readLStep h6.live]
      exact ⟨rfl,rfl,rfl⟩
    have tail := advance ha i n next s10 h10 (rg.1.trans l) (rg.2.1.trans r) (rg.2.2.trans c)
    have tail9 := prepend ha h9 (loaded ha h9) rfl (by decide) w9 rfl rfl rfl (items := []) rfl tail
    have tail8 := prepend ha h8 (loaded ha h8) rfl (by decide) w8 rfl rfl rfl (items := []) rfl tail9
    have tail7 := prepend ha h7 (loaded ha h7) rfl (by decide) w7 rfl rfl rfl obs7 tail8
    exact prepend ha h6 (loaded ha h6) rfl (by decide) w6 rfl rfl rfl obs6 tail7
  · simp only [same,not_false_eq_true,↓reduceIte] at h10 ⊢
    have tail := miss he ha s10 h10
    have tail9 := prepend ha h9 (loaded ha h9) rfl (by decide) w9 rfl rfl rfl (items := []) rfl tail
    have tail8 := prepend ha h8 (loaded ha h8) rfl (by decide) w8 rfl rfl rfl (items := []) rfl tail9
    have tail7 := prepend ha h7 (loaded ha h7) rfl (by decide) w7 rfl rfl rfl obs7 tail8
    exact prepend ha h6 (loaded ha h6) rfl (by decide) w6 rfl rfl rfl obs6 tail7

private theorem loop {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) (n i : Nat) (fit : i+n = a.count) :
    Chain e m a i n := by
  have check (n : Nat) (lt : n < 2^64) (s4 : Cpu) (h4 : At e s4 12 e.cpu.mem)
      (c : s4.regs.get .rsi = addr n) :
      ∃ t, At e t (if n = 0 then 50 else 17) e.cpu.mem ∧ t.regs = s4.regs ∧
        ∀ v tr acc, Runs e a t v tr acc →
          Runs e a s4 v ((e.base+12,checkLen)::(e.base+15,atEnd)::tr) acc := by
    obtain ⟨s5,w4⟩ : ∃ t, t = step checkLen s4 := ⟨_,rfl⟩
    have h5 : At e s5 15 e.cpu.mem := by
      rw [w4,checkLenStep h4.live]
      exact h4.same (len := 3) h4.live rfl rfl (fun _ _ _ _ _ _ => rfl) rfl rfl
    have flag : Cc.e.eval s5.flags = decide (n = 0) := by
      rw [w4,checkLenStep h4.live,c]
      change Cc.e.eval (Flags.logic .q _ _ _) = _
      simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q,← BitVec.toNat_inj,addr,Nat.mod_eq_of_lt lt]
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq,decide_eq_true_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt]
    obtain ⟨s6,w5⟩ : ∃ t, t = step atEnd s5 := ⟨_,rfl⟩
    have fall : s5.rip + addr 2 = e.base + addr 17 := by rw [h5.pc,BitVec.add_assoc]; rfl
    have jump : s5.rip + addr 2 + 33 = e.base + addr 50 := by rw [fall,BitVec.add_assoc]; rfl
    have canon : canonical (s5.rip + addr 2 + 33) = true := by
      rw [jump]
      exact ((loaded ha h5).2 ⟨50,by rw [bodySize]; decide⟩).1
    have eq : s6 = {s5 with rip := if n = 0 then e.base+addr 50 else e.base+addr 17} := by
      rw [w5,atEnd,step_jcc .e _ h5.live (fun _ => canon)]
      simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
      rw [jump,fall]
    have h6 : At e s6 (if n = 0 then 50 else 17) e.cpu.mem := by
      rw [eq]
      refine ⟨h5.live,?_,h5.memory,h5.regs,h5.direction,h5.fp⟩
      split <;> rfl
    have regs : s6.regs = s5.regs := by rw [eq]
    refine ⟨s6,h6,?_,?_⟩
    · rw [regs,w4,checkLenStep h4.live];rfl
    intro v tr acc tail
    have tail5 := prepend ha h5 (loaded ha h5) rfl (by decide) w5 rfl rfl rfl (items := []) rfl tail
    exact prepend ha h4 (loaded ha h4) rfl (by decide) w4 rfl rfl rfl (items := []) rfl tail5
  have bound := countBound he
  induction n generalizing i with
  | zero =>
    intro s h l r c
    obtain ⟨t,T,_,head⟩ := check 0 (by decide) s h c
    rw [path,items,search]
    exact head _ _ _ (success he ha t T)
  | succ n ih =>
    intro s h l r c
    obtain ⟨t,T,regs,head⟩ := check (n+1) (by omega) s h c
    rw [path,items]
    exact head _ _ _ (compare he ha i n (ih (i+1) (by omega)) t T
      (by rw [regs,l]) (by rw [regs,r]) (by rw [regs,c]))

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e a e.cpu (ref m a) (trace e m a) (accesses e m a) := by
  let s0 := e.cpu
  have h0 : At e s0 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  obtain ⟨s1,w0⟩ : ∃ t, t = step lenB s0 := ⟨_,rfl⟩
  have h1 : At e s1 4 e.cpu.mem := by
    rw [w0,lenBStep h0.live]
    refine h0.same (len := 4) h0.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5
    cases g <;> first | rfl | contradiction
  obtain ⟨s2,w1⟩ : ∃ t, t = step lenA s1 := ⟨_,rfl⟩
  have h2 : At e s2 7 e.cpu.mem := by
    rw [w1,lenAStep h1.live]
    refine h1.same (len := 3) h1.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5
    cases g <;> first | rfl | contradiction
  obtain ⟨s3,w2⟩ : ∃ t, t = step cmpLen s2 := ⟨_,rfl⟩
  have h3 : At e s3 10 e.cpu.mem := by
    rw [w2,cmpLenStep h2.live]
    exact h2.same (len := 3) h2.live rfl rfl (fun _ _ _ _ _ _ => rfl) rfl rfl
  have q : s0.regs.get .rsi = addr a.query := ha.2.argValues 1 (by simp [argsList])
  have q1 : s1.regs.get .rsi = addr a.query := by rw [w0,lenBStep h0.live];exact q
  have loc : s0.regs.get .rsi + 8 = addr (a.query+8) := by rw [q]; exact (BitVec.ofNat_add ..).symm
  have obs0 : accessOf lenB s0 = [⟨false,addr (a.query+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,lenB,Ea.addr,Ea.offset]
    exact loc
  have obs1 : accessOf lenA s1 = [⟨false,addr a.query,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,lenA,Ea.addr,Ea.offset,q1]
  have v : s2.regs.get .rax = addr a.other := by
    rw [w1,lenAStep h1.live,w0,lenBStep h0.live]
    change s0.mem.readSize .q (s0.regs.get .rsi + 8) = _
    rw [loc,h0.memory,← he.otherEq]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory
      (show Fits (a.query+8) 8 by have := he.queryFit; unfold Fits at this ⊢; omega)
  have u : s2.regs.get .rsi = addr a.count := by
    rw [w1,lenAStep h1.live]
    change s1.mem.readSize .q (s1.regs.get .rsi) = _
    rw [q1,h1.memory,← he.countEq]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory
      (show Fits a.query 8 by have := he.queryFit; unfold Fits at this ⊢; omega)
  have flag : Cc.ne.eval s3.flags = decide (a.count ≠ a.other) := by
    rw [w2,cmpLenStep h2.live,u,v]
    change (!Cc.e.eval (Flags.sub .q _ _ _)) = _
    rw [cc_eq]
    have eq : addr a.count = addr a.other ↔ a.count = a.other := by
      rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (countBound he),Nat.mod_eq_of_lt (otherBound he)]
    simp only [eq,Ne,decide_not]
  obtain ⟨s4,w3⟩ : ∃ t, t = step unequal s3 := ⟨_,rfl⟩
  have fall : s3.rip + addr 2 = e.base + addr 12 := by rw [h3.pc,BitVec.add_assoc]; rfl
  have jump : s3.rip + addr 2 + 31 = e.base + addr 43 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s3.rip + addr 2 + 31) = true := by
    rw [jump]
    exact ((loaded ha h3).2 ⟨43,by rw [bodySize]; decide⟩).1
  have eq : s4 = {s3 with rip := if a.count ≠ a.other then e.base+addr 43 else e.base+addr 12} := by
    rw [w3,unequal,step_jcc .ne _ h3.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  have h4 : At e s4 (if a.count ≠ a.other then 43 else 12) e.cpu.mem := by
    rw [eq]
    refine ⟨h3.live,?_,h3.memory,h3.regs,h3.direction,h3.fp⟩
    split <;> rfl
  have regs : s4.regs = s3.regs := by rw [eq]
  rw [ref_eq,trace,accesses]
  by_cases same : a.count = a.other
  · rw [ite_eq_left same,ite_eq_left same,ite_eq_left same]
    rw [ite_eq_right (fun ne => ne same)] at h4
    have tail := loop he ha a.count 0 (Nat.zero_add _) s4 h4
      (by rw [regs,w2,cmpLenStep h2.live,w1,lenAStep h1.live,w0,lenBStep h0.live,Nat.add_zero];exact ha.2.argValues 0 (by simp [argsList]))
      (by rw [regs,w2,cmpLenStep h2.live,w1,lenAStep h1.live,w0,lenBStep h0.live,Nat.add_zero];exact ha.2.argValues 2 (by simp [argsList]))
      (by rw [regs,w2,cmpLenStep h2.live];exact u)
    have tail3 := prepend ha h3 (loaded ha h3) rfl (by decide) w3 rfl rfl rfl (items := []) rfl tail
    have tail2 := prepend ha h2 (loaded ha h2) rfl (by decide) w2 rfl rfl rfl (items := []) rfl tail3
    have tail1 := prepend ha h1 (loaded ha h1) rfl (by decide) w1 rfl rfl rfl obs1 tail2
    exact prepend ha h0 (loaded ha h0) rfl (by decide) w0 rfl rfl rfl obs0 tail1
  · rw [ite_eq_right same,ite_eq_right same,ite_eq_right same]
    rw [ite_eq_left same] at h4
    have tail := miss he ha s4 h4
    have tail3 := prepend ha h3 (loaded ha h3) rfl (by decide) w3 rfl rfl rfl (items := []) rfl tail
    have tail2 := prepend ha h2 (loaded ha h2) rfl (by decide) w2 rfl rfl rfl (items := []) rfl tail3
    have tail1 := prepend ha h1 (loaded ha h1) rfl (by decide) w1 rfl rfl rfl obs1 tail2
    exact prepend ha h0 (loaded ha h0) rfl (by decide) w0 rfl rfl rfl obs0 tail1

private theorem writeAccess {a : Args} {m : Memory} (he : Entry m a) {q : Val}
    (hq : q ∈ (DataAccess.mk true (addr a.out) 8).addresses) : contract.writable m a q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  exact within_of_add he.outFits (List.mem_range.mp hj)



private theorem allowed (e : Env) (m : Memory) (a : Args)
    (x : DataAccess) (h : x ∈ accesses e m a) :
    x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ x = ⟨true,addr a.out,8⟩ ∨
      (∃ j, j+1 ≤ a.count ∧ x = ⟨false,addr (a.left+j),1⟩) ∨
      (∃ j, j+1 ≤ a.other ∧ x = ⟨false,addr (a.right+j),1⟩) ∨
      ∃ j, j+8 ≤ 16 ∧ x = ⟨false,addr (a.query+j),8⟩ := by
  have exit (hx : x ∈ exitData e a) :
      x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ x = ⟨true,addr a.out,8⟩ := by
    simp [exitData] at hx; exact hx.symm
  rw [accesses,List.mem_cons,List.mem_cons] at h
  rcases h with h|h|h
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨8,by decide,h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨0,by decide,h⟩)))
  split at h
  case isFalse => exact (exit h).imp_right Or.inl
  rename_i same
  suffices ∀ k d, d+k ≤ a.count → x ∈ items e m a d k →
      x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ x = ⟨true,addr a.out,8⟩ ∨
      (∃ j, j+1 ≤ a.count ∧ x = ⟨false,addr (a.left+j),1⟩) ∨
      (∃ j, j+1 ≤ a.other ∧ x = ⟨false,addr (a.right+j),1⟩) ∨
      ∃ j, j+8 ≤ 16 ∧ x = ⟨false,addr (a.query+j),8⟩ from this _ _ (by omega) h
  intro k
  induction k with
  | zero => intro d _ hx; rw [items] at hx; exact (exit hx).imp_right Or.inl
  | succ k ih =>
    intro d fit hx
    rw [items,List.mem_cons,List.mem_cons] at hx
    rcases hx with hx|hx|hx
    · exact Or.inr (Or.inr (Or.inl ⟨d,by omega,hx⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d,by omega,hx⟩)))
    · split at hx
      · exact ih (d+1) (by omega) hx
      · exact (exit hx).imp_right Or.inl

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


  rcases allowed e m a x hraw with rfl | rfl | ⟨d,fit,rfl⟩ | ⟨d,fit,rfl⟩ | ⟨d,fit,rfl⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside
  · rw [← hwrite]; exact writeAccess he hp
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have bound : j < 1 := List.mem_range.mp hj
    exact Or.inl (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.leftFit (by omega : d+j < a.count))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have bound : j < 1 := List.mem_range.mp hj
    exact Or.inr (Or.inr (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.rightFit (by omega : d+j < a.other)))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have bound : j < 8 := List.mem_range.mp hj
    exact Or.inr (Or.inl (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.queryFit (by omega : d+j < 16)))

private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn




private theorem pathSize (e : Env) (m : Memory) (a : Args) (n i : Nat) :
    (path e m a i n).length ≤ 10*n+6 := by
  induction n generalizing i with
  | zero => simp [path,endLog]
  | succ n ih =>
    rw [path]
    split
    · simp only [List.length_cons]
      have := ih (i+1)
      omega
    · simp [failLog,endLog]; omega

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha

  have hrun := execution e m a he ha
  have len : (trace e m a).length ≤ stepBound m a := by
    unfold trace stepBound
    split
    · simp only [List.length_cons]
      have := pathSize e m a a.count 0
      omega
    · simp [failLog,endLog]
  have live : (trace e m a).map Prod.snd ≠ [] := by
    simp [trace]
  generalize trace e m a = tr at hrun len live
  obtain ⟨f,hr,hcl,hs,habi,mem,hacc,hc,hsp⟩ := hrun
  refine ⟨⟨f,project e f tr,⟨tr,hr,hcl,rfl⟩⟩,?_⟩
  intro f' run ⟨tr',hr',hcl',hrun'⟩
  obtain ⟨rfl,rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun']

  have holds : HoldsU64 f.mem.read a.out (ref m a) := by
    have h : ref m a < 2^64 := by unfold ref; split <;> decide
    refine ⟨h,?_⟩
    rw [mem]
    exact (readLE_write8 e.cpu.mem a.out (addr (ref m a)) he.outFits).trans
      (show (addr (ref m a)).toNat = ref m a from Nat.mod_eq_of_lt h)
  refine ⟨{ result := ⟨hs,holds⟩
            writes := fun q hq => Or.inl (dataAllowed ha.1 he hacc true q hq)
            reads := fun q hq => Or.inl (dataAllowed ha.1 he hacc false q hq)
            unchanged := fun q hq _ _ => by change f.mem.read q = _; rw [mem,unchanged (e := e) (v := ref m a) he q hq,ha.2.memory]
            rollback := fun _ _ h => h.elim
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
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a := by

  by_cases same : a.count = a.other
  case neg =>
    simp [trace,accesses,same,failLog,endLog,exitData,hp.1,hp.2.2.2.2.2.1]
  have agree (i : Nat) (lt : i < a.count) : hit m₁ a i ↔ hit m₂ a i := by
    unfold hit
    rw [show addr (a.left+i) = addr a.left + addr i from BitVec.ofNat_add ..,
      show addr (a.right+i) = addr a.right + addr i from BitVec.ofNat_add ..,
      hm _ (Or.inl (within_of_add he.leftFit lt)) (fun h => h),
      hm _ (Or.inr (Or.inr (within_of_add he.rightFit (by omega : i < a.other)))) (fun h => h)]
  have aux (k d : Nat) (fit : d+k ≤ a.count) :
      path e₁ m₁ a d k = path e₂ m₂ a d k ∧ items e₁ m₁ a d k = items e₂ m₂ a d k := by
    induction k generalizing d with
    | zero => simp [path,items,failLog,endLog,exitData,hp.1,hp.2.2.2.2.2.1]
    | succ k ih =>
      have same := ih (d+1) (by omega)
      have eq := agree d (by omega)
      simp only [path,items,failLog,endLog,exitData,hp.1,hp.2.2.2.2.2.1,eq,same.1,same.2,and_self]
  have all := aux a.count 0 (by omega)
  simp only [trace,accesses,ite_eq_left same,hp.1,all.1,all.2,and_self]

theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂

  have u := execution e₁ m₁ a he₁ ha₁
  have v := execution e₂ m₂ a he₂ ha₂
  obtain ⟨ht,hd⟩ := samePath he₁ hpub hm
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

abbrev ControlTrace : Prop := Lantern.Reference.AppNameIs.ControlTrace machine controlExecution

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
  let args : Args := ⟨.mainnet, 0x20038, 0x22000, 0x23000, 0x30000, 0, 0⟩
  let mem : Mem := mkCodeMem base imageBytes
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((((Regs.set default .rdi (addr args.left)).set .rsi (addr args.query)).set .rdx (addr args.right)).set .rcx (addr args.out)).set .rsp 0x10008 }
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
      rcases hi with rfl | rfl | rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by change i < 4 at hi; omega
      rcases h with rfl | rfl | rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes).size)
        rw [bodySize]; bv_omega
      · change ¬(Within 0x20038 0 p ∨ Within 0x22000 16 p ∨ Within 0x23000 0 p); unfold Within; omega
      · change ¬Within 0x30000 8 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; bv_omega


end Lantern.X86_64.AppNameIs
