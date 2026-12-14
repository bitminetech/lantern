import LanternProofs.X86_64.lantern_base64url.Steps
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.AppSpace
import LanternModels.X86_64.lantern_app_spaceImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.AppSpace

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppSpace Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 750000
set_option maxRecDepth 8192

private abbrev contract := spec


abbrev imageBytes := lantern_app_space.bytes0

abbrev stepBound (_ : Memory) (a : Args) : Nat := 14*a.count+8


private def jump (cc : Cc) (delta : Val) : Instr := ⟨.jcc cc delta, 2⟩
private def lenA : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rsi }), 3⟩
private def lenB : Instr := ⟨.mov .q (.reg .rsi) (.mem { base := some .rsi, disp := 8 }), 4⟩
private def baseAdd : Instr := ⟨.bin .add .q (.reg .rdi) (.reg .rcx), 3⟩
private def cmpLen : Instr := ⟨.bin .cmp .q (.reg .rcx) (.reg .rsi), 3⟩
private def atEnd : Instr := jump .e 37
private def readL : Instr := ⟨.movx .zero .d .b .rax (.mem { base := some .rdi }), 3⟩
private def cmp32 : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm 32), 4⟩
private def j32 : Instr := jump .e 18
private def cmp9 : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm 9), 4⟩
private def j9 : Instr := jump .e 12
private def cmp10 : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm 10), 4⟩
private def j10 : Instr := jump .e 6
private def cmp13 : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm 13), 4⟩
private def j13 : Instr := jump .ne 10
private def incL : Instr := ⟨.bin .add .q (.reg .rdi) (.imm 1), 4⟩
private def incR : Instr := ⟨.bin .add .q (.reg .rcx) (.imm 1), 4⟩
private def again : Instr := ⟨.jmp (.rel (-42)), 2⟩
private def publish : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.reg .rcx), 3⟩
private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

def program : List (Nat × Instr × List UInt8) :=
  [(0, lenA, [0x48, 0x8b, 0x0e]),
   (3, lenB, [0x48, 0x8b, 0x76, 0x08]),
   (7, baseAdd, [0x48, 0x01, 0xcf]),
   (10, cmpLen, [0x48, 0x39, 0xf1]),
   (13, atEnd, [0x74, 0x25]),
   (15, readL, [0x0f, 0xb6, 0x07]),
   (18, cmp32, [0x48, 0x83, 0xf8, 0x20]),
   (22, j32, [0x74, 0x12]),
   (24, cmp9, [0x48, 0x83, 0xf8, 0x09]),
   (28, j9, [0x74, 0x0c]),
   (30, cmp10, [0x48, 0x83, 0xf8, 0x0a]),
   (34, j10, [0x74, 0x06]),
   (36, cmp13, [0x48, 0x83, 0xf8, 0x0d]),
   (40, j13, [0x75, 0x0a]),
   (42, incL, [0x48, 0x83, 0xc7, 0x01]),
   (46, incR, [0x48, 0x83, 0xc1, 0x01]),
   (50, again, [0xeb, 0xd6]),
   (52, publish, [0x48, 0x89, 0x0a]),
   (55, zeroStatus, [0x31, 0xc0]),
   (57, returnInstr, [0xc3])]

theorem encodingMatches : (program).flatMap (·.2.2) = (imageBytes).data.toList := by decide

def instrAt (offset : Nat) : Option Instr :=
  ((program).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize : (imageBytes).size = 58 := by decide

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
  regs : ∀ g, g ≠ .rax → g ≠ .rsi → g ≠ .rcx → g ≠ .rdi → g ≠ .r8 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .rsi → g ≠ .rcx → g ≠ .rdi → g ≠ .r8 → t.regs.get g = s.regs.get g)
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
      (s.writeMem .q (s.regs.get .rdx) (s.regs.get .rcx)).setRip (s.rip + 3) := by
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
    (fits : i + op.len ≤ 58) (ht : t = step op s)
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
    (v i : Nat) (op : instrAt i = some returnInstr) (bound : i+1 ≤ 58)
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
    have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .rsi ∧ g ≠ .rcx ∧ g ≠ .rdi ∧ g ≠ .r8 := by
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
    (val : s.regs.get .rcx = addr v) :
    At e b (i+3) (output e a v) ∧ accessOf publish s = [⟨true,addr a.out,8⟩] := by
  have outArg : s.regs.get .rdx = addr a.out :=
    (p.regs .rdx (by decide) (by decide) (by decide) (by decide) (by decide)).trans (ha.2.argValues 2 (by simp [argsList]))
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


private theorem branch {e : Env} {m : Memory} {a : Args} {s t : Cpu} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) (cc : Cc) (delta : Val)
    (ht : t = step (jump cc delta) s)
    (target : Nat) (ok : target < 58) (offset : addr (i+2) + delta = addr target)
    (P : Prop) [Decidable P] (flag : cc.eval s.flags = decide P) :
    At e t (if P then target else i+2) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr (i+2) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have dest : s.rip + addr 2 + delta = e.base + addr target := by rw [fall,BitVec.add_assoc,offset]
  have canon : canonical (s.rip + addr 2 + delta) = true := by
    rw [dest]; exact ((loaded ha h).2 ⟨target,by rw [bodySize];exact ok⟩).1
  rw [ht,jump,step_jcc cc delta h.live (fun _ => canon)]
  simp only [flag,decide_eq_true_eq]
  rw [show BitVec.ofNat 64 2 = addr 2 from rfl,dest,fall]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,h.fp⟩,trivial⟩
  split <;> rfl


private def endLog (e : Env) : Log :=
  [(e.base+52,publish),(e.base+55,zeroStatus),(e.base+57,returnInstr)]

private theorem finish {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (b : Cpu) (B : At e b 52 e.cpu.mem)
    (v : Nat) (val : b.regs.get .rcx = addr v) :
    Runs e a b v (endLog e) (exitData e a) := by
  obtain ⟨c,hc⟩ : ∃ c, c = step publish b := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ : ∃ d, d = step zeroStatus c := ⟨_,rfl⟩
  obtain ⟨C,w⟩ := setFlag ha 52 v b c B hc val
  obtain ⟨D,z⟩ := zeroed C hd
  have last := done he ha v 57 rfl (by decide) d D z
  have clear := prepend ha C (C.memory.symm ▸ afterStore he ha v) rfl (by decide) hd
    rfl rfl rfl (items := []) rfl last
  exact prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl w clear


private def path (e : Env) (m : Memory) (a : Args) (i : Nat) : Nat → Log
  | 0 => (e.base+10,cmpLen)::(e.base+13,atEnd)::endLog e
  | n+1 =>
    let more := (e.base+42,incL)::(e.base+46,incR)::(e.base+50,again)::path e m a (i+1) n
    (e.base+10,cmpLen)::(e.base+13,atEnd)::(e.base+15,readL)::
      (e.base+18,cmp32)::(e.base+22,j32)::(if tag m a i = 32 then more else
      (e.base+24,cmp9)::(e.base+28,j9)::(if tag m a i = 9 then more else
      (e.base+30,cmp10)::(e.base+34,j10)::(if tag m a i = 10 then more else
      (e.base+36,cmp13)::(e.base+40,j13)::(if tag m a i = 13 then more else endLog e))))

private def chooseItems (b : BitVec 64) (stop more : List DataAccess) :=
  if b = 0 then stop else more

private def items (e : Env) (m : Memory) (a : Args) (i : Nat) : Nat → List DataAccess
  | 0 => exitData e a
  | n+1 => ⟨false,addr (a.left+i),1⟩ ::
    chooseItems (tag m a i) (exitData e a) (items e m a (i+1) n)

def trace (e : Env) (m : Memory) (a : Args) :=
  (e.base+0,lenA)::(e.base+3,lenB)::(e.base+7,baseAdd)::path e m a a.start (a.count-a.start)

def accesses (e : Env) (m : Memory) (a : Args) :=
  ⟨false,addr a.query,8⟩ :: ⟨false,addr (a.query+8),8⟩ :: items e m a a.start (a.count-a.start)

private def Chain (e : Env) (m : Memory) (a : Args) (i n : Nat) :=
  ∀ s, At e s 10 e.cpu.mem → s.regs.get .rdi = addr (a.left+i) →
    s.regs.get .rcx = addr i → s.regs.get .rsi = addr a.count →
    Runs e a s (skip m a i n) (path e m a i n) (items e m a i n)

private theorem lenBStep {s : Cpu} (h : s.ms = none) :
    X86.step lenB s =
      (s.setReg .q .rsi (s.mem.readSize .q (s.regs.get .rsi + 8))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,lenB,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem lenAStep {s : Cpu} (h : s.ms = none) :
    X86.step lenA s =
      (s.setReg .q .rcx (s.mem.readSize .q (s.regs.get .rsi))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,lenA,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem cmpLenStep {s : Cpu} (h : s.ms = none) :
    X86.step cmpLen s =
      (s.setFlags (Flags.sub .q (s.regs.get .rcx) (s.regs.get .rsi) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,cmpLen,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem readLStep {s : Cpu} (h : s.ms = none) :
    X86.step readL s =
      (s.setReg .q .rax ((s.mem.read (s.regs.get .rdi)).setWidth 64)).setRip (s.rip + 3) := by
  have h' := Lantern.Proofs.X86_64.lantern_base64url.step_movzx_d_b s h .rax { base := some .rdi } 3 rfl
  rw [readL,h']
  simp [Ea.addr,Ea.offset,Cpu.setReg,Cpu.setRip,Value.writeView_q]

private theorem incLStep {s : Cpu} (h : s.ms = none) :
    X86.step incL s =
      ((s.setFlags (Flags.add .q (s.regs.get .rdi) 1 s.flags)).setReg .q .rdi (s.regs.get .rdi + 1)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,incL,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem incRStep {s : Cpu} (h : s.ms = none) :
    X86.step incR s =
      ((s.setFlags (Flags.add .q (s.regs.get .rcx) 1 s.flags)).setReg .q .rcx (s.regs.get .rcx + 1)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,incR,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem baseAddStep {s : Cpu} (h : s.ms = none) :
    X86.step baseAdd s =
      ((s.setFlags (Flags.add .q (s.regs.get .rdi) (s.regs.get .rcx) s.flags)).setReg .q .rdi (s.regs.get .rdi + s.regs.get .rcx)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,baseAdd,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem cmp32Step {s : Cpu} (h : s.ms = none) :
    X86.step cmp32 s =
      (s.setFlags (Flags.sub .q (s.regs.get .rax) 32 s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,cmp32,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem cmp9Step {s : Cpu} (h : s.ms = none) :
    X86.step cmp9 s =
      (s.setFlags (Flags.sub .q (s.regs.get .rax) 9 s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,cmp9,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem cmp10Step {s : Cpu} (h : s.ms = none) :
    X86.step cmp10 s =
      (s.setFlags (Flags.sub .q (s.regs.get .rax) 10 s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,cmp10,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem cmp13Step {s : Cpu} (h : s.ms = none) :
    X86.step cmp13 s =
      (s.setFlags (Flags.sub .q (s.regs.get .rax) 13 s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,cmp13,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem advance {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    (i n : Nat) (next : Chain e m a (i+1) n)
    (s10 : Cpu) (h10 : At e s10 42 e.cpu.mem)
    (l : s10.regs.get .rdi = addr (a.left+i)) (r : s10.regs.get .rcx = addr i)
    (c : s10.regs.get .rsi = addr a.count) :
    Runs e a s10 (skip m a (i+1) n)
      ((e.base+42,incL)::(e.base+46,incR)::(e.base+50,again)::path e m a (i+1) n) (items e m a (i+1) n) := by
  obtain ⟨s11,w10⟩ : ∃ t, t = step incL s10 := ⟨_,rfl⟩
  have h11 : At e s11 46 e.cpu.mem := by
    rw [w10,incLStep h10.live]
    refine h10.same (len := 4) h10.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5
    cases g <;> first | rfl | contradiction
  obtain ⟨s12,w11⟩ : ∃ t, t = step incR s11 := ⟨_,rfl⟩
  have h12 : At e s12 50 e.cpu.mem := by
    rw [w11,incRStep h11.live]
    refine h11.same (len := 4) h11.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5
    cases g <;> first | rfl | contradiction
  obtain ⟨s14,w13⟩ : ∃ t, t = step again s12 := ⟨_,rfl⟩
  have jump : s12.rip + addr 2 + (-42) = e.base + addr 10 := by
    rw [h12.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s12.rip + addr 2 + (-42)) = true := by
    rw [jump]
    exact ((loaded ha h12).2 ⟨10,by rw [bodySize]; decide⟩).1
  have jmp : At e s14 10 e.cpu.mem ∧ s14.regs = s12.regs := by
    rw [w13,again,step_jmp_rel (-42) h12.live canon]
    refine ⟨⟨h12.live,jump,h12.memory,h12.regs,h12.direction,?_⟩,rfl⟩
    rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h12.fp
  have tail := next s14 jmp.1
    (by rw [jmp.2,w11,incRStep h11.live,w10,incLStep h10.live]
        change s10.regs.get .rdi + 1 = _
        rw [l,← Nat.add_assoc];exact (BitVec.ofNat_add ..).symm)
    (by rw [jmp.2,w11,incRStep h11.live,w10,incLStep h10.live]
        change s10.regs.get .rcx + 1 = _
        rw [r];exact (BitVec.ofNat_add ..).symm)
    (by rw [jmp.2,w11,incRStep h11.live,w10,incLStep h10.live]
        exact c
        )
  have tail13 := prepend ha h12 (loaded ha h12) rfl (by decide) w13 rfl rfl rfl (items := []) rfl tail
  have tail11 := prepend ha h11 (loaded ha h11) rfl (by decide) w11 rfl rfl rfl (items := []) rfl tail13
  exact prepend ha h10 (loaded ha h10) rfl (by decide) w10 rfl rfl rfl (items := []) rfl tail11

private theorem loop {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (n i : Nat) (fit : i+n = a.count) : Chain e m a i n := by
  induction n generalizing i with
  | zero =>
    intro s10 h10 l idx cnt
    obtain ⟨s13,w10⟩ : ∃ t, t = step cmpLen s10 := ⟨_,rfl⟩
    have h13 : At e s13 13 e.cpu.mem := by
      rw [w10,cmpLenStep h10.live]
      refine h10.same (len := 3) h10.live rfl rfl (fun _ _ _ _ _ _ => rfl) rfl rfl
    have flag13 : Cc.e.eval s13.flags = decide (addr i = addr a.count) := by
      rw [w10,cmpLenStep h10.live,idx,cnt]
      exact cc_eq ..
    obtain ⟨s15,w13⟩ : ∃ t, t = step atEnd s13 := ⟨_,rfl⟩
    obtain ⟨h15,regs15⟩ := branch ha h13 .e 37 w13 52 (by decide) (by decide)
      (addr i = addr a.count) flag13
    have ridx : s15.regs.get .rcx = addr i := by rw [regs15,w10,cmpLenStep h10.live];exact idx
    rw [ite_eq_left (congrArg addr (by omega : i = a.count))] at h15
    rw [path,items,skip]
    refine prepend ha h10 (loaded ha h10) rfl (by decide) w10 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha h13 (loaded ha h13) rfl (by decide) w13 rfl rfl rfl (items := []) rfl ?_
    exact finish he ha _ h15 i ridx
  | succ n ih =>
    intro s10 h10 l idx cnt
    obtain ⟨s13,w10⟩ : ∃ t, t = step cmpLen s10 := ⟨_,rfl⟩
    have h13 : At e s13 13 e.cpu.mem := by
      rw [w10,cmpLenStep h10.live]
      refine h10.same (len := 3) h10.live rfl rfl (fun _ _ _ _ _ _ => rfl) rfl rfl
    have flag13 : Cc.e.eval s13.flags = decide (addr i = addr a.count) := by
      rw [w10,cmpLenStep h10.live,idx,cnt]
      exact cc_eq ..
    obtain ⟨s15,w13⟩ : ∃ t, t = step atEnd s13 := ⟨_,rfl⟩
    obtain ⟨h15,regs15⟩ := branch ha h13 .e 37 w13 52 (by decide) (by decide)
      (addr i = addr a.count) flag13
    have ridx : s15.regs.get .rcx = addr i := by rw [regs15,w10,cmpLenStep h10.live];exact idx
    have bound := countBound he
    have ne : addr i ≠ addr a.count := by
      intro e
      have v := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound,Nat.mod_eq_of_lt (by omega : i < 2^64)] at v
      omega
    rw [ite_eq_right ne] at h15
    have left : s15.regs.get .rdi = addr (a.left+i) := by rw [regs15,w10,cmpLenStep h10.live];exact l
    have count : s15.regs.get .rsi = addr a.count := by rw [regs15,w10,cmpLenStep h10.live];exact cnt
    obtain ⟨s18,w15⟩ : ∃ t, t = step readL s15 := ⟨_,rfl⟩
    have h18 : At e s18 18 e.cpu.mem := by
      rw [w15,readLStep h15.live]
      refine h15.same (len := 3) h15.live rfl rfl ?_ rfl rfl
      intro g v1 v2 v3 v4 v5
      cases g <;> first | contradiction | rfl
    have obs15 : accessOf readL s15 = [⟨false,addr (a.left+i),1⟩] := by
      simp [accessOf,dataAccesses,operandAccess,readL,Ea.addr,Ea.offset,left]
    have v18 : s18.regs.get .rax = oct m a i := by
      rw [w15,readLStep h15.live]
      change (s15.mem.read (s15.regs.get .rdi)).setWidth 64 = _
      rw [left,h15.memory,ha.2.memory]
    have next := ih (i+1) (by omega)
    rw [path,items,skip_step]
    simp only [tag_is m a i 32 (by decide),tag_is m a i 9 (by decide),
      tag_is m a i 10 (by decide),tag_is m a i 13 (by decide)]
    refine prepend ha h10 (loaded ha h10) rfl (by decide) w10 rfl rfl rfl (items := []) rfl ?_
    refine prepend ha h13 (loaded ha h13) rfl (by decide) w13 rfl rfl rfl (items := []) rfl ?_
    refine prepend (remaining := chooseItems (tag m a i) (exitData e a) (items e m a (i+1) n)) ha h15 (loaded ha h15) rfl (by decide) w15 rfl rfl rfl obs15 ?_
    obtain ⟨s22,w18⟩ : ∃ t, t = step cmp32 s18 := ⟨_,rfl⟩
    have h22 : At e s22 22 e.cpu.mem := by
      rw [w18,cmp32Step h18.live]
      refine h18.same (len := 4) h18.live rfl rfl (fun _ _ _ _ _ _ => rfl) rfl rfl
    have flag22 : Cc.e.eval s22.flags = decide (oct m a i = 32) := by
      rw [w18,cmp32Step h18.live,v18]
      exact cc_eq ..
    obtain ⟨s24,w22⟩ : ∃ t, t = step j32 s22 := ⟨_,rfl⟩
    obtain ⟨h24,regs24⟩ := branch ha h22 .e 18 w22 42 (by decide) (by decide)
      (oct m a i = 32) flag22
    have same24 : s24.regs = s18.regs := by
      rw [regs24,w18,cmp32Step h18.live]
      rfl
    refine prepend (remaining := chooseItems (tag m a i) (exitData e a) (items e m a (i+1) n)) ha h18 (loaded ha h18) rfl (by decide) w18 rfl rfl rfl (items := []) rfl ?_
    refine prepend (remaining := chooseItems (tag m a i) (exitData e a) (items e m a (i+1) n)) ha h22 (loaded ha h22) rfl (by decide) w22 rfl rfl rfl (items := []) rfl ?_
    by_cases b32 : oct m a i = 32
    · have nz : tag m a i ≠ 0 := by rw [(tag_is m a i 32 (by decide)).mpr b32];decide
      simp only [chooseItems,ite_eq_right nz,ite_eq_left b32]
      rw [ite_eq_left b32] at h24
      exact advance ha i n next _ h24
        (by rw [same24,w15,readLStep h15.live];exact left)
        (by rw [same24,w15,readLStep h15.live];exact ridx)
        (by rw [same24,w15,readLStep h15.live];exact count)
    rw [ite_eq_right b32]
    rw [ite_eq_right b32] at h24
    have v24 : s24.regs.get .rax = oct m a i := by rw [same24];exact v18
    obtain ⟨s28,w24⟩ : ∃ t, t = step cmp9 s24 := ⟨_,rfl⟩
    have h28 : At e s28 28 e.cpu.mem := by
      rw [w24,cmp9Step h24.live]
      refine h24.same (len := 4) h24.live rfl rfl (fun _ _ _ _ _ _ => rfl) rfl rfl
    have flag28 : Cc.e.eval s28.flags = decide (oct m a i = 9) := by
      rw [w24,cmp9Step h24.live,v24]
      exact cc_eq ..
    obtain ⟨s30,w28⟩ : ∃ t, t = step j9 s28 := ⟨_,rfl⟩
    obtain ⟨h30,regs30⟩ := branch ha h28 .e 12 w28 42 (by decide) (by decide)
      (oct m a i = 9) flag28
    have same30 : s30.regs = s18.regs := by
      rw [regs30,w24,cmp9Step h24.live]
      exact same24
    refine prepend (remaining := chooseItems (tag m a i) (exitData e a) (items e m a (i+1) n)) ha h24 (loaded ha h24) rfl (by decide) w24 rfl rfl rfl (items := []) rfl ?_
    refine prepend (remaining := chooseItems (tag m a i) (exitData e a) (items e m a (i+1) n)) ha h28 (loaded ha h28) rfl (by decide) w28 rfl rfl rfl (items := []) rfl ?_
    by_cases b9 : oct m a i = 9
    · have nz : tag m a i ≠ 0 := by rw [(tag_is m a i 9 (by decide)).mpr b9];decide
      simp only [chooseItems,ite_eq_right nz,ite_eq_left b9]
      rw [ite_eq_left b9] at h30
      exact advance ha i n next _ h30
        (by rw [same30,w15,readLStep h15.live];exact left)
        (by rw [same30,w15,readLStep h15.live];exact ridx)
        (by rw [same30,w15,readLStep h15.live];exact count)
    rw [ite_eq_right b9]
    rw [ite_eq_right b9] at h30
    have v30 : s30.regs.get .rax = oct m a i := by rw [same30];exact v18
    obtain ⟨s34,w30⟩ : ∃ t, t = step cmp10 s30 := ⟨_,rfl⟩
    have h34 : At e s34 34 e.cpu.mem := by
      rw [w30,cmp10Step h30.live]
      refine h30.same (len := 4) h30.live rfl rfl (fun _ _ _ _ _ _ => rfl) rfl rfl
    have flag34 : Cc.e.eval s34.flags = decide (oct m a i = 10) := by
      rw [w30,cmp10Step h30.live,v30]
      exact cc_eq ..
    obtain ⟨s36,w34⟩ : ∃ t, t = step j10 s34 := ⟨_,rfl⟩
    obtain ⟨h36,regs36⟩ := branch ha h34 .e 6 w34 42 (by decide) (by decide)
      (oct m a i = 10) flag34
    have same36 : s36.regs = s18.regs := by
      rw [regs36,w30,cmp10Step h30.live]
      exact same30
    refine prepend (remaining := chooseItems (tag m a i) (exitData e a) (items e m a (i+1) n)) ha h30 (loaded ha h30) rfl (by decide) w30 rfl rfl rfl (items := []) rfl ?_
    refine prepend (remaining := chooseItems (tag m a i) (exitData e a) (items e m a (i+1) n)) ha h34 (loaded ha h34) rfl (by decide) w34 rfl rfl rfl (items := []) rfl ?_
    by_cases b10 : oct m a i = 10
    · have nz : tag m a i ≠ 0 := by rw [(tag_is m a i 10 (by decide)).mpr b10];decide
      simp only [chooseItems,ite_eq_right nz,ite_eq_left b10]
      rw [ite_eq_left b10] at h36
      exact advance ha i n next _ h36
        (by rw [same36,w15,readLStep h15.live];exact left)
        (by rw [same36,w15,readLStep h15.live];exact ridx)
        (by rw [same36,w15,readLStep h15.live];exact count)
    rw [ite_eq_right b10]
    rw [ite_eq_right b10] at h36
    have v36 : s36.regs.get .rax = oct m a i := by rw [same36];exact v18
    obtain ⟨s40,w36⟩ : ∃ t, t = step cmp13 s36 := ⟨_,rfl⟩
    have h40 : At e s40 40 e.cpu.mem := by
      rw [w36,cmp13Step h36.live]
      refine h36.same (len := 4) h36.live rfl rfl (fun _ _ _ _ _ _ => rfl) rfl rfl
    have flag40 : Cc.ne.eval s40.flags = decide (oct m a i ≠ 13) := by
      rw [w36,cmp13Step h36.live,v36]
      change (!Cc.e.eval (Flags.sub .q _ _ _)) = _
      rw [cc_eq];simp
    obtain ⟨s42,w40⟩ : ∃ t, t = step j13 s40 := ⟨_,rfl⟩
    obtain ⟨h42,regs42⟩ := branch ha h40 .ne 10 w40 52 (by decide) (by decide)
      (oct m a i ≠ 13) flag40
    have same42 : s42.regs = s18.regs := by
      rw [regs42,w36,cmp13Step h36.live]
      exact same36
    refine prepend (remaining := chooseItems (tag m a i) (exitData e a) (items e m a (i+1) n)) ha h36 (loaded ha h36) rfl (by decide) w36 rfl rfl rfl (items := []) rfl ?_
    refine prepend (remaining := chooseItems (tag m a i) (exitData e a) (items e m a (i+1) n)) ha h40 (loaded ha h40) rfl (by decide) w40 rfl rfl rfl (items := []) rfl ?_
    by_cases b13 : oct m a i = 13
    · have nz : tag m a i ≠ 0 := by rw [(tag_is m a i 13 (by decide)).mpr b13];decide
      simp only [chooseItems,ite_eq_right nz,ite_eq_left b13]
      rw [ite_eq_right (show ¬ oct m a i ≠ 13 from fun h => h b13)] at h42
      exact advance ha i n next _ h42
        (by rw [same42,w15,readLStep h15.live];exact left)
        (by rw [same42,w15,readLStep h15.live];exact ridx)
        (by rw [same42,w15,readLStep h15.live];exact count)
    rw [ite_eq_right b13]
    rw [ite_eq_left b13] at h42
    simp only [chooseItems,ite_eq_left ((tag_zero m a i).mpr ⟨b32,b9,b10,b13⟩)]
    exact finish he ha _ h42 i (by rw [same42,w15,readLStep h15.live];exact ridx)

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e a e.cpu (ref m a) (trace e m a) (accesses e m a) := by
  let s0 := e.cpu
  have h0 : At e s0 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  obtain ⟨s3,w0⟩ : ∃ t, t = step lenA s0 := ⟨_,rfl⟩
  have h3 : At e s3 3 e.cpu.mem := by
    rw [w0,lenAStep h0.live]
    refine h0.same (len := 3) h0.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5
    cases g <;> first | contradiction | rfl
  obtain ⟨s7,w3⟩ : ∃ t, t = step lenB s3 := ⟨_,rfl⟩
  have h7 : At e s7 7 e.cpu.mem := by
    rw [w3,lenBStep h3.live]
    refine h3.same (len := 4) h3.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5
    cases g <;> first | contradiction | rfl
  obtain ⟨s10,w7⟩ : ∃ t, t = step baseAdd s7 := ⟨_,rfl⟩
  have h10 : At e s10 10 e.cpu.mem := by
    rw [w7,baseAddStep h7.live]
    refine h7.same (len := 3) h7.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5
    cases g <;> first | contradiction | rfl
  have q : s0.regs.get .rsi = addr a.query := ha.2.argValues 1 (by simp [argsList])
  have l : s0.regs.get .rdi = addr a.left := ha.2.argValues 0 (by simp [argsList])
  have q3 : s3.regs.get .rsi = addr a.query := by rw [w0,lenAStep h0.live];exact q
  have loc : s3.regs.get .rsi + 8 = addr (a.query+8) := by rw [q3]; exact (BitVec.ofNat_add ..).symm
  have obs0 : accessOf lenA s0 = [⟨false,addr a.query,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,lenA,Ea.addr,Ea.offset,q]
  have obs3 : accessOf lenB s3 = [⟨false,addr (a.query+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,lenB,Ea.addr,Ea.offset]
    exact loc
  have idx : s7.regs.get .rcx = addr a.start := by
    rw [w3,lenBStep h3.live,w0,lenAStep h0.live]
    change s0.mem.readSize .q (s0.regs.get .rsi) = _
    rw [q,h0.memory,← he.startEq]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory
      (show Fits a.query 8 by have := he.queryFit; unfold Fits at this ⊢; omega)
  have cnt : s7.regs.get .rsi = addr a.count := by
    rw [w3,lenBStep h3.live]
    change s3.mem.readSize .q (s3.regs.get .rsi + 8) = _
    rw [loc,h3.memory,← he.countEq]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory
      (show Fits (a.query+8) 8 by have := he.queryFit; unfold Fits at this ⊢; omega)
  have left : s7.regs.get .rdi = addr a.left := by rw [w3,lenBStep h3.live,w0,lenAStep h0.live];exact l
  have le := he.ordered
  unfold trace accesses ref
  refine prepend ha h0 (loaded ha h0) rfl (by decide) w0 rfl rfl rfl obs0 ?_
  refine prepend ha h3 (loaded ha h3) rfl (by decide) w3 rfl rfl rfl obs3 ?_
  refine prepend ha h7 (loaded ha h7) rfl (by decide) w7 rfl rfl rfl (items := []) rfl ?_
  refine loop he ha (a.count-a.start) a.start (by omega) _ h10 ?_ ?_ ?_
  · rw [w7,baseAddStep h7.live]
    change s7.regs.get .rdi + s7.regs.get .rcx = _
    rw [left,idx,← BitVec.ofNat_add]
  · rw [w7,baseAddStep h7.live];exact idx
  · rw [w7,baseAddStep h7.live];exact cnt

private theorem writeAccess {a : Args} {m : Memory} (he : Entry m a) {q : Val}
    (hq : q ∈ (DataAccess.mk true (addr a.out) 8).addresses) : contract.writable m a q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  exact within_of_add he.outFits (List.mem_range.mp hj)



private theorem allowed (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    (x : DataAccess) (h : x ∈ accesses e m a) :
    x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ x = ⟨true,addr a.out,8⟩ ∨
      (∃ j, j+1 ≤ a.count ∧ x = ⟨false,addr (a.left+j),1⟩) ∨
      ∃ j, j+8 ≤ 16 ∧ x = ⟨false,addr (a.query+j),8⟩ := by
  have exit (hx : x ∈ exitData e a) :
      x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ x = ⟨true,addr a.out,8⟩ := by
    simp [exitData] at hx; exact hx.symm
  rw [accesses,List.mem_cons,List.mem_cons] at h
  rcases h with h|h|h
  · exact Or.inr (Or.inr (Or.inr ⟨0,by decide,h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨8,by decide,h⟩))
  have le := he.ordered
  suffices ∀ k d, d+k ≤ a.count → x ∈ items e m a d k →
      x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ x = ⟨true,addr a.out,8⟩ ∨
      (∃ j, j+1 ≤ a.count ∧ x = ⟨false,addr (a.left+j),1⟩) ∨
      ∃ j, j+8 ≤ 16 ∧ x = ⟨false,addr (a.query+j),8⟩ from this _ _ (by omega) h
  intro k
  induction k with
  | zero => intro d _ hx; rw [items] at hx; exact (exit hx).imp_right Or.inl
  | succ k ih =>
    intro d fit hx
    rw [items,List.mem_cons,chooseItems] at hx
    rcases hx with hx|hx
    · exact Or.inr (Or.inr (Or.inl ⟨d,by omega,hx⟩))
    · split at hx
      · exact (exit hx).imp_right Or.inl
      · exact ih (d+1) (by omega) hx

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


  rcases allowed e m a he x hraw with rfl | rfl | ⟨d,fit,rfl⟩ | ⟨d,fit,rfl⟩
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
    have bound : j < 8 := List.mem_range.mp hj
    exact Or.inr (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.queryFit (by omega : d+j < 16))

private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn




private theorem pathSize (e : Env) (m : Memory) (a : Args) (n i : Nat) :
    (path e m a i n).length ≤ 14*n+5 := by
  induction n generalizing i with
  | zero => simp [path,endLog]
  | succ n ih =>
    rw [path]
    have bound := ih (i+1)
    by_cases b : tag m a i = 32
    · rw [ite_eq_left b];simp only [List.length_cons];omega
    rw [ite_eq_right b]
    by_cases c : tag m a i = 9
    · rw [ite_eq_left c];simp only [List.length_cons];omega
    rw [ite_eq_right c]
    by_cases d : tag m a i = 10
    · rw [ite_eq_left d];simp only [List.length_cons];omega
    rw [ite_eq_right d]
    split <;> simp only [endLog,List.length_cons,List.length_nil] <;> omega

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha

  have hrun := execution e m a he ha
  have len : (trace e m a).length ≤ stepBound m a := by
    unfold trace stepBound
    simp only [List.length_cons]
    have := pathSize e m a (a.count-a.start) a.start
    omega
  have live : (trace e m a).map Prod.snd ≠ [] := by
    simp [trace]
  generalize trace e m a = tr at hrun len live
  obtain ⟨f,hr,hcl,hs,habi,mem,hacc,hc,hsp⟩ := hrun
  refine ⟨⟨f,project e f tr,⟨tr,hr,hcl,rfl⟩⟩,?_⟩
  intro f' run ⟨tr',hr',hcl',hrun'⟩
  obtain ⟨rfl,rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun']

  have holds : HoldsU64 f.mem.read a.out (ref m a) := by
    have h : ref m a < 2^64 := by
      have aux (n i : Nat) : skip m a i n ≤ i+n := by
        induction n generalizing i with
        | zero => simp [skip]
        | succ n ih => rw [skip];have := ih (i+1);split <;> omega
      have := aux (a.count-a.start) a.start
      have := countBound he
      have := he.ordered
      unfold ref
      omega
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
    (he : Entry m₁ a) (he₂ : Entry m₂ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a := by

  have aux (k d : Nat) (fit : d+k ≤ a.count) :
      path e₁ m₁ a d k = path e₂ m₂ a d k ∧ items e₁ m₁ a d k = items e₂ m₂ a d k := by
    induction k generalizing d with
    | zero => simp only [path,items,endLog,exitData,hp.1,hp.2.2.2.2.2.1,and_self]
    | succ k ih =>
      have same := ih (d+1) (by omega)
      have eq := tagAgree he he₂ hm d (by omega)
      simp only [path,items,endLog,exitData,hp.1,hp.2.2.2.2.2.1,eq,same.1,same.2,and_self]
  have le := he.ordered
  have all := aux (a.count-a.start) a.start (by omega)
  simp only [trace,accesses,all.1,all.2,hp.1,and_self]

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

abbrev ControlTrace : Prop := Lantern.Reference.AppSpace.ControlTrace machine controlExecution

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
  let args : Args := ⟨.mainnet, 0x20038, 0x22000, 0x30000, 0, 0, 0, 0⟩
  let mem : Mem := mkCodeMem base imageBytes
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((Regs.set default .rdi (addr args.left)).set .rsi (addr args.query)).set .rdx (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes).size, fetchAt (imageBytes) (instrAt) base, bytesLoaded (imageBytes) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first | (intro i hi; change i < 0 at hi; omega) | (unfold Fits; decide) | (unfold Apart; decide) | decide | (decide +kernel)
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
      · change ¬(Within 0x20038 0 p ∨ Within 0x22000 16 p); unfold Within; omega
      · change ¬Within 0x30000 8 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; bv_omega


end Lantern.X86_64.AppSpace
