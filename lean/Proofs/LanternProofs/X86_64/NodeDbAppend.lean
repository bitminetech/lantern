import LanternReference.NodeDbAppend
import LanternModels.X86_64.lantern_node_db_appendImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.NodeDbAppend

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeDbAppend Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 5000000


set_option maxRecDepth 12000

abbrev stepBound (_ : Memory) (_ : Args) := 38

abbrev imageBytes := lantern_node_db_append.bytes0
private abbrev bodyLen := 150

private def readWord (rd base : GPR) (d len : Nat) : Instr :=
  ⟨.mov .q (.reg rd) (.mem {base := some base,disp := addr d}),len⟩

private def publish (d : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some .rax,disp := addr d}) (.reg .r10),4⟩

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36
private def i16 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r10),3⟩
private def i26 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rdi),3⟩
private def i71 : Instr := ⟨.bin .add .q (.reg .r10) (.imm 128),7⟩
private def i75 : Instr := ⟨.mov .q (.mem {base := some .rdi,disp := 16}) (.reg .r10),4⟩
private def sizeWord : Instr := ⟨.mov .q (.mem {base := some .rax}) (.imm 128),7⟩
private def tagWord : Instr := ⟨.mov .q (.mem {base := some .rax,disp := 8}) (.imm 9),8⟩

def program : List (Nat × Instr × List UInt8) :=
  [(0,readWord .rax .rdi 8 4,[0x48,0x8b,0x47,0x08]),
   (4,i26,[0x48,0x01,0xf8]),
   (7,readWord .r10 .rdi 16 4,[0x4c,0x8b,0x57,0x10]),
   (11,i16,[0x4c,0x01,0xd0]),
   (14,i71,[0x49,0x81,0xc2,0x80,0x00,0x00,0x00]),
   (21,i75,[0x4c,0x89,0x57,0x10]),
   (25,sizeWord,[0x48,0xc7,0x00,0x80,0x00,0x00,0x00]),
   (32,tagWord,[0x48,0xc7,0x40,0x08,0x09,0x00,0x00,0x00]),
   (40,readWord .r10 .rsi 0 3,[0x4c,0x8b,0x16]),
   (43,publish 16,[0x4c,0x89,0x50,0x10]),
   (47,readWord .r10 .rdx 0 3,[0x4c,0x8b,0x12]),
   (50,publish 24,[0x4c,0x89,0x50,0x18]),
   (54,readWord .r10 .rcx 0 3,[0x4c,0x8b,0x11]),
   (57,publish 32,[0x4c,0x89,0x50,0x20]),
   (61,readWord .r10 .r8 0 3,[0x4d,0x8b,0x10]),
   (64,publish 40,[0x4c,0x89,0x50,0x28]),
   (68,readWord .r10 .r9 0 3,[0x4d,0x8b,0x11]),
   (71,publish 48,[0x4c,0x89,0x50,0x30]),
   (75,readWord .r10 .r9 8 4,[0x4d,0x8b,0x51,0x08]),
   (79,publish 56,[0x4c,0x89,0x50,0x38]),
   (83,readWord .r10 .r9 16 4,[0x4d,0x8b,0x51,0x10]),
   (87,publish 64,[0x4c,0x89,0x50,0x40]),
   (91,readWord .r10 .r9 24 4,[0x4d,0x8b,0x51,0x18]),
   (95,publish 72,[0x4c,0x89,0x50,0x48]),
   (99,readWord .r10 .r9 32 4,[0x4d,0x8b,0x51,0x20]),
   (103,publish 80,[0x4c,0x89,0x50,0x50]),
   (107,readWord .r10 .r9 40 4,[0x4d,0x8b,0x51,0x28]),
   (111,publish 88,[0x4c,0x89,0x50,0x58]),
   (115,readWord .r10 .r9 48 4,[0x4d,0x8b,0x51,0x30]),
   (119,publish 96,[0x4c,0x89,0x50,0x60]),
   (123,readWord .r10 .r9 56 4,[0x4d,0x8b,0x51,0x38]),
   (127,publish 104,[0x4c,0x89,0x50,0x68]),
   (131,readWord .r10 .r9 64 4,[0x4d,0x8b,0x51,0x40]),
   (135,publish 112,[0x4c,0x89,0x50,0x70]),
   (139,readWord .r10 .r9 72 4,[0x4d,0x8b,0x51,0x48]),
   (143,publish 120,[0x4c,0x89,0x50,0x78]),
   (147,zeroStatus,[0x31,0xc0]),
   (149,returnInstr,[0xc3])]

theorem encodingMatches : (program).flatMap (·.2.2) = (imageBytes).data.toList := by
  decide

def instrAt (offset : Nat) : Option Instr :=
  ((program).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize : (imageBytes).size = bodyLen := by decide

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = ((imageBytes)).size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt ((imageBytes)) ((instrAt)) e.base
  loaded : e.loaded = bytesLoaded ((imageBytes)) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image e ∧ Admissible (argsList a) ((spec).readable m a) ((spec).writable m a) e m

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
  regs : ∀ g, g ≠ .rax → g ≠ .r10 → g ≠ .r11 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .r10 → g ≠ .r11 → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd => (regs g hg hc hd).trans (h.regs g hg hc hd),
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

private theorem codeRetAddr (e : Env) (h : Image e) (j : Nat) (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp + addr j) := by
  unfold stack stackLow
  rw [h.bound]
  change ((e.cpu.regs.get .rsp + addr j) - (e.cpu.regs.get .rsp + 8#64 - 8#64)).toNat < 8
  rw [BitVec.add_sub_cancel, BitVec.add_comm (e.cpu.regs.get .rsp), BitVec.add_sub_cancel]
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] using hj

private theorem encodedFetch {e : Env} {s : Cpu} {off : Nat} {i : Instr}
    (h : Image e) (hl : bytesLoaded ((imageBytes)) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : ((instrAt)) off = some i)
    (fits : off + i.len ≤ ((imageBytes)).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded ((imageBytes)) ((instrAt)) e.base s off i hl pc hi fits (by rw [bodySize] at fits; simp [bodyLen] at fits <;> omega)

abbrev Log := List (Val × Instr)

private def Runs (e : Env) (m : Memory) (a : Args) (s : Cpu) (tr : Log) (acc : List DataAccess) : Prop :=
  ∃ f, Run e.fetch s tr f ∧ closes 0 tr = true ∧
    (machine).returned e f ∧ ((spec).result m a (f.regs.get .rax).toNat f.mem.read ∧
    (∀ q, ¬(spec).writable m a q → f.mem.read q = m q)) ∧ accessList (observe s (tr.map Prod.snd)) = acc ∧
    calls e (observe s (tr.map Prod.snd)) = [] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp)

private theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide)


private theorem loaded {e : Env} {a : Args} {m : Memory} (ha : admitted e m a)
    {mem : Mem} (unchanged : ∀ p, ¬Writable a p → mem.read p = m p) :
    bytesLoaded (imageBytes) e.base mem := by
  have hcode : bytesLoaded (imageBytes) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  refine ⟨hcode.1,fun j => ⟨(hcode.2 j).1,?_⟩⟩
  have inCode : code e (e.base + addr j.val) := by
    unfold code
    rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans j.isLt (by decide : (imageBytes).size < 2^64))]
    exact j.isLt
  rw [unchanged _ (fun hw => ha.2.dataApart _ hw inCode),← ha.2.memory]
  exact (hcode.2 j).2

private theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) (bytes : bytesLoaded (imageBytes) e.base s.mem)
    {op : Instr} (found : (instrAt) i = some op)
    (fits : i + op.len ≤ (bodyLen)) (ht : t = step op s)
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
    (i : Nat) (op : (instrAt) i = some returnInstr) (bound : i+1 ≤ (bodyLen))
    (s : Cpu) {mem : Mem} (p : At e s i mem) (status : Val) (zero : s.regs.get .rax = status)
    (ok : result m a status.toNat mem.read ∧ (∀ q, ¬Writable a q → mem.read q = m q)) :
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
    have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .r10 ∧ g ≠ .r11 := by
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (gf g hr.1).trans (p.regs g hr.2.1 hr.2.2.1 hr.2.2.2)
  have post : (f.regs.get .rax).toNat = status.toNat :=
    congrArg BitVec.toNat ((gf .rax (by decide)).trans zero)
  refine ⟨f,?_,rfl,⟨preserved,(returnFP p.live can).trans p.fp⟩,?_,?_,rfl,?_⟩
  · rw [← p.pc]
    exact .step p.live (encodedFetch ha.1 (p.memory.symm ▸ loaded ha ok.2) p.pc op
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
  exact ⟨h.same (len := 2) l pc m (fun x hx _ _ => g x hx) df (zeroFP h.live),v⟩

private theorem i16Step {s : Cpu} (h : s.ms = none) :
    X86.step i16 s = ((s.setFlags (Flags.add .q (s.regs.get .rax) (s.regs.get .r10) s.flags)).setReg .q .rax (s.regs.get .rax + s.regs.get .r10)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i16,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult] <;> rfl

private theorem i26Step {s : Cpu} (h : s.ms = none) :
    X86.step i26 s = ((s.setFlags (Flags.add .q (s.regs.get .rax) (s.regs.get .rdi) s.flags)).setReg .q .rax (s.regs.get .rax + s.regs.get .rdi)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i26,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult] <;> rfl

private theorem i71Step {s : Cpu} (h : s.ms = none) :
    X86.step i71 s = ((s.setFlags (Flags.add .q (s.regs.get .r10) 128 s.flags)).setReg .q .r10 (s.regs.get .r10 + 128)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i71,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult] <;> rfl

private theorem i75Step {s : Cpu} (h : s.ms = none) :
    X86.step i75 s =
      (s.writeMem .q (s.regs.get .rdi + 16) (s.regs.get .r10)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, i75, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset, getReg_q]


private theorem readStep {s : Cpu} (h : s.ms = none) (rd base : GPR) (d len : Nat) :
    step (readWord rd base d len) s = (s.setReg .q rd
      (s.mem.readSize .q (s.regs.get base + addr d))).setRip (s.rip + addr len) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,readWord,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset]
  <;> rfl

private theorem writeStep {s : Cpu} (h : s.ms = none) (d : Nat) :
    step (publish d) s = (s.writeMem .q (s.regs.get .rax + addr d)
      (s.regs.get .r10)).setRip (s.rip + addr 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,publish,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,getReg_q]
  <;> rfl


variable {e : Env} {m : Memory} {a : Args} {s : Cpu} {n i : Nat}

private structure Ready (e : Env) (m : Memory) (a : Args) (n i : Nat) (s : Cpu) : Prop where
  cpu : At e s i s.mem
  dest : s.regs.get .rax = addr (dst a)
  filled : Filled m a n s.mem.read

private theorem store (ha : admitted e m a) (he : Entry m a)
    (h : Ready e m a n i s) (hn : n < 16) (hi : i+4 ≤ bodyLen)
    (fetch : instrAt i = some (publish (n*8)))
    (val : s.regs.get .r10 = addr (value m a n))
    (tr : Log) (acc : List DataAccess)
    (next : ∀ b, Ready e m a (n+1) (i+4) b → Runs e m a b tr acc) :
    Runs e m a s ((e.base+addr i,publish (n*8))::tr)
      (⟨true,addr (dst a+n*8),8⟩::acc) := by
  obtain ⟨b,hb⟩ : ∃ b, b = step (publish (n*8)) s := ⟨_,rfl⟩
  let v := addr (value m a n)
  have hf := he.wordFit hn
  have dest : s.regs.get .rax + addr (n*8) = addr (dst a+n*8) := by
    rw [h.dest,← BitVec.ofNat_add]
  have B : Ready e m a (n+1) (i+4) b := by
    rw [hb,writeStep h.cpu.live]
    constructor
    · refine ⟨h.cpu.live,?_,rfl,h.cpu.regs,h.cpu.direction,h.cpu.fp⟩
      change s.rip + addr 4 = _
      rw [h.cpu.pc,BitVec.add_assoc,← BitVec.ofNat_add]
    · exact h.dest
    · change Filled _ _ _ (s.mem.writeSize .q _ _).read
      rw [dest,val]
      exact h.filled.next (m'' := (s.mem.writeSize .q (addr (dst a+n*8)) v).read) he hn
        ⟨valueLt m a _,(readLE_write8 s.mem _ v hf).trans (Nat.mod_eq_of_lt (valueLt m a n))⟩
        (writeSize_q_unchanged s.mem _ v hf)
  refine prepend ha h.cpu (loaded ha h.filled.frame) fetch hi hb rfl rfl rfl
    (items := [⟨true,addr (dst a+n*8),8⟩]) ?_ (next b B)
  simp [accessOf,dataAccesses,operandAccess,publish,Ea.addr,Ea.offset,dest]

private theorem load (ha : admitted e m a)
    (h : Ready e m a n i s) (g : GPR) (d len p : Nat)
    (hi : i+len ≤ bodyLen) (fetch : instrAt i = some (readWord .r10 g d len))
    (ptr : s.regs.get g + addr d = addr p)
    (fit : Fits p 8) (val : u64At s.mem.read p = value m a n)
    (tr : Log) (acc : List DataAccess)
    (next : ∀ b, Ready e m a n (i+len) b → b.regs.get .r10 = addr (value m a n) →
      Runs e m a b tr acc) :
    Runs e m a s ((e.base+addr i,readWord .r10 g d len)::tr) (⟨false,addr p,8⟩::acc) := by
  obtain ⟨b,hb⟩ : ∃ b, b = step (readWord .r10 g d len) s := ⟨_,rfl⟩
  have B : Ready e m a n (i+len) b := by
    rw [hb,readStep h.cpu.live]
    refine ⟨?_,h.dest,h.filled⟩
    refine h.cpu.same (len := len) h.cpu.live rfl rfl ?_ rfl rfl
    intro x ha hx hd
    cases x <;> first | rfl | exact (hx rfl).elim
  have v : b.regs.get .r10 = addr (value m a n) := by
    rw [hb,readStep h.cpu.live,Cpu.setRip_regs,setReg_q_same,ptr,
      readSize_q_eq_ofNat_u64At s.mem s.mem.read p (fun _ => rfl) fit,val]
  refine prepend ha h.cpu (loaded ha h.filled.frame) fetch hi hb rfl rfl rfl
    (items := [⟨false,addr p,8⟩]) ?_ (next b B v)
  simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset,ptr]


private theorem finish (ha : admitted e m a) (he : Entry m a) (h : Ready e m a 16 147 s) :
    Runs e m a s [(e.base+addr 147,zeroStatus),(e.base+addr 149,returnInstr)]
      [⟨false,e.cpu.regs.get .rsp,8⟩] := by
  obtain ⟨b,hb⟩ : ∃ t, t = step zeroStatus s := ⟨_,rfl⟩
  obtain ⟨B,zero⟩ := zeroed h.cpu hb
  exact prepend ha h.cpu (loaded ha h.filled.frame) (op := zeroStatus) rfl (by decide) hb
    rfl rfl rfl (items := []) rfl (done ha 149 rfl (by decide) b B 0 zero ⟨h.filled.finish he,h.filled.frame⟩)

private def trace (e : Env) : Log := [
    (e.base+addr 0,readWord .rax .rdi 8 4),
    (e.base+addr 4,i26),
    (e.base+addr 7,readWord .r10 .rdi 16 4),
    (e.base+addr 11,i16),
    (e.base+addr 14,i71),
    (e.base+addr 21,i75),
    (e.base+addr 25,sizeWord),
    (e.base+addr 32,tagWord),
    (e.base+addr 40,readWord .r10 .rsi 0 3),
    (e.base+addr 43,publish 16),
    (e.base+addr 47,readWord .r10 .rdx 0 3),
    (e.base+addr 50,publish 24),
    (e.base+addr 54,readWord .r10 .rcx 0 3),
    (e.base+addr 57,publish 32),
    (e.base+addr 61,readWord .r10 .r8 0 3),
    (e.base+addr 64,publish 40),
    (e.base+addr 68,readWord .r10 .r9 0 3),
    (e.base+addr 71,publish 48),
    (e.base+addr 75,readWord .r10 .r9 8 4),
    (e.base+addr 79,publish 56),
    (e.base+addr 83,readWord .r10 .r9 16 4),
    (e.base+addr 87,publish 64),
    (e.base+addr 91,readWord .r10 .r9 24 4),
    (e.base+addr 95,publish 72),
    (e.base+addr 99,readWord .r10 .r9 32 4),
    (e.base+addr 103,publish 80),
    (e.base+addr 107,readWord .r10 .r9 40 4),
    (e.base+addr 111,publish 88),
    (e.base+addr 115,readWord .r10 .r9 48 4),
    (e.base+addr 119,publish 96),
    (e.base+addr 123,readWord .r10 .r9 56 4),
    (e.base+addr 127,publish 104),
    (e.base+addr 131,readWord .r10 .r9 64 4),
    (e.base+addr 135,publish 112),
    (e.base+addr 139,readWord .r10 .r9 72 4),
    (e.base+addr 143,publish 120),
    (e.base+addr 147,zeroStatus),
    (e.base+addr 149,returnInstr)]
private def accesses (e : Env) (a : Args) : List DataAccess := [
    ⟨false,addr (a.list+8),8⟩,
    ⟨false,addr (countPtr a),8⟩,
    ⟨true,addr (countPtr a),8⟩,
    ⟨true,addr (dst a),8⟩,
    ⟨true,addr (dst a+8),8⟩,
    ⟨false,addr (src a 0),8⟩,
    ⟨true,addr (dst a+16),8⟩,
    ⟨false,addr (src a 1),8⟩,
    ⟨true,addr (dst a+24),8⟩,
    ⟨false,addr (src a 2),8⟩,
    ⟨true,addr (dst a+32),8⟩,
    ⟨false,addr (src a 3),8⟩,
    ⟨true,addr (dst a+40),8⟩,
    ⟨false,addr (src a 4),8⟩,
    ⟨true,addr (dst a+48),8⟩,
    ⟨false,addr (src a 5),8⟩,
    ⟨true,addr (dst a+56),8⟩,
    ⟨false,addr (src a 6),8⟩,
    ⟨true,addr (dst a+64),8⟩,
    ⟨false,addr (src a 7),8⟩,
    ⟨true,addr (dst a+72),8⟩,
    ⟨false,addr (src a 8),8⟩,
    ⟨true,addr (dst a+80),8⟩,
    ⟨false,addr (src a 9),8⟩,
    ⟨true,addr (dst a+88),8⟩,
    ⟨false,addr (src a 10),8⟩,
    ⟨true,addr (dst a+96),8⟩,
    ⟨false,addr (src a 11),8⟩,
    ⟨true,addr (dst a+104),8⟩,
    ⟨false,addr (src a 12),8⟩,
    ⟨true,addr (dst a+112),8⟩,
    ⟨false,addr (src a 13),8⟩,
    ⟨true,addr (dst a+120),8⟩,
    ⟨false,e.cpu.regs.get .rsp,8⟩]

private theorem rows (ha : admitted e m a) (he : Entry m a)
    {s8 : Cpu} (h8 : Ready e m a 2 40 s8) :
    Runs e m a s8 ((trace e).drop 8) ((accesses e a).drop 5) := by
  have arg8 : e.cpu.regs.get .rsi = addr a.ident := ha.2.argValues 1 (by simp [argsList])
  have ptr8 : s8.regs.get .rsi + addr 0 = addr (src a 0) := by
    rw [h8.cpu.regs _ (by decide) (by decide) (by decide),arg8,← BitVec.ofNat_add];rfl
  refine load ha h8 .rsi 0 3 (src a 0) (by decide) rfl ptr8
    (he.source (i:=0) (by decide)).1.fit (h8.filled.read he (i:=0) (by decide)) _ _ ?_
  intro s9 h9 v9
  refine store ha he h9 (by decide) (by decide) rfl v9 _ _ ?_
  intro s10 h10
  have arg10 : e.cpu.regs.get .rdx = addr a.segment := ha.2.argValues 2 (by simp [argsList])
  have ptr10 : s10.regs.get .rdx + addr 0 = addr (src a 1) := by
    rw [h10.cpu.regs _ (by decide) (by decide) (by decide),arg10,← BitVec.ofNat_add];rfl
  refine load ha h10 .rdx 0 3 (src a 1) (by decide) rfl ptr10
    (he.source (i:=1) (by decide)).1.fit (h10.filled.read he (i:=1) (by decide)) _ _ ?_
  intro s11 h11 v11
  refine store ha he h11 (by decide) (by decide) rfl v11 _ _ ?_
  intro s12 h12
  have arg12 : e.cpu.regs.get .rcx = addr a.sidecars := ha.2.argValues 3 (by simp [argsList])
  have ptr12 : s12.regs.get .rcx + addr 0 = addr (src a 2) := by
    rw [h12.cpu.regs _ (by decide) (by decide) (by decide),arg12,← BitVec.ofNat_add];rfl
  refine load ha h12 .rcx 0 3 (src a 2) (by decide) rfl ptr12
    (he.source (i:=2) (by decide)).1.fit (h12.filled.read he (i:=2) (by decide)) _ _ ?_
  intro s13 h13 v13
  refine store ha he h13 (by decide) (by decide) rfl v13 _ _ ?_
  intro s14 h14
  have arg14 : e.cpu.regs.get .r8 = addr a.offset := ha.2.argValues 4 (by simp [argsList])
  have ptr14 : s14.regs.get .r8 + addr 0 = addr (src a 3) := by
    rw [h14.cpu.regs _ (by decide) (by decide) (by decide),arg14,← BitVec.ofNat_add];rfl
  refine load ha h14 .r8 0 3 (src a 3) (by decide) rfl ptr14
    (he.source (i:=3) (by decide)).1.fit (h14.filled.read he (i:=3) (by decide)) _ _ ?_
  intro s15 h15 v15
  refine store ha he h15 (by decide) (by decide) rfl v15 _ _ ?_
  intro s16 h16
  have arg16 : e.cpu.regs.get .r9 = addr a.record := ha.2.argValues 5 (by simp [argsList])
  have ptr16 : s16.regs.get .r9 + addr 0 = addr (src a 4) := by
    rw [h16.cpu.regs _ (by decide) (by decide) (by decide),arg16,← BitVec.ofNat_add];rfl
  refine load ha h16 .r9 0 3 (src a 4) (by decide) rfl ptr16
    (he.source (i:=4) (by decide)).1.fit (h16.filled.read he (i:=4) (by decide)) _ _ ?_
  intro s17 h17 v17
  refine store ha he h17 (by decide) (by decide) rfl v17 _ _ ?_
  intro s18 h18
  have arg18 : e.cpu.regs.get .r9 = addr a.record := ha.2.argValues 5 (by simp [argsList])
  have ptr18 : s18.regs.get .r9 + addr 8 = addr (src a 5) := by
    rw [h18.cpu.regs _ (by decide) (by decide) (by decide),arg18,← BitVec.ofNat_add];rfl
  refine load ha h18 .r9 8 4 (src a 5) (by decide) rfl ptr18
    (he.source (i:=5) (by decide)).1.fit (h18.filled.read he (i:=5) (by decide)) _ _ ?_
  intro s19 h19 v19
  refine store ha he h19 (by decide) (by decide) rfl v19 _ _ ?_
  intro s20 h20
  have arg20 : e.cpu.regs.get .r9 = addr a.record := ha.2.argValues 5 (by simp [argsList])
  have ptr20 : s20.regs.get .r9 + addr 16 = addr (src a 6) := by
    rw [h20.cpu.regs _ (by decide) (by decide) (by decide),arg20,← BitVec.ofNat_add];rfl
  refine load ha h20 .r9 16 4 (src a 6) (by decide) rfl ptr20
    (he.source (i:=6) (by decide)).1.fit (h20.filled.read he (i:=6) (by decide)) _ _ ?_
  intro s21 h21 v21
  refine store ha he h21 (by decide) (by decide) rfl v21 _ _ ?_
  intro s22 h22
  have arg22 : e.cpu.regs.get .r9 = addr a.record := ha.2.argValues 5 (by simp [argsList])
  have ptr22 : s22.regs.get .r9 + addr 24 = addr (src a 7) := by
    rw [h22.cpu.regs _ (by decide) (by decide) (by decide),arg22,← BitVec.ofNat_add];rfl
  refine load ha h22 .r9 24 4 (src a 7) (by decide) rfl ptr22
    (he.source (i:=7) (by decide)).1.fit (h22.filled.read he (i:=7) (by decide)) _ _ ?_
  intro s23 h23 v23
  refine store ha he h23 (by decide) (by decide) rfl v23 _ _ ?_
  intro s24 h24
  have arg24 : e.cpu.regs.get .r9 = addr a.record := ha.2.argValues 5 (by simp [argsList])
  have ptr24 : s24.regs.get .r9 + addr 32 = addr (src a 8) := by
    rw [h24.cpu.regs _ (by decide) (by decide) (by decide),arg24,← BitVec.ofNat_add];rfl
  refine load ha h24 .r9 32 4 (src a 8) (by decide) rfl ptr24
    (he.source (i:=8) (by decide)).1.fit (h24.filled.read he (i:=8) (by decide)) _ _ ?_
  intro s25 h25 v25
  refine store ha he h25 (by decide) (by decide) rfl v25 _ _ ?_
  intro s26 h26
  have arg26 : e.cpu.regs.get .r9 = addr a.record := ha.2.argValues 5 (by simp [argsList])
  have ptr26 : s26.regs.get .r9 + addr 40 = addr (src a 9) := by
    rw [h26.cpu.regs _ (by decide) (by decide) (by decide),arg26,← BitVec.ofNat_add];rfl
  refine load ha h26 .r9 40 4 (src a 9) (by decide) rfl ptr26
    (he.source (i:=9) (by decide)).1.fit (h26.filled.read he (i:=9) (by decide)) _ _ ?_
  intro s27 h27 v27
  refine store ha he h27 (by decide) (by decide) rfl v27 _ _ ?_
  intro s28 h28
  have arg28 : e.cpu.regs.get .r9 = addr a.record := ha.2.argValues 5 (by simp [argsList])
  have ptr28 : s28.regs.get .r9 + addr 48 = addr (src a 10) := by
    rw [h28.cpu.regs _ (by decide) (by decide) (by decide),arg28,← BitVec.ofNat_add];rfl
  refine load ha h28 .r9 48 4 (src a 10) (by decide) rfl ptr28
    (he.source (i:=10) (by decide)).1.fit (h28.filled.read he (i:=10) (by decide)) _ _ ?_
  intro s29 h29 v29
  refine store ha he h29 (by decide) (by decide) rfl v29 _ _ ?_
  intro s30 h30
  have arg30 : e.cpu.regs.get .r9 = addr a.record := ha.2.argValues 5 (by simp [argsList])
  have ptr30 : s30.regs.get .r9 + addr 56 = addr (src a 11) := by
    rw [h30.cpu.regs _ (by decide) (by decide) (by decide),arg30,← BitVec.ofNat_add];rfl
  refine load ha h30 .r9 56 4 (src a 11) (by decide) rfl ptr30
    (he.source (i:=11) (by decide)).1.fit (h30.filled.read he (i:=11) (by decide)) _ _ ?_
  intro s31 h31 v31
  refine store ha he h31 (by decide) (by decide) rfl v31 _ _ ?_
  intro s32 h32
  have arg32 : e.cpu.regs.get .r9 = addr a.record := ha.2.argValues 5 (by simp [argsList])
  have ptr32 : s32.regs.get .r9 + addr 64 = addr (src a 12) := by
    rw [h32.cpu.regs _ (by decide) (by decide) (by decide),arg32,← BitVec.ofNat_add];rfl
  refine load ha h32 .r9 64 4 (src a 12) (by decide) rfl ptr32
    (he.source (i:=12) (by decide)).1.fit (h32.filled.read he (i:=12) (by decide)) _ _ ?_
  intro s33 h33 v33
  refine store ha he h33 (by decide) (by decide) rfl v33 _ _ ?_
  intro s34 h34
  have arg34 : e.cpu.regs.get .r9 = addr a.record := ha.2.argValues 5 (by simp [argsList])
  have ptr34 : s34.regs.get .r9 + addr 72 = addr (src a 13) := by
    rw [h34.cpu.regs _ (by decide) (by decide) (by decide),arg34,← BitVec.ofNat_add];rfl
  refine load ha h34 .r9 72 4 (src a 13) (by decide) rfl ptr34
    (he.source (i:=13) (by decide)).1.fit (h34.filled.read he (i:=13) (by decide)) _ _ ?_
  intro s35 h35 v35
  refine store ha he h35 (by decide) (by decide) rfl v35 _ _ ?_
  intro s36 h36
  exact finish ha he h36

private theorem sizeWordStep {s : Cpu} (h : s.ms = none) :
    step sizeWord s = (s.writeMem .q (s.regs.get .rax + addr 0) (addr 128)).setRip (s.rip + addr 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,sizeWord,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,getReg_q,addr] <;> rfl

private theorem tagWordStep {s : Cpu} (h : s.ms = none) :
    step tagWord s = (s.writeMem .q (s.regs.get .rax + addr 8) (addr 9)).setRip (s.rip + addr 8) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,tagWord,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,getReg_q,addr] <;> rfl

theorem execution (ha : admitted e m a) (he : Entry m a) :
    Runs e m a e.cpu (trace e) (accesses e a) := by
  let s0 := e.cpu
  have bytes : bytesLoaded imageBytes e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  have h0 : At e s0 0 e.cpu.mem :=
    ⟨ha.2.live,by rw [← ha.1.offset];exact ha.2.pc,rfl,fun _ _ _ _ => rfl,ha.2.direction,rfl⟩
  have input : e.cpu.regs.get .rdi = addr a.list := ha.2.argValues 0 (by simp [argsList])
  have read0 : s0.regs.get .rdi + addr 8 = addr (a.list+8) := by
    rw [h0.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  obtain ⟨s1,eq1⟩ : ∃ b, b = step (readWord .rax .rdi 8 4) s0 := ⟨_,rfl⟩
  have h1 : At e s1 4 e.cpu.mem := by
    rw [eq1,readStep h0.live]
    refine h0.same (len := 4) h0.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | rfl | exact (x rfl).elim | exact (y rfl).elim
  obtain ⟨s2,eq2⟩ : ∃ b, b = step (i26) s1 := ⟨_,rfl⟩
  have h2 : At e s2 7 e.cpu.mem := by
    rw [eq2,i26Step h1.live]
    refine h1.same (len := 3) h1.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | rfl | exact (x rfl).elim | exact (y rfl).elim
  obtain ⟨s3,eq3⟩ : ∃ b, b = step (readWord .r10 .rdi 16 4) s2 := ⟨_,rfl⟩
  have h3 : At e s3 11 e.cpu.mem := by
    rw [eq3,readStep h2.live]
    refine h2.same (len := 4) h2.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | rfl | exact (x rfl).elim | exact (y rfl).elim
  obtain ⟨s4,eq4⟩ : ∃ b, b = step (i16) s3 := ⟨_,rfl⟩
  have h4 : At e s4 14 e.cpu.mem := by
    rw [eq4,i16Step h3.live]
    refine h3.same (len := 3) h3.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | rfl | exact (x rfl).elim | exact (y rfl).elim
  obtain ⟨s5,eq5⟩ : ∃ b, b = step (i71) s4 := ⟨_,rfl⟩
  have h5 : At e s5 21 e.cpu.mem := by
    rw [eq5,i71Step h4.live]
    refine h4.same (len := 7) h4.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | rfl | exact (x rfl).elim | exact (y rfl).elim

  have read2 : s2.regs.get .rdi + addr 16 = addr (countPtr a) := by
    rw [h2.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have write5 : s5.regs.get .rdi + 16 = addr (countPtr a) := by
    rw [h5.regs _ (by decide) (by decide) (by decide),input]
    exact (BitVec.ofNat_add ..).symm
  have start : s1.regs.get .rax = addr a.start := by
    rw [eq1,readStep h0.live,Cpu.setRip_regs,setReg_q_same,read0,h0.memory,
      readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory he.startFit,he.startEq]
  have used : s3.regs.get .r10 = addr a.used := by
    rw [eq3,readStep h2.live,Cpu.setRip_regs,setReg_q_same,read2,h2.memory,
      readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory he.countFit,he.countEq]
  have ptr2 : s2.regs.get .rax = addr (a.list+a.start) := by
    rw [eq2,i26Step h1.live]
    change s1.regs.get .rax + s1.regs.get .rdi = _
    rw [start,h1.regs _ (by decide) (by decide) (by decide),input,BitVec.add_comm,← BitVec.ofNat_add]
  have ptr4 : s4.regs.get .rax = addr (dst a) := by
    rw [eq4,i16Step h3.live]
    change s3.regs.get .rax + s3.regs.get .r10 = _
    rw [used,eq3,readStep h2.live]
    change s2.regs.get .rax + addr a.used = _
    rw [ptr2,← BitVec.ofNat_add]
  have len : s5.regs.get .r10 = addr (a.used+128) := by
    rw [eq5,i71Step h4.live]
    change s4.regs.get .r10 + 128 = _
    rw [eq4,i16Step h3.live]
    change s3.regs.get .r10 + 128 = _
    rw [used];exact (BitVec.ofNat_add ..).symm
  obtain ⟨s6,eq6⟩ : ∃ t, t = step i75 s5 := ⟨_,rfl⟩
  have H6 : Ready e m a 0 25 s6 := by
    rw [eq6,i75Step h5.live]
    constructor
    · refine ⟨h5.live,?_,rfl,h5.regs,h5.direction,h5.fp⟩
      change s5.rip + addr 4 = _
      rw [h5.pc,BitVec.add_assoc,← BitVec.ofNat_add]
    · change s5.regs.get .rax = _
      rw [eq5,i71Step h4.live];exact ptr4
    · change Filled _ _ _ (s5.mem.writeSize .q _ _).read
      rw [write5,len,h5.memory]
      exact initial ha.2.memory
        ⟨he.usedLt,(readLE_write8 e.cpu.mem _ _ he.countFit).trans (Nat.mod_eq_of_lt he.usedLt)⟩
        (writeSize_q_unchanged e.cpu.mem _ _ he.countFit)
  obtain ⟨s7,eq7⟩ : ∃ t, t = step sizeWord s6 := ⟨_,rfl⟩
  have write6 : s6.regs.get .rax + addr 0 = addr (dst a+0) := by rw [H6.dest,← BitVec.ofNat_add]
  have H7 : Ready e m a 1 32 s7 := by
    rw [eq7,sizeWordStep H6.cpu.live]
    constructor
    · refine ⟨H6.cpu.live,?_,rfl,H6.cpu.regs,H6.cpu.direction,H6.cpu.fp⟩
      change s6.rip + addr 7 = _
      rw [H6.cpu.pc,BitVec.add_assoc,← BitVec.ofNat_add]
    · exact H6.dest
    · change Filled _ _ _ (s6.mem.writeSize .q _ _).read
      rw [write6]
      have hf := he.wordFit (by decide : 0 < 16)
      exact H6.filled.next he (by decide)
        ⟨valueLt m a _,(readLE_write8 s6.mem _ (addr 128) hf).trans (Nat.mod_eq_of_lt (valueLt m a 0))⟩
        (writeSize_q_unchanged s6.mem _ _ hf)
  obtain ⟨s8,eq8⟩ : ∃ t, t = step tagWord s7 := ⟨_,rfl⟩
  have write7 : s7.regs.get .rax + addr 8 = addr (dst a+8) := by rw [H7.dest,← BitVec.ofNat_add]
  have H8 : Ready e m a 2 40 s8 := by
    rw [eq8,tagWordStep H7.cpu.live]
    constructor
    · refine ⟨H7.cpu.live,?_,rfl,H7.cpu.regs,H7.cpu.direction,H7.cpu.fp⟩
      change s7.rip + addr 8 = _
      rw [H7.cpu.pc,BitVec.add_assoc,← BitVec.ofNat_add]
    · exact H7.dest
    · change Filled _ _ _ (s7.mem.writeSize .q _ _).read
      rw [write7]
      have hf := he.wordFit (by decide : 1 < 16)
      exact H7.filled.next he (by decide)
        ⟨valueLt m a _,(readLE_write8 s7.mem _ (addr 9) hf).trans (Nat.mod_eq_of_lt (valueLt m a 1))⟩
        (writeSize_q_unchanged s7.mem _ _ hf)
  refine prepend ha h0 (h0.memory.symm ▸ bytes) (op := readWord .rax .rdi 8 4) rfl (by decide) eq1 rfl rfl rfl
    (items := [⟨false,addr (a.list+8),8⟩]) ?_ ?_
  · simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact read0
  refine prepend ha h1 (h1.memory.symm ▸ bytes) (op := i26) rfl (by decide) eq2 rfl rfl rfl
    (items := []) rfl ?_
  refine prepend ha h2 (h2.memory.symm ▸ bytes) (op := readWord .r10 .rdi 16 4) rfl (by decide) eq3 rfl rfl rfl
    (items := [⟨false,addr (countPtr a),8⟩]) ?_ ?_
  · simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact read2
  refine prepend ha h3 (h3.memory.symm ▸ bytes) (op := i16) rfl (by decide) eq4 rfl rfl rfl
    (items := []) rfl ?_
  refine prepend ha h4 (h4.memory.symm ▸ bytes) (op := i71) rfl (by decide) eq5 rfl rfl rfl
    (items := []) rfl ?_
  refine prepend ha h5 (h5.memory.symm ▸ bytes) (op := i75) rfl (by decide) eq6 rfl rfl rfl
    (items := [⟨true,addr (countPtr a),8⟩]) ?_ ?_
  · simp [accessOf,dataAccesses,operandAccess,i75,Ea.addr,Ea.offset]
    <;> exact write5
  refine prepend ha H6.cpu (loaded ha H6.filled.frame) (op := sizeWord) rfl (by decide) eq7 rfl rfl rfl
    (items := [⟨true,addr (dst a),8⟩]) ?_ ?_
  · simp [accessOf,dataAccesses,operandAccess,sizeWord,Ea.addr,Ea.offset]
    <;> exact H6.dest
  refine prepend ha H7.cpu (loaded ha H7.filled.frame) (op := tagWord) rfl (by decide) eq8 rfl rfl rfl
    (items := [⟨true,addr (dst a+8),8⟩]) ?_ ?_
  · simp [accessOf,dataAccesses,operandAccess,tagWord,Ea.addr,Ea.offset]
    <;> exact write7
  exact rows ha he H8

private theorem accessInside {p n off len : Nat} {w : Bool} {q : Val}
    (fit : Fits p n) (limit : off+len ≤ n)
    (hp : q ∈ (DataAccess.mk w (addr (p+off)) len).addresses) : Within p n q := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  have hj' : j < len := List.mem_range.mp hj
  have hjn : off+j < n := by omega
  simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add fit hjn

private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e) (he : Entry m a) (hacc : accessList obs = accesses e a)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then (spec).writable m a q else (spec).readable m a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hraw := (List.mem_filter.mp hx).1
  clear hx hq

  unfold accesses at hraw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hraw
  rcases hraw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [← hwrite]
    have sub := accessInside (off := 0) (len := 8) (w := false) he.startFit (by decide) hp
    exact Or.inl (by simp only [Within,countPtr] at sub ⊢;omega)
  · rw [← hwrite]
    have sub := accessInside (off := 0) (len := 8) (w := false) he.countFit (by decide) hp
    exact Or.inl (by simp only [Within,countPtr] at sub ⊢;omega)
  · rw [← hwrite]
    exact Or.inl (accessInside (off := 0) (len := 8) (w := true) he.countFit (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 0) (len := 8) (w := true) he.outFit (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 8) (len := 8) (w := true) he.outFit (by decide) hp)
  · rw [← hwrite]
    exact (he.source (by decide : 0 < 14)).2 _ (accessInside (off := 0) (len := 8) (w := false) (he.source (by decide : 0 < 14)).1.fit (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 16) (len := 8) (w := true) he.outFit (by decide) hp)
  · rw [← hwrite]
    exact (he.source (by decide : 1 < 14)).2 _ (accessInside (off := 0) (len := 8) (w := false) (he.source (by decide : 1 < 14)).1.fit (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 24) (len := 8) (w := true) he.outFit (by decide) hp)
  · rw [← hwrite]
    exact (he.source (by decide : 2 < 14)).2 _ (accessInside (off := 0) (len := 8) (w := false) (he.source (by decide : 2 < 14)).1.fit (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 32) (len := 8) (w := true) he.outFit (by decide) hp)
  · rw [← hwrite]
    exact (he.source (by decide : 3 < 14)).2 _ (accessInside (off := 0) (len := 8) (w := false) (he.source (by decide : 3 < 14)).1.fit (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 40) (len := 8) (w := true) he.outFit (by decide) hp)
  · rw [← hwrite]
    exact (he.source (by decide : 4 < 14)).2 _ (accessInside (off := 0) (len := 8) (w := false) (he.source (by decide : 4 < 14)).1.fit (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 48) (len := 8) (w := true) he.outFit (by decide) hp)
  · rw [← hwrite]
    exact (he.source (by decide : 5 < 14)).2 _ (accessInside (off := 0) (len := 8) (w := false) (he.source (by decide : 5 < 14)).1.fit (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 56) (len := 8) (w := true) he.outFit (by decide) hp)
  · rw [← hwrite]
    exact (he.source (by decide : 6 < 14)).2 _ (accessInside (off := 0) (len := 8) (w := false) (he.source (by decide : 6 < 14)).1.fit (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 64) (len := 8) (w := true) he.outFit (by decide) hp)
  · rw [← hwrite]
    exact (he.source (by decide : 7 < 14)).2 _ (accessInside (off := 0) (len := 8) (w := false) (he.source (by decide : 7 < 14)).1.fit (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 72) (len := 8) (w := true) he.outFit (by decide) hp)
  · rw [← hwrite]
    exact (he.source (by decide : 8 < 14)).2 _ (accessInside (off := 0) (len := 8) (w := false) (he.source (by decide : 8 < 14)).1.fit (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 80) (len := 8) (w := true) he.outFit (by decide) hp)
  · rw [← hwrite]
    exact (he.source (by decide : 9 < 14)).2 _ (accessInside (off := 0) (len := 8) (w := false) (he.source (by decide : 9 < 14)).1.fit (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 88) (len := 8) (w := true) he.outFit (by decide) hp)
  · rw [← hwrite]
    exact (he.source (by decide : 10 < 14)).2 _ (accessInside (off := 0) (len := 8) (w := false) (he.source (by decide : 10 < 14)).1.fit (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 96) (len := 8) (w := true) he.outFit (by decide) hp)
  · rw [← hwrite]
    exact (he.source (by decide : 11 < 14)).2 _ (accessInside (off := 0) (len := 8) (w := false) (he.source (by decide : 11 < 14)).1.fit (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 104) (len := 8) (w := true) he.outFit (by decide) hp)
  · rw [← hwrite]
    exact (he.source (by decide : 12 < 14)).2 _ (accessInside (off := 0) (len := 8) (w := false) (he.source (by decide : 12 < 14)).1.fit (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 112) (len := 8) (w := true) he.outFit (by decide) hp)
  · rw [← hwrite]
    exact (he.source (by decide : 13 < 14)).2 _ (accessInside (off := 0) (len := 8) (w := false) (he.source (by decide : 13 < 14)).1.fit (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 120) (len := 8) (w := true) he.outFit (by decide) hp)
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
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

theorem equal : (spec).Equal .x86_64 stepBound (machine) := by
  intro e m a he ha
  obtain ⟨f, hr, hcl, habi, ⟨hres,hframe⟩, hacc, hc, hsp⟩ := execution ha he
  refine ⟨⟨f, project e f (trace e), ⟨trace e, hr, hcl, rfl⟩⟩, ?_⟩
  intro f' run ⟨tr', hr', hcl', hrun⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun]
  refine ⟨{ result := hres
            writes := fun q hq => Or.inl (dataAllowed ha.1 he hacc true q hq)
            reads := fun q hq => Or.inl (dataAllowed ha.1 he hacc false q hq)
            unchanged := fun q hq _ _ => hframe q hq
            rollback := fun h _ _ => (h hres.1).elim
            noFailedEffects := fun _ => rfl
            calls := by change ∀ _, _ ∈ calls e _ → _; rw [hc]; simp
            effects := rfl
            stack := by change stackUse e _ ≤ 8; rw [stackExact hsp (by simp [trace, observe])]
                        exact Nat.le_refl _
            steps := Nat.le_refl 38 }, habi⟩

private theorem sameData {e₁ e₂ : Env} {l₁ l₂ : List (Cpu × Instr)}
    (hpub : SamePublic e₁ e₂) (hacc : accessList l₁ = accessList l₂) (w : Bool) :
    dataBytes e₁ w l₁ = dataBytes e₂ w l₂ := by
  obtain ⟨base, text, _, bound, _, sp, _⟩ := hpub
  unfold dataBytes
  rw [hacc]
  simp only [stack, stackLow, code, base, text, bound, sp]
  rfl

theorem publicTrace : (spec).PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub _ hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _, _, hacc₁, hc₁, _⟩ := execution ha₁ he₁
  obtain ⟨q₂, hw₂, hcl₂, _, _, hacc₂, hc₂, _⟩ := execution ha₂ he₂
  obtain ⟨l₁, hr₁, hclose₁, hp₁⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, hp₂⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  have accessesEq : accesses e₁ a = accesses e₂ a := by
    simp only [accesses, hpub.2.2.2.2.2.1]
  have heq := hacc₁.trans (accessesEq.trans hacc₂.symm)
  rw [hp₁, hp₂]
  refine ⟨sameData hpub heq false, sameData hpub heq true, hc₁.trans hc₂.symm, ?_, ?_⟩ <;> rfl

def controlExecution (e : Env) (f : Cpu) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ l, Run e.fetch e.cpu l f ∧ closes 0 l = true ∧ pcs = l.map Prod.fst

abbrev ControlTrace : Prop := Lantern.Reference.NodeDbAppend.ControlTrace (machine) controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub _ hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _⟩ := execution ha₁ he₁
  obtain ⟨q₂, hw₂, hcl₂, _⟩ := execution ha₂ he₂
  obtain ⟨l₁, hr₁, hclose₁, rfl⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, rfl⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  simp only [trace, hpub.1]

set_option maxHeartbeats 7000000 in
theorem nonVacuity : ∃ e m a, (spec).entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000
  let args : Args := ⟨0x20000,0x30000,0x30008,0x30010,0x30018,0x31000,152,24,0⟩
  let mem : Mem := { bytes := (0x20000,152) :: (0x20008,24) :: (mkCodeMem base imageBytes).bytes }
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((((((Regs.set default .rdi (addr args.list)).set .rsi (addr args.ident)).set .rdx (addr args.segment)).set .rcx (addr args.sidecars)).set .r8 (addr args.offset)).set .r9 (addr args.record)).set .rsp 0x10008 }
  let e : Env := ⟨base, ((imageBytes)).size, fetchAt ((imageBytes)) ((instrAt)) base, bytesLoaded ((imageBytes)) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals try apply Input.mk
    all_goals first | (unfold Fits;decide) | (unfold Apart;decide) | (decide +kernel)
  have hload : bytesLoaded ((imageBytes)) base mem := by
    exact ⟨by decide,by decide⟩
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
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by change i < 6 at hi; omega
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < ((imageBytes)).size)
        rw [bodySize];simp [bodyLen] <;> bv_omega
      · change ¬Readable args p; unfold Readable Within; dsimp [args]; omega
      · change ¬(Within 0x20010 8 p ∨ Within 0x20018 128 p); unfold Within; omega
    · intro p hp
      change (Within 0x20010 8 p ∨ Within 0x20018 128 p) at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < ((imageBytes)).size)
      rw [bodySize];simp [bodyLen] <;> bv_omega

end Lantern.X86_64.NodeDbAppend
