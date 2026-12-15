import LanternReference.NodeElHash
import LanternModels.X86_64.lantern_node_el_hashImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.NodeElHash

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeElHash Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000




def imageBytes (_p : Preset) := lantern_node_el_hash.bytes0
abbrev stepBound (_m : Memory) (_a : Args) : Nat := 17

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev contract := spec

private def getWord (i n : Nat) : Instr :=
  ⟨.mov .q (.reg .rax) (.mem {base := some .r8,disp := addr i}),n⟩
private def setWord (i n : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some .rdx,disp := addr i}) (.reg .rax),n⟩
private def op0 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}),3⟩
private def op3 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi,disp := 8}),4⟩
private def op7 : Instr := ⟨.bin .sub .q (.reg .rax) (.imm 7),4⟩
private def op11 : Instr := ⟨.bin .or .q (.reg .rax) (.reg .rcx),3⟩
private def baseAt (n : Nat) : Instr := ⟨.lea .q .r8 {base := some .rdi,disp := addr n},7⟩
private def op21 : Instr := ⟨.jcc .ne 7,2⟩
abbrev length (_p : Preset) := 63
private theorem small (p : Preset) : length p ≤ 63 := Nat.le_refl _

def program (_p : Preset) : List (Nat × Instr × List UInt8) :=
  [(0, op0, [0x48, 0x8b, 0x6]),
   (3, op3, [0x48, 0x8b, 0x4e, 0x8]),
   (7, op7, [0x48, 0x83, 0xe8, 0x7]),
   (11, op11, [0x48, 0x9, 0xc8]),
   (14, baseAt 176, [0x4c, 0x8d, 0x87, 0xb0, 0x0, 0x0, 0x0]),
   (21, op21, [0x75, 0x7]),
   (23, baseAt 224, [0x4c, 0x8d, 0x87, 0xe0, 0x0, 0x0, 0x0]),
   (30, getWord 0 3, [0x49, 0x8b, 0x0]),
   (33, setWord 0 3, [0x48, 0x89, 0x2]),
   (36, getWord 8 4, [0x49, 0x8b, 0x40, 0x8]),
   (40, setWord 8 4, [0x48, 0x89, 0x42, 0x8]),
   (44, getWord 16 4, [0x49, 0x8b, 0x40, 0x10]),
   (48, setWord 16 4, [0x48, 0x89, 0x42, 0x10]),
   (52, getWord 24 4, [0x49, 0x8b, 0x40, 0x18]),
   (56, setWord 24 4, [0x48, 0x89, 0x42, 0x18]),
   (60, zeroStatus, [0x31, 0xc0]),
   (62, returnInstr, [0xc3])]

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
  regs : ∀ g, g ≠ .rax → g ≠ .rdi → g ≠ .rcx → g ≠ .r8 → g ≠ .r10 → g ≠ .r11 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .rdi → g ≠ .rcx → g ≠ .r8 → g ≠ .r10 → g ≠ .r11 → t.regs.get g = s.regs.get g)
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
      (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .r8 + addr (i)))).setRip (s.rip + addr n) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,getWord,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]


private theorem storeStep {s : Cpu} (i n : Nat) (h : s.ms = none) :
    step (setWord i n) s =
      (s.writeMem .q (s.regs.get .rdx + addr i) (s.regs.get .rax)).setRip (s.rip + addr n) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,setWord,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl]


private structure Ready (e : Env) (m : Memory) (a : Args) (i pc : Nat) (s : Cpu) : Prop where
  atPC : At e s pc s.mem
  bytes : bytesLoaded (imageBytes a.preset) e.base s.mem
  base : s.regs.get .r8 = addr (src a)
  copied : Copied m a s.mem.read i

private theorem setReady {e : Env} {s : Cpu} {pc : Nat} (h : At e s pc s.mem) (v : Val) (n : Nat) :
    At e ((s.setReg .q .rax v).setRip (s.rip+addr n)) (pc+n) s.mem := by
  refine h.same (len := n) h.live rfl rfl ?_ rfl rfl
  intro g hrax _ _ _ _ _
  cases g <;> first | rfl | exact (hrax rfl).elim

private theorem writtenRax (s : Cpu) (v : Val) (n : Nat) :
    ((s.setReg .q .rax v).setRip (s.rip+addr n)).regs.get .rax = v := rfl

private theorem pair {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {s : Cpu} {i pc : Nat} (h : Ready e m a i pc s) (n : Nat)
    (le : i+8 ≤ extent a) (al : i % 8 = 0) (bound : pc+n+n ≤ length a.preset)
    (op : instrAt a.preset pc = some (getWord (field i) n))
    (op' : instrAt a.preset (pc+n) = some (setWord i n)) :
    ∃ b, Ready e m a (i+8) (pc+n+n) b ∧ ∀ l acc, Runs e m a b l acc →
      Runs e m a s ((e.base+addr pc,getWord (field i) n)::(e.base+addr (pc+n),setWord i n)::l)
        (⟨false,addr (src a+field i),8⟩::⟨true,addr (a.out+i),8⟩::acc) := by
  have H := h.atPC
  obtain ⟨hf,_,ho,_⟩ := wordBounds he le al
  have loc : s.regs.get .r8 + addr (field i) = addr (src a+field i) := by
    rw [h.base,← BitVec.ofNat_add]
  have value : s.mem.readSize .q (s.regs.get .r8 + addr (field i)) =
      addr (u64At m (src a+field i)) := by
    rw [loc,readSize_q_eq_ofNat_u64At s.mem s.mem.read _ (fun _ => rfl) hf]
    rw [equalWord he h.copied le]
  obtain ⟨t,hl⟩ : ∃ t, t = step (getWord (field i) n) s := ⟨_,rfl⟩
  have eq : t = (s.setReg .q .rax (addr (u64At m (src a+field i)))).setRip (s.rip+addr n) := by
    rw [hl,loadStep _ _ H.live,value]
  have T : At e t (pc+n) s.mem := by rw [eq]; exact setReady H _ n
  have vt : t.regs.get .rax = addr (u64At m (src a+field i)) := by
    rw [eq]; exact writtenRax _ _ n
  have out : t.regs.get .rdx = addr a.out :=
    (T.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.argValues 2 (by simp [argsList]))
  obtain ⟨b,hb⟩ : ∃ b, b = step (setWord i n) t := ⟨_,rfl⟩
  have B : At e b (pc+n+n) b.mem := by
    rw [hb,storeStep _ _ T.live]
    exact ⟨T.live,by rw [Cpu.setRip_rip,T.pc,BitVec.add_assoc];exact congrArg _ (BitVec.ofNat_add ..).symm,
      rfl,T.regs,T.direction,T.fp⟩
  have bm : b.mem = s.mem.writeSize .q (addr (a.out+i)) (addr (u64At m (src a+field i))) := by
    rw [hb,storeStep _ _ T.live,out,vt,← BitVec.ofNat_add]
    exact congrArg (fun mem : Mem => mem.writeSize .q _ _) T.memory
  obtain ⟨img,w⟩ := write ha h.bytes (a.out+i) (u64At m (src a+field i)) ho (GetCurrentEpoch.u64At_lt _ _) (allow le)
  refine ⟨b,⟨B,by rw [bm];exact img,by rw [hb,storeStep _ _ T.live,eq];exact h.base,by rw [bm];exact extend he h.copied al le w⟩,?_⟩
  intro l acc rest
  have a1 : accessOf (getWord (field i) n) s = [⟨false,addr (src a+field i),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,getWord,Ea.addr,Ea.offset,loc]
  have a2 : accessOf (setWord i n) t = [⟨true,addr (a.out+i),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,setWord,Ea.addr,Ea.offset,out,BitVec.ofNat_add]
  have last := prepend ha T (T.memory.symm ▸ h.bytes) op' bound hb rfl rfl rfl a2 rest
  exact prepend ha H h.bytes op (by change pc+n ≤ length a.preset;omega) hl rfl rfl rfl a1 last



private def width (i : Nat) := if i = 0 then 3 else 4
private def pc : Nat → Nat
  | 0 => 30
  | i+1 => pc i + width i + width i

set_option maxHeartbeats 10000000 in
private theorem pairAt (p : Preset) (i : Fin (4)) :
    pc i.val + width i.val + width i.val ≤ length p ∧
    instrAt p (pc i.val) = some (getWord (field (8*i.val)) (width i.val)) ∧
    instrAt p (pc i.val+width i.val) = some (setWord (8*i.val) (width i.val)) := by
  cases p <;> decide +revert

private def path (e : Env) (p : Preset) : Nat → Nat → Log
  | i,0 => [(e.base+addr (pc i),zeroStatus),(e.base+addr (pc i+2),returnInstr)]
  | i,n+1 => (e.base+addr (pc i),getWord (field (8*i)) (width i)) ::
      (e.base+addr (pc i+width i),setWord (8*i) (width i)) :: path e p (i+1) n

private def data (e : Env) (a : Args) : Nat → Nat → List DataAccess
  | _,0 => [⟨false,e.cpu.regs.get .rsp,8⟩]
  | i,n+1 => ⟨false,addr (src a+field (8*i)),8⟩ :: ⟨true,addr (a.out+8*i),8⟩ :: data e a (i+1) n

private theorem lastAt (p : Preset) :
    let k := pc (4)
    instrAt p k = some zeroStatus ∧ instrAt p (k+2) = some returnInstr ∧
    k+2+1 ≤ length p := by
  cases p <;> decide

private theorem copySchedule {e : Env} {a : Args} {m : Memory} (he : Entry m a) (ha : admitted e m a)
    (n i : Nat) (eq : i+n = 4)
    (s : Cpu) (h : Ready e m a (8*i) (pc i) s) :
    Runs e m a s (path e a.preset i n) (data e a i n) := by
  induction n generalizing i s with
  | zero =>
    rw [Nat.add_zero] at eq
    subst i
    obtain ⟨op,op',lim⟩ := lastAt a.preset
    obtain ⟨f,hf⟩ : ∃ f, f = step zeroStatus s := ⟨_,rfl⟩
    obtain ⟨F,v,_⟩ := i66Write h.atPC hf
    have last := done he ha _ op' lim f F h.bytes (by rw [v];exact after he h.copied)
    exact prepend ha h.atPC h.bytes op (by change pc (4)+2 ≤ _;omega)
      hf rfl rfl rfl (items := []) rfl last
  | succ n ih =>
    obtain ⟨lim,op,op'⟩ := pairAt a.preset ⟨i,by omega⟩
    obtain ⟨b,B,step⟩ := pair he ha h (width i) (by unfold extent;omega) (by omega) lim op op'
    rw [show 8*i+8 = 8*(i+1) by omega] at B
    exact step _ _ (ih (i+1) (by omega) b B)


def trace (e : Env) (_m : Memory) (a : Args) : Log :=
  (e.base+addr 0,op0) :: (e.base+addr 3,op3) :: (e.base+addr 7,op7) ::
    (e.base+addr 11,op11) :: (e.base+addr 14,baseAt 176) :: (e.base+addr 21,op21) ::
    if parent a then (e.base+addr 23,baseAt 224) :: path e a.preset 0 4 else path e a.preset 0 4

def accesses (e : Env) (_m : Memory) (a : Args) :=
  (⟨false,addr (a.query+0),8⟩ : DataAccess) :: ⟨false,addr (a.query+8),8⟩ :: data e a 0 4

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


private theorem read0 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 0 mem) (hb : b = step (op0) s)
    (loc v : Nat) (ptr : s.regs.get .rsi + addr 0 = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 3 mem ∧ b.regs.get .rax = addr v ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have hh : step (op0) s = (s.setReg .q .rax (s.mem.readSize .q
      (s.regs.get .rsi + addr 0))).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q]
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hg _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem read3 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 3 mem) (hb : b = step (op3) s)
    (loc v : Nat) (ptr : s.regs.get .rsi + addr 8 = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 7 mem ∧ b.regs.get .rcx = addr v ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  have hh : step (op3) s = (s.setReg .q .rcx (s.mem.readSize .q
      (s.regs.get .rsi + addr 8))).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op3,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q]
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ hg _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem subStep {s : Cpu} (h : s.ms = none) :
    X86.step (op7) s =
      ((s.setFlags (Flags.sub .q (s.regs.get .rax) (7) s.flags)).setReg .q .rax
        (s.regs.get .rax - (7))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op7,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.subResult]


private theorem subWrite {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 7 mem) (hb : b = step op7 s) :
    At e b 11 mem ∧ b.regs.get .rax = s.regs.get .rax - 7#64 ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,subStep h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hg _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem orWrite {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 11 mem) (hb : b = step op11 s) :
    At e b 14 mem ∧ Cc.eval .ne b.flags = decide ((s.regs.get .rax ||| s.regs.get .rcx) ≠ 0#64) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  let x := s.regs.get .rax ||| s.regs.get .rcx
  have eq : b = ((s.undefBit.2.setFlags (Flags.logic .q x s.undefBit.1 s.flags)).setReg .q .rax
      x).setRip (s.rip + 3) := by
    simp [hb,step,op11,live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.writeOperand,getReg_q,x,trunc_q]
  rw [eq]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hg _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Cpu.setRip,Cpu.setReg,Cpu.setFlags,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q,x]
    apply Bool.eq_iff_iff.mpr; simp
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem leaWrite {e : Env} {s b : Cpu} {mem : Mem} {k n : Nat}
    (h : At e s k mem) (hb : b = step (baseAt n) s) :
    At e b (k+7) mem ∧ b.regs.get .r8 = s.regs.get .rdi + addr n ∧ b.flags = s.flags ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  have live : s.stopped = false := by simp [Cpu.stopped,h.live]
  have eq : b = (s.setReg .q .r8 (s.regs.get .rdi + addr n)).setRip (s.rip + 7) := by
    simp [hb,step,baseAt,live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.writeOperand,getReg_q,Ea.addr,Ea.offset,trunc_q]
  rw [eq]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,rfl,rfl,?_⟩
  · intro g _ _ _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset];exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  have code : bytesLoaded (imageBytes a.preset) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  have mem : e.cpu.mem.read = m := funext ha.2.memory
  have node : e.cpu.regs.get .rdi = addr a.node := ha.2.argValues 0 (by simp [argsList])
  have query : e.cpu.regs.get .rsi = addr a.query := ha.2.argValues 1 (by simp [argsList])
  obtain ⟨s3,e0⟩ : ∃ s, s = step op0 e.cpu := ⟨_,rfl⟩
  obtain ⟨H3,v3,r3⟩ := read0 H0 e0 (a.query+0) a.fork
    (by rw [query,← BitVec.ofNat_add]) (by have := he.queryFit;unfold Fits at *;omega)
    (by rw [mem,Nat.add_zero,he.forkEq])
  have acc0 : accessOf op0 e.cpu = [⟨false,addr (a.query+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op0,Ea.addr,Ea.offset,query]
  obtain ⟨s7,e3⟩ : ∃ s, s = step op3 s3 := ⟨_,rfl⟩
  obtain ⟨H7,v7,r7⟩ := read3 H3 e3 (a.query+8) a.full
    (by rw [r3 _ (by decide),query,← BitVec.ofNat_add]) (by have := he.queryFit;unfold Fits at *;omega)
    (by rw [mem,he.fullEq])
  have acc3 : accessOf op3 s3 = [⟨false,addr (a.query+8),8⟩] := by
    have ptr : s3.regs.get .rsi = addr a.query := by rw [r3 _ (by decide),query]
    simp [accessOf,dataAccesses,operandAccess,op3,Ea.addr,Ea.offset,ptr,BitVec.ofNat_add]
  obtain ⟨s11,e7⟩ : ∃ s, s = step op7 s7 := ⟨_,rfl⟩
  obtain ⟨H11,v11,r11⟩ := subWrite H7 e7
  obtain ⟨s14,e11⟩ : ∃ s, s = step op11 s11 := ⟨_,rfl⟩
  obtain ⟨H14,v14,r14⟩ := orWrite H11 e11
  obtain ⟨s21,e14⟩ : ∃ s, s = step (baseAt 176) s14 := ⟨_,rfl⟩
  obtain ⟨H21,v21,cc,r21⟩ := leaWrite H14 e14
  have src14 : s14.regs.get .rdi = addr a.node := by
    rw [r14 _ (by decide),r11 _ (by decide),r7 _ (by decide),r3 _ (by decide),node]
  have flag : Cc.eval .ne s21.flags = decide (¬parent a) := by
    rw [cc,v14,v11,r7 _ (by decide),v3,r11 _ (by decide),v7]
    simp only [ne_eq,choose he]
  obtain ⟨sB,e21⟩ : ∃ s, s = step op21 s21 := ⟨_,rfl⟩
  obtain ⟨HB,r⟩ := jump (j := 30) H21.self (by rw [H21.memory];exact code) .ne 7 e21 _ flag
    (by decide) (by unfold length;decide)
  rw [H21.memory] at HB
  have initial : Copied m a e.cpu.mem.read 0 := by rw [mem];exact start m a
  suffices tail : Runs e m a sB
      (if parent a then (e.base+addr 23,baseAt 224) :: path e a.preset 0 4 else path e a.preset 0 4)
      (data e a 0 4) by
    have opAt21 : instrAt a.preset 21 = some (op21) := by cases a.preset <;> decide
    have b21 := prepend ha H21 (by rw [H21.memory];exact code) opAt21 (by unfold length;decide) e21 rfl rfl rfl (items := []) rfl tail
    have opAt14 : instrAt a.preset 14 = some (baseAt 176) := by cases a.preset <;> decide
    have b14 := prepend ha H14 (by rw [H14.memory];exact code) opAt14 (by unfold length;decide) e14 rfl rfl rfl (items := []) rfl b21
    have opAt11 : instrAt a.preset 11 = some (op11) := by cases a.preset <;> decide
    have b11 := prepend ha H11 (by rw [H11.memory];exact code) opAt11 (by unfold length;decide) e11 rfl rfl rfl (items := []) rfl b14
    have opAt7 : instrAt a.preset 7 = some (op7) := by cases a.preset <;> decide
    have b7 := prepend ha H7 (by rw [H7.memory];exact code) opAt7 (by unfold length;decide) e7 rfl rfl rfl (items := []) rfl b11
    have opAt3 : instrAt a.preset 3 = some (op3) := by cases a.preset <;> decide
    have b3 := prepend ha H3 (by rw [H3.memory];exact code) opAt3 (by unfold length;decide) e3 rfl rfl rfl acc3 b7
    have opAt0 : instrAt a.preset 0 = some (op0) := by cases a.preset <;> decide
    exact prepend ha H0 code opAt0 (by unfold length;decide) e0 rfl rfl rfl acc0 b3

  by_cases cond : parent a
  · rw [ite_eq_left cond]
    rw [ite_eq_right (fun hn => hn cond)] at HB
    obtain ⟨s30,e23⟩ : ∃ s, s = step (baseAt 224) sB := ⟨_,rfl⟩
    obtain ⟨H30,v30,_,_⟩ := leaWrite HB e23
    have h : Ready e m a 0 30 s30 := by
      refine ⟨H30.self,by rw [H30.memory];exact code,?_,by rw [H30.memory];exact initial⟩
      rw [v30,r,r21 _ (by decide),src14,← BitVec.ofNat_add,src,ite_eq_left cond]
    have opAt23 : instrAt a.preset 23 = some (baseAt 224) := by cases a.preset <;> decide
    exact prepend ha HB (by rw [HB.memory];exact code) opAt23 (by unfold length;decide) e23
      rfl rfl rfl (items := []) rfl (copySchedule he ha 4 0 rfl _ h)
  · rw [ite_eq_right cond]
    rw [ite_eq_left cond] at HB
    apply copySchedule he ha 4 0 rfl
    refine ⟨HB.self,by rw [HB.memory];exact code,?_,by rw [HB.memory];exact initial⟩
    rw [r,v21,src14,← BitVec.ofNat_add,src,ite_eq_right cond]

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

  rw [accesses] at hraw

  simp only [data,List.mem_cons,List.not_mem_nil,or_false] at hraw
  rcases hraw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact Or.inr (fieldWithin he.queryFit (by decide : 0+8 ≤ 16) (List.mem_range.mp hj))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact Or.inr (fieldWithin he.queryFit (by decide : 8+8 ≤ 16) (List.mem_range.mp hj))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact Or.inl (sourceWithin (fieldWithin (srcFit he) (by decide : 0+8 ≤ 32) (List.mem_range.mp hj)))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact fieldWithin he.outFits (by decide : 0+8 ≤ 32) (List.mem_range.mp hj)
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact Or.inl (sourceWithin (fieldWithin (srcFit he) (by decide : 8+8 ≤ 32) (List.mem_range.mp hj)))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact fieldWithin he.outFits (by decide : 8+8 ≤ 32) (List.mem_range.mp hj)
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact Or.inl (sourceWithin (fieldWithin (srcFit he) (by decide : 16+8 ≤ 32) (List.mem_range.mp hj)))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact fieldWithin he.outFits (by decide : 16+8 ≤ 32) (List.mem_range.mp hj)
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact Or.inl (sourceWithin (fieldWithin (srcFit he) (by decide : 24+8 ≤ 32) (List.mem_range.mp hj)))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact fieldWithin he.outFits (by decide : 24+8 ≤ 32) (List.mem_range.mp hj)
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
  · unfold trace
    split <;> simp [path,stepBound]
  · unfold trace
    split <;> simp [observe]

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
    fun q hq _ _ => hs.2 q hq, fun bad _ _ => (bad hs.1.1).elim, fun _ => rfl, ?_, Nat.le_of_eq hh, hlen,rfl⟩,habi⟩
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
private theorem samePath {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (_he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (_hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a := by
  simp only [trace,accesses,path,data,hp.1,hp.2.2.2.2.2.1,and_self]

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

abbrev ControlTrace : Prop := Lantern.Reference.NodeElHash.ControlTrace machine controlExecution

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
  let args : Args := ⟨.minimal, 0x20038, 0x40000, 0x30000, 0, 0⟩
  let mem : Mem := { bytes := (0x22891,0x2b) :: (mkCodeMem base (imageBytes .minimal)).bytes }
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((Regs.set default .rdi (addr args.node)).set .rsi (addr args.query)).set .rdx (addr args.out)).set .rsp 0x10008 }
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
      rcases hi with rfl | rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 ∨ i = 2 := by change i < 3 at hi; omega
      rcases h with rfl | rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
        rw [bodySize,show length .minimal = 63 from rfl]; bv_omega
      · change ¬(Within 0x20038 256 p ∨ Within 0x40000 16 p)
        unfold Within
        omega
      · change ¬Within 0x30000 32 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 32 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
      rw [bodySize,show length .minimal = 63 from rfl]; bv_omega

end Lantern.X86_64.NodeElHash
