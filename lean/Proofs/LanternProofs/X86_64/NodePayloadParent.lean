import LanternReference.NodePayloadParent
import LanternModels.X86_64.lantern_node_payload_parentImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.NodePayloadParent

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodePayloadParent Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000



def imageBytes (p : Variant) := match p with
  | .absent => lantern_node_payload_parent.bytes0
  | .mainnet => lantern_node_payload_parent.bytes1
  | .minimal => lantern_node_payload_parent.bytes2


abbrev stepBound (_m : Memory) (_a : Args) : Nat := 14

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev contract := spec
private def getWord (i : Nat) : Instr :=
  ⟨.mov .q (.reg .rax) (.mem {base := some .rdi,disp := addr (i)}),7⟩

private def setWord (i n : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some .rsi,disp := addr i}) (.reg .rax),n⟩


private def failStatus : Instr := ⟨.mov .d (.reg .rax) (.imm 57),5⟩

private def addBase : Instr := ⟨.bin .add .q (.reg .rdi) (.reg .rax), 3⟩
def length (p : Variant) := if p = .absent then 6 else 67
private theorem small (p : Variant) : length p ≤ 67 := by cases p <;> decide

def program (p : Variant) : List (Nat × Instr × List UInt8) := match p with
  | .absent =>
    [(0, failStatus, [0xb8, 0x39, 0x0, 0x0, 0x0]),
     (5, returnInstr, [0xc3])]
  | .mainnet =>
    [(0, getWord (offset .mainnet), [0x48, 0x8b, 0x87, 0x58, 0xc2, 0x29, 0x0]),
     (7, addBase, [0x48, 0x1, 0xc7]),
     (10, getWord (field 0), [0x48, 0x8b, 0x87, 0xa0, 0x1, 0x0, 0x0]),
     (17, setWord 0 3, [0x48, 0x89, 0x6]),
     (20, getWord (field 8), [0x48, 0x8b, 0x87, 0xf0, 0x1, 0x0, 0x0]),
     (27, setWord 8 4, [0x48, 0x89, 0x46, 0x8]),
     (31, getWord (field 16), [0x48, 0x8b, 0x87, 0xf8, 0x1, 0x0, 0x0]),
     (38, setWord 16 4, [0x48, 0x89, 0x46, 0x10]),
     (42, getWord (field 24), [0x48, 0x8b, 0x87, 0x0, 0x2, 0x0, 0x0]),
     (49, setWord 24 4, [0x48, 0x89, 0x46, 0x18]),
     (53, getWord (field 32), [0x48, 0x8b, 0x87, 0x8, 0x2, 0x0, 0x0]),
     (60, setWord 32 4, [0x48, 0x89, 0x46, 0x20]),
     (64, zeroStatus, [0x31, 0xc0]),
     (66, returnInstr, [0xc3])]
  | .minimal =>
    [(0, getWord (offset .minimal), [0x48, 0x8b, 0x87, 0x58, 0x28, 0x0, 0x0]),
     (7, addBase, [0x48, 0x1, 0xc7]),
     (10, getWord (field 0), [0x48, 0x8b, 0x87, 0xa0, 0x1, 0x0, 0x0]),
     (17, setWord 0 3, [0x48, 0x89, 0x6]),
     (20, getWord (field 8), [0x48, 0x8b, 0x87, 0xf0, 0x1, 0x0, 0x0]),
     (27, setWord 8 4, [0x48, 0x89, 0x46, 0x8]),
     (31, getWord (field 16), [0x48, 0x8b, 0x87, 0xf8, 0x1, 0x0, 0x0]),
     (38, setWord 16 4, [0x48, 0x89, 0x46, 0x10]),
     (42, getWord (field 24), [0x48, 0x8b, 0x87, 0x0, 0x2, 0x0, 0x0]),
     (49, setWord 24 4, [0x48, 0x89, 0x46, 0x18]),
     (53, getWord (field 32), [0x48, 0x8b, 0x87, 0x8, 0x2, 0x0, 0x0]),
     (60, setWord 32 4, [0x48, 0x89, 0x46, 0x20]),
     (64, zeroStatus, [0x31, 0xc0]),
     (66, returnInstr, [0xc3])]

theorem encodingMatches (p : Variant) : (program p).flatMap (·.2.2) = (imageBytes p).data.toList := by cases p <;> decide

def instrAt (p : Variant) (offset : Nat) : Option Instr :=
  ((program p).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize (p : Variant) : (imageBytes p).size = length p := by cases p <;> decide

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (e : Env) (p : Variant) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = (imageBytes p).size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt (imageBytes p) (instrAt p) e.base
  loaded : e.loaded = bytesLoaded (imageBytes p) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image e a.version ∧ Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m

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
  regs : ∀ g, g ≠ .rax → g ≠ .rdi → g ≠ .rdx → g ≠ .r8 → g ≠ .r10 → g ≠ .r11 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .rdi → g ≠ .rdx → g ≠ .r8 → g ≠ .r10 → g ≠ .r11 → t.regs.get g = s.regs.get g)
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
    {p : Variant} (h : Image e p) (hl : bytesLoaded (imageBytes p) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : (instrAt p) off = some i)
    (fits : off + i.len ≤ (imageBytes p).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded (imageBytes p) (instrAt p) e.base s off i hl pc hi fits (by have z := bodySize p;have := small p;omega)

private theorem codeRetAddr (e : Env) {p : Variant} (h : Image e p) (j : Nat) (hj : j < 8) :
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
    bytesLoaded (imageBytes a.version) e.base s.mem := by
  rw [h.memory, ← ha.1.loaded]
  exact ha.2.loaded

private theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)


private theorem write {a : Args} {e : Env} {m : Memory} (ha : admitted e m a)
    {old : Mem} (codeOK : bytesLoaded (imageBytes a.version) e.base old) (p v : Nat) (hf : Fits p 8) (hv : v < 2^64)
    (allow : ∀ q, Within p 8 q → Writable a q) :
    let post := old.writeSize .q (addr p) (addr v)
    bytesLoaded (imageBytes a.version) e.base post ∧ Write old.read p v post.read := by
  intro post
  have outside : ∀ q, ¬Within p 8 q → post.read q = old.read q :=
    writeSize_q_unchanged _ _ _ hf
  refine ⟨⟨codeOK.1,fun j => ⟨(codeOK.2 j).1,?_⟩⟩,
    ⟨⟨hv,(readLE_write8 old p (addr v) hf).trans (Nat.mod_eq_of_lt hv)⟩,outside⟩⟩
  have inCode : Lantern.Proofs.X86_64.Contract.code e (e.base + addr j.val) := by
    unfold Lantern.Proofs.X86_64.Contract.code
    rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have : j.val < (imageBytes a.version).size := j.isLt; have := bodySize a.version;have := small a.version;omega)]
    exact j.isLt
  rw [outside _ (fun hw => ha.2.dataApart _ (allow _ hw) inCode)]
  exact (codeOK.2 j).2

private theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) (bytes : bytesLoaded (imageBytes a.version) e.base s.mem)
    {op : Instr} (found : instrAt a.version i = some op)
    (fits : i + op.len ≤ length a.version) (ht : t = step op s)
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
    (i : Nat) (op : instrAt a.version i = some returnInstr) (bound : i+1 ≤ length a.version)
    (s : Cpu) {mem : Mem} (p : At e s i mem) (bytes : bytesLoaded (imageBytes a.version) e.base mem)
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


private theorem loadStep {s : Cpu} (i : Nat) (h : s.ms = none) :
    step (getWord i) s =
      (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi + addr (i)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,getWord,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl


private theorem storeStep {s : Cpu} (i n : Nat) (h : s.ms = none) :
    step (setWord i n) s =
      (s.writeMem .q (s.regs.get .rsi + addr i) (s.regs.get .rax)).setRip (s.rip + addr n) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,setWord,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl


private structure Ready (e : Env) (m : Memory) (a : Args) (i pc : Nat) (s : Cpu) : Prop where
  atPC : At e s pc s.mem
  bytes : bytesLoaded (imageBytes a.version) e.base s.mem
  base : s.regs.get .rdi = addr (src a)
  copied : Copied m a s.mem.read i

private theorem setReady {e : Env} {s : Cpu} {pc : Nat} (h : At e s pc s.mem) (v : Val) :
    At e ((s.setReg .q .rax v).setRip (s.rip+7)) (pc+7) s.mem := by
  refine h.same (len := 7) h.live rfl rfl ?_ rfl rfl
  intro g hrax _ _ _ _ _
  cases g <;> first | rfl | exact (hrax rfl).elim

private theorem writtenRax (s : Cpu) (v : Val) :
    ((s.setReg .q .rax v).setRip (s.rip+7)).regs.get .rax = v := rfl

private theorem pair {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ok : a.version ≠ .absent) (ha : admitted e m a)
    {s : Cpu} {i pc : Nat} (h : Ready e m a i pc s) (n : Nat)
    (le : i+8 ≤ extent a) (al : i % 8 = 0) (bound : pc+7+n ≤ length a.version)
    (op : instrAt a.version pc = some (getWord (field i)))
    (op' : instrAt a.version (pc+7) = some (setWord i n)) :
    ∃ b, Ready e m a (i+8) (pc+7+n) b ∧ ∀ l acc, Runs e m a b l acc →
      Runs e m a s ((e.base+addr pc,getWord (field i))::(e.base+addr (pc+7),setWord i n)::l)
        (⟨false,addr (src a+field i),8⟩::⟨true,addr (a.out+i),8⟩::acc) := by
  have H := h.atPC
  obtain ⟨hf,_,ho,_⟩ := wordBounds he ok le al
  have loc : s.regs.get .rdi + addr (field i) = addr (src a+field i) := by
    rw [h.base,← BitVec.ofNat_add]
  have value : s.mem.readSize .q (s.regs.get .rdi + addr (field i)) =
      addr (u64At m (src a+field i)) := by
    rw [loc,readSize_q_eq_ofNat_u64At s.mem s.mem.read _ (fun _ => rfl) hf]
    rw [equalWord he ok h.copied le]
  obtain ⟨t,hl⟩ : ∃ t, t = step (getWord (field i)) s := ⟨_,rfl⟩
  have eq : t = (s.setReg .q .rax (addr (u64At m (src a+field i)))).setRip (s.rip+7) := by
    rw [hl,loadStep _ H.live,value]
  have T : At e t (pc+7) s.mem := by rw [eq]; exact setReady H _
  have vt : t.regs.get .rax = addr (u64At m (src a+field i)) := by
    rw [eq]; exact writtenRax _ _
  have out : t.regs.get .rsi = addr a.out :=
    (T.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.argValues 1 (by simp [argsList]))
  obtain ⟨b,hb⟩ : ∃ b, b = step (setWord i n) t := ⟨_,rfl⟩
  have B : At e b (pc+7+n) b.mem := by
    rw [hb,storeStep _ _ T.live]
    exact ⟨T.live,by rw [Cpu.setRip_rip,T.pc,BitVec.add_assoc];exact congrArg _ (BitVec.ofNat_add ..).symm,
      rfl,T.regs,T.direction,T.fp⟩
  have bm : b.mem = s.mem.writeSize .q (addr (a.out+i)) (addr (u64At m (src a+field i))) := by
    rw [hb,storeStep _ _ T.live,out,vt,← BitVec.ofNat_add]
    exact congrArg (fun mem : Mem => mem.writeSize .q _ _) T.memory
  obtain ⟨img,w⟩ := write ha h.bytes (a.out+i) (u64At m (src a+field i)) ho (GetCurrentEpoch.u64At_lt _ _) (allow le)
  refine ⟨b,⟨B,by rw [bm];exact img,by rw [hb,storeStep _ _ T.live,eq];exact h.base,by rw [bm];exact extend he h.copied al le w⟩,?_⟩
  intro l acc rest
  have a1 : accessOf (getWord (field i)) s = [⟨false,addr (src a+field i),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,getWord,Ea.addr,Ea.offset,loc]
  have a2 : accessOf (setWord i n) t = [⟨true,addr (a.out+i),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,setWord,Ea.addr,Ea.offset,out,BitVec.ofNat_add]
  have last := prepend ha T (T.memory.symm ▸ h.bytes) op' bound hb rfl rfl rfl a2 rest
  exact prepend ha H h.bytes op (by change pc+7 ≤ length a.version;omega) hl rfl rfl rfl a1 last


private theorem addBaseStep {s : Cpu} (h : s.ms = none) :
    X86.step addBase s =
      ((s.setFlags (Flags.add .q (s.regs.get .rdi) (s.regs.get .rax) s.flags)).setReg .q .rdi
        (s.regs.get .rdi + s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,addBase,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult]

private def width (i : Nat) := if i = 0 then 3 else if i < 16 then 4 else 7

private def pc : Nat → Nat
  | 0 => 10
  | i+1 => pc i + 7 + width i

set_option maxHeartbeats 10000000 in
private theorem pairAt (p : Variant) (ok : p ≠ .absent) (i : Fin (5)) :
    pc i.val + 7 + width i.val ≤ length p ∧
    instrAt p (pc i.val) = some (getWord (field (8*i.val))) ∧
    instrAt p (pc i.val+7) = some (setWord (8*i.val) (width i.val)) := by
  cases p <;> first | contradiction | (clear ok;decide +revert)

private def path (e : Env) (p : Variant) : Nat → Nat → Log
  | i,0 => [(e.base+addr (pc i),zeroStatus),(e.base+addr (pc i+2),returnInstr)]
  | i,n+1 => (e.base+addr (pc i),getWord (field (8*i))) ::
      (e.base+addr (pc i+7),setWord (8*i) (width i)) :: path e p (i+1) n

private def data (e : Env) (a : Args) : Nat → Nat → List DataAccess
  | _,0 => [⟨false,e.cpu.regs.get .rsp,8⟩]
  | i,n+1 => ⟨false,addr (src a+field (8*i)),8⟩ :: ⟨true,addr (a.out+8*i),8⟩ :: data e a (i+1) n

def trace (e : Env) (_m : Memory) (a : Args) : Log :=
  if a.version = .absent then [(e.base+addr 0,failStatus),(e.base+addr 5,returnInstr)]
  else (e.base+addr 0,getWord (offset a.version)) :: (e.base+addr 7,addBase) :: path e a.version 0 5

def accesses (e : Env) (_m : Memory) (a : Args) :=
  if a.version = .absent then [⟨false,e.cpu.regs.get .rsp,8⟩] else
    ⟨false,addr (slot a),8⟩ :: data e a 0 5

private theorem lastAt (p : Variant) (h : p ≠ .absent) :
    let k := pc (5)
    instrAt p k = some zeroStatus ∧ instrAt p (k+2) = some returnInstr ∧
    k+2+1 ≤ length p := by
  cases p <;> first | contradiction | decide

private theorem copySchedule {e : Env} {a : Args} {m : Memory} (he : Entry m a) (ha : admitted e m a)
    (ok : a.version ≠ .absent) (n i : Nat) (eq : i+n = 5)
    (s : Cpu) (h : Ready e m a (8*i) (pc i) s) :
    Runs e m a s (path e a.version i n) (data e a i n) := by
  induction n generalizing i s with
  | zero =>
    rw [Nat.add_zero] at eq
    subst i
    obtain ⟨op,op',lim⟩ := lastAt _ ok
    obtain ⟨f,hf⟩ : ∃ f, f = step zeroStatus s := ⟨_,rfl⟩
    obtain ⟨F,v,_⟩ := i66Write h.atPC hf
    have last := done he ha _ op' lim f F h.bytes (by rw [v];exact after he ok h.copied)
    exact prepend ha h.atPC h.bytes op (by change pc (5)+2 ≤ _;omega)
      hf rfl rfl rfl (items := []) rfl last
  | succ n ih =>
    obtain ⟨lim,op,op'⟩ := pairAt a.version ok ⟨i,by omega⟩
    obtain ⟨b,B,step⟩ := pair he ok ha h (width i) (by unfold extent;omega) (by omega) lim op op'
    rw [show 8*i+8 = 8*(i+1) by omega] at B
    exact step _ _ (ih (i+1) (by omega) b B)

private theorem failStep {s : Cpu} (h : s.ms = none) :
    X86.step failStatus s = (s.setReg .d .rax 57).setRip (s.rip+5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,failStatus,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem]
  <;> rfl

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  have H : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  have code : bytesLoaded (imageBytes a.version) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  have mem : e.cpu.mem.read = m := funext ha.2.memory
  rw [trace,accesses]
  split
  · rename_i no
    let b := (e.cpu.setReg .d .rax 57).setRip (e.cpu.rip+5)
    have B : At e b 5 e.cpu.mem := by
      refine H.same (len := 5) H.live rfl rfl ?_ rfl rfl
      intro g hr _ _ _ _ _
      cases g <;> first | rfl | exact (hr rfl).elim
    have last := done he ha 5 (by rw [no];rfl) (by rw [no];decide) b B code
      (by rw [mem];exact early no)
    try rw [ite_eq_left no]
    exact prepend ha H code (op := failStatus) (by rw [no];rfl) (by rw [no];decide)
      (failStep H.live).symm rfl rfl rfl (items := []) rfl last
  · rename_i ok
    try rw [ite_eq_right ok]
    have arg : e.cpu.regs.get .rdi = addr a.state := ha.2.argValues 0 (by simp [argsList])
    have addrEq : e.cpu.regs.get .rdi + addr (offset a.version) = addr (slot a) := by
      rw [arg,← BitVec.ofNat_add];rfl
    have hf : Fits (slot a) 8 := by
      have := slotRoom he ok
      have := he.stateFit
      unfold Fits slot at *
      omega
    obtain ⟨b,eb⟩ : ∃ b, b = step (getWord (offset a.version)) e.cpu := ⟨_,rfl⟩
    have eq : b = (e.cpu.setReg .q .rax (addr a.relative)).setRip (e.cpu.rip+7) := by
      rw [eb,loadStep _ H.live,addrEq,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory hf,he.pointer ok]
    have B : At e b 7 e.cpu.mem := by rw [eq];exact setReady H _
    obtain ⟨c,ec⟩ : ∃ c, c = step addBase b := ⟨_,rfl⟩
    have C : At e c 10 e.cpu.mem := by
      rw [ec,addBaseStep B.live]
      refine B.same (len := 3) B.live rfl rfl ?_ rfl rfl
      intro g _ hr _ _ _ _
      cases g <;> first | rfl | exact (hr rfl).elim
    have base : c.regs.get .rdi = addr (src a) := by
      rw [ec,addBaseStep B.live,eq]
      change e.cpu.regs.get .rdi + addr a.relative = _
      rw [arg,← BitVec.ofNat_add];rfl
    have tail := copySchedule he ha ok 5 0 rfl c
      ⟨by rw [C.memory];exact C,by rw [C.memory];exact code,base,by rw [C.memory,mem];exact start _ _⟩
    have op : instrAt a.version 7 = some addBase := by cases h : a.version <;> first | exact (ok h).elim | rfl
    have bound : length a.version = 67 := by rw [length,ite_eq_right ok]
    have mid := prepend ha B (B.memory.symm ▸ code) op (by rw [bound];decide) ec rfl rfl rfl (items := []) rfl tail
    have op0 : instrAt a.version 0 = some (getWord (offset a.version)) := by
      cases h : a.version <;> first | exact (ok h).elim | rfl
    have acc : accessOf (getWord (offset a.version)) e.cpu = [⟨false,addr (slot a),8⟩] := by
      simp [accessOf,dataAccesses,operandAccess,getWord,Ea.addr,Ea.offset,addrEq]
    exact prepend ha H code op0 (by rw [bound];change 0+7 ≤ 67;decide) eb rfl rfl rfl acc mid

private theorem fieldWithin {p n off i : Nat} (hf : Fits p n) (ho : off + 8 ≤ n) (hi : i < 8) :
    Within p n (addr (p + off) + addr i) := by
  have hin : off + i < n := by omega
  simpa only [← BitVec.ofNat_add, Nat.add_assoc] using within_of_add hf hin

private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e a.version) (he : Entry m a) (hacc : accessList obs = accesses e m a)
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
  split at hraw
  · have ex := List.mem_singleton.mp hraw
    subst x
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside
  rename_i ok
  simp only [data,List.mem_cons,List.not_mem_nil,or_false] at hraw
  rcases hraw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact fieldWithin he.stateFit (slotRoom he ok) (List.mem_range.mp hj)
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact sourceWithin he ok (fieldWithin (srcFit he ok) (by decide : field 0+8 ≤ 0x210) (List.mem_range.mp hj))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact fieldWithin he.outFits (by decide : 0+8 ≤ 40) (List.mem_range.mp hj)
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact sourceWithin he ok (fieldWithin (srcFit he ok) (by decide : field 8+8 ≤ 0x210) (List.mem_range.mp hj))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact fieldWithin he.outFits (by decide : 8+8 ≤ 40) (List.mem_range.mp hj)
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact sourceWithin he ok (fieldWithin (srcFit he ok) (by decide : field 16+8 ≤ 0x210) (List.mem_range.mp hj))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact fieldWithin he.outFits (by decide : 16+8 ≤ 40) (List.mem_range.mp hj)
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact sourceWithin he ok (fieldWithin (srcFit he ok) (by decide : field 24+8 ≤ 0x210) (List.mem_range.mp hj))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact fieldWithin he.outFits (by decide : 24+8 ≤ 40) (List.mem_range.mp hj)
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact sourceWithin he ok (fieldWithin (srcFit he ok) (by decide : field 32+8 ≤ 0x210) (List.mem_range.mp hj))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact fieldWithin he.outFits (by decide : 32+8 ≤ 40) (List.mem_range.mp hj)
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
    fun q hq _ _ => hs.2 q hq, fun bad p _ => congrFun (onFailure hs.1 bad) p, fun _ => rfl, ?_, Nat.le_of_eq hh, hlen,rfl⟩,habi⟩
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

abbrev ControlTrace : Prop := Lantern.Reference.NodePayloadParent.ControlTrace machine controlExecution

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
  let args : Args := ⟨.minimal, 0x20038, 0x30000, 0x2d10, 0x2b00⟩
  let mem : Mem := { bytes := (0x22891,0x2b) :: (mkCodeMem base (imageBytes .minimal)).bytes }
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((Regs.set default .rdi (addr args.state)).set .rsi (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .minimal).size, fetchAt (imageBytes .minimal) (instrAt .minimal) base, bytesLoaded (imageBytes .minimal) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals try intro _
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
        rw [bodySize,show length .minimal = 67 from rfl]; bv_omega
      · change ¬Within 0x20038 0x2d10 p
        unfold Within
        omega
      · change ¬Within 0x30000 40 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 40 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
      rw [bodySize,show length .minimal = 67 from rfl]; bv_omega

end Lantern.X86_64.NodePayloadParent
