import LanternProofs.X86_64.AppNameIs
import LanternProofs.X86_64.lantern_node_size.Steps
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.DbWord
import LanternModels.X86_64.lantern_db_wordImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.DbWord

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.DbWord Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.X86_64.lantern_node_size (shift shlStep shrStep)

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 750000
set_option maxRecDepth 8192

private abbrev contract := spec


abbrev imageBytes := lantern_db_word.bytes0

abbrev stepBound (_ : Memory) (a : Args) : Nat := 7*a.bytes+12

private def readCount : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rsi }), 3⟩
private def cmp8 : Instr := ⟨.bin .cmp .q (.reg .rcx) (.imm 8), 4⟩
private def shortJump : Instr := ⟨.jcc .b 11, 2⟩
private abbrev signBit : Instr := shift .shr .rcx 63
private def negativeJump : Instr := ⟨.jcc .ne 29, 2⟩
private def eight : Instr := ⟨.mov .d (.reg .rcx) (.imm 8), 5⟩
private def cmp0 : Instr := ⟨.bin .cmp .q (.reg .rcx) (.imm 0), 4⟩
private def atEnd : Instr := ⟨.jcc .e 18, 2⟩
private def decr : Instr := ⟨.bin .sub .q (.reg .rcx) (.imm 1), 4⟩
private def octet : Instr :=
  ⟨.movx .zero .d .b .r8 (.mem { base := some .rdi, index := some .rcx }), 5⟩
private abbrev raiseWord : Instr := shift .shl .rax 8
private def plusByte : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r8), 3⟩
private def again : Instr := ⟨.jmp (.rel (-24)), 2⟩
private def publish : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.reg .rax), 3⟩
private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

def program : List (Nat × Instr × List UInt8) :=
  [(0, zeroStatus, [0x31, 0xc0]),
   (2, readCount, [0x48, 0x8b, 0x0e]),
   (5, cmp8, [0x48, 0x83, 0xf9, 0x08]),
   (9, shortJump, [0x72, 0x0b]),
   (11, signBit, [0x48, 0xc1, 0xe9, 0x3f]),
   (15, negativeJump, [0x75, 0x1d]),
   (17, eight, [0xb9, 0x08, 0x00, 0x00, 0x00]),
   (22, cmp0, [0x48, 0x83, 0xf9, 0x00]),
   (26, atEnd, [0x74, 0x12]),
   (28, decr, [0x48, 0x83, 0xe9, 0x01]),
   (32, octet, [0x44, 0x0f, 0xb6, 0x04, 0x0f]),
   (37, raiseWord, [0x48, 0xc1, 0xe0, 0x08]),
   (41, plusByte, [0x4c, 0x01, 0xc0]),
   (44, again, [0xeb, 0xe8]),
   (46, publish, [0x48, 0x89, 0x02]),
   (49, zeroStatus, [0x31, 0xc0]),
   (51, returnInstr, [0xc3])]

theorem encodingMatches : (program).flatMap (·.2.2) = (imageBytes).data.toList := by decide

def instrAt (offset : Nat) : Option Instr :=
  ((program).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize : (imageBytes).size = 52 := by decide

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
  regs : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdi → g ≠ .r8 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdi → g ≠ .r8 → t.regs.get g = s.regs.get g)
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

private theorem cc_eq (a b : Val) (f : Flags) :
    Cc.eval .e (Flags.sub .q a b f) = decide (a = b) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega

private theorem storeStep {s : Cpu} (h : s.ms = none) :
    X86.step publish s =
      (s.writeMem .q (s.regs.get .rdx) (s.regs.get .rax)).setRip (s.rip + 3) := by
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
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide)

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
    (fits : i + op.len ≤ 52) (ht : t = step op s)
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
    (v i : Nat) (op : instrAt i = some returnInstr) (bound : i+1 ≤ 52)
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
    have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .rcx ∧ g ≠ .rdi ∧ g ≠ .r8 := by
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (gf g hr.1).trans (p.regs g hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2)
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
  have outArg : s.regs.get .rdx = addr a.out :=
    (p.regs .rdx (by decide) (by decide) (by decide) (by decide)).trans (ha.2.argValues 2 (by simp [argsList]))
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
  exact ⟨h.same (len := 2) l pc m (fun x hx _ _ _ => g x hx) df (zeroFP h.live),v⟩


private def exitData (e : Env) (a : Args) : List DataAccess :=
  [⟨true,addr a.out,8⟩,⟨false,e.cpu.regs.get .rsp,8⟩]


private def endLog (e : Env) : Log :=
  [(e.base+46,publish),(e.base+49,zeroStatus),(e.base+51,returnInstr)]

private theorem finish {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (b : Cpu) (B : At e b 46 e.cpu.mem)
    (v : Nat) (val : b.regs.get .rax = addr v) :
    Runs e a b v (endLog e) (exitData e a) := by
  obtain ⟨c,hc⟩ : ∃ c, c = step publish b := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ : ∃ d, d = step zeroStatus c := ⟨_,rfl⟩
  obtain ⟨C,w⟩ := setFlag ha 46 v b c B hc val
  obtain ⟨D,z⟩ := zeroed C hd
  have last := done he ha v 51 rfl (by decide) d D z
  have clear := prepend ha C (C.memory.symm ▸ afterStore he ha v) rfl (by decide) hd
    rfl rfl rfl (items := []) rfl last
  exact prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl w clear

private theorem ccBelow (a b : Val) (f : Flags) :
    Cc.eval .b (Flags.sub .q a b f) = decide (a < b) := by
  simp only [Cc.eval, Flags.sub, Flags.subCF, uval_q, BitVec.lt_def]

private theorem readCountStep {s : Cpu} (h : s.ms = none) :
    X86.step readCount s =
      (s.setReg .q .rcx (s.mem.readSize .q (s.regs.get .rsi))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,readCount,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem cmp8Step {s : Cpu} (h : s.ms = none) :
    X86.step cmp8 s =
      (s.setFlags (Flags.sub .q (s.regs.get .rcx) 8 s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,cmp8,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem cmp0Step {s : Cpu} (h : s.ms = none) :
    X86.step cmp0 s =
      (s.setFlags (Flags.sub .q (s.regs.get .rcx) 0 s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,cmp0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem decrStep {s : Cpu} (h : s.ms = none) :
    X86.step decr s =
      ((s.setFlags (Flags.sub .q (s.regs.get .rcx) 1 s.flags)).setReg .q .rcx (s.regs.get .rcx - 1)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,decr,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem eightStep {s : Cpu} (h : s.ms = none) :
    X86.step eight s = (s.setReg .q .rcx 8).setRip (s.rip+5) := by
  rw [eight,step_mov_reg_imm .d .rcx _ h];rfl

private theorem plusByteStep {s : Cpu} (h : s.ms = none) :
    X86.step plusByte s =
      ((s.setFlags (Flags.add .q (s.regs.get .rax) (s.regs.get .r8) s.flags)).setReg .q .rax
        (s.regs.get .rax + s.regs.get .r8)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,plusByte,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult]

private theorem back {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 44 e.cpu.mem) (ht : t = step again s) :
    At e t 22 e.cpu.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-24) = e.base + addr 22 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-24)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨22,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,again,step_jmp_rel (-24) live canon]
  refine ⟨⟨h.live,jump,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp


private theorem query {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) :
    s.regs.get .rsi = addr a.query :=
  (h.regs _ (by decide) (by decide) (by decide) (by decide)).trans (ha.2.argValues 1 (by simp [argsList]))


private theorem octetStep {s : Cpu} (h : s.ms = none) :
    X86.step octet s =
      (s.setReg .q .r8 ((s.mem.read (s.regs.get .rdi + s.regs.get .rcx)).setWidth 64)).setRip (s.rip + 5) := by
  have h' := Lantern.Proofs.X86_64.lantern_base64url.step_movzx_d_b s h .r8
    { base := some .rdi, index := some .rcx } 5 rfl
  rw [octet,h']
  simp [Ea.addr,Ea.offset,Scale.toVal,Cpu.setReg,Cpu.setRip,Value.writeView_q]

private def path (e : Env) : Nat → Log
  | 0 => (e.base+22,cmp0)::(e.base+26,atEnd)::endLog e
  | n+1 => (e.base+22,cmp0)::(e.base+26,atEnd)::(e.base+28,decr)::(e.base+32,octet)::
    (e.base+37,raiseWord)::(e.base+41,plusByte)::(e.base+44,again)::path e n

private def items (e : Env) (a : Args) : Nat → List DataAccess
  | 0 => exitData e a
  | i+1 => ⟨false,addr (a.table+i),1⟩ :: items e a i

def trace (e : Env) (_m : Memory) (a : Args) :=
  (e.base+0,zeroStatus)::(e.base+2,readCount)::(e.base+5,cmp8)::(e.base+9,shortJump)::
    if a.count < 8 then path e a.bytes else
      (e.base+11,signBit)::(e.base+15,negativeJump)::
        if ¬a.count < 2^63 then endLog e else (e.base+17,eight)::path e a.bytes

def accesses (e : Env) (_m : Memory) (a : Args) := DataAccess.mk false (addr a.query) 8 :: items e a a.bytes

private def Chain (e : Env) (m : Memory) (a : Args) (i : Nat) :=
  ∀ s, At e s 22 e.cpu.mem → s.regs.get .rdi = addr a.table →
    s.regs.get .rcx = addr i → s.regs.get .rax = addr (suffix m a i) →
    Runs e a s (ref m a) (path e i) (items e a i)

private theorem advance {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    (i : Nat) (hi : i+1 ≤ a.bytes) (ih : Chain e m a i)
    (s9 : Cpu) (h9 : At e s9 28 e.cpu.mem) (base : s9.regs.get .rdi = addr a.table)
    (ix : s9.regs.get .rcx = addr (i+1)) (acc : s9.regs.get .rax = addr (suffix m a (i+1))) :
    Runs e a s9 (ref m a) ((e.base+28,decr)::(e.base+32,octet)::(e.base+37,raiseWord)::
      (e.base+41,plusByte)::(e.base+44,again)::path e i)
      (⟨false,addr (a.table+i),1⟩ :: items e a i) := by
  obtain ⟨s10,w9⟩ : ∃ t, t = step decr s9 := ⟨_,rfl⟩
  have h10 : At e s10 32 e.cpu.mem := by
    rw [w9,decrStep h9.live]
    refine h9.same (len := 4) h9.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4
    cases g <;> first | rfl | contradiction
  obtain ⟨s11,w10⟩ : ∃ t, t = step octet s10 := ⟨_,rfl⟩
  have h11 : At e s11 37 e.cpu.mem := by
    rw [w10,octetStep h10.live]
    refine h10.same (len := 5) h10.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4
    cases g <;> first | rfl | contradiction
  obtain ⟨s12,w11⟩ : ∃ t, t = step raiseWord s11 := ⟨_,rfl⟩
  have h12 : At e s12 41 e.cpu.mem := by
    rw [w11,shlStep s11 .rax 8 8 h11.live rfl (by decide)]
    refine h11.same (len := 4) h11.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4
    cases g <;> first | rfl | contradiction
  obtain ⟨s13,w12⟩ : ∃ t, t = step plusByte s12 := ⟨_,rfl⟩
  have h13 : At e s13 44 e.cpu.mem := by
    rw [w12,plusByteStep h12.live]
    refine h12.same (len := 3) h12.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4
    cases g <;> first | rfl | contradiction
  obtain ⟨s14,w13⟩ : ∃ t, t = step again s13 := ⟨_,rfl⟩
  obtain ⟨h14,regs⟩ := back ha h13 w13
  have ix10 : s10.regs.get .rcx = addr i := by
    rw [w9,decrStep h9.live]
    change s9.regs.get .rcx - 1 = _
    rw [ix,show addr (i+1) = addr i + 1 from BitVec.ofNat_add ..]
    exact BitVec.add_sub_cancel _ _
  have base10 : s10.regs.get .rdi = addr a.table := by rw [w9,decrStep h9.live];exact base
  have loc : s10.regs.get .rdi + s10.regs.get .rcx = addr (a.table+i) := by
    rw [base10,ix10,← BitVec.ofNat_add]
  have obs10 : accessOf octet s10 = [⟨false,addr (a.table+i),1⟩] := by
    simp [accessOf,dataAccesses,operandAccess,octet,Ea.addr,Ea.offset,Scale.toVal,loc]
  have byte : s11.regs.get .r8 = (m (addr (a.table+i))).zeroExtend 64 := by
    rw [w10,octetStep h10.live]
    change (s10.mem.read (s10.regs.get .rdi + s10.regs.get .rcx)).setWidth 64 = _
    rw [loc,h10.memory,ha.2.memory]
  have acc11 : s11.regs.get .rax = addr (suffix m a (i+1)) := by
    rw [w10,octetStep h10.live,w9,decrStep h9.live];exact acc
  have res : s14.regs.get .rax = addr (suffix m a i) := by
    rw [regs,w12,plusByteStep h12.live,w11,shlStep s11 .rax 8 8 h11.live rfl (by decide)]
    change (s11.regs.get .rax <<< 8) + s11.regs.get .r8 = _
    rw [acc11,byte,suffix_step hi]
  have base14 : s14.regs.get .rdi = addr a.table := by
    rw [regs]
    rw [w12,plusByteStep h12.live,
        w11,shlStep s11 .rax 8 8 h11.live rfl (by decide),
        w10,octetStep h10.live]
    exact base10
  have ix14 : s14.regs.get .rcx = addr i := by
    rw [regs]
    rw [w12,plusByteStep h12.live,
        w11,shlStep s11 .rax 8 8 h11.live rfl (by decide),
        w10,octetStep h10.live]
    exact ix10
  have tail := ih s14 h14 base14 ix14 res
  have done13 := prepend ha h13 (loaded ha h13) rfl (by decide) w13 rfl rfl rfl (items := []) rfl tail
  have done12 := prepend ha h12 (loaded ha h12) rfl (by decide) w12 rfl rfl rfl (items := []) rfl done13
  have done11 := prepend ha h11 (loaded ha h11) rfl (by decide) w11 rfl rfl rfl (items := []) rfl done12
  have done10 := prepend ha h10 (loaded ha h10) rfl (by decide) w10 rfl rfl rfl obs10 done11
  exact prepend ha h9 (loaded ha h9) rfl (by decide) w9 rfl rfl rfl (items := []) rfl done10

private theorem check {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (i : Nat) (hi : i ≤ a.bytes) (prev : ∀ j, i = j+1 → Chain e m a j) : Chain e m a i := by
  intro s7 h7 base ix acc
  obtain ⟨s8,w7⟩ : ∃ t, t = step cmp0 s7 := ⟨_,rfl⟩
  have h8 : At e s8 26 e.cpu.mem := by
    rw [w7,cmp0Step h7.live]
    refine h7.same (len := 4) h7.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4
    cases g <;> first | rfl | contradiction
  have flag : Cc.e.eval s8.flags = decide (i = 0) := by
    rw [w7,cmp0Step h7.live,ix]
    change Cc.e.eval (Flags.sub .q _ _ _) = _
    have eq : addr i = 0 ↔ i = 0 := by
      rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := bytes_le a;omega : i < 2^64)]
      rfl
    simp only [cc_eq,eq]
  obtain ⟨s9,w8⟩ : ∃ t, t = step atEnd s8 := ⟨_,rfl⟩
  have fall : s8.rip + addr 2 = e.base + addr 28 := by rw [h8.pc,BitVec.add_assoc];rfl
  have jump : s8.rip + addr 2 + 18 = e.base + addr 46 := by rw [fall,BitVec.add_assoc];rfl
  have canon : canonical (s8.rip + addr 2 + 18) = true := by
    rw [jump]
    exact ((loaded ha h8).2 ⟨46,by rw [bodySize]; decide⟩).1
  have eq : s9 = {s8 with rip := if i = 0 then e.base+addr 46 else e.base+addr 28} := by
    rw [w8,atEnd,step_jcc .e _ h8.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  have h9 : At e s9 (if i = 0 then 46 else 28) e.cpu.mem := by
    rw [eq]
    refine ⟨h8.live,?_,h8.memory,h8.regs,h8.direction,h8.fp⟩
    split <;> rfl
  have regs : s9.regs = s8.regs := by rw [eq]
  have same : s9.regs = s7.regs := by rw [regs,w7,cmp0Step h7.live];rfl
  cases i with
  | zero =>
    rw [ite_eq_left rfl] at h9
    rw [path,items]
    have tail := finish he ha s9 h9 (ref m a) (by rw [same,acc,suffix_start he])
    have done8 := prepend ha h8 (loaded ha h8) rfl (by decide) w8 rfl rfl rfl (items := []) rfl tail
    exact prepend ha h7 (loaded ha h7) rfl (by decide) w7 rfl rfl rfl (items := []) rfl done8
  | succ j =>
    rw [ite_eq_right (Nat.succ_ne_zero j)] at h9
    rw [path,items]
    have tail := advance ha j hi (prev j rfl) s9 h9 (by rw [same,base]) (by rw [same,ix]) (by rw [same,acc])
    have done8 := prepend ha h8 (loaded ha h8) rfl (by decide) w8 rfl rfl rfl (items := []) rfl tail
    exact prepend ha h7 (loaded ha h7) rfl (by decide) w7 rfl rfl rfl (items := []) rfl done8

private theorem loop {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (i : Nat) (hi : i ≤ a.bytes) : Chain e m a i := by
  induction i with
  | zero => exact check he ha 0 hi (by intro j hj;omega)
  | succ i ih =>
    apply check he ha (i+1) hi
    intro j hj
    have : j = i := by omega
    subst j
    exact ih (by omega)

private theorem nonzeroShift (x : Val) (k : Nat) (u v w : Bool) (f : Flags) :
    Cc.eval .ne (Flags.shiftFlags .shr .q x (x >>> k) k u v w f) =
      decide (x >>> k ≠ 0#64) := by
  unfold Flags.shiftFlags
  by_cases h : x >>> k = 0#64 <;> simp [Cc.eval, Flags.fromResult, Value.isZero, trunc_q, h]


private theorem large {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s4 : Cpu) (h4 : At e s4 11 e.cpu.mem) (short : ¬a.count < 8)
    (base : s4.regs.get .rdi = addr a.table) (raw : s4.regs.get .rcx = addr a.count)
    (acc : s4.regs.get .rax = addr (suffix m a a.bytes)) :
    Runs e a s4 (ref m a) ((e.base+11,signBit)::(e.base+15,negativeJump)::
        if ¬a.count < 2^63 then endLog e else (e.base+17,eight)::path e a.bytes)
      (items e a a.bytes) := by
  obtain ⟨s5,w4⟩ : ∃ t, t = step signBit s4 := ⟨_,rfl⟩
  have h5 : At e s5 15 e.cpu.mem := by
    rw [w4,shrStep s4 .rcx 63 63 h4.live rfl (by decide)]
    refine h4.same (len := 4) h4.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4
    cases g <;> first | rfl | contradiction
  have flag : Cc.ne.eval s5.flags = decide (¬a.count < 2^63) := by
    rw [w4,shrStep s4 .rcx 63 63 h4.live rfl (by decide)]
    change Cc.ne.eval (Flags.shiftFlags .shr .q _ _ _ _ _ _ _) = _
    rw [nonzeroShift,raw]
    simp only [show (0#64) = (0 : Val) from rfl,Ne,topBit (countBound he)]
  obtain ⟨s6,w5⟩ : ∃ t, t = step negativeJump s5 := ⟨_,rfl⟩
  have fall : s5.rip + addr 2 = e.base + addr 17 := by rw [h5.pc,BitVec.add_assoc];rfl
  have jump : s5.rip + addr 2 + 29 = e.base + addr 46 := by rw [fall,BitVec.add_assoc];rfl
  have canon : canonical (s5.rip + addr 2 + 29) = true := by
    rw [jump]
    exact ((loaded ha h5).2 ⟨46,by rw [bodySize]; decide⟩).1
  have eq : s6 = {s5 with rip := if ¬a.count < 2^63 then e.base+addr 46 else e.base+addr 17} := by
    rw [w5,negativeJump,step_jcc .ne _ h5.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  have h6 : At e s6 (if ¬a.count < 2^63 then 46 else 17) e.cpu.mem := by
    rw [eq]
    refine ⟨h5.live,?_,h5.memory,h5.regs,h5.direction,h5.fp⟩
    split <;> rfl
  have regs : s6.regs = s5.regs := by rw [eq]
  have kept : s6.regs.get .rax = addr (suffix m a a.bytes) := by
    rw [regs,w4,shrStep s4 .rcx 63 63 h4.live rfl (by decide)];exact acc
  by_cases neg : ¬a.count < 2^63
  · rw [ite_eq_left neg] at h6 ⊢
    rw [negative neg,suffix_start he] at kept
    rw [negative neg,items]
    have tail := finish he ha s6 h6 (ref m a) kept
    have done5 := prepend ha h5 (loaded ha h5) rfl (by decide) w5 rfl rfl rfl (items := []) rfl tail
    exact prepend ha h4 (loaded ha h4) rfl (by decide) w4 rfl rfl rfl (items := []) rfl done5
  · rw [ite_eq_right neg] at h6 ⊢
    have pos : a.count < 2^63 := by omega
    obtain ⟨s7,w6⟩ : ∃ t, t = step eight s6 := ⟨_,rfl⟩
    have h7 : At e s7 22 e.cpu.mem := by
      rw [w6,eightStep h6.live]
      refine h6.same (len := 5) h6.live rfl rfl ?_ rfl rfl
      intro g v1 v2 v3 v4
      cases g <;> first | rfl | contradiction
    have tail := loop he ha _ (Nat.le_refl _) s7 h7
      (by rw [w6,eightStep h6.live];change s6.regs.get .rdi = _
          rw [regs,w4,shrStep s4 .rcx 63 63 h4.live rfl (by decide)];exact base)
      (by rw [w6,eightStep h6.live,full short pos];rfl)
      (by rw [w6,eightStep h6.live];exact kept)
    have done6 := prepend ha h6 (loaded ha h6) rfl (by decide) w6 rfl rfl rfl (items := []) rfl tail
    have done5 := prepend ha h5 (loaded ha h5) rfl (by decide) w5 rfl rfl rfl (items := []) rfl done6
    exact prepend ha h4 (loaded ha h4) rfl (by decide) w4 rfl rfl rfl (items := []) rfl done5

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e a e.cpu (ref m a) (trace e m a) (accesses e m a) := by
  let s0 := e.cpu
  have h0 : At e s0 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  obtain ⟨s1,w0⟩ : ∃ t, t = step zeroStatus s0 := ⟨_,rfl⟩
  obtain ⟨h1,zero⟩ := zeroed h0 w0
  have base : s1.regs.get .rdi = addr a.table := by
    obtain ⟨_,_,_,_,_,regs⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i34 s0 h0.live
    rw [w0,show (step zeroStatus s0).regs.get .rdi = s0.regs.get .rdi from regs .rdi (by decide)]
    exact ha.2.argValues 0 (by simp [argsList])
  obtain ⟨s2,w1⟩ : ∃ t, t = step readCount s1 := ⟨_,rfl⟩
  have h2 : At e s2 5 e.cpu.mem := by
    rw [w1,readCountStep h1.live]
    refine h1.same (len := 3) h1.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4
    cases g <;> first | rfl | contradiction
  have q := query ha h1
  have obs1 : accessOf readCount s1 = [⟨false,addr a.query,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readCount,Ea.addr,Ea.offset,q]
  have raw : s2.regs.get .rcx = addr a.count := by
    rw [w1,readCountStep h1.live]
    change s1.mem.readSize .q (s1.regs.get .rsi) = _
    rw [q,h1.memory,← he.countEq]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory he.queryFit
  obtain ⟨s3,w2⟩ : ∃ t, t = step cmp8 s2 := ⟨_,rfl⟩
  have h3 : At e s3 9 e.cpu.mem := by
    rw [w2,cmp8Step h2.live]
    refine h2.same (len := 4) h2.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4
    cases g <;> first | rfl | contradiction
  have flag : Cc.b.eval s3.flags = decide (a.count < 8) := by
    rw [w2,cmp8Step h2.live,raw]
    change Cc.b.eval (Flags.sub .q _ _ _) = _
    rw [ccBelow]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq,BitVec.lt_def,show (addr a.count).toNat = a.count from Nat.mod_eq_of_lt (countBound he)]
    rfl
  obtain ⟨s4,w3⟩ : ∃ t, t = step shortJump s3 := ⟨_,rfl⟩
  have fall : s3.rip + addr 2 = e.base + addr 11 := by rw [h3.pc,BitVec.add_assoc];rfl
  have jump : s3.rip + addr 2 + 11 = e.base + addr 22 := by rw [fall,BitVec.add_assoc];rfl
  have canon : canonical (s3.rip + addr 2 + 11) = true := by
    rw [jump]
    exact ((loaded ha h3).2 ⟨22,by rw [bodySize]; decide⟩).1
  have eq : s4 = {s3 with rip := if a.count < 8 then e.base+addr 22 else e.base+addr 11} := by
    rw [w3,shortJump,step_jcc .b _ h3.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  have h4 : At e s4 (if a.count < 8 then 22 else 11) e.cpu.mem := by
    rw [eq]
    refine ⟨h3.live,?_,h3.memory,h3.regs,h3.direction,h3.fp⟩
    split <;> rfl
  have regs : s4.regs = s3.regs := by rw [eq]
  have raw4 : s4.regs.get .rcx = addr a.count := by rw [regs,w2,cmp8Step h2.live];exact raw
  have base4 : s4.regs.get .rdi = addr a.table := by
    rw [regs,w2,cmp8Step h2.live,w1,readCountStep h1.live];exact base
  have acc : s4.regs.get .rax = addr (suffix m a a.bytes) := by
    rw [regs,w2,cmp8Step h2.live,w1,readCountStep h1.live,suffix_end];exact zero
  unfold trace accesses
  by_cases short : a.count < 8
  · rw [ite_eq_left short] at h4 ⊢
    have tail := loop he ha _ (Nat.le_refl _) s4 h4 base4 (by rw [small short];exact raw4) acc
    have done3 := prepend ha h3 (loaded ha h3) rfl (by decide) w3 rfl rfl rfl (items := []) rfl tail
    have done2 := prepend ha h2 (loaded ha h2) rfl (by decide) w2 rfl rfl rfl (items := []) rfl done3
    have done1 := prepend ha h1 (loaded ha h1) rfl (by decide) w1 rfl rfl rfl obs1 done2
    exact prepend ha h0 (loaded ha h0) rfl (by decide) w0 rfl rfl rfl (items := []) rfl done1
  · rw [ite_eq_right short] at h4 ⊢
    have tail := large he ha s4 h4 short base4 raw4 acc
    have done3 := prepend ha h3 (loaded ha h3) rfl (by decide) w3 rfl rfl rfl (items := []) rfl tail
    have done2 := prepend ha h2 (loaded ha h2) rfl (by decide) w2 rfl rfl rfl (items := []) rfl done3
    have done1 := prepend ha h1 (loaded ha h1) rfl (by decide) w1 rfl rfl rfl obs1 done2
    exact prepend ha h0 (loaded ha h0) rfl (by decide) w0 rfl rfl rfl (items := []) rfl done1

private theorem writeAccess {a : Args} {m : Memory} (he : Entry m a) {q : Val}
    (hq : q ∈ (DataAccess.mk true (addr a.out) 8).addresses) : contract.writable m a q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  exact within_of_add he.outFits (List.mem_range.mp hj)



private theorem allowed (e : Env) (m : Memory) (a : Args) (x : DataAccess)
    (h : x ∈ accesses e m a) :
    x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ x = ⟨true,addr a.out,8⟩ ∨
      (∃ j, j+1 ≤ a.bytes ∧ x = ⟨false,addr (a.table+j),1⟩) ∨
      ∃ j, j+8 ≤ 8 ∧ x = ⟨false,addr (a.query+j),8⟩ := by
  rcases List.mem_cons.mp h with h | h
  · exact Or.inr (Or.inr (Or.inr ⟨0,by decide,h⟩))
  suffices aux : ∀ k, k ≤ a.bytes → x ∈ items e a k →
      x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ x = ⟨true,addr a.out,8⟩ ∨
      ∃ j, j+1 ≤ a.bytes ∧ x = ⟨false,addr (a.table+j),1⟩ by
    rcases aux a.bytes (Nat.le_refl _) h with hx | hx | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr (Or.inl hx))
  intro k
  induction k with
  | zero =>
    intro _ hx
    simp [items,exitData] at hx
    exact hx.symm.imp_right Or.inl
  | succ k ih =>
    intro hk hx
    rw [items,List.mem_cons] at hx
    exact hx.elim (fun eq => Or.inr (Or.inr ⟨k,hk,eq⟩)) (ih (by omega))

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


  rcases allowed e m a x hraw with rfl | rfl | ⟨d,fit,rfl⟩ | ⟨d,fit,rfl⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside
  · rw [← hwrite]; exact writeAccess he hp
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have bound : j < 1 := List.mem_range.mp hj
    exact Or.inl (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.tableFit (by omega : d+j < a.bytes))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have bound : j < 8 := List.mem_range.mp hj
    exact Or.inr (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.queryFit (by omega : d+j < 8))

private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn




private theorem pathSize (e : Env) (n : Nat) : (path e n).length = 7*n+5 := by
  induction n with
  | zero => simp [path,endLog]
  | succ n ih =>
    rw [path]
    simp only [List.length_cons,ih]
    omega

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha

  have hrun := execution e m a he ha
  have len : (trace e m a).length ≤ stepBound m a := by
    have size := pathSize e a.bytes
    unfold trace stepBound
    split
    · simp only [List.length_cons,size];omega
    · split
      · simp only [List.length_cons,endLog,List.length_nil];omega
      · simp only [List.length_cons,size];omega
  have live : (trace e m a).map Prod.snd ≠ [] := by
    simp [trace]
  generalize trace e m a = tr at hrun len live
  obtain ⟨f,hr,hcl,hs,habi,mem,hacc,hc,hsp⟩ := hrun
  refine ⟨⟨f,project e f tr,⟨tr,hr,hcl,rfl⟩⟩,?_⟩
  intro f' run ⟨tr',hr',hcl',hrun'⟩
  obtain ⟨rfl,rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun']

  have holds : HoldsU64 f.mem.read a.out (ref m a) := by
    have h : ref m a < 2^64 := ref_bound he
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
    (_he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (_hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a := by

  have log (n : Nat) : path e₁ n = path e₂ n := by
    induction n with
    | zero => simp only [path,endLog,hp.1]
    | succ n ih => simp only [path,hp.1,ih]
  have aux (n : Nat) : items e₁ a n = items e₂ a n := by
    induction n with
    | zero => simp only [items,exitData,hp.2.2.2.2.2.1]
    | succ n ih => simp only [items,ih]
  simp only [trace,accesses,endLog,hp.1,log,aux,and_self]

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

abbrev ControlTrace : Prop := Lantern.Reference.DbWord.ControlTrace machine controlExecution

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
  let args : Args := ⟨.mainnet, 0x20038, 0x22000, 0x30000, 0⟩
  let mem : Mem := mkCodeMem base imageBytes
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((Regs.set default .rdi (addr args.table)).set .rsi (addr args.query)).set .rdx (addr args.out)).set .rsp 0x10008 }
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
      · change ¬(Within 0x20038 0 p ∨ Within 0x22000 8 p); unfold Within; omega
      · change ¬Within 0x30000 8 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; bv_omega


end Lantern.X86_64.DbWord
