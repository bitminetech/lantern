import LanternReference.GetMaxPayloadGasLimit
import LanternReference.NodeColumnCount
import LanternModels.X86_64.lantern_node_column_countImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.NodeColumnCount

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeColumnCount Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 750000
set_option maxRecDepth 8192

private abbrev contract := spec


abbrev imageBytes := lantern_node_column_count.bytes0

abbrev stepBound (_ : Memory) (_ : Args) : Nat := 6*128+10

private def readHigh : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := 8}), 4⟩
private def atEnd : Instr := ⟨.jcc .e 13, 2⟩
private def predOp : Instr := ⟨.lea .q .rdx {base := some .rcx, disp := -1}, 4⟩
private def maskOp : Instr := ⟨.bin .and .q (.reg .rcx) (.reg .rdx), 3⟩
private def readKey : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rdi }), 3⟩
private def testKey : Instr := ⟨.bin .cmp .q (.reg .rcx) (.imm 0), 4⟩
private def bump : Instr := ⟨.bin .add .q (.reg .rax) (.imm 1), 4⟩
private def again : Instr := ⟨.jmp (.rel (-19)), 2⟩
private def publish : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax), 3⟩
private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

def program : List (Nat × Instr × List UInt8) :=
  [(0, zeroStatus, [0x31, 0xc0]),
   (2, readKey, [0x48, 0x8b, 0x0f]),
   (5, testKey, [0x48, 0x83, 0xf9, 0x00]),
   (9, atEnd, [0x74, 0x0d]),
   (11, predOp, [0x48, 0x8d, 0x51, 0xff]),
   (15, maskOp, [0x48, 0x21, 0xd1]),
   (18, bump, [0x48, 0x83, 0xc0, 0x01]),
   (22, again, [0xeb, 0xed]),
   (24, readHigh, [0x48, 0x8b, 0x4f, 0x08]),
   (28, testKey, [0x48, 0x83, 0xf9, 0x00]),
   (32, atEnd, [0x74, 0x0d]),
   (34, predOp, [0x48, 0x8d, 0x51, 0xff]),
   (38, maskOp, [0x48, 0x21, 0xd1]),
   (41, bump, [0x48, 0x83, 0xc0, 0x01]),
   (45, again, [0xeb, 0xed]),
   (47, publish, [0x48, 0x89, 0x06]),
   (50, zeroStatus, [0x31, 0xc0]),
   (52, returnInstr, [0xc3])]

theorem encodingMatches : (program).flatMap (·.2.2) = (imageBytes).data.toList := by decide

def instrAt (offset : Nat) : Option Instr :=
  ((program).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize : (imageBytes).size = 53 := by decide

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
  regs : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdx → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdx → t.regs.get g = s.regs.get g)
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
      (s.writeMem .q (s.regs.get .rsi) (s.regs.get .rax)).setRip (s.rip + 3) := by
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
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide)

private theorem unchanged {e : Env} {a : Args} {m : Memory} (he : Entry m a) {v : Nat}
    (q : Val) (hq : ¬Within a.out 8 q) : (output e a v).read q = e.cpu.mem.read q :=
  writeSize_q_unchanged _ _ _ he.outFits q hq

private theorem afterStore {e : Env} {a : Args} {m : Memory} (he : Entry m a)
    (ha : admitted e m a) (v : Nat) : bytesLoaded imageBytes e.base (output e a v) := by
  have hcode : bytesLoaded imageBytes e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  refine ⟨hcode.1,fun j => ⟨(hcode.2 j).1,?_⟩⟩
  have inCode : code e (e.base + addr j.val) := by
    unfold Lantern.Proofs.X86_64.Contract.code
    rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have : j.val < imageBytes.size := j.isLt; have := bodySize; omega)]
    exact j.isLt
  rw [unchanged he _ (fun hw => ha.2.dataApart _ hw inCode)]
  exact (hcode.2 j).2

private theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) (bytes : bytesLoaded imageBytes e.base s.mem)
    {op : Instr} (found : instrAt i = some op)
    (fits : i + op.len ≤ 53) (ht : t = step op s)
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
    (v i : Nat) (op : instrAt i = some returnInstr) (bound : i+1 ≤ 53)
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
    have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .rcx ∧ g ≠ .rdx := by
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (gf g hr.1).trans (p.regs g hr.2.1 hr.2.2.1 hr.2.2.2)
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

private theorem storeCount {e : Env} {a : Args} {m : Memory} (ha : admitted e m a)
    (i v : Nat) (s b : Cpu) (p : At e s i e.cpu.mem) (hb : b = step publish s)
    (val : s.regs.get .rax = addr v) :
    At e b (i+3) (output e a v) ∧ accessOf publish s = [⟨true,addr a.out,8⟩] := by
  have outArg : s.regs.get .rsi = addr a.out :=
    (p.regs .rsi (by decide) (by decide) (by decide)).trans (ha.2.argValues 1 (by simp [argsList]))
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
  exact ⟨h.same (len := 2) l pc m (fun x hx _ _ => g x hx) df (zeroFP h.live),v⟩


private def exitData (e : Env) (a : Args) : List DataAccess :=
  [⟨true,addr a.out,8⟩,⟨false,e.cpu.regs.get .rsp,8⟩]


private def endLog (e : Env) : Log :=
  [(e.base+47,publish),(e.base+50,zeroStatus),(e.base+52,returnInstr)]

private theorem finish {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (b : Cpu) (B : At e b 47 e.cpu.mem)
    (v : Nat) (val : b.regs.get .rax = addr v) :
    Runs e a b v (endLog e) (exitData e a) := by
  obtain ⟨c,hc⟩ : ∃ c, c = step publish b := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ : ∃ d, d = step zeroStatus c := ⟨_,rfl⟩
  obtain ⟨C,w⟩ := storeCount ha 47 v b c B hc val
  obtain ⟨D,z⟩ := zeroed C hd
  have last := done he ha v 52 rfl (by decide) d D z
  have clear := prepend ha C (C.memory.symm ▸ afterStore he ha v) rfl (by decide) hd
    rfl rfl rfl (items := []) rfl last
  exact prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl w clear

private theorem readStep {s : Cpu} (h : s.ms = none) :
    X86.step readKey s =
      (s.setReg .q .rcx (s.mem.readSize .q (s.regs.get .rdi))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,readKey,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]

private theorem readHighStep {s : Cpu} (h : s.ms = none) :
    X86.step readHigh s =
      (s.setReg .q .rcx (s.mem.readSize .q (s.regs.get .rdi+8))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,readHigh,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]

private theorem testKeyStep {s : Cpu} (h : s.ms = none) :
    X86.step testKey s =
      (s.setFlags (Flags.sub .q (s.regs.get .rcx)
        0 s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,testKey,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]

private theorem bumpStep {s b : Cpu} {e : Env} {i : Nat} (h : At e s i e.cpu.mem)
    (hb : b = step bump s) :
    At e b (i+4) e.cpu.mem ∧ b.regs.get .rax = s.regs.get .rax + 1 ∧ b.regs.get .rcx = s.regs.get .rcx := by
  have live : Live s := h.live
  rw [hb,bump,step_add_reg_op .q .rax false (.imm 1) live rfl]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ ?_ rfl,?_,rfl⟩
  · intro g hg _ _
    simp [hg, Ne.symm hg]
  · simp [Flags.add,Flags.fromResult]
  · simp [Cpu.getReg,Cpu.readOperand,Value.writeView_q,Flags.addResult]




private theorem predStep {s b : Cpu} {e : Env} {i : Nat} (h : At e s i e.cpu.mem)
    (hb : b = step predOp s) :
    At e b (i+4) e.cpu.mem ∧ b.regs.get .rdx = s.regs.get .rcx - 1 ∧
      b.regs.get .rcx = s.regs.get .rcx ∧ b.regs.get .rax = s.regs.get .rax := by
  have live : Live s := h.live
  rw [hb]
  refine ⟨h.same (t := step predOp s) (len := 4) ?_ ?_ ?_ ?_ ?_ ?_,?_,?_,?_⟩
  all_goals rw [predOp,step_lea .q .rdx _ live rfl]
  · exact h.live
  · intro g _ _ hg
    simp [hg, Ne.symm hg]
  · simp [floatingState]
  · simp [Ea.offset,Value.writeView_q,BitVec.sub_eq_add_neg]
  · simp
  · simp

private theorem maskStep {s b : Cpu} {e : Env} {i : Nat} (h : At e s i e.cpu.mem)
    (hb : b = step maskOp s) :
    At e b (i+3) e.cpu.mem ∧ b.regs.get .rcx = s.regs.get .rcx &&& s.regs.get .rdx ∧
      b.regs.get .rax = s.regs.get .rax := by
  have live : Live s := h.live
  rw [hb]
  refine ⟨h.same (t := step maskOp s) (len := 3) ?_ ?_ ?_ ?_ ?_ ?_,?_,?_⟩
  all_goals rw [maskOp,step_and_reg_reg .q .rcx .rdx live]
  · exact h.live
  · intro g _ hg _
    simp [hg, Ne.symm hg]
  · simp [Flags.logic,Flags.fromResult]
  · simp [floatingState]
  · simp [Value.writeView_q,getReg_q]
  · simp

private theorem back {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    {i : Nat} (hi : i = 5 ∨ i = 28) (ha : admitted e m a) (h : At e s (i+17) e.cpu.mem) (ht : t = step again s) :
    At e t i e.cpu.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-19) = e.base + addr i := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rcases hi with rfl|rfl <;> rfl
  have canon : canonical (s.rip + addr 2 + (-19)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨i,by rw [bodySize]; omega⟩).1
  have live : Live s := h.live
  rw [ht,again,step_jmp_rel (-19) live canon]
  refine ⟨⟨h.live,jump,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp


private theorem branch {e : Env} {m : Memory} {a : Args} {i : Nat}
    (hi : i = 5 ∨ i = 28) (ha : admitted e m a) {s b t : Cpu}
    (h : At e s i e.cpu.mem) (hb : b = step testKey s) (ht : t = step atEnd b) :
    At e b (i+4) e.cpu.mem ∧ At e t (if s.regs.get .rcx = 0 then i+19 else i+6) e.cpu.mem ∧
    t.regs = s.regs := by
  have B : At e b (i+4) e.cpu.mem := by
    rw [hb,testKeyStep h.live]
    exact h.same (len := 4) h.live rfl rfl (fun _ _ _ _ => rfl) rfl rfl
  have flag : Cc.e.eval b.flags = decide (s.regs.get .rcx = 0) := by
    rw [hb,testKeyStep h.live]
    exact cc_eq _ _ _
  have fall : b.rip + addr 2 = e.base + addr (i+6) := by
    rw [B.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have jump : b.rip + addr 2 + 13 = e.base + addr (i+19) := by
    rw [fall,BitVec.add_assoc];rcases hi with rfl|rfl <;> rfl
  have canon : canonical (b.rip + addr 2 + 13) = true := by
    rw [jump]
    exact ((loaded ha B).2 ⟨i+19,by rw [bodySize];omega⟩).1
  have eq : t = {b with rip := if s.regs.get .rcx = 0 then e.base+addr (i+19) else e.base+addr (i+6)} := by
    rw [ht,atEnd,step_jcc .e _ B.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨B,⟨B.live,?_,B.memory,B.regs,B.direction,?_⟩,?_⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact B.fp
  · rw [hb,testKeyStep h.live];rfl

def scan (e : Env) (i : Nat) : Nat → Log → Log
  | 0, tail => (e.base+addr i,testKey)::(e.base+addr (i+4),atEnd)::tail
  | n+1, tail => (e.base+addr i,testKey)::(e.base+addr (i+4),atEnd)::
      (e.base+addr (i+6),predOp)::(e.base+addr (i+10),maskOp)::
      (e.base+addr (i+13),bump)::(e.base+addr (i+17),again)::scan e i n tail

private theorem loop {e : Env} {m : Memory} {a : Args}
    (ha : admitted e m a) (i : Nat) (hi : i = 5 ∨ i = 28) (result : Nat)
    (tail : Log) (access : List DataAccess) (n : Nat) (v : Val) (hv : count v = n) (acc : Nat)
    (next : ∀ t, At e t (i+19) e.cpu.mem → t.regs.get .rax = addr (acc+n) → Runs e a t result tail access)
    (s : Cpu) (hs : At e s i e.cpu.mem) (reg : s.regs.get .rcx = v) (cnt : s.regs.get .rax = addr acc) :
    Runs e a s result (scan e i n tail) access := by
  induction n generalizing acc v s with
  | _ =>
    obtain ⟨b,hb⟩ : ∃ b, b = step testKey s := ⟨_,rfl⟩
    obtain ⟨u,hu⟩ : ∃ u, u = step atEnd b := ⟨_,rfl⟩
    obtain ⟨B,U,regs⟩ := branch hi ha hs hb hu
    rw [reg] at U
    rw [scan]
    refine prepend ha hs (loaded ha hs) (by rcases hi with rfl|rfl <;> rfl)
      (by rcases hi with rfl|rfl <;> decide) hb rfl rfl rfl (items := []) rfl ?_
    refine prepend ha B (loaded ha B) (by rcases hi with rfl|rfl <;> rfl)
      (by rcases hi with rfl|rfl <;> decide) hu rfl rfl rfl (items := []) rfl ?_
    first
    | have zero : v = 0 := EthLib.Base.BitVec.toNat_cpop_eq_zero_iff.mp hv
      rw [ite_eq_left zero] at U
      exact next u U (by rw [regs,cnt,Nat.add_zero])
    | rename_i n ih
      have nz : v ≠ 0 := fun h => Nat.succ_ne_zero n
        (hv.symm.trans (EthLib.Base.BitVec.toNat_cpop_eq_zero_iff.mpr h))
      rw [ite_eq_right nz] at U
      obtain ⟨c,hc⟩ : ∃ c, c = step predOp u := ⟨_,rfl⟩
      obtain ⟨d,hd⟩ : ∃ d, d = step maskOp c := ⟨_,rfl⟩
      obtain ⟨f,hf⟩ : ∃ f, f = step bump d := ⟨_,rfl⟩
      obtain ⟨t,ht⟩ : ∃ t, t = step again f := ⟨_,rfl⟩
      obtain ⟨C,pred,key,keepC⟩ := predStep U hc
      obtain ⟨D,mask,keepD⟩ := maskStep C hd
      obtain ⟨F,inc,keepF⟩ := bumpStep D hf
      obtain ⟨T,rest⟩ := back hi ha F ht
      have dec : count (v &&& (v-1)) = n := Nat.succ.inj ((clearOne v nz).trans hv)
      refine prepend ha U (loaded ha U) (by rcases hi with rfl|rfl <;> rfl)
        (by rcases hi with rfl|rfl <;> decide) hc rfl rfl rfl (items := []) rfl ?_
      refine prepend ha C (loaded ha C) (by rcases hi with rfl|rfl <;> rfl)
        (by rcases hi with rfl|rfl <;> decide) hd rfl rfl rfl (items := []) rfl ?_
      refine prepend ha D (loaded ha D) (by rcases hi with rfl|rfl <;> rfl)
        (by rcases hi with rfl|rfl <;> decide) hf rfl rfl rfl (items := []) rfl ?_
      refine prepend ha F (loaded ha F) (by rcases hi with rfl|rfl <;> rfl)
        (by rcases hi with rfl|rfl <;> decide) ht rfl rfl rfl (items := []) rfl ?_
      exact ih _ dec (acc+1) (by rw [show acc+1+n = acc+(n+1) by omega];exact next) t T
        (by rw [rest,keepF,mask,key,pred,regs,reg])
        (by rw [rest,inc,keepD,keepC,regs,cnt];exact (BitVec.ofNat_add ..).symm)

def trace (e : Env) (m : Memory) (a : Args) :=
  (e.base+addr 0,zeroStatus)::(e.base+addr 2,readKey)::
    scan e 5 (count (word m a.columns)) ((e.base+addr 24,readHigh)::
      scan e 28 (count (word m (a.columns+8))) (endLog e))

def accesses (e : Env) (_ : Memory) (a : Args) :=
  (⟨false,addr a.columns,8⟩ : DataAccess)::⟨false,addr (a.columns+8),8⟩::exitData e a

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e a e.cpu (ref m a) (trace e m a) (accesses e m a) := by
  have h : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ => rfl, ha.2.direction, rfl⟩
  obtain ⟨b,hb⟩ : ∃ b, b = step zeroStatus e.cpu := ⟨_,rfl⟩
  obtain ⟨B,zero⟩ := zeroed h hb
  obtain ⟨c,hc⟩ : ∃ c, c = step readKey b := ⟨_,rfl⟩
  have C : At e c 5 e.cpu.mem := by
    rw [hc,readStep B.live]
    refine B.same (len := 3) B.live rfl rfl ?_ rfl rfl
    intro g _ hg _
    cases g <;> first | exact (hg rfl).elim | rfl
  have row0 : b.regs.get .rdi = addr a.columns :=
    (B.regs .rdi (by decide) (by decide) (by decide)).trans (ha.2.argValues 0 (by simp [argsList]))
  have val0 : c.regs.get .rcx = word m a.columns := by
    rw [hc,readStep B.live,Cpu.setRip_regs,setReg_q_same,row0,B.memory,word_eq]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory he.first
  have keep0 : c.regs.get .rax = b.regs.get .rax := by rw [hc,readStep B.live];rfl
  have obs0 : accessOf readKey b = [⟨false,addr a.columns,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readKey,Ea.addr,Ea.offset,row0]
  refine prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl (items := []) rfl ?_
  refine prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl obs0 ?_
  refine loop ha 5 (by decide) _ _ _ _ _ rfl 0 ?_ c C val0 (keep0.trans zero)
  intro u U cnt
  rw [Nat.zero_add] at cnt
  obtain ⟨d,hd⟩ : ∃ d, d = step readHigh u := ⟨_,rfl⟩
  have D : At e d 28 e.cpu.mem := by
    rw [hd,readHighStep U.live]
    refine U.same (len := 4) U.live rfl rfl ?_ rfl rfl
    intro g _ hg _
    cases g <;> first | exact (hg rfl).elim | rfl
  have row1 : u.regs.get .rdi = addr a.columns :=
    (U.regs .rdi (by decide) (by decide) (by decide)).trans (ha.2.argValues 0 (by simp [argsList]))
  have val1 : d.regs.get .rcx = word m (a.columns+8) := by
    rw [hd,readHighStep U.live,Cpu.setRip_regs,setReg_q_same,row1,U.memory,word_eq]
    rw [show addr a.columns + 8 = addr (a.columns+8) from (BitVec.ofNat_add ..).symm]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory he.second
  have keep1 : d.regs.get .rax = u.regs.get .rax := by rw [hd,readHighStep U.live];rfl
  have obs1 : accessOf readHigh u = [⟨false,addr (a.columns+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readHigh,Ea.addr,Ea.offset,row1]
    exact (BitVec.ofNat_add ..).symm
  refine prepend ha U (loaded ha U) rfl (by decide) hd rfl rfl rfl obs1 ?_
  refine loop ha 28 (by decide) _ _ _ _ _ rfl _ ?_ d D val1 (keep1.trans cnt)
  intro f F val
  rw [← ref_eq] at val
  exact finish he ha f F _ val

private theorem writeAccess {a : Args} {m : Memory} (he : Entry m a) {q : Val}
    (hq : q ∈ (DataAccess.mk true (addr a.out) 8).addresses) : contract.writable m a q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  exact within_of_add he.outFits (List.mem_range.mp hj)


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
  simp only [accesses,exitData,List.mem_cons,List.not_mem_nil,or_false] at hraw
  rcases hraw with rfl|rfl|rfl|rfl
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact left (within_of_add he.first (List.mem_range.mp hj))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact right (within_of_add he.second (List.mem_range.mp hj))
  · rw [← hwrite];exact writeAccess he hp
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


private theorem scanSize (e : Env) (i n : Nat) (tail : Log) :
    (scan e i n tail).length = tail.length+6*n+2 := by
  induction n with
  | zero => simp [scan]
  | succ n ih => rw [scan];simp only [List.length_cons,ih];omega

private theorem lengthBound (e : Env) (m : Memory) (a : Args) : (trace e m a).length ≤ stepBound m a := by
    have hb := bound m a
    rw [ref_eq] at hb
    unfold trace
    rw [List.length_cons,List.length_cons,scanSize,List.length_cons,scanSize]
    simp only [endLog,List.length_cons,List.length_nil,stepBound]
    omega

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha

  have hrun := execution e m a he ha
  have len := lengthBound e m a
  have live : (trace e m a).map Prod.snd ≠ [] := by
    simp [trace]
  generalize trace e m a = tr at hrun len live
  obtain ⟨f,hr,hcl,hs,habi,mem,hacc,hc,hsp⟩ := hrun
  refine ⟨⟨f,project e f tr,⟨tr,hr,hcl,rfl⟩⟩,?_⟩
  intro f' run ⟨tr',hr',hcl',hrun'⟩
  obtain ⟨rfl,rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun']

  have holds : HoldsU64 f.mem.read a.out (ref m a) := by
    have h : ref m a < 2^64 := by have := bound m a; omega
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
    rw [stackExact hsp]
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
  simp only [stack, stackLow, Lantern.Proofs.X86_64.Contract.code, base, text, bound, sp]
  rfl


private theorem samePath {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a := by
  have lo := sameWord (m₂ := m₂) (fun q h => hm q (left h) (fun h => h)) he.first
  have hi := sameWord (m₂ := m₂) (fun q h => hm q (right h) (fun h => h)) he.second
  have aux (i n : Nat) (l : Log) : scan e₁ i n l = scan e₂ i n l := by
    induction n <;> simp_all only [scan,hp.1]
  simp only [trace,accesses,lo,hi,aux,endLog,exitData,hp.1,hp.2.2.2.2.2.1,and_self]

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

abbrev ControlTrace : Prop := Lantern.Reference.NodeColumnCount.ControlTrace machine controlExecution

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
  let args : Args := ⟨.mainnet, 0x20038, 0x30000⟩
  let mem : Mem := mkCodeMem base imageBytes
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((Regs.set default .rdi (addr args.columns)).set .rsi (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes).size, fetchAt (imageBytes) (instrAt) base, bytesLoaded (imageBytes) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | decide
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
      rcases hi with rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
      rcases h with rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes).size)
        rw [bodySize]; bv_omega
      · change ¬Within 0x20038 16 p; unfold Within; omega
      · change ¬Within 0x30000 8 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; bv_omega


end Lantern.X86_64.NodeColumnCount
