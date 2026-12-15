import LanternReference.NodeWindow
import LanternModels.X86_64.lantern_node_windowImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.NodeWindow

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeWindow Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 1500000


def imageBytes (p : Preset) := match p with
  | .mainnet => lantern_node_window.bytes0
  | .minimal => lantern_node_window.bytes1

abbrev stepBound (_ : Memory) (_ : Args) : Nat := 11

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private def readSlot : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rdi }), 3⟩
private def readLength : Instr := ⟨.mov .q (.reg .r9) (.mem { base := some .rsi }), 3⟩
private def readFork : Instr := ⟨.mov .q (.reg .rdx) (.mem { base := some .rdx }), 3⟩
private def shiftEpoch (p : Preset) : Instr := ⟨.shift .shr .q (.reg .r8) (.imm8 (BitVec.ofNat 8 (amount p))), 4⟩
private def reduceEpoch : Instr := ⟨.bin .sub .q (.reg .r8) (.reg .r9), 3⟩
private def clampZero : Instr := ⟨.cmov .b .q .r8 (.reg .rax), 4⟩
private def testEpoch : Instr := ⟨.bin .cmp .q (.reg .r8) (.reg .rdx), 3⟩
private def clampFork : Instr := ⟨.cmov .b .q .r8 (.reg .rdx), 4⟩
private def storeRoom : Instr := ⟨.mov .q (.mem { base := some .rcx }) (.reg .r8), 3⟩

def program (p : Preset) : List (Nat × Instr × List UInt8) :=
  [(0, readSlot, [0x4c, 0x8b, 0x07]),
   (3, readLength, [0x4c, 0x8b, 0x0e]),
   (6, readFork, [0x48, 0x8b, 0x12]),
   (9, zeroStatus, [0x31, 0xc0]),
   (11, shiftEpoch p, [0x49, 0xc1, 0xe8, UInt8.ofNat (amount p)]),
   (15, reduceEpoch, [0x4d, 0x29, 0xc8]),
   (18, clampZero, [0x4c, 0x0f, 0x42, 0xc0]),
   (22, testEpoch, [0x49, 0x39, 0xd0]),
   (25, clampFork, [0x4c, 0x0f, 0x42, 0xc2]),
   (29, storeRoom, [0x4c, 0x89, 0x01]),
   (32, returnInstr, [0xc3])]

theorem encodingMatches (p : Preset) : (program p).flatMap (·.2.2) = (imageBytes p).data.toList := by cases p <;> decide

def instrAt (p : Preset) (offset : Nat) : Option Instr :=
  ((program p).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize (p : Preset) : (imageBytes p).size = 33 := by cases p <;> decide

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
  regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdx → g ≠ .r8 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdx → g ≠ .r8 → t.regs.get g = s.regs.get g)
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
    {p : Preset} (h : Image e p) (hl : bytesLoaded (imageBytes p) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : (instrAt p) off = some i)
    (fits : off + i.len ≤ (imageBytes p).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded (imageBytes p) (instrAt p) e.base s off i hl pc hi fits (by have := bodySize p; omega)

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
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide)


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
  have inCode : code e (e.base + addr j.val) := by
    unfold code
    rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have : j.val < (imageBytes a.preset).size := j.isLt; have := bodySize a.preset; omega)]
    exact j.isLt
  rw [outside _ (fun hw => ha.2.dataApart _ (allow _ hw) inCode)]
  exact (codeOK.2 j).2

private theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) (bytes : bytesLoaded (imageBytes a.preset) e.base s.mem)
    {op : Instr} (found : instrAt a.preset i = some op)
    (fits : i + op.len ≤ 33) (ht : t = step op s)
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
    (i : Nat) (op : instrAt a.preset i = some returnInstr) (bound : i+1 ≤ 33)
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
    have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .r9 ∧ g ≠ .rdx ∧ g ≠ .r8 := by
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


private theorem readSlotStep {s : Cpu} (h : s.ms = none) :
    X86.step readSlot s = (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rdi))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,readSlot,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem readLengthStep {s : Cpu} (h : s.ms = none) :
    X86.step readLength s = (s.setReg .q .r9 (s.mem.readSize .q (s.regs.get .rsi))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,readLength,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem readForkStep {s : Cpu} (h : s.ms = none) :
    X86.step readFork s = (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rdx))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,readFork,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem reduceEpochStep {s : Cpu} (h : s.ms = none) :
    X86.step reduceEpoch s = ((s.setFlags (Flags.sub .q (s.regs.get .r8) (s.regs.get .r9) s.flags)).setReg .q .r8 (s.regs.get .r8 - s.regs.get .r9)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,reduceEpoch,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem testEpochStep {s : Cpu} (h : s.ms = none) :
    X86.step testEpoch s = (s.setFlags (Flags.sub .q (s.regs.get .r8) (s.regs.get .rdx) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,testEpoch,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem storeRoomStep {s : Cpu} (h : s.ms = none) :
    X86.step storeRoom s = (s.writeMem .q (s.regs.get .rcx) (s.regs.get .r8)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,storeRoom,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem clampZeroStep (s : Cpu) (h : Live s) :
    step clampZero s =
      (s.setReg .q .r8 (if Cc.eval .b s.flags then s.regs.get .rax else s.regs.get .r8)).setRip
        (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, clampZero, hlive, Op.lockIllegal, Cpu.readOperand, getReg_q]

private theorem clampForkStep (s : Cpu) (h : Live s) :
    step clampFork s =
      (s.setReg .q .r8 (if Cc.eval .b s.flags then s.regs.get .rdx else s.regs.get .r8)).setRip
        (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, clampFork, hlive, Op.lockIllegal, Cpu.readOperand, getReg_q]

def trace (e : Env) (p : Preset) : List (Val × Instr) := (program p).map fun x => (e.base + addr x.1, x.2.1)

def accesses (e : Env) (a : Args) : List DataAccess :=
  [⟨false, addr (a.slot + 0), 8⟩, ⟨false, addr (a.epochs + 0), 8⟩, ⟨false, addr (a.activation + 0), 8⟩, ⟨true, addr a.out, 8⟩,
   ⟨false, e.cpu.regs.get .rsp, 8⟩]

private theorem epochStep {s : Cpu} (p : Preset) (h : s.ms = none) :
    let b := step (shiftEpoch p) s
    b.ms = none ∧ b.rip = s.rip + 4 ∧ b.mem = s.mem ∧
    (∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g) ∧ b.flags.df = s.flags.df ∧
    floatingState b = floatingState s ∧ b.regs.get .r8 = s.regs.get .r8 >>> amount p := by
  intro b
  unfold b shiftEpoch
  rw [step_shift_reg_nonzero .shr .q .r8 _ (show Live s from h) (by cases p <;> decide)]
  refine ⟨h,rfl,rfl,?_,rfl,rfl,?_⟩
  · intro g hg;cases g <;> first | rfl | exact (hg rfl).elim
  · cases p <;> simp [amount,ComputeEpochAtSlot.log2SlotsPerEpoch,Value.writeView,trunc_q,getReg_q,
      Regs.get_set_same,show Flags.shiftCount .q 5#8 = 5 from rfl,show Flags.shiftCount .q 3#8 = 3 from rfl]

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e a.preset) (accesses e a) := by
  have h : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  have hcode : bytesLoaded (imageBytes a.preset) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  have slotArg : e.cpu.regs.get .rdi = addr a.slot := ha.2.argValues 0 (by simp [argsList])
  have epochsArg : e.cpu.regs.get .rsi = addr a.epochs := ha.2.argValues 1 (by simp [argsList])
  have activationArg : e.cpu.regs.get .rdx = addr a.activation := ha.2.argValues 2 (by simp [argsList])
  have outArg : e.cpu.regs.get .rcx = addr a.out := ha.2.argValues 3 (by simp [argsList])
  obtain ⟨b,hb⟩ : ∃ b, b = step readSlot e.cpu := ⟨_,rfl⟩
  obtain ⟨c,hc⟩ : ∃ c, c = step readLength b := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ : ∃ d, d = step readFork c := ⟨_,rfl⟩
  obtain ⟨f,hf⟩ : ∃ f, f = step zeroStatus d := ⟨_,rfl⟩
  obtain ⟨g,hg⟩ : ∃ g, g = step (shiftEpoch a.preset) f := ⟨_,rfl⟩
  obtain ⟨j,hj⟩ : ∃ j, j = step reduceEpoch g := ⟨_,rfl⟩
  obtain ⟨k,hk⟩ : ∃ k, k = step clampZero j := ⟨_,rfl⟩
  obtain ⟨l,hl⟩ : ∃ l, l = step testEpoch k := ⟨_,rfl⟩
  obtain ⟨t,ht⟩ : ∃ t, t = step clampFork l := ⟨_,rfl⟩
  obtain ⟨z,hz⟩ : ∃ z, z = step storeRoom t := ⟨_,rfl⟩
  have B : At e b 3 e.cpu.mem := by
    rw [hb,readSlotStep h.live]
    refine h.same (len := 3) h.live rfl rfl ?_ rfl rfl
    intro g _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim
  have C : At e c 6 e.cpu.mem := by
    rw [hc,readLengthStep B.live]
    refine B.same (len := 3) B.live rfl rfl ?_ rfl rfl
    intro g _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  have D : At e d 9 e.cpu.mem := by
    rw [hd,readForkStep C.live]
    refine C.same (len := 3) C.live rfl rfl ?_ rfl rfl
    intro g _ _ hg _
    cases g <;> first | rfl | exact (hg rfl).elim

  obtain ⟨F,zero⟩ := zeroed D hf
  obtain ⟨_,_,_,_,_,keep⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i34 d D.live
  have same (r : GPR) (ne : r ≠ .rax) : f.regs.get r = d.regs.get r := by rw [hf];exact keep r ne
  have G : At e g 15 e.cpu.mem := by
    rw [hg]
    obtain ⟨live,pc,mem,regs,df,fp,_⟩ := epochStep a.preset F.live
    exact F.same (len := 4) live pc mem (fun r _ _ _ ne => regs r ne) df fp
  have reg (r : GPR) (ne : r ≠ .r8) : g.regs.get r = f.regs.get r := by
    rw [hg]; exact (epochStep a.preset F.live).2.2.2.1 r ne
  have J : At e j 18 e.cpu.mem := by
    rw [hj,reduceEpochStep G.live]
    refine G.same (len := 3) G.live rfl rfl ?_ rfl rfl
    intro g _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim
  have K : At e k 22 e.cpu.mem := by
    rw [hk,clampZeroStep j J.live]
    refine J.same (len := 4) J.live rfl rfl ?_ rfl rfl
    intro g _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim

  have L : At e l 25 e.cpu.mem := by
    rw [hl,testEpochStep K.live]
    exact K.same (len := 3) K.live rfl rfl (fun _ _ _ _ _ => rfl) rfl rfl
  have T : At e t 29 e.cpu.mem := by
    rw [ht,clampForkStep l L.live]
    refine L.same (len := 4) L.live rfl rfl ?_ rfl rfl
    intro g _ _ _ hg
    cases g <;> first | rfl | exact (hg rfl).elim

  have lengthPtr : b.regs.get .rsi = addr a.epochs := by rw [hb,readSlotStep h.live];exact epochsArg
  have forkPtr : c.regs.get .rdx = addr a.activation := by
    rw [hc,readLengthStep B.live,hb,readSlotStep h.live];exact activationArg
  have dest : t.regs.get .rcx = addr a.out :=
    (T.regs .rcx (by decide) (by decide) (by decide) (by decide)).trans outArg
  have value : f.regs.get .r8 = addr (u64At m a.slot) := by
    rw [same _ (by decide),hd,readForkStep C.live,hc,readLengthStep B.live]
    change b.regs.get .r8 = _
    rw [hb,readSlotStep h.live,Cpu.setRip_regs,setReg_q_same,slotArg]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory he.slotFits
  have epochVal : g.regs.get .r8 = shifted m a := by
    rw [hg,(epochStep a.preset F.live).2.2.2.2.2.2,value];rfl
  have len : g.regs.get .r9 = addr (u64At m a.epochs) := by
    rw [reg _ (by decide),same _ (by decide),hd,readForkStep C.live]
    change c.regs.get .r9 = _
    rw [hc,readLengthStep B.live,Cpu.setRip_regs,setReg_q_same,lengthPtr,B.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory he.epochsFits
  have fork : k.regs.get .rdx = addr (u64At m a.activation) := by
    rw [hk,clampZeroStep _ J.live,hj,reduceEpochStep G.live]
    change g.regs.get .rdx = _
    rw [reg _ (by decide),same _ (by decide),hd,readForkStep C.live,Cpu.setRip_regs,setReg_q_same,forkPtr,C.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory he.activationFits
  have cut : k.regs.get .r8 = sat (shifted m a) (addr (u64At m a.epochs)) := by
    have z : j.regs.get .rax = 0 := by
      rw [hj,reduceEpochStep G.live]
      change g.regs.get .rax = _
      rw [reg _ (by decide),zero]
    rw [hk,clampZeroStep _ J.live,Cpu.setRip_regs,setReg_q_same,z]
    have flags : j.flags = Flags.sub .q (g.regs.get .r8) (g.regs.get .r9) g.flags := by rw [hj,reduceEpochStep G.live];rfl
    rw [flags,ccBelow,hj,reduceEpochStep G.live,Cpu.setRip_regs,setReg_q_same,epochVal,len]
    simp only [decide_eq_true_eq,BitVec.lt_def,sat]
  have resultVal : t.regs.get .r8 = pick m a := by
    rw [ht,clampForkStep _ L.live,Cpu.setRip_regs,setReg_q_same,hl,testEpochStep K.live]
    change (if Cc.b.eval (Flags.sub .q (k.regs.get .r8) (k.regs.get .rdx) k.flags) then
      k.regs.get .rdx else k.regs.get .r8) = _
    rw [ccBelow,cut,fork]
    simp only [decide_eq_true_eq,BitVec.lt_def,pick,larger]
  have ok : t.regs.get .rax = 0 := by
    rw [ht,clampForkStep _ L.live,hl,testEpochStep K.live,hk,clampZeroStep _ J.live,hj,reduceEpochStep G.live]
    change g.regs.get .rax = _
    rw [reg _ (by decide),zero]
  let val := (pick m a).toNat
  obtain ⟨bytes,w⟩ := write ha hcode a.out val he.outFits (pick m a).isLt (fun _ hq => hq)
  let written := e.cpu.mem.writeSize .q (addr a.out) (addr val)
  have Z : At e z 32 written := by
    rw [hz,storeRoomStep T.live]
    refine ⟨T.live,?_,?_,T.regs,T.direction,T.fp⟩
    · change t.rip + addr 3 = _
      rw [T.pc,BitVec.add_assoc,← BitVec.ofNat_add]
    · change t.mem.writeSize .q _ _ = _
      rw [T.memory,dest,resultVal]
      simp [written,val,addr]
  have w' : Write m a.out val written.read := by rw [← funext ha.2.memory];exact w
  have status : z.regs.get .rax = 0 := by rw [hz,storeRoomStep T.live];exact ok
  have last := done he ha 32 rfl (by decide) z Z bytes (by rw [status];exact post w')
  have o0 : accessOf readSlot e.cpu = [⟨false,addr a.slot,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readSlot,Ea.addr,Ea.offset,slotArg]
  have o3 : accessOf readLength b = [⟨false,addr a.epochs,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readLength,Ea.addr,Ea.offset,lengthPtr]
  have o6 : accessOf readFork c = [⟨false,addr a.activation,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readFork,Ea.addr,Ea.offset,forkPtr]
  have o29 : accessOf storeRoom t = [⟨true,addr a.out,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,storeRoom,Ea.addr,Ea.offset,dest]
  have rest29 := prepend ha T (loaded ha T) rfl (by decide) hz rfl rfl rfl o29 last
  have rest25 := prepend ha L (loaded ha L) rfl (by decide) ht rfl rfl rfl (items := []) rfl rest29
  have rest22 := prepend ha K (loaded ha K) rfl (by decide) hl rfl rfl rfl (items := []) rfl rest25
  have rest18 := prepend ha J (loaded ha J) rfl (by decide) hk rfl rfl rfl (items := []) rfl rest22
  have rest15 := prepend ha G (loaded ha G) rfl (by decide) hj rfl rfl rfl (items := []) rfl rest18
  have rest11 := prepend ha F (loaded ha F) rfl (by change 11+4 ≤ 33;decide) hg rfl rfl rfl (items := []) rfl rest15
  have rest9 := prepend ha D (loaded ha D) rfl (by decide) hf rfl rfl rfl (items := []) rfl rest11
  have rest6 := prepend ha C (loaded ha C) rfl (by decide) hd rfl rfl rfl o6 rest9
  have rest3 := prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl o3 rest6
  have rest0 := prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl o0 rest3
  exact rest0

private theorem fieldWithin {p n off i : Nat} (hf : Fits p n) (ho : off + 8 ≤ n) (hi : i < 8) :
    Within p n (addr (p + off) + addr i) := by
  have hin : off + i < n := by omega
  simpa only [← BitVec.ofNat_add, Nat.add_assoc] using within_of_add hf hin

private theorem writeAccess {a : Args} {m : Memory} (he : Entry m a) {q : Val}
    (hq : q ∈ (DataAccess.mk true (addr a.out) 8).addresses) : spec.writable m a q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  exact within_of_add he.outFits (List.mem_range.mp hj)

private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e a.preset) (he : Entry m a) (hacc : accessList obs = accesses e a)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then spec.writable m a q else spec.readable m a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hraw := (List.mem_filter.mp hx).1
  clear hx hq
  simp only [accesses, List.mem_cons, List.not_mem_nil, or_false] at hraw
  rcases hraw with rfl | rfl | rfl | rfl | rfl
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact Or.inl (fieldWithin he.slotFits (by decide : 0 + 8 ≤ 8) (List.mem_range.mp hj))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact Or.inr (Or.inl (fieldWithin he.epochsFits (by decide : 0 + 8 ≤ 8) (List.mem_range.mp hj)))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact Or.inr (Or.inr (fieldWithin he.activationFits (by decide : 0 + 8 ≤ 8) (List.mem_range.mp hj)))
  · rw [← hwrite]; exact writeAccess he hp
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

theorem equal : spec.Equal .x86_64 stepBound (machine) := by
  intro e m a he ha
  obtain ⟨f, hr, hcl, hs, habi, hacc, hc, hsp⟩ := execution e m a he ha
  refine ⟨⟨f, project e f (trace e a.preset), ⟨trace e a.preset, hr, hcl, rfl⟩⟩, ?_⟩
  intro f' run ⟨tr', hr', hcl', hrun⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun]
  refine ⟨{ result := hs.1
            writes := fun q hq => Or.inl (dataAllowed ha.1 he hacc true q hq)
            reads := fun q hq => Or.inl (dataAllowed ha.1 he hacc false q hq)
            unchanged := fun q hq _ _ => hs.2 q hq
            rollback := fun h _ _ => (h hs.1.1).elim
            noFailedEffects := fun _ => rfl
            calls := by change ∀ _, _ ∈ calls e _ → _; rw [hc]; simp
            effects := rfl
            stack := by change stackUse e _ ≤ 8; rw [stackExact hsp (by simp [trace, program, observe])]
                        exact Nat.le_refl _
            steps := Nat.le_refl _ }, habi⟩

private theorem sameData {e₁ e₂ : Env} {l₁ l₂ : List (Cpu × Instr)}
    (hpub : SamePublic e₁ e₂) (hacc : accessList l₁ = accessList l₂) (w : Bool) :
    dataBytes e₁ w l₁ = dataBytes e₂ w l₂ := by
  obtain ⟨base, text, _, bound, _, sp, _⟩ := hpub
  unfold dataBytes
  rw [hacc]
  simp only [stack, stackLow, code, base, text, bound, sp]
  rfl

theorem publicTrace : spec.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub _ hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _, _, hacc₁, hc₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨q₂, hw₂, hcl₂, _, _, hacc₂, hc₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨l₁, hr₁, hclose₁, hp₁⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, hp₂⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  have accessesEq : accesses e₁ a = accesses e₂ a := by
    simp only [accesses, hpub.2.2.2.2.2.1]
  have heq := hacc₁.trans (accessesEq.trans hacc₂.symm)
  rw [hp₁, hp₂]
  exact ⟨sameData hpub heq false, sameData hpub heq true, hc₁.trans hc₂.symm, rfl, rfl⟩

def controlExecution (e : Env) (f : Cpu) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ l, Run e.fetch e.cpu l f ∧ closes 0 l = true ∧ pcs = l.map Prod.fst

abbrev ControlTrace : Prop := Lantern.Reference.NodeWindow.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub _ hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨q₂, hw₂, hcl₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨l₁, hr₁, hclose₁, rfl⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, rfl⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  simp only [trace, hpub.1]

set_option maxHeartbeats 7000000 in
theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000
  let args : Args := ⟨.mainnet, 0x20038, 0x20080, 0x200c0, 0x30000⟩
  let mem : Mem := mkCodeMem base (imageBytes .mainnet)
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((((Regs.set default .rdi (addr args.slot)).set .rsi (addr args.epochs)).set .rdx
      (addr args.activation)).set .rcx (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .mainnet).size, fetchAt (imageBytes .mainnet) (instrAt .mainnet) base, bytesLoaded (imageBytes .mainnet) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | decide | (decide +kernel)
  have hload : bytesLoaded (imageBytes .mainnet) base mem := by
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
      · change ¬((p - 0x1000#64).toNat < (imageBytes .mainnet).size)
        rw [bodySize]; bv_omega
      · change ¬(Within 0x20038 8 p ∨ Within 0x20080 8 p ∨ Within 0x200c0 8 p)
        unfold Within
        omega
      · change ¬Within 0x30000 8 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes .mainnet).size)
      rw [bodySize]; bv_omega

end Lantern.X86_64.NodeWindow
