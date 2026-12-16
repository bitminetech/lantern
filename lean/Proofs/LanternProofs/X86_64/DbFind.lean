import LanternProofs.X86_64.lantern_trie_hp.Steps
import LanternReference.DbFind
import LanternModels.X86_64.lantern_db_findImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.DbFind

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.DbFind Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 750000
set_option maxRecDepth 8192

private abbrev contract := spec


abbrev imageBytes := lantern_db_find.bytes0

abbrev stepBound (_ : Memory) (a : Args) : Nat := 23*a.count+12



private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private def i0 : Instr := ⟨.mov .q (.reg .r11) (.mem { base := some .rdi, disp := 40 }), 4⟩
private def i4 : Instr := ⟨.bin .add .q (.reg .r11) (.reg .rdi), 4⟩
private def i8 : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rdi, disp := 48 }), 3⟩
private def i11 : Instr := ⟨.mov .q (.reg .r8) (.reg .rcx), 3⟩
private def i14 : Instr := ⟨.bin .sub .q (.reg .r8) (.imm (1)), 4⟩
private def i18 : Instr := ⟨.bin .add .q (.reg .rdi) (.mem { base := some .rdi, disp := 24 }), 4⟩
private def i22 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rsi, disp := 0 }), 3⟩
private def i25 : Instr := ⟨.bin .and .q (.reg .rax) (.reg .r8), 3⟩
private def i28 : Instr := ⟨.mov .q (.reg .r9) (.mem { base := some .r11, index := some .rax, scale := .s8 }), 4⟩
private def i32 : Instr := ⟨.bin .test .q (.reg .r9) (.reg .r9), 3⟩
private def i35 : Instr := ⟨.jcc .e (74), 2⟩
private def i37 : Instr := ⟨.bin .sub .q (.reg .r9) (.imm (1)), 4⟩
private def i41 : Instr := ⟨.imulr .q .r9 (.reg .r9) (some 104), 4⟩
private def i45 : Instr := ⟨.bin .add .q (.reg .r9) (.reg .rdi), 3⟩
private def i48 : Instr := ⟨.mov .q (.reg .r10) (.mem { base := some .r9, disp := 0 }), 3⟩
private def i51 : Instr := ⟨.bin .cmp .q (.reg .r10) (.mem { base := some .rsi, disp := 0 }), 3⟩
private def i54 : Instr := ⟨.jcc .ne (40), 2⟩
private def i56 : Instr := ⟨.mov .q (.reg .r10) (.mem { base := some .r9, disp := 8 }), 4⟩
private def i60 : Instr := ⟨.bin .cmp .q (.reg .r10) (.mem { base := some .rsi, disp := 8 }), 4⟩
private def i64 : Instr := ⟨.jcc .ne (30), 2⟩
private def i66 : Instr := ⟨.mov .q (.reg .r10) (.mem { base := some .r9, disp := 16 }), 4⟩
private def i70 : Instr := ⟨.bin .cmp .q (.reg .r10) (.mem { base := some .rsi, disp := 16 }), 4⟩
private def i74 : Instr := ⟨.jcc .ne (20), 2⟩
private def i76 : Instr := ⟨.mov .q (.reg .r10) (.mem { base := some .r9, disp := 24 }), 4⟩
private def i80 : Instr := ⟨.bin .cmp .q (.reg .r10) (.mem { base := some .rsi, disp := 24 }), 4⟩
private def i84 : Instr := ⟨.jcc .ne (10), 2⟩
private def i86 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .r11, index := some .rax, scale := .s8 }), 4⟩
private def i90 : Instr := ⟨.bin .sub .q (.reg .rax) (.imm (1)), 4⟩
private def i94 : Instr := ⟨.jmp (.rel (22)), 2⟩
private def i96 : Instr := ⟨.bin .sub .q (.reg .rcx) (.imm (1)), 4⟩
private def i100 : Instr := ⟨.jcc .e (9), 2⟩
private def i102 : Instr := ⟨.bin .add .q (.reg .rax) (.imm (1)), 4⟩
private abbrev i106 := i25
private def i109 : Instr := ⟨.jmp (.rel (-83)), 2⟩
private def i111 : Instr := ⟨.mov .q (.reg .rax) (.imm (-1)), 7⟩
private def publish : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.reg .rax), 3⟩

def program : List (Nat × Instr × List UInt8) :=
  [(0, i0, [0x4c, 0x8b, 0x5f, 0x28]),
   (4, i4, [0x49, 0x01, 0xfb, 0x48]),
   (8, i8, [0x8b, 0x4f, 0x30]),
   (11, i11, [0x49, 0x89, 0xc8]),
   (14, i14, [0x49, 0x83, 0xe8, 0x01]),
   (18, i18, [0x48, 0x03, 0x7f, 0x18]),
   (22, i22, [0x48, 0x8b, 0x06]),
   (25, i25, [0x4c, 0x21, 0xc0]),
   (28, i28, [0x4d, 0x8b, 0x0c, 0xc3]),
   (32, i32, [0x4d, 0x85, 0xc9]),
   (35, i35, [0x74, 0x4a]),
   (37, i37, [0x49, 0x83, 0xe9, 0x01]),
   (41, i41, [0x4d, 0x6b, 0xc9, 0x68]),
   (45, i45, [0x49, 0x01, 0xf9]),
   (48, i48, [0x4d, 0x8b, 0x11]),
   (51, i51, [0x4c, 0x3b, 0x16]),
   (54, i54, [0x75, 0x28]),
   (56, i56, [0x4d, 0x8b, 0x51, 0x08]),
   (60, i60, [0x4c, 0x3b, 0x56, 0x08]),
   (64, i64, [0x75, 0x1e]),
   (66, i66, [0x4d, 0x8b, 0x51, 0x10]),
   (70, i70, [0x4c, 0x3b, 0x56, 0x10]),
   (74, i74, [0x75, 0x14]),
   (76, i76, [0x4d, 0x8b, 0x51, 0x18]),
   (80, i80, [0x4c, 0x3b, 0x56, 0x18]),
   (84, i84, [0x75, 0x0a]),
   (86, i86, [0x49, 0x8b, 0x04, 0xc3]),
   (90, i90, [0x48, 0x83, 0xe8, 0x01]),
   (94, i94, [0xeb, 0x16]),
   (96, i96, [0x48, 0x83, 0xe9, 0x01]),
   (100, i100, [0x74, 0x09]),
   (102, i102, [0x48, 0x83, 0xc0, 0x01]),
   (106, i106, [0x4c, 0x21, 0xc0]),
   (109, i109, [0xeb, 0xad]),
   (111, i111, [0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff]),
   (118, publish, [0x48, 0x89, 0x02]),
   (121, zeroStatus, [0x31, 0xc0]),
   (123, returnInstr, [0xc3])]

theorem encodingMatches : (program).flatMap (·.2.2) = (imageBytes).data.toList := by decide

def instrAt (offset : Nat) : Option Instr :=
  ((program).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize : (imageBytes).size = 124 := by decide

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
  regs : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdi → g ≠ .r8 → g ≠ .r9 → g ≠ .r10 → g ≠ .r11 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdi → g ≠ .r8 → g ≠ .r9 → g ≠ .r10 → g ≠ .r11 → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd he8 h9 h10 h11 => (regs g hg hc hd he8 h9 h10 h11).trans (h.regs g hg hc hd he8 h9 h10 h11),
    direction.trans h.direction, fp.trans h.fp⟩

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
def output (e : Env) (a : Args) (v : Nat) :=
  e.cpu.mem.writeSize .q (addr a.out) (addr v)

def Runs (e : Env) (a : Args) (s : Cpu) (v : Nat) (tr : Log) (acc : List DataAccess) : Prop :=
  ∃ f, Run e.fetch s tr f ∧ closes 0 tr = true ∧ (f.regs.get .rax).toNat = Status.OK ∧
    f.ms = none ∧ machine.returned e f ∧ f.mem = output e a v ∧ accessList (observe s (tr.map Prod.snd)) = acc ∧
    calls e (observe s (tr.map Prod.snd)) = [] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp)

private theorem loaded {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) :
    bytesLoaded imageBytes e.base s.mem := by
  rw [h.memory, ← ha.1.loaded]
  exact ha.2.loaded

private theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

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
    (fits : i + op.len ≤ 124) (ht : t = step op s)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    {items : List DataAccess} (acc : accessOf op s = items)
    {n : Nat} {rest : Log} {remaining : List DataAccess}
    (tail : Runs e a t n rest remaining) :
    Runs e a s n ((e.base+addr i,op)::rest) (items ++ remaining) := by
  obtain ⟨f,walk,closed,status,live,abi,frame,data,callsTail,sp⟩ := tail
  have obs : observe s (((e.base+addr i,op)::rest).map Prod.snd) =
      (s,op)::observe t (rest.map Prod.snd) := by
    rw [ht]; rfl
  refine ⟨f,?_,?_,status,live,abi,frame,?_,?_,?_⟩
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
    (v i : Nat) (op : instrAt i = some returnInstr) (bound : i+1 ≤ 124)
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
  obtain ⟨lf,mf,pcf,dff,spf,gf⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 s p.live can
  have preserved : Returned e f := by
    refine ⟨pcf.trans mem,spf.trans (congrArg (· + 8) p.sp),?_,dff.trans p.direction⟩
    intro g hg
    simp [sysvCalleeSaved] at hg
    have nr : g ≠ .rsp := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine (gf g nr).trans ?_
    apply p.regs <;> rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have post : (f.regs.get .rax).toNat = Status.OK :=
    congrArg BitVec.toNat ((gf .rax (by decide)).trans zero)
  refine ⟨f,?_,rfl,post,lf,⟨preserved,(returnFP p.live can).trans p.fp⟩,mf.trans p.memory,?_,rfl,?_⟩
  · rw [← p.pc]
    exact .step p.live (encodedFetch ha.1 (p.memory.symm ▸ afterStore he ha v) p.pc op
      (by rw [bodySize]; exact bound)) (.nil _)
  · rw [← p.sp]; rfl
  · intro x hx
    change x ∈ [(s,returnInstr)] at hx
    rw [List.mem_singleton.mp hx]
    exact p.sp

private theorem i0Step {s : Cpu} (h : s.ms = none) :
    X86.step i0 s =
      (s.setReg .q .r11 ((s.mem.readSize .q (s.regs.get .rdi + addr 40)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i4Step {s : Cpu} (h : s.ms = none) :
    X86.step i4 s =
      ((s.setFlags (Flags.add .q (s.regs.get .r11) (s.regs.get .rdi) s.flags)).setReg .q .r11 (s.regs.get .r11 + s.regs.get .rdi)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i4,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i8Step {s : Cpu} (h : s.ms = none) :
    X86.step i8 s =
      (s.setReg .q .rcx ((s.mem.readSize .q (s.regs.get .rdi + addr 48)))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i8,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i11Step {s : Cpu} (h : s.ms = none) :
    X86.step i11 s =
      (s.setReg .q .r8 (s.regs.get .rcx)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i11,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i14Step {s : Cpu} (h : s.ms = none) :
    X86.step i14 s =
      ((s.setFlags (Flags.sub .q (s.regs.get .r8) (1#64) s.flags)).setReg .q .r8 (s.regs.get .r8 - 1#64)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i14,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i18Step {s : Cpu} (h : s.ms = none) :
    X86.step i18 s =
      ((s.setFlags (Flags.add .q (s.regs.get .rdi) ((s.mem.readSize .q (s.regs.get .rdi + addr 24))) s.flags)).setReg .q .rdi (s.regs.get .rdi + (s.mem.readSize .q (s.regs.get .rdi + addr 24)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i18,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i22Step {s : Cpu} (h : s.ms = none) :
    X86.step i22 s =
      (s.setReg .q .rax ((s.mem.readSize .q (s.regs.get .rsi + addr 0)))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i22,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i25Step {s : Cpu} (h : s.ms = none) :
    X86.step i25 s =
      ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rax &&& s.regs.get .r8) s.undefBit.1 s.flags)).setReg .q .rax (s.regs.get .rax &&& s.regs.get .r8)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i25,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i28Step {s : Cpu} (h : s.ms = none) :
    X86.step i28 s =
      (s.setReg .q .r9 ((s.mem.readSize .q (s.regs.get .r11 + s.regs.get .rax * 8)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i28,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i37Step {s : Cpu} (h : s.ms = none) :
    X86.step i37 s =
      ((s.setFlags (Flags.sub .q (s.regs.get .r9) (1#64) s.flags)).setReg .q .r9 (s.regs.get .r9 - 1#64)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i37,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i45Step {s : Cpu} (h : s.ms = none) :
    X86.step i45 s =
      ((s.setFlags (Flags.add .q (s.regs.get .r9) (s.regs.get .rdi) s.flags)).setReg .q .r9 (s.regs.get .r9 + s.regs.get .rdi)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i45,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i48Step {s : Cpu} (h : s.ms = none) :
    X86.step i48 s =
      (s.setReg .q .r10 ((s.mem.readSize .q (s.regs.get .r9 + addr 0)))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i48,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i56Step {s : Cpu} (h : s.ms = none) :
    X86.step i56 s =
      (s.setReg .q .r10 ((s.mem.readSize .q (s.regs.get .r9 + addr 8)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i56,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i66Step {s : Cpu} (h : s.ms = none) :
    X86.step i66 s =
      (s.setReg .q .r10 ((s.mem.readSize .q (s.regs.get .r9 + addr 16)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i66,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i76Step {s : Cpu} (h : s.ms = none) :
    X86.step i76 s =
      (s.setReg .q .r10 ((s.mem.readSize .q (s.regs.get .r9 + addr 24)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i76,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i86Step {s : Cpu} (h : s.ms = none) :
    X86.step i86 s =
      (s.setReg .q .rax ((s.mem.readSize .q (s.regs.get .r11 + s.regs.get .rax * 8)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i86,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i90Step {s : Cpu} (h : s.ms = none) :
    X86.step i90 s =
      ((s.setFlags (Flags.sub .q (s.regs.get .rax) (1#64) s.flags)).setReg .q .rax (s.regs.get .rax - 1#64)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i90,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i96Step {s : Cpu} (h : s.ms = none) :
    X86.step i96 s =
      ((s.setFlags (Flags.sub .q (s.regs.get .rcx) (1#64) s.flags)).setReg .q .rcx (s.regs.get .rcx - 1#64)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i96,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i102Step {s : Cpu} (h : s.ms = none) :
    X86.step i102 s =
      ((s.setFlags (Flags.add .q (s.regs.get .rax) (1#64) s.flags)).setReg .q .rax (s.regs.get .rax + 1#64)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i102,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i111Step {s : Cpu} (h : s.ms = none) :
    X86.step i111 s =
      (s.setReg .q .rax ((-1#64))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i111,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem zeroStatusStep {s : Cpu} (h : s.ms = none) :
    X86.step zeroStatus s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,zeroStatus,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl


open Lantern.Proofs.X86_64.lantern_trie_hp
  (byCount byCountR dynamicRStep dynamicStep readCount readCountR shifted shrStep)

private theorem testStep {s : Cpu} (h : s.ms = none) :
    X86.step i32 s =
      (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r9) s.undefBit.1 s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i32,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,trunc_q]

private theorem i51Step {s : Cpu} (h : s.ms = none) :
    X86.step i51 s =
      (s.setFlags (Flags.sub .q (s.regs.get .r10) (s.mem.readSize .q (s.regs.get .rsi + addr 0)) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i51,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,trunc_q]
  <;> rfl

private theorem i60Step {s : Cpu} (h : s.ms = none) :
    X86.step i60 s =
      (s.setFlags (Flags.sub .q (s.regs.get .r10) (s.mem.readSize .q (s.regs.get .rsi + addr 8)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i60,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,trunc_q]
  <;> rfl

private theorem i70Step {s : Cpu} (h : s.ms = none) :
    X86.step i70 s =
      (s.setFlags (Flags.sub .q (s.regs.get .r10) (s.mem.readSize .q (s.regs.get .rsi + addr 16)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i70,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,trunc_q]
  <;> rfl

private theorem i80Step {s : Cpu} (h : s.ms = none) :
    X86.step i80 s =
      (s.setFlags (Flags.sub .q (s.regs.get .r10) (s.mem.readSize .q (s.regs.get .rsi + addr 24)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i80,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,trunc_q]
  <;> rfl

private theorem i0Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i0 s) :
    At e b (i+4) mem ∧ b.regs.get .r11 = ((s.mem.readSize .q (s.regs.get .rdi + addr 40))) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i0Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h11 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i4Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i4 s) :
    At e b (i+4) mem ∧ b.regs.get .r11 = (s.regs.get .r11 + s.regs.get .rdi) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i4Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h11 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i8Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i8 s) :
    At e b (i+3) mem ∧ b.regs.get .rcx = ((s.mem.readSize .q (s.regs.get .rdi + addr 48))) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i8Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (hc rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i11Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i11 s) :
    At e b (i+3) mem ∧ b.regs.get .r8 = (s.regs.get .rcx) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i11Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h8 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i14Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i14 s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = (s.regs.get .r8 - 1#64) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i14Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h8 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i18Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i18 s) :
    At e b (i+4) mem ∧ b.regs.get .rdi = (s.regs.get .rdi + (s.mem.readSize .q (s.regs.get .rdi + addr 24))) ∧
      ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  rw [hb,i18Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (hd rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i22Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i22 s) :
    At e b (i+3) mem ∧ b.regs.get .rax = ((s.mem.readSize .q (s.regs.get .rsi + addr 0))) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i22Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (ha rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i25Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i25 s) :
    At e b (i+3) mem ∧ b.regs.get .rax = (s.regs.get .rax &&& s.regs.get .r8) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i25Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (ha rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i28Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i28 s) :
    At e b (i+4) mem ∧ b.regs.get .r9 = ((s.mem.readSize .q (s.regs.get .r11 + s.regs.get .rax * 8))) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i28Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h9 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i32Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i32 s) :
    At e b (i+3) mem ∧ Cc.eval .e b.flags = decide (s.regs.get .r9 = 0#64) ∧ b.regs = s.regs := by
  rw [hb,testStep h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  simp [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero]
  exact Bool.eq_iff_iff.mpr (by simp)

private theorem i37Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i37 s) :
    At e b (i+4) mem ∧ b.regs.get .r9 = (s.regs.get .r9 - 1#64) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i37Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h9 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i45Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i45 s) :
    At e b (i+3) mem ∧ b.regs.get .r9 = (s.regs.get .r9 + s.regs.get .rdi) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i45Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h9 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i48Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i48 s) :
    At e b (i+3) mem ∧ b.regs.get .r10 = ((s.mem.readSize .q (s.regs.get .r9 + addr 0))) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i48Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h10 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i51Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i51 s) :
    At e b (i+3) mem ∧ Cc.eval .ne b.flags = decide (s.regs.get .r10 ≠ s.mem.readSize .q (s.regs.get .rsi + addr 0)) ∧ b.regs = s.regs := by
  rw [hb,i51Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  change (!Cc.e.eval (Flags.sub .q _ _ _)) = _
  simp [cc_eq]

private theorem i56Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i56 s) :
    At e b (i+4) mem ∧ b.regs.get .r10 = ((s.mem.readSize .q (s.regs.get .r9 + addr 8))) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i56Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h10 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i60Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i60 s) :
    At e b (i+4) mem ∧ Cc.eval .ne b.flags = decide (s.regs.get .r10 ≠ s.mem.readSize .q (s.regs.get .rsi + addr 8)) ∧ b.regs = s.regs := by
  rw [hb,i60Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  change (!Cc.e.eval (Flags.sub .q _ _ _)) = _
  simp [cc_eq]

private theorem i66Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i66 s) :
    At e b (i+4) mem ∧ b.regs.get .r10 = ((s.mem.readSize .q (s.regs.get .r9 + addr 16))) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i66Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h10 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i70Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i70 s) :
    At e b (i+4) mem ∧ Cc.eval .ne b.flags = decide (s.regs.get .r10 ≠ s.mem.readSize .q (s.regs.get .rsi + addr 16)) ∧ b.regs = s.regs := by
  rw [hb,i70Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  change (!Cc.e.eval (Flags.sub .q _ _ _)) = _
  simp [cc_eq]

private theorem i76Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i76 s) :
    At e b (i+4) mem ∧ b.regs.get .r10 = ((s.mem.readSize .q (s.regs.get .r9 + addr 24))) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i76Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (h10 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i80Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i80 s) :
    At e b (i+4) mem ∧ Cc.eval .ne b.flags = decide (s.regs.get .r10 ≠ s.mem.readSize .q (s.regs.get .rsi + addr 24)) ∧ b.regs = s.regs := by
  rw [hb,i80Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  change (!Cc.e.eval (Flags.sub .q _ _ _)) = _
  simp [cc_eq]

private theorem i86Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i86 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = ((s.mem.readSize .q (s.regs.get .r11 + s.regs.get .rax * 8))) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i86Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (ha rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i90Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i90 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.regs.get .rax - 1#64) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i90Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (ha rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i96Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i96 s) :
    At e b (i+4) mem ∧ b.regs.get .rcx = (s.regs.get .rcx - 1#64) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i96Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (hc rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i102Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i102 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.regs.get .rax + 1#64) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i102Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (ha rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i111Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i111 s) :
    At e b (i+7) mem ∧ b.regs.get .rax = ((-1#64)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i111Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (ha rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem zeroStatusWrite {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = (0) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,zeroStatusStep h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hc hd h8 h9 h10 h11
    cases g <;> first | rfl | exact (ha rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem setFlag {e : Env} {a : Args} {m : Memory} (_ha : admitted e m a)
    (i v : Nat) (s b : Cpu) (p : At e s i e.cpu.mem) (hb : b = step publish s)
    (outArg : s.regs.get .rdx = addr a.out) (val : s.regs.get .rax = addr v) :
    At e b (i+3) (output e a v) ∧ accessOf publish s = [⟨true,addr a.out,8⟩] := by
  rw [hb,storeStep p.live]
  refine ⟨⟨p.live,?_,?_,p.regs,p.direction,p.fp⟩,?_⟩
  · change s.rip + addr 3 = _
    rw [p.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  · change s.mem.writeSize .q _ _ = _
    rw [p.memory,outArg,val]; rfl
  · simp [accessOf,dataAccesses,operandAccess,publish,Ea.addr,Ea.offset,outArg]

private def exitData (e : Env) (a : Args) : List DataAccess :=
  [⟨true,addr a.out,8⟩,⟨false,e.cpu.regs.get .rsp,8⟩]


private def endLog (e : Env) : Log :=
  [(e.base+118,publish),(e.base+121,zeroStatus),(e.base+123,returnInstr)]

private theorem finish {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (b : Cpu) (B : At e b 118 e.cpu.mem)
    (out : b.regs.get .rdx = addr a.out) (v : Nat) (val : b.regs.get .rax = addr v) :
    Runs e a b v (endLog e) (exitData e a) := by
  obtain ⟨c,hc⟩ : ∃ c, c = step publish b := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ : ∃ d, d = step zeroStatus c := ⟨_,rfl⟩
  obtain ⟨C,w⟩ := setFlag ha 118 v b c B hc out val
  obtain ⟨D,z,_⟩ := zeroStatusWrite C hd
  have last := done he ha v 123 rfl (by decide) d D z
  have clear := prepend ha C (C.memory.symm ▸ afterStore he ha v) rfl (by decide) hd
    rfl rfl rfl (items := []) rfl last
  exact prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl w clear

private theorem jump35 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 35 e.cpu.mem) (ht : t = step i35 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .e s.flags = decide P) :
    At e t (if P then 111 else 37) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 37 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (74) = e.base + addr 111 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (74)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨111,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 111 else e.base+addr 37} := by
    rw [ht,i35,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump54 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 54 e.cpu.mem) (ht : t = step i54 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 96 else 56) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 56 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (40) = e.base + addr 96 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (40)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨96,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 96 else e.base+addr 56} := by
    rw [ht,i54,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump64 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 64 e.cpu.mem) (ht : t = step i64 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 96 else 66) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 66 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (30) = e.base + addr 96 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (30)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨96,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 96 else e.base+addr 66} := by
    rw [ht,i64,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump74 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 74 e.cpu.mem) (ht : t = step i74 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 96 else 76) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 76 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (20) = e.base + addr 96 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (20)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨96,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 96 else e.base+addr 76} := by
    rw [ht,i74,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump84 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 84 e.cpu.mem) (ht : t = step i84 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 96 else 86) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 86 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (10) = e.base + addr 96 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (10)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨96,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 96 else e.base+addr 86} := by
    rw [ht,i84,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump94 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 94 e.cpu.mem) (ht : t = step i94 s) :
    At e t 118 e.cpu.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (22) = e.base + addr 118 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (22)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨118,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,i94,step_jmp_rel (22) live canon]
  refine ⟨⟨h.live,jump,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp


private theorem jump100 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 100 e.cpu.mem) (ht : t = step i100 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .e s.flags = decide P) :
    At e t (if P then 111 else 102) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 102 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (9) = e.base + addr 111 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (9)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨111,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 111 else e.base+addr 102} := by
    rw [ht,i100,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump109 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 109 e.cpu.mem) (ht : t = step i109 s) :
    At e t 28 e.cpu.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-83) = e.base + addr 28 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-83)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨28,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,i109,step_jmp_rel (-83) live canon]
  refine ⟨⟨h.live,jump,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp



private theorem outPtr {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) : s.regs.get .rdx = addr a.out :=
  (h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    (ha.2.argValues 2 (by simp [argsList]))

private theorem queryPtr {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) : s.regs.get .rsi = addr a.query :=
  (h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    (ha.2.argValues 1 (by simp [argsList]))

private theorem mulExact (x y : Val) : (Value.imulPair .q x y).1 = x*y := by
  let z := Value.sval .q x * Value.sval .q y
  change BitVec.ofNat 64 ((z % (2^128 : Int)).toNat % 2^64) = _
  have mod64 (x : Val) : Value.sval .q x % 2^64 = (x.toNat : Int) := by
    have h := x.isLt
    simp only [Value.sval,uval_q,Size.bits]
    split <;> omega
  have h : (z % (2^128 : Int)).toNat % 2^64 = (x.toNat * y.toNat) % 2^64 := by
    apply Int.ofNat_inj.mp
    rw [Int.natCast_emod,Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)),Int.natCast_emod,
      Int.natCast_mul,Int.natCast_pow,show ((2 : Nat) : Int) = 2 from rfl,Int.emod_emod_of_dvd _ (by decide : (2:Int)^64 ∣ 2^128)]
    unfold z
    rw [Int.mul_emod (Value.sval .q x),mod64,mod64]
  rw [h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat,BitVec.toNat_mul,Nat.mod_mod]
private theorem i41Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i41 s) :
    At e b (i+4) mem ∧ b.regs.get .r9 = s.regs.get .r9 * 104 ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i41,step_imulr .q .r9 _ (some 104) (show Live s from h.live) rfl rfl]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Cpu.readOperand,getReg_q,Value.writeView,Regs.get_set_same,mulExact,trunc_q]
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


def pathAdvance (e : Env) (_a : Args) (n : Nat) (tail : Log) :=
  (e.base+addr 96,i96) :: (e.base+addr 100,i100) :: (if n = 0 then (e.base+addr 111,i111) :: endLog e else (e.base+addr 102,i102) :: (e.base+addr 106,i106) :: (e.base+addr 109,i109) ::
      tail)

def pathTest3 (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : Log) :=
  (e.base+addr 76,i76) :: (e.base+addr 80,i80) :: (e.base+addr 84,i84) ::
      (if u64At m (rowBase m a i+24) = u64At m (a.query+24) then (e.base+addr 86,i86) :: (e.base+addr 90,i90) :: (e.base+addr 94,i94) ::
      endLog e else tail)

def pathTest2 (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : Log) :=
  (e.base+addr 66,i66) :: (e.base+addr 70,i70) :: (e.base+addr 74,i74) ::
      (if u64At m (rowBase m a i+16) = u64At m (a.query+16) then pathTest3 e m a i tail else tail)

def pathTest1 (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : Log) :=
  (e.base+addr 56,i56) :: (e.base+addr 60,i60) :: (e.base+addr 64,i64) ::
      (if u64At m (rowBase m a i+8) = u64At m (a.query+8) then pathTest2 e m a i tail else tail)

def pathTest0 (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : Log) :=
  (e.base+addr 37,i37) :: (e.base+addr 41,i41) :: (e.base+addr 45,i45) ::
      (e.base+addr 48,i48) :: (e.base+addr 51,i51) :: (e.base+addr 54,i54) ::
      (if u64At m (rowBase m a i+0) = u64At m (a.query+0) then pathTest1 e m a i tail else tail)

def path (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → Log
  | _, 0 => (e.base+addr 111,i111) :: endLog e
  | i, n+1 => (e.base+addr 28,i28) :: (e.base+addr 32,i32) :: (e.base+addr 35,i35) ::
      (if stored m a i = 0 then (e.base+addr 111,i111) :: endLog e else
      pathTest0 e m a i (pathAdvance e a n (path e m a ((i+1)%a.count) n)))

def trace (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  (e.base+addr 0,i0) :: (e.base+addr 4,i4) :: (e.base+addr 8,i8) ::
      (e.base+addr 11,i11) :: (e.base+addr 14,i14) :: (e.base+addr 18,i18) ::
      (e.base+addr 22,i22) :: (e.base+addr 25,i25) :: path e m a (start m a) a.count


def itemsAdvance (e : Env) (a : Args) (n : Nat) (tail : List DataAccess) :=
  (if n = 0 then exitData e a else tail)

def itemsTest3 (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List DataAccess) :=
  ⟨false,addr (rowBase m a i+24),8⟩ :: ⟨false,addr (a.query+24),8⟩ :: (if u64At m (rowBase m a i+24) = u64At m (a.query+24) then ⟨false,addr (bucket a i),8⟩ :: exitData e a else tail)

def itemsTest2 (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List DataAccess) :=
  ⟨false,addr (rowBase m a i+16),8⟩ :: ⟨false,addr (a.query+16),8⟩ :: (if u64At m (rowBase m a i+16) = u64At m (a.query+16) then itemsTest3 e m a i tail else tail)

def itemsTest1 (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List DataAccess) :=
  ⟨false,addr (rowBase m a i+8),8⟩ :: ⟨false,addr (a.query+8),8⟩ :: (if u64At m (rowBase m a i+8) = u64At m (a.query+8) then itemsTest2 e m a i tail else tail)

def itemsTest0 (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List DataAccess) :=
  ⟨false,addr (rowBase m a i+0),8⟩ :: ⟨false,addr (a.query+0),8⟩ :: (if u64At m (rowBase m a i+0) = u64At m (a.query+0) then itemsTest1 e m a i tail else tail)

def items (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List DataAccess
  | _, 0 => exitData e a
  | i, n+1 => ⟨false,addr (bucket a i),8⟩ :: (if stored m a i = 0 then exitData e a else
      itemsTest0 e m a i (itemsAdvance e a n (items e m a ((i+1)%a.count) n)))

def accesses (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  ⟨false,addr (a.table+40),8⟩ :: ⟨false,addr (a.table+48),8⟩ :: ⟨false,addr (a.table+24),8⟩ ::
      ⟨false,addr (a.query+0),8⟩ :: items e m a (start m a) a.count

private theorem miss {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s111 : Cpu) (H111 : At e s111 111 e.cpu.mem) :
    Runs e a s111 missing ((e.base+addr 111,i111) :: endLog e) (exitData e a) := by
  obtain ⟨s118,eq111⟩ : ∃ b, b = step i111 s111 := ⟨_,rfl⟩
  obtain ⟨H118,set111,keep111⟩ := i111Write H111 eq111
  have val111 : s118.regs.get .rax = addr missing := by
    rw [set111]
    <;> rfl
  have tail := finish he ha s118 H118 (outPtr ha H118) missing val111
  have run111 := prepend ha H111 (loaded ha H111) (op := i111) rfl (by decide) eq111 rfl rfl rfl (items := []) rfl tail
  exact run111


private def Chain (e : Env) (m : Memory) (a : Args) (i n : Nat) : Prop :=
  ∀ s, At e s 28 e.cpu.mem → s.regs.get .rax = addr i → s.regs.get .rcx = addr (n+1) →
    s.regs.get .r8 = addr a.count - 1 → s.regs.get .r11 = addr (a.table+a.roots) →
    s.regs.get .rdi = addr (a.table+a.slots) →
    Runs e a s (search m a i (n+1)) (path e m a i (n+1)) (items e m a i (n+1))

private theorem found {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) (i : Nat) (lt : i < a.count) (nz : stored m a i ≠ 0)
    (s86 : Cpu) (H86 : At e s86 86 e.cpu.mem) (ix : s86.regs.get .rax = addr i)
    (roots : s86.regs.get .r11 = addr (a.table+a.roots)) :
    Runs e a s86 (index m a i) ((e.base+addr 86,i86) :: (e.base+addr 90,i90) :: (e.base+addr 94,i94) ::
      endLog e) (⟨false,addr (bucket a i),8⟩ :: exitData e a) := by
  obtain ⟨s90,eq86⟩ : ∃ b, b = step i86 s86 := ⟨_,rfl⟩
  obtain ⟨H90,set86,keep86⟩ := i86Write H86 eq86
  have ptr86 : s86.regs.get .r11 + s86.regs.get .rax * 8 = addr (bucket a i) := by
    rw [roots,ix,show addr i * 8 = addr (i*8) from (BitVec.ofNat_mul ..).symm,← BitVec.ofNat_add] <;> rfl
  have read86 : s86.mem.readSize .q (s86.regs.get .r11 + s86.regs.get .rax * 8) = addr (u64At m (bucket a i)) := by
    rw [ptr86,H86.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (bucket a i) 8 by
      have hfit := he.tableFit;unfold Fits at hfit ⊢;unfold bucket;have := fitBucket he lt;omega)
  have obs86 : accessOf i86 s86 = [⟨false,addr (bucket a i),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i86,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
    simpa [addr] using ptr86
  have val86 : s90.regs.get .rax = addr (stored m a i) := by
    rw [set86,read86]
    <;> rfl
  obtain ⟨s94,eq90⟩ : ∃ b, b = step i90 s90 := ⟨_,rfl⟩
  obtain ⟨H94,set90,keep90⟩ := i90Write H90 eq90
  have val90 : s94.regs.get .rax = addr (index m a i) := by
    rw [set90,val86]
    exact indexSub _ _ _ nz
    <;> rfl
  obtain ⟨sExit,eq94⟩ : ∃ b, b = step i94 s94 := ⟨_,rfl⟩
  obtain ⟨HExit,regs94⟩ := jump94 ha H94 eq94
  have tail := finish he ha _ HExit (outPtr ha HExit) (index m a i) (by rw [regs94,val90])
  have run94 := prepend ha H94 (loaded ha H94) (op := i94) rfl (by decide) eq94 rfl rfl rfl (items := []) rfl tail
  have run90 := prepend ha H90 (loaded ha H90) (op := i90) rfl (by decide) eq90 rfl rfl rfl (items := []) rfl run94
  have run86 := prepend ha H86 (loaded ha H86) (op := i86) rfl (by decide) eq86 rfl rfl rfl obs86 run90
  exact run86

private theorem inspect3 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) (i n v : Nat)
    (log : Log) (data : List DataAccess) (lt : i < a.count) (nz : stored m a i ≠ 0)
    (reject : ∀ t, At e t 96 e.cpu.mem → t.regs.get .rax = addr i → t.regs.get .rcx = addr (n+1) →
      t.regs.get .r8 = addr a.count - 1 → t.regs.get .r11 = addr (a.table+a.roots) →
      t.regs.get .rdi = addr (a.table+a.slots) → Runs e a t v log data)
    (s76 : Cpu) (H76 : At e s76 76 e.cpu.mem)
    (ix : s76.regs.get .rax = addr i) (left : s76.regs.get .rcx = addr (n+1))
    (cnt : s76.regs.get .r8 = addr a.count - 1) (roots : s76.regs.get .r11 = addr (a.table+a.roots))
    (slots : s76.regs.get .rdi = addr (a.table+a.slots))
    (row : s76.regs.get .r9 = addr (rowBase m a i)) :
    Runs e a s76 (if u64At m (rowBase m a i+24) = u64At m (a.query+24) then index m a i else v)
      (pathTest3 e m a i log) (itemsTest3 e m a i data) := by
  obtain ⟨s80,eq76⟩ : ∃ b, b = step i76 s76 := ⟨_,rfl⟩
  obtain ⟨H80,set76,keep76⟩ := i76Write H76 eq76
  have ptr76 : s76.regs.get .r9 + addr 24 = addr (rowBase m a i+24) := by
    rw [row,← BitVec.ofNat_add] <;> rfl
  have read76 : s76.mem.readSize .q (s76.regs.get .r9 + addr 24) = addr (u64At m (rowBase m a i+24)) := by
    rw [ptr76,H76.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (rowBase m a i+24) 8 by
      have hfit := he.tableFit;unfold Fits at hfit ⊢;unfold rowBase slot;have := fitRow he lt nz;omega)
  have obs76 : accessOf i76 s76 = [⟨false,addr (rowBase m a i+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i76,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
    simpa [addr] using ptr76
  have val76 : s80.regs.get .r10 = addr (u64At m (rowBase m a i+24)) := by
    rw [set76,read76]
    <;> rfl
  obtain ⟨s84,eq80⟩ : ∃ b, b = step i80 s80 := ⟨_,rfl⟩
  obtain ⟨H84,set80,regs80⟩ := i80Write H80 eq80
  have ptr80 : s80.regs.get .rsi + addr 24 = addr (a.query+24) := by
    rw [queryPtr ha H80,← BitVec.ofNat_add] <;> rfl
  have read80 : s80.mem.readSize .q (s80.regs.get .rsi + addr 24) = addr (u64At m (a.query+24)) := by
    rw [ptr80,H80.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.query+24) 8 by
      have := he.queryFit;unfold Fits at this ⊢;omega)
  have obs80 : accessOf i80 s80 = [⟨false,addr (a.query+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i80,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
    simpa [addr] using ptr80
  obtain ⟨s86,eq84⟩ : ∃ b, b = step i84 s84 := ⟨_,rfl⟩
  obtain ⟨H86,regs84⟩ := jump84 ha H84 eq84 (¬(u64At m (rowBase m a i+24) = u64At m (a.query+24))) (by
    rw [set80,val76,read80]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,ne_eq,← BitVec.toNat_inj,word])
  unfold pathTest3 itemsTest3
  by_cases ok : u64At m (rowBase m a i+24) = u64At m (a.query+24)
  · rw [ite_eq_right (fun h => h ok)] at H86
    simp only [ok,true_and, ite_true]
    have tail := found he ha i lt nz _ H86 (by rw [regs84,regs80,keep76 .rax (by decide),ix]) (by rw [regs84,regs80,keep76 .r11 (by decide),roots])
    have run84 := prepend ha H84 (loaded ha H84) (op := i84) rfl (by decide) eq84 rfl rfl rfl (items := []) rfl tail
    have run80 := prepend ha H80 (loaded ha H80) (op := i80) rfl (by decide) eq80 rfl rfl rfl obs80 run84
    have run76 := prepend ha H76 (loaded ha H76) (op := i76) rfl (by decide) eq76 rfl rfl rfl obs76 run80
    exact run76

  · rw [ite_eq_left ok] at H86
    simp only [ok,false_and, ite_false]
    have tail := reject _ H86
      (by rw [regs84,regs80,keep76 .rax (by decide),ix])
      (by rw [regs84,regs80,keep76 .rcx (by decide),left])
      (by rw [regs84,regs80,keep76 .r8 (by decide),cnt])
      (by rw [regs84,regs80,keep76 .r11 (by decide),roots])
      (by rw [regs84,regs80,keep76 .rdi (by decide),slots])
    have run84 := prepend ha H84 (loaded ha H84) (op := i84) rfl (by decide) eq84 rfl rfl rfl (items := []) rfl tail
    have run80 := prepend ha H80 (loaded ha H80) (op := i80) rfl (by decide) eq80 rfl rfl rfl obs80 run84
    have run76 := prepend ha H76 (loaded ha H76) (op := i76) rfl (by decide) eq76 rfl rfl rfl obs76 run80
    exact run76

private theorem inspect2 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) (i n v : Nat)
    (log : Log) (data : List DataAccess) (lt : i < a.count) (nz : stored m a i ≠ 0)
    (reject : ∀ t, At e t 96 e.cpu.mem → t.regs.get .rax = addr i → t.regs.get .rcx = addr (n+1) →
      t.regs.get .r8 = addr a.count - 1 → t.regs.get .r11 = addr (a.table+a.roots) →
      t.regs.get .rdi = addr (a.table+a.slots) → Runs e a t v log data)
    (s66 : Cpu) (H66 : At e s66 66 e.cpu.mem)
    (ix : s66.regs.get .rax = addr i) (left : s66.regs.get .rcx = addr (n+1))
    (cnt : s66.regs.get .r8 = addr a.count - 1) (roots : s66.regs.get .r11 = addr (a.table+a.roots))
    (slots : s66.regs.get .rdi = addr (a.table+a.slots))
    (row : s66.regs.get .r9 = addr (rowBase m a i)) :
    Runs e a s66 (if u64At m (rowBase m a i+16) = u64At m (a.query+16) ∧ u64At m (rowBase m a i+24) = u64At m (a.query+24) then index m a i else v)
      (pathTest2 e m a i log) (itemsTest2 e m a i data) := by
  obtain ⟨s70,eq66⟩ : ∃ b, b = step i66 s66 := ⟨_,rfl⟩
  obtain ⟨H70,set66,keep66⟩ := i66Write H66 eq66
  have ptr66 : s66.regs.get .r9 + addr 16 = addr (rowBase m a i+16) := by
    rw [row,← BitVec.ofNat_add] <;> rfl
  have read66 : s66.mem.readSize .q (s66.regs.get .r9 + addr 16) = addr (u64At m (rowBase m a i+16)) := by
    rw [ptr66,H66.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (rowBase m a i+16) 8 by
      have hfit := he.tableFit;unfold Fits at hfit ⊢;unfold rowBase slot;have := fitRow he lt nz;omega)
  have obs66 : accessOf i66 s66 = [⟨false,addr (rowBase m a i+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i66,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
    simpa [addr] using ptr66
  have val66 : s70.regs.get .r10 = addr (u64At m (rowBase m a i+16)) := by
    rw [set66,read66]
    <;> rfl
  obtain ⟨s74,eq70⟩ : ∃ b, b = step i70 s70 := ⟨_,rfl⟩
  obtain ⟨H74,set70,regs70⟩ := i70Write H70 eq70
  have ptr70 : s70.regs.get .rsi + addr 16 = addr (a.query+16) := by
    rw [queryPtr ha H70,← BitVec.ofNat_add] <;> rfl
  have read70 : s70.mem.readSize .q (s70.regs.get .rsi + addr 16) = addr (u64At m (a.query+16)) := by
    rw [ptr70,H70.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.query+16) 8 by
      have := he.queryFit;unfold Fits at this ⊢;omega)
  have obs70 : accessOf i70 s70 = [⟨false,addr (a.query+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i70,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
    simpa [addr] using ptr70
  obtain ⟨s76,eq74⟩ : ∃ b, b = step i74 s74 := ⟨_,rfl⟩
  obtain ⟨H76,regs74⟩ := jump74 ha H74 eq74 (¬(u64At m (rowBase m a i+16) = u64At m (a.query+16))) (by
    rw [set70,val66,read70]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,ne_eq,← BitVec.toNat_inj,word])
  unfold pathTest2 itemsTest2
  by_cases ok : u64At m (rowBase m a i+16) = u64At m (a.query+16)
  · rw [ite_eq_right (fun h => h ok)] at H76
    simp only [ok,true_and, ite_true]
    have tail := inspect3 he ha i n v log data lt nz reject _ H76
      (by rw [regs74,regs70,keep66 .rax (by decide),ix])
      (by rw [regs74,regs70,keep66 .rcx (by decide),left])
      (by rw [regs74,regs70,keep66 .r8 (by decide),cnt])
      (by rw [regs74,regs70,keep66 .r11 (by decide),roots])
      (by rw [regs74,regs70,keep66 .rdi (by decide),slots])
      (by rw [regs74,regs70,keep66 .r9 (by decide),row])
    have run74 := prepend ha H74 (loaded ha H74) (op := i74) rfl (by decide) eq74 rfl rfl rfl (items := []) rfl tail
    have run70 := prepend ha H70 (loaded ha H70) (op := i70) rfl (by decide) eq70 rfl rfl rfl obs70 run74
    have run66 := prepend ha H66 (loaded ha H66) (op := i66) rfl (by decide) eq66 rfl rfl rfl obs66 run70
    exact run66

  · rw [ite_eq_left ok] at H76
    simp only [ok,false_and, ite_false]
    have tail := reject _ H76
      (by rw [regs74,regs70,keep66 .rax (by decide),ix])
      (by rw [regs74,regs70,keep66 .rcx (by decide),left])
      (by rw [regs74,regs70,keep66 .r8 (by decide),cnt])
      (by rw [regs74,regs70,keep66 .r11 (by decide),roots])
      (by rw [regs74,regs70,keep66 .rdi (by decide),slots])
    have run74 := prepend ha H74 (loaded ha H74) (op := i74) rfl (by decide) eq74 rfl rfl rfl (items := []) rfl tail
    have run70 := prepend ha H70 (loaded ha H70) (op := i70) rfl (by decide) eq70 rfl rfl rfl obs70 run74
    have run66 := prepend ha H66 (loaded ha H66) (op := i66) rfl (by decide) eq66 rfl rfl rfl obs66 run70
    exact run66

private theorem inspect1 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) (i n v : Nat)
    (log : Log) (data : List DataAccess) (lt : i < a.count) (nz : stored m a i ≠ 0)
    (reject : ∀ t, At e t 96 e.cpu.mem → t.regs.get .rax = addr i → t.regs.get .rcx = addr (n+1) →
      t.regs.get .r8 = addr a.count - 1 → t.regs.get .r11 = addr (a.table+a.roots) →
      t.regs.get .rdi = addr (a.table+a.slots) → Runs e a t v log data)
    (s56 : Cpu) (H56 : At e s56 56 e.cpu.mem)
    (ix : s56.regs.get .rax = addr i) (left : s56.regs.get .rcx = addr (n+1))
    (cnt : s56.regs.get .r8 = addr a.count - 1) (roots : s56.regs.get .r11 = addr (a.table+a.roots))
    (slots : s56.regs.get .rdi = addr (a.table+a.slots))
    (row : s56.regs.get .r9 = addr (rowBase m a i)) :
    Runs e a s56 (if u64At m (rowBase m a i+8) = u64At m (a.query+8) ∧ u64At m (rowBase m a i+16) = u64At m (a.query+16) ∧ u64At m (rowBase m a i+24) = u64At m (a.query+24) then index m a i else v)
      (pathTest1 e m a i log) (itemsTest1 e m a i data) := by
  obtain ⟨s60,eq56⟩ : ∃ b, b = step i56 s56 := ⟨_,rfl⟩
  obtain ⟨H60,set56,keep56⟩ := i56Write H56 eq56
  have ptr56 : s56.regs.get .r9 + addr 8 = addr (rowBase m a i+8) := by
    rw [row,← BitVec.ofNat_add] <;> rfl
  have read56 : s56.mem.readSize .q (s56.regs.get .r9 + addr 8) = addr (u64At m (rowBase m a i+8)) := by
    rw [ptr56,H56.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (rowBase m a i+8) 8 by
      have hfit := he.tableFit;unfold Fits at hfit ⊢;unfold rowBase slot;have := fitRow he lt nz;omega)
  have obs56 : accessOf i56 s56 = [⟨false,addr (rowBase m a i+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i56,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
    simpa [addr] using ptr56
  have val56 : s60.regs.get .r10 = addr (u64At m (rowBase m a i+8)) := by
    rw [set56,read56]
    <;> rfl
  obtain ⟨s64,eq60⟩ : ∃ b, b = step i60 s60 := ⟨_,rfl⟩
  obtain ⟨H64,set60,regs60⟩ := i60Write H60 eq60
  have ptr60 : s60.regs.get .rsi + addr 8 = addr (a.query+8) := by
    rw [queryPtr ha H60,← BitVec.ofNat_add] <;> rfl
  have read60 : s60.mem.readSize .q (s60.regs.get .rsi + addr 8) = addr (u64At m (a.query+8)) := by
    rw [ptr60,H60.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.query+8) 8 by
      have := he.queryFit;unfold Fits at this ⊢;omega)
  have obs60 : accessOf i60 s60 = [⟨false,addr (a.query+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i60,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
    simpa [addr] using ptr60
  obtain ⟨s66,eq64⟩ : ∃ b, b = step i64 s64 := ⟨_,rfl⟩
  obtain ⟨H66,regs64⟩ := jump64 ha H64 eq64 (¬(u64At m (rowBase m a i+8) = u64At m (a.query+8))) (by
    rw [set60,val56,read60]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,ne_eq,← BitVec.toNat_inj,word])
  unfold pathTest1 itemsTest1
  by_cases ok : u64At m (rowBase m a i+8) = u64At m (a.query+8)
  · rw [ite_eq_right (fun h => h ok)] at H66
    simp only [ok,true_and, ite_true]
    have tail := inspect2 he ha i n v log data lt nz reject _ H66
      (by rw [regs64,regs60,keep56 .rax (by decide),ix])
      (by rw [regs64,regs60,keep56 .rcx (by decide),left])
      (by rw [regs64,regs60,keep56 .r8 (by decide),cnt])
      (by rw [regs64,regs60,keep56 .r11 (by decide),roots])
      (by rw [regs64,regs60,keep56 .rdi (by decide),slots])
      (by rw [regs64,regs60,keep56 .r9 (by decide),row])
    have run64 := prepend ha H64 (loaded ha H64) (op := i64) rfl (by decide) eq64 rfl rfl rfl (items := []) rfl tail
    have run60 := prepend ha H60 (loaded ha H60) (op := i60) rfl (by decide) eq60 rfl rfl rfl obs60 run64
    have run56 := prepend ha H56 (loaded ha H56) (op := i56) rfl (by decide) eq56 rfl rfl rfl obs56 run60
    exact run56

  · rw [ite_eq_left ok] at H66
    simp only [ok,false_and, ite_false]
    have tail := reject _ H66
      (by rw [regs64,regs60,keep56 .rax (by decide),ix])
      (by rw [regs64,regs60,keep56 .rcx (by decide),left])
      (by rw [regs64,regs60,keep56 .r8 (by decide),cnt])
      (by rw [regs64,regs60,keep56 .r11 (by decide),roots])
      (by rw [regs64,regs60,keep56 .rdi (by decide),slots])
    have run64 := prepend ha H64 (loaded ha H64) (op := i64) rfl (by decide) eq64 rfl rfl rfl (items := []) rfl tail
    have run60 := prepend ha H60 (loaded ha H60) (op := i60) rfl (by decide) eq60 rfl rfl rfl obs60 run64
    have run56 := prepend ha H56 (loaded ha H56) (op := i56) rfl (by decide) eq56 rfl rfl rfl obs56 run60
    exact run56

private theorem inspect0 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) (i n v : Nat)
    (log : Log) (data : List DataAccess) (lt : i < a.count) (nz : stored m a i ≠ 0)
    (reject : ∀ t, At e t 96 e.cpu.mem → t.regs.get .rax = addr i → t.regs.get .rcx = addr (n+1) →
      t.regs.get .r8 = addr a.count - 1 → t.regs.get .r11 = addr (a.table+a.roots) →
      t.regs.get .rdi = addr (a.table+a.slots) → Runs e a t v log data)
    (s37 : Cpu) (H37 : At e s37 37 e.cpu.mem)
    (ix : s37.regs.get .rax = addr i) (left : s37.regs.get .rcx = addr (n+1))
    (cnt : s37.regs.get .r8 = addr a.count - 1) (roots : s37.regs.get .r11 = addr (a.table+a.roots))
    (slots : s37.regs.get .rdi = addr (a.table+a.slots)) (row : s37.regs.get .r9 = addr (stored m a i)) :
    Runs e a s37 (if u64At m (rowBase m a i+0) = u64At m (a.query+0) ∧ u64At m (rowBase m a i+8) = u64At m (a.query+8) ∧ u64At m (rowBase m a i+16) = u64At m (a.query+16) ∧ u64At m (rowBase m a i+24) = u64At m (a.query+24) then index m a i else v)
      (pathTest0 e m a i log) (itemsTest0 e m a i data) := by
  obtain ⟨s41,eq37⟩ : ∃ b, b = step i37 s37 := ⟨_,rfl⟩
  obtain ⟨H41,set37,keep37⟩ := i37Write H37 eq37
  have val37 : s41.regs.get .r9 = addr (index m a i) := by
    rw [set37,row]
    exact indexSub _ _ _ nz
    <;> rfl
  obtain ⟨s45,eq41⟩ : ∃ b, b = step i41 s41 := ⟨_,rfl⟩
  obtain ⟨H45,set41,keep41⟩ := i41Write H41 eq41
  have val41 : s45.regs.get .r9 = addr (index m a i*104) := by
    rw [set41]
    rw [val37]; exact (BitVec.ofNat_mul ..).symm
    <;> rfl
  obtain ⟨s48,eq45⟩ : ∃ b, b = step i45 s45 := ⟨_,rfl⟩
  obtain ⟨H48,set45,keep45⟩ := i45Write H45 eq45
  have val45 : s48.regs.get .r9 = addr (rowBase m a i) := by
    rw [set45,val41]
    rw [keep41 .rdi (by decide),keep37 .rdi (by decide),slots,rowBase,slot,BitVec.add_comm,← BitVec.ofNat_add]
    <;> rfl
  obtain ⟨s51,eq48⟩ : ∃ b, b = step i48 s48 := ⟨_,rfl⟩
  obtain ⟨H51,set48,keep48⟩ := i48Write H48 eq48
  have ptr48 : s48.regs.get .r9 + addr 0 = addr (rowBase m a i+0) := by
    rw [val45,← BitVec.ofNat_add] <;> rfl
  have read48 : s48.mem.readSize .q (s48.regs.get .r9 + addr 0) = addr (u64At m (rowBase m a i+0)) := by
    rw [ptr48,H48.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (rowBase m a i+0) 8 by
      have hfit := he.tableFit;unfold Fits at hfit ⊢;unfold rowBase slot;have := fitRow he lt nz;omega)
  have obs48 : accessOf i48 s48 = [⟨false,addr (rowBase m a i+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i48,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
    simpa [addr] using ptr48
  have val48 : s51.regs.get .r10 = addr (u64At m (rowBase m a i+0)) := by
    rw [set48,read48]
    <;> rfl
  obtain ⟨s54,eq51⟩ : ∃ b, b = step i51 s51 := ⟨_,rfl⟩
  obtain ⟨H54,set51,regs51⟩ := i51Write H51 eq51
  have ptr51 : s51.regs.get .rsi + addr 0 = addr (a.query+0) := by
    rw [queryPtr ha H51,← BitVec.ofNat_add] <;> rfl
  have read51 : s51.mem.readSize .q (s51.regs.get .rsi + addr 0) = addr (u64At m (a.query+0)) := by
    rw [ptr51,H51.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.query+0) 8 by
      have := he.queryFit;unfold Fits at this ⊢;omega)
  have obs51 : accessOf i51 s51 = [⟨false,addr (a.query+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i51,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
    simpa [addr] using ptr51
  obtain ⟨s56,eq54⟩ : ∃ b, b = step i54 s54 := ⟨_,rfl⟩
  obtain ⟨H56,regs54⟩ := jump54 ha H54 eq54 (¬(u64At m (rowBase m a i+0) = u64At m (a.query+0))) (by
    rw [set51,val48,read51]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,ne_eq,← BitVec.toNat_inj,word])
  unfold pathTest0 itemsTest0
  by_cases ok : u64At m (rowBase m a i+0) = u64At m (a.query+0)
  · rw [ite_eq_right (fun h => h ok)] at H56
    simp only [ok,true_and, ite_true]
    have tail := inspect1 he ha i n v log data lt nz reject _ H56
      (by rw [regs54,regs51,keep48 .rax (by decide),keep45 .rax (by decide),keep41 .rax (by decide),keep37 .rax (by decide),ix])
      (by rw [regs54,regs51,keep48 .rcx (by decide),keep45 .rcx (by decide),keep41 .rcx (by decide),keep37 .rcx (by decide),left])
      (by rw [regs54,regs51,keep48 .r8 (by decide),keep45 .r8 (by decide),keep41 .r8 (by decide),keep37 .r8 (by decide),cnt])
      (by rw [regs54,regs51,keep48 .r11 (by decide),keep45 .r11 (by decide),keep41 .r11 (by decide),keep37 .r11 (by decide),roots])
      (by rw [regs54,regs51,keep48 .rdi (by decide),keep45 .rdi (by decide),keep41 .rdi (by decide),keep37 .rdi (by decide),slots])
      (by rw [regs54,regs51,keep48 .r9 (by decide),val45])
    have run54 := prepend ha H54 (loaded ha H54) (op := i54) rfl (by decide) eq54 rfl rfl rfl (items := []) rfl tail
    have run51 := prepend ha H51 (loaded ha H51) (op := i51) rfl (by decide) eq51 rfl rfl rfl obs51 run54
    have run48 := prepend ha H48 (loaded ha H48) (op := i48) rfl (by decide) eq48 rfl rfl rfl obs48 run51
    have run45 := prepend ha H45 (loaded ha H45) (op := i45) rfl (by decide) eq45 rfl rfl rfl (items := []) rfl run48
    have run41 := prepend ha H41 (loaded ha H41) (op := i41) rfl (by decide) eq41 rfl rfl rfl (items := []) rfl run45
    have run37 := prepend ha H37 (loaded ha H37) (op := i37) rfl (by decide) eq37 rfl rfl rfl (items := []) rfl run41
    exact run37

  · rw [ite_eq_left ok] at H56
    simp only [ok,false_and, ite_false]
    have tail := reject _ H56
      (by rw [regs54,regs51,keep48 .rax (by decide),keep45 .rax (by decide),keep41 .rax (by decide),keep37 .rax (by decide),ix])
      (by rw [regs54,regs51,keep48 .rcx (by decide),keep45 .rcx (by decide),keep41 .rcx (by decide),keep37 .rcx (by decide),left])
      (by rw [regs54,regs51,keep48 .r8 (by decide),keep45 .r8 (by decide),keep41 .r8 (by decide),keep37 .r8 (by decide),cnt])
      (by rw [regs54,regs51,keep48 .r11 (by decide),keep45 .r11 (by decide),keep41 .r11 (by decide),keep37 .r11 (by decide),roots])
      (by rw [regs54,regs51,keep48 .rdi (by decide),keep45 .rdi (by decide),keep41 .rdi (by decide),keep37 .rdi (by decide),slots])
    have run54 := prepend ha H54 (loaded ha H54) (op := i54) rfl (by decide) eq54 rfl rfl rfl (items := []) rfl tail
    have run51 := prepend ha H51 (loaded ha H51) (op := i51) rfl (by decide) eq51 rfl rfl rfl obs51 run54
    have run48 := prepend ha H48 (loaded ha H48) (op := i48) rfl (by decide) eq48 rfl rfl rfl obs48 run51
    have run45 := prepend ha H45 (loaded ha H45) (op := i45) rfl (by decide) eq45 rfl rfl rfl (items := []) rfl run48
    have run41 := prepend ha H41 (loaded ha H41) (op := i41) rfl (by decide) eq41 rfl rfl rfl (items := []) rfl run45
    have run37 := prepend ha H37 (loaded ha H37) (op := i37) rfl (by decide) eq37 rfl rfl rfl (items := []) rfl run41
    exact run37

private theorem advance {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) (i n : Nat) (bound : n+1 ≤ a.count)
    (next : ∀ j, n = j+1 → Chain e m a ((i+1)%a.count) j)
    (s96 : Cpu) (H96 : At e s96 96 e.cpu.mem)
    (ix : s96.regs.get .rax = addr i) (left : s96.regs.get .rcx = addr (n+1))
    (cnt : s96.regs.get .r8 = addr a.count - 1) (roots : s96.regs.get .r11 = addr (a.table+a.roots))
    (slots : s96.regs.get .rdi = addr (a.table+a.slots)) :
    Runs e a s96 (search m a ((i+1)%a.count) n)
      (pathAdvance e a n (path e m a ((i+1)%a.count) n))
      (itemsAdvance e a n (items e m a ((i+1)%a.count) n)) := by
  have cap := countBound he
  obtain ⟨s100,eq96⟩ : ∃ b, b = step i96 s96 := ⟨_,rfl⟩
  obtain ⟨H100,set96,keep96⟩ := i96Write H96 eq96
  have val96 : s100.regs.get .rcx = addr n := by
    rw [set96,left]
    rw [show addr (n+1) = addr n + 1#64 from BitVec.ofNat_add ..]
    bv_omega
    <;> rfl
  obtain ⟨s102,eq100⟩ : ∃ b, b = step i100 s100 := ⟨_,rfl⟩
  obtain ⟨H102,regs100⟩ := jump100 ha H100 eq100 (n = 0) (by
    rw [eq96,i96Step H96.live]
    change Cc.eval .e (Flags.sub .q (s96.regs.get .rcx) 1#64 s96.flags) = _
    rw [cc_eq,left]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,← BitVec.toNat_inj,show (addr (n+1)).toNat = n+1 from Nat.mod_eq_of_lt (by omega)]
    change n+1 = 1 ↔ n = 0
    omega)
  unfold pathAdvance itemsAdvance
  by_cases hn : n = 0
  · rw [ite_eq_left hn] at H102
    simp only [hn,empty,ite_true]
    have tail := miss he ha _ H102
    have run100 := prepend ha H100 (loaded ha H100) (op := i100) rfl (by decide) eq100 rfl rfl rfl (items := []) rfl tail
    have run96 := prepend ha H96 (loaded ha H96) (op := i96) rfl (by decide) eq96 rfl rfl rfl (items := []) rfl run100
    exact run96

  rw [ite_eq_right hn] at H102
  simp only [ite_eq_right hn]
  obtain ⟨s106,eq102⟩ : ∃ b, b = step i102 s102 := ⟨_,rfl⟩
  obtain ⟨H106,set102,keep102⟩ := i102Write H102 eq102
  have val102 : s106.regs.get .rax = addr (i+1) := by
    rw [set102,regs100,keep96 .rax (by decide),ix]
    exact (BitVec.ofNat_add ..).symm
    <;> rfl
  obtain ⟨s109,eq106⟩ : ∃ b, b = step i106 s106 := ⟨_,rfl⟩
  obtain ⟨H109,set106,keep106⟩ := i25Write H106 eq106
  have val106 : s109.regs.get .rax = addr ((i+1)%a.count) := by
    rw [set106,val102]
    rw [keep102 .r8 (by decide),regs100,keep96 .r8 (by decide),cnt,he.mask]
    <;> rfl
  obtain ⟨sNext,eq109⟩ : ∃ b, b = step i109 s109 := ⟨_,rfl⟩
  obtain ⟨HNext,regs109⟩ := jump109 ha H109 eq109
  obtain ⟨j,hj⟩ : ∃ j, n = j+1 := ⟨n-1,by omega⟩
  have tail := next j hj _ HNext
    (by rw [regs109,val106])
    (by rw [regs109,keep106 .rcx (by decide),keep102 .rcx (by decide),regs100,val96,hj])
    (by rw [regs109,keep106 .r8 (by decide),keep102 .r8 (by decide),regs100,keep96 .r8 (by decide),cnt])
    (by rw [regs109,keep106 .r11 (by decide),keep102 .r11 (by decide),regs100,keep96 .r11 (by decide),roots])
    (by rw [regs109,keep106 .rdi (by decide),keep102 .rdi (by decide),regs100,keep96 .rdi (by decide),slots])
  rw [← hj] at tail
  have run109 := prepend ha H109 (loaded ha H109) (op := i109) rfl (by decide) eq109 rfl rfl rfl (items := []) rfl tail
  have run106 := prepend ha H106 (loaded ha H106) (op := i106) rfl (by decide) eq106 rfl rfl rfl (items := []) rfl run109
  have run102 := prepend ha H102 (loaded ha H102) (op := i102) rfl (by decide) eq102 rfl rfl rfl (items := []) rfl run106
  have run100 := prepend ha H100 (loaded ha H100) (op := i100) rfl (by decide) eq100 rfl rfl rfl (items := []) rfl run102
  have run96 := prepend ha H96 (loaded ha H96) (op := i96) rfl (by decide) eq96 rfl rfl rfl (items := []) rfl run100
  exact run96

private theorem probe {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) (i n : Nat) (lt : i < a.count) (bound : n+1 ≤ a.count)
    (next : ∀ j, n = j+1 → Chain e m a ((i+1)%a.count) j) :
    Chain e m a i n := by
  intro s28 H28 ix left cnt roots slots
  obtain ⟨s32,eq28⟩ : ∃ b, b = step i28 s28 := ⟨_,rfl⟩
  obtain ⟨H32,set28,keep28⟩ := i28Write H28 eq28
  have ptr28 : s28.regs.get .r11 + s28.regs.get .rax * 8 = addr (bucket a i) := by
    rw [roots,ix,show addr i * 8 = addr (i*8) from (BitVec.ofNat_mul ..).symm,← BitVec.ofNat_add] <;> rfl
  have read28 : s28.mem.readSize .q (s28.regs.get .r11 + s28.regs.get .rax * 8) = addr (u64At m (bucket a i)) := by
    rw [ptr28,H28.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (bucket a i) 8 by
      have hfit := he.tableFit;unfold Fits at hfit ⊢;unfold bucket;have := fitBucket he lt;omega)
  have obs28 : accessOf i28 s28 = [⟨false,addr (bucket a i),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i28,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
    simpa [addr] using ptr28
  have val28 : s32.regs.get .r9 = addr (stored m a i) := by
    rw [set28,read28]
    <;> rfl
  obtain ⟨s35,eq32⟩ : ∃ b, b = step i32 s32 := ⟨_,rfl⟩
  obtain ⟨H35,set32,regs32⟩ := i32Write H32 eq32
  obtain ⟨s37,eq35⟩ : ∃ b, b = step i35 s35 := ⟨_,rfl⟩
  obtain ⟨H37,regs35⟩ := jump35 ha H35 eq35 (stored m a i = 0) (by
    rw [set32,val28]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq,← BitVec.toNat_inj,stored,word]
    rfl)
  rw [more,path,items]
  by_cases nz : stored m a i = 0
  · rw [ite_eq_left nz] at H37
    simp only [ite_eq_left nz]
    have tail := miss he ha _ H37
    have run35 := prepend ha H35 (loaded ha H35) (op := i35) rfl (by decide) eq35 rfl rfl rfl (items := []) rfl tail
    have run32 := prepend ha H32 (loaded ha H32) (op := i32) rfl (by decide) eq32 rfl rfl rfl (items := []) rfl run35
    have run28 := prepend ha H28 (loaded ha H28) (op := i28) rfl (by decide) eq28 rfl rfl rfl obs28 run32
    exact run28

  rw [ite_eq_right nz] at H37
  simp only [ite_eq_right nz]
  have tail := inspect0 he ha i n _ _ _ lt nz (advance he ha i n bound next) _ H37
    (by rw [regs35,regs32,keep28 .rax (by decide),ix])
    (by rw [regs35,regs32,keep28 .rcx (by decide),left])
    (by rw [regs35,regs32,keep28 .r8 (by decide),cnt])
    (by rw [regs35,regs32,keep28 .r11 (by decide),roots])
    (by rw [regs35,regs32,keep28 .rdi (by decide),slots])
    (by rw [regs35,regs32,val28])
  have run35 := prepend ha H35 (loaded ha H35) (op := i35) rfl (by decide) eq35 rfl rfl rfl (items := []) rfl tail
  have run32 := prepend ha H32 (loaded ha H32) (op := i32) rfl (by decide) eq32 rfl rfl rfl (items := []) rfl run35
  have run28 := prepend ha H28 (loaded ha H28) (op := i28) rfl (by decide) eq28 rfl rfl rfl obs28 run32
  exact run28

private theorem loop {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) (n i : Nat) (lt : i < a.count)
    (bound : n+1 ≤ a.count) : Chain e m a i n := by
  induction n generalizing i with
  | zero => exact probe he ha i 0 lt bound (by intro j h;omega)
  | succ k ih =>
    refine probe he ha i _ lt bound ?_
    intro j hj
    cases hj
    exact ih _ (Nat.mod_lt _ he.positive) (by omega)

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e a e.cpu (ref m a) (trace e m a) (accesses e m a) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  let s0 := e.cpu
  have slots : s0.regs.get .rdi = addr a.table := ha.2.argValues 0 (by simp [argsList])
  obtain ⟨s4,eq0⟩ : ∃ b, b = step i0 s0 := ⟨_,rfl⟩
  obtain ⟨H4,set0,keep0⟩ := i0Write H0 eq0
  have ptr0 : s0.regs.get .rdi + addr 40 = addr (a.table+40) := by
    rw [slots,← BitVec.ofNat_add] <;> rfl
  have read0 : s0.mem.readSize .q (s0.regs.get .rdi + addr 40) = addr (u64At m (a.table+40)) := by
    rw [ptr0,H0.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.table+40) 8 by
      have hfit := he.tableFit;have := he.headerFit;unfold Fits at hfit ⊢;omega)
  have obs0 : accessOf i0 s0 = [⟨false,addr (a.table+40),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
    simpa [addr] using ptr0
  have val0 : s4.regs.get .r11 = addr a.roots := by
    rw [set0,read0]
    rw [he.rootsEq]
    <;> rfl
  obtain ⟨s8,eq4⟩ : ∃ b, b = step i4 s4 := ⟨_,rfl⟩
  obtain ⟨H8,set4,keep4⟩ := i4Write H4 eq4
  have val4 : s8.regs.get .r11 = addr (a.table+a.roots) := by
    rw [set4,val0]
    rw [keep0 .rdi (by decide),slots,BitVec.add_comm,← BitVec.ofNat_add]
    <;> rfl
  obtain ⟨s11,eq8⟩ : ∃ b, b = step i8 s8 := ⟨_,rfl⟩
  obtain ⟨H11,set8,keep8⟩ := i8Write H8 eq8
  have ptr8 : s8.regs.get .rdi + addr 48 = addr (a.table+48) := by
    rw [keep4 .rdi (by decide),keep0 .rdi (by decide),slots,← BitVec.ofNat_add] <;> rfl
  have read8 : s8.mem.readSize .q (s8.regs.get .rdi + addr 48) = addr (u64At m (a.table+48)) := by
    rw [ptr8,H8.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.table+48) 8 by
      have hfit := he.tableFit;have := he.headerFit;unfold Fits at hfit ⊢;omega)
  have obs8 : accessOf i8 s8 = [⟨false,addr (a.table+48),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i8,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
    simpa [addr] using ptr8
  have val8 : s11.regs.get .rcx = addr a.count := by
    rw [set8,read8]
    rw [he.countEq]
    <;> rfl
  obtain ⟨s14,eq11⟩ : ∃ b, b = step i11 s11 := ⟨_,rfl⟩
  obtain ⟨H14,set11,keep11⟩ := i11Write H11 eq11
  have val11 : s14.regs.get .r8 = addr a.count := by
    rw [set11]
    rw [val8]
    <;> rfl
  obtain ⟨s18,eq14⟩ : ∃ b, b = step i14 s14 := ⟨_,rfl⟩
  obtain ⟨H18,set14,keep14⟩ := i14Write H14 eq14
  have val14 : s18.regs.get .r8 = addr a.count - 1 := by
    rw [set14,val11]
    <;> rfl
  obtain ⟨s22,eq18⟩ : ∃ b, b = step i18 s18 := ⟨_,rfl⟩
  obtain ⟨H22,set18,keep18⟩ := i18Write H18 eq18
  have ptr18 : s18.regs.get .rdi + addr 24 = addr (a.table+24) := by
    rw [keep14 .rdi (by decide),keep11 .rdi (by decide),keep8 .rdi (by decide),keep4 .rdi (by decide),keep0 .rdi (by decide),slots,← BitVec.ofNat_add] <;> rfl
  have read18 : s18.mem.readSize .q (s18.regs.get .rdi + addr 24) = addr (u64At m (a.table+24)) := by
    rw [ptr18,H18.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.table+24) 8 by
      have hfit := he.tableFit;have := he.headerFit;unfold Fits at hfit ⊢;omega)
  have obs18 : accessOf i18 s18 = [⟨false,addr (a.table+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i18,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
    simpa [addr] using ptr18
  have val18 : s22.regs.get .rdi = addr (a.table+a.slots) := by
    rw [set18,read18,keep14 .rdi (by decide),keep11 .rdi (by decide),keep8 .rdi (by decide),keep4 .rdi (by decide),keep0 .rdi (by decide),slots]
    rw [he.slotsEq,← BitVec.ofNat_add]
    <;> rfl
  obtain ⟨s25,eq22⟩ : ∃ b, b = step i22 s22 := ⟨_,rfl⟩
  obtain ⟨H25,set22,keep22⟩ := i22Write H22 eq22
  have ptr22 : s22.regs.get .rsi + addr 0 = addr (a.query+0) := by
    rw [queryPtr ha H22,← BitVec.ofNat_add] <;> rfl
  have read22 : s22.mem.readSize .q (s22.regs.get .rsi + addr 0) = addr (u64At m (a.query+0)) := by
    rw [ptr22,H22.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.query+0) 8 by
      have := he.queryFit;unfold Fits at this ⊢;omega)
  have obs22 : accessOf i22 s22 = [⟨false,addr (a.query+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i22,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
    simpa [addr] using ptr22
  have val22 : s25.regs.get .rax = addr (u64At m (a.query+0)) := by
    rw [set22,read22]
    <;> rfl
  obtain ⟨s28,eq25⟩ : ∃ b, b = step i25 s25 := ⟨_,rfl⟩
  obtain ⟨H28,set25,keep25⟩ := i25Write H25 eq25
  have val25 : s28.regs.get .rax = addr (start m a) := by
    rw [set25,val22]
    rw [keep22 .r8 (by decide),keep18 .r8 (by decide),val14,he.mask]
    <;> rfl
  rw [ref_eq _ _ he,trace,accesses]
  have positive := he.positive
  obtain ⟨j,hj⟩ : ∃ j, a.count = j+1 := ⟨a.count-1,by omega⟩
  rw [hj]
  have tail := loop he ha j (start m a) (Nat.mod_lt _ positive) (by omega) _ H28
    (by rw [val25])
    (by rw [keep25 .rcx (by decide),keep22 .rcx (by decide),keep18 .rcx (by decide),keep14 .rcx (by decide),keep11 .rcx (by decide),val8,hj])
    (by rw [keep25 .r8 (by decide),keep22 .r8 (by decide),keep18 .r8 (by decide),val14])
    (by rw [keep25 .r11 (by decide),keep22 .r11 (by decide),keep18 .r11 (by decide),keep14 .r11 (by decide),keep11 .r11 (by decide),keep8 .r11 (by decide),val4])
    (by rw [keep25 .rdi (by decide),keep22 .rdi (by decide),val18])
  have run25 := prepend ha H25 (loaded ha H25) (op := i25) rfl (by decide) eq25 rfl rfl rfl (items := []) rfl tail
  have run22 := prepend ha H22 (loaded ha H22) (op := i22) rfl (by decide) eq22 rfl rfl rfl obs22 run25
  have run18 := prepend ha H18 (loaded ha H18) (op := i18) rfl (by decide) eq18 rfl rfl rfl obs18 run22
  have run14 := prepend ha H14 (loaded ha H14) (op := i14) rfl (by decide) eq14 rfl rfl rfl (items := []) rfl run18
  have run11 := prepend ha H11 (loaded ha H11) (op := i11) rfl (by decide) eq11 rfl rfl rfl (items := []) rfl run14
  have run8 := prepend ha H8 (loaded ha H8) (op := i8) rfl (by decide) eq8 rfl rfl rfl obs8 run11
  have run4 := prepend ha H4 (loaded ha H4) (op := i4) rfl (by decide) eq4 rfl rfl rfl (items := []) rfl run8
  have run0 := prepend ha H0 (loaded ha H0) (op := i0) rfl (by decide) eq0 rfl rfl rfl obs0 run4
  exact run0

private theorem writeAccess {a : Args} {m : Memory} (he : Entry m a) {q : Val}
    (hq : q ∈ (DataAccess.mk true (addr a.out) 8).addresses) : contract.writable m a q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  exact within_of_add he.outFits (List.mem_range.mp hj)




def okAccess (e : Env) (a : Args) (x : DataAccess) : Prop :=
    x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ x = ⟨true,addr a.out,8⟩ ∨
      (∃ j, j+8 ≤ a.extent ∧ x = ⟨false,addr (a.table+j),8⟩) ∨
      ∃ j, j+8 ≤ 32 ∧ x = ⟨false,addr (a.query+j),8⟩

theorem allowed (e : Env) (m : Memory) (a : Args) (he : Entry m a) (x : DataAccess)
    (h : x ∈ accesses e m a) : okAccess e a x := by
  have exit (hx : x ∈ exitData e a) : okAccess e a x := by
    simp [exitData] at hx
    exact hx.symm.imp_right Or.inl
  have query (d : Nat) (hd : d+8 ≤ 32) (hx : x = ⟨false,addr (a.query+d),8⟩) :
      okAccess e a x := Or.inr (Or.inr (Or.inr ⟨d,hd,hx⟩))
  have tab (d : Nat) (hd : d+8 ≤ a.extent) (hx : x = ⟨false,addr (a.table+d),8⟩) :
      okAccess e a x := Or.inr (Or.inr (Or.inl ⟨d,hd,hx⟩))
  have scan (n i : Nat) (lt : i < a.count) (hx : x ∈ items e m a i n) : okAccess e a x := by
    induction n generalizing i with
    | zero => exact exit hx
    | succ n ih =>
      have load (hx : x = ⟨false,addr (bucket a i),8⟩) : okAccess e a x := by
        rw [bucket,Nat.add_assoc] at hx
        exact tab _ (fitBucket he lt) hx
      have fail (hx : x ∈ itemsAdvance e a n (items e m a ((i+1)%a.count) n)) : okAccess e a x := by
        unfold itemsAdvance at hx
        split at hx
        · exact exit hx
        · exact ih _ (Nat.mod_lt _ he.positive) hx
      rw [items,List.mem_cons] at hx
      rcases hx with p | hx
      · exact load p
      by_cases nz : stored m a i = 0
      · rw [ite_eq_left nz] at hx
        exact exit hx
      rw [ite_eq_right nz] at hx
      have row (d : Nat) (hd : d+8 ≤ 32) (hx : x = ⟨false,addr (rowBase m a i+d),8⟩) :
          okAccess e a x := by
        have := fitRow he lt nz
        simp only [rowBase,slot,Nat.add_assoc] at hx
        exact tab _ (by omega : a.slots + (index m a i*104+d)+8 ≤ a.extent) hx
      simp only [itemsTest0,List.mem_cons] at hx
      rcases hx with p | p | hx
      · exact row 0 (by decide) p
      · exact query 0 (by decide) p
      split at hx
      case isFalse => exact fail hx
      simp only [itemsTest1,List.mem_cons] at hx
      rcases hx with p | p | hx
      · exact row 8 (by decide) p
      · exact query 8 (by decide) p
      split at hx
      case isFalse => exact fail hx
      simp only [itemsTest2,List.mem_cons] at hx
      rcases hx with p | p | hx
      · exact row 16 (by decide) p
      · exact query 16 (by decide) p
      split at hx
      case isFalse => exact fail hx
      simp only [itemsTest3,List.mem_cons] at hx
      rcases hx with p | p | hx
      · exact row 24 (by decide) p
      · exact query 24 (by decide) p
      split at hx
      case isFalse => exact fail hx
      exact (List.mem_cons.mp hx).elim load exit
  have := he.headerFit
  simp only [accesses,List.mem_cons] at h
  rcases h with p | p | p | p | h
  · exact tab 40 (by omega) p
  · exact tab 48 (by omega) p
  · exact tab 24 (by omega) p
  · exact query 0 (by decide) p
  exact scan _ _ (Nat.mod_lt _ he.positive) h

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
    have bound : j < 8 := List.mem_range.mp hj
    exact Or.inl (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.tableFit (by omega : d+j < a.extent))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have bound : j < 8 := List.mem_range.mp hj
    exact Or.inr (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.queryFit (by omega : d+j < 32))

private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn




theorem pathSize (e : Env) (m : Memory) (a : Args) (n i : Nat) :
    (path e m a i n).length ≤ 23*n+4 := by
  induction n generalizing i with
  | zero => rw [path]; exact Nat.le_refl _
  | succ n ih =>
    have next := ih ((i+1)%a.count)
    have fail : (pathAdvance e a n (path e m a ((i+1)%a.count) n)).length ≤ 23*n+9 := by
      unfold pathAdvance
      split <;> simp only [endLog,List.length_cons,List.length_nil] <;> omega
    rw [path]
    simp only [pathTest0,pathTest1,pathTest2,pathTest3,endLog,List.length_cons]
    split
    case isTrue => simp only [List.length_cons,List.length_nil] <;> omega
    split
    case isFalse => simp only [List.length_cons] <;> omega
    split
    case isFalse => simp only [List.length_cons] <;> omega
    split
    case isFalse => simp only [List.length_cons] <;> omega
    split <;> simp only [List.length_cons,List.length_nil] <;> omega

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha

  have hrun := execution e m a he ha
  have len : (trace e m a).length ≤ stepBound m a := by
    have h := pathSize e m a a.count (start m a)
    simp only [trace,stepBound,List.length_cons]
    omega
  have live : (trace e m a).map Prod.snd ≠ [] := by
    simp [trace]
  generalize trace e m a = tr at hrun len live
  obtain ⟨f,hr,hcl,hs,_,habi,mem,hacc,hc,hsp⟩ := hrun
  refine ⟨⟨f,project e f tr,⟨tr,hr,hcl,rfl⟩⟩,?_⟩
  intro f' run ⟨tr',hr',hcl',hrun'⟩
  obtain ⟨rfl,rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun']

  have holds : HoldsU64 f.mem.read a.out (ref m a) := by
    have h : ref m a < 2^64 := by rw [ref_eq _ _ he];exact searchBound ..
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


theorem samePathAt {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (he : Entry m₁ a) (baseEq : e₁.base = e₂.base) (spEq : e₁.cpu.regs.get .rsp = e₂.cpu.regs.get .rsp)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a := by
  have hq (d : Nat) (hd : d+8 ≤ 32) :
      u64At m₁ (a.query+d) = u64At m₂ (a.query+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.query+d+j) = addr (a.query+d) + addr j from BitVec.ofNat_add ..]
    exact Or.inr (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.queryFit (by omega : d+j < 32))
  have hd (d : Nat) (hd : d+8 ≤ a.extent) :
      u64At m₁ (a.table+d) = u64At m₂ (a.table+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.table+d+j) = addr (a.table+d) + addr j from BitVec.ofNat_add ..]
    exact Or.inl (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.tableFit (by omega : d+j < a.extent))
  have startEq : start m₁ a = start m₂ a := by
    unfold start
    have eq := hq 0 (by decide)
    rw [Nat.add_zero] at eq
    rw [eq]
  constructor
  · have aux (n i : Nat) (lt : i < a.count) :
        path e₁ m₁ a i n = path e₂ m₂ a i n := by
      induction n generalizing i with
      | zero => simp only [path,endLog,baseEq]
      | succ n ih =>
        have same := ih ((i+1)%a.count) (Nat.mod_lt _ he.positive)
        have hb : stored m₁ a i = stored m₂ a i := by
          unfold stored bucket
          rw [Nat.add_assoc]
          exact hd _ (fitBucket he lt)
        rw [path,path,← hb]
        by_cases nz : stored m₁ a i = 0
        · simp only [ite_eq_left nz,endLog,baseEq]
        have hr : rowBase m₂ a i = rowBase m₁ a i := by rw [rowBase,rowBase,index,index,hb]
        have ht (j : Nat) (hj : j+8 ≤ 32) :
            u64At m₁ (rowBase m₁ a i+j) = u64At m₂ (rowBase m₁ a i+j) := by
          have := fitRow he lt nz
          unfold rowBase slot
          simp only [Nat.add_assoc]
          exact hd _ (by omega)
        simp only [ite_eq_right nz,pathTest0,pathTest1,pathTest2,pathTest3,pathAdvance,endLog,baseEq,same,hr,
          hq 0 (by decide),hq 8 (by decide),hq 16 (by decide),hq 24 (by decide),
          ht 0 (by decide),ht 8 (by decide),ht 16 (by decide),ht 24 (by decide)]
    have all := aux a.count (start m₁ a) (Nat.mod_lt _ he.positive)
    rw [startEq] at all
    simp only [trace,startEq,all,endLog,baseEq]

  · have aux (n i : Nat) (lt : i < a.count) :
        items e₁ m₁ a i n = items e₂ m₂ a i n := by
      induction n generalizing i with
      | zero => simp only [items,exitData,spEq]
      | succ n ih =>
        have same := ih ((i+1)%a.count) (Nat.mod_lt _ he.positive)
        have hb : stored m₁ a i = stored m₂ a i := by
          unfold stored bucket
          rw [Nat.add_assoc]
          exact hd _ (fitBucket he lt)
        rw [items,items,← hb]
        by_cases nz : stored m₁ a i = 0
        · simp only [ite_eq_left nz,exitData,spEq]
        have hr : rowBase m₂ a i = rowBase m₁ a i := by rw [rowBase,rowBase,index,index,hb]
        have ht (j : Nat) (hj : j+8 ≤ 32) :
            u64At m₁ (rowBase m₁ a i+j) = u64At m₂ (rowBase m₁ a i+j) := by
          have := fitRow he lt nz
          unfold rowBase slot
          simp only [Nat.add_assoc]
          exact hd _ (by omega)
        simp only [ite_eq_right nz,itemsTest0,itemsTest1,itemsTest2,itemsTest3,itemsAdvance,exitData,spEq,same,hr,
          hq 0 (by decide),hq 8 (by decide),hq 16 (by decide),hq 24 (by decide),
          ht 0 (by decide),ht 8 (by decide),ht 16 (by decide),ht 24 (by decide)]
    have all := aux a.count (start m₁ a) (Nat.mod_lt _ he.positive)
    rw [startEq] at all
    simp only [accesses,startEq,all,exitData,spEq]


theorem samePath {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a :=
  samePathAt he hp.1 hp.2.2.2.2.2.1 hm

theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂

  have u := execution e₁ m₁ a he₁ ha₁
  have v := execution e₂ m₂ a he₂ ha₂
  obtain ⟨ht,hd⟩ := samePath he₁ hpub hm
  generalize trace e₁ m₁ a = t₁ at u ht
  generalize trace e₂ m₂ a = t₂ at v ht
  generalize accesses e₁ m₁ a = x₁ at u hd
  generalize accesses e₂ m₂ a = x₂ at v hd
  obtain ⟨_,hw₁,hcl₁,_,_,_,_,hacc₁,hc₁,_⟩ := u
  obtain ⟨_,hw₂,hcl₂,_,_,_,_,hacc₂,hc₂,_⟩ := v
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

abbrev ControlTrace : Prop := Lantern.Reference.DbFind.ControlTrace machine controlExecution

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
  let args : Args := ⟨.mainnet, 0x20038, 0x22000, 0x30000, 1, 72, 64, 0, 64⟩
  let mem : Mem := (((mkCodeMem base imageBytes).write 0x20050 64).write 0x20060 64).write 0x20068 1
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((Regs.set default .rdi (addr args.table)).set .rsi (addr args.query)).set .rdx (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes).size, fetchAt (imageBytes) (instrAt) base, bytesLoaded (imageBytes) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | decide | (decide +kernel) | exact ⟨0,rfl⟩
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
      · change ¬(Within 0x20038 72 p ∨ Within 0x22000 32 p); unfold Within; omega
      · change ¬Within 0x30000 8 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; bv_omega


end Lantern.X86_64.DbFind
