import LanternReference.WithdrawalAppend
import LanternModels.X86_64.lantern_append_withdrawalImage
import LanternModels.X86_64.lantern_append_address_withdrawalImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.WithdrawalAppend

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.WithdrawalAppend Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 5000000


set_option maxRecDepth 12000

abbrev stepBound (_ : Memory) (_ : Args) := 24

abbrev imageBytes : Source → ByteArray
  | .validator => lantern_append_withdrawal.bytes0
  | .address => lantern_append_address_withdrawal.bytes0

private def width : Source → Nat
  | .validator => 4
  | .address => 3

private abbrev cut (k : Source) := 40+width k
private abbrev bodyLen (k : Source) := cut k+44

private def readWord (rd base : GPR) (d len : Nat) : Instr :=
  ⟨.mov .q (.reg rd) (.mem {base := some base,disp := addr d}),len⟩

private def publish (d : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some .rax,disp := addr d}) (.reg .r9),4⟩

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36
private def i0 : Instr := readWord .r9 .rsi 0 3
private def i3 : Instr := ⟨.bin .cmp .q (.reg .r9) (.imm (-1)),4⟩
private def i7 (k : Source) : Instr := ⟨.jcc .e (addr (cut k+29)),2⟩
private def i9 : Instr := readWord .r10 .rdi 16 4
private def i13 : Instr := ⟨.mov .q (.reg .rax) (.reg .r10),3⟩
private def i16 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r10),3⟩
private def i19 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r10),3⟩
private def i22 : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 4),4⟩
private def i26 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rdi),3⟩
private def i29 : Instr := publish 24
private def i33 : Instr := readWord .r9 .rdx 0 3
private def i36 : Instr := publish 32
private def i40 (k : Source) : Instr := readWord .r9 .rcx k.skip (width k)
private def i44 : Instr := publish 40
private def i48 (k : Source) : Instr := readWord .r9 .rcx (k.skip+8) 4
private def i52 : Instr := publish 48
private def i56 (k : Source) : Instr := ⟨.mov .d (.reg .r9) (.mem {base := some .rcx,disp := addr (k.skip+16)}),4⟩
private def i60 : Instr := publish 56
private def i64 : Instr := readWord .r9 .r8 0 3
private def i67 : Instr := publish 64
private def i71 : Instr := ⟨.bin .add .q (.reg .r10) (.imm 1),4⟩
private def i75 : Instr := ⟨.mov .q (.mem {base := some .rdi,disp := 16}) (.reg .r10),4⟩
private def i82 : Instr := ⟨.mov .d (.reg .rax) (.imm 4),5⟩

def program (k : Source) : List (Nat × Instr × List UInt8) :=
  [(0,i0,[0x4c, 0x8b, 0xe]),
    (3,i3,[0x49, 0x83, 0xf9, 0xff]),
    (7,(i7 k),(match k with | .validator => [0x74, 0x49] | .address => [0x74, 0x48])),
    (9,i9,[0x4c, 0x8b, 0x57, 0x10]),
    (13,i13,[0x4c, 0x89, 0xd0]),
    (16,i16,[0x4c, 0x1, 0xd0]),
    (19,i19,[0x4c, 0x1, 0xd0]),
    (22,i22,[0x48, 0xc1, 0xe0, 0x4]),
    (26,i26,[0x48, 0x1, 0xf8]),
    (29,i29,[0x4c, 0x89, 0x48, 0x18]),
    (33,i33,[0x4c, 0x8b, 0xa]),
    (36,i36,[0x4c, 0x89, 0x48, 0x20]),
    (40,(i40 k),(match k with | .validator => [0x4c, 0x8b, 0x49, 0x3c] | .address => [0x4c, 0x8b, 0x9])),
    ((cut k),i44,[0x4c, 0x89, 0x48, 0x28]),
    ((cut k+4),(i48 k),(match k with | .validator => [0x4c, 0x8b, 0x49, 0x44] | .address => [0x4c, 0x8b, 0x49, 0x8])),
    ((cut k+8),i52,[0x4c, 0x89, 0x48, 0x30]),
    ((cut k+12),(i56 k),(match k with | .validator => [0x44, 0x8b, 0x49, 0x4c] | .address => [0x44, 0x8b, 0x49, 0x10])),
    ((cut k+16),i60,[0x4c, 0x89, 0x48, 0x38]),
    ((cut k+20),i64,[0x4d, 0x8b, 0x8]),
    ((cut k+23),i67,[0x4c, 0x89, 0x48, 0x40]),
    ((cut k+27),i71,[0x49, 0x83, 0xc2, 0x1]),
    ((cut k+31),i75,[0x4c, 0x89, 0x57, 0x10]),
    ((cut k+35),zeroStatus,[0x31, 0xc0]),
    ((cut k+37),returnInstr,[0xc3]),
    ((cut k+38),i82,[0xb8, 0x4, 0x0, 0x0, 0x0]),
    ((cut k+43),returnInstr,[0xc3])]


theorem encodingMatches (k : Source) : (program k).flatMap (·.2.2) = (imageBytes k).data.toList := by
  cases k <;> decide

def instrAt (k : Source) (offset : Nat) : Option Instr :=
  ((program k).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize (k : Source) : (imageBytes k).size = bodyLen k := by cases k <;> decide

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (k : Source) (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = ((imageBytes k)).size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt ((imageBytes k)) ((instrAt k)) e.base
  loaded : e.loaded = bytesLoaded ((imageBytes k)) e.base

def admitted (k : Source) (e : Env) (m : Memory) (a : Args) : Prop :=
  Image k e ∧ Admissible (argsList a) ((spec k).readable m a) ((spec k).writable m a) e m

def machine (k : Source) : Lantern.Contract.Machine Args where
  Env := Env
  Final := Cpu
  admissible := admitted k
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.cpu
  samePublic := SamePublic

variable {k : Source}

structure At (e : Env) (s : Cpu) (off : Nat) (mem : Mem) : Prop where
  live : s.ms = none
  pc : s.rip = e.base + addr off
  memory : s.mem = mem
  regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .r10 → g ≠ .r11 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .r10 → g ≠ .r11 → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd hi => (regs g hg hc hd hi).trans (h.regs g hg hc hd hi),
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

private theorem codeRetAddr (e : Env) (h : Image k e) (j : Nat) (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp + addr j) := by
  unfold stack stackLow
  rw [h.bound]
  change ((e.cpu.regs.get .rsp + addr j) - (e.cpu.regs.get .rsp + 8#64 - 8#64)).toNat < 8
  rw [BitVec.add_sub_cancel, BitVec.add_comm (e.cpu.regs.get .rsp), BitVec.add_sub_cancel]
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] using hj

private theorem encodedFetch {e : Env} {s : Cpu} {off : Nat} {i : Instr}
    (h : Image k e) (hl : bytesLoaded ((imageBytes k)) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : ((instrAt k)) off = some i)
    (fits : off + i.len ≤ ((imageBytes k)).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded ((imageBytes k)) ((instrAt k)) e.base s off i hl pc hi fits (by rw [bodySize] at fits; cases k <;> simp [bodyLen,cut,width] at fits <;> omega)

private theorem i22Step {s1 : Cpu} (hs1_live : s1.ms = none) :
    X86.step (i22) s1 =
      { s1 with
        regs := s1.regs.set .rax (s1.regs.get .rax <<< Flags.shiftCount .q (4#8)),
        flags := Flags.shiftFlags .shl .q (s1.getReg .q .rax)
          (s1.regs.get .rax <<< Flags.shiftCount .q (4#8))
          (Flags.shiftCount .q (4#8))
          (s1.oracle.bits s1.oracle.cursor)
          (s1.oracle.bits (s1.oracle.cursor + 1))
          (s1.oracle.bits (s1.oracle.cursor + 2)) s1.flags,
        oracle := { s1.oracle with cursor := s1.oracle.cursor + 3 },
        rip := s1.rip + 4#64 } := by
    have hs := step_shift_reg_nonzero (len := 4) .shl .q .rax
      (4#8) hs1_live (by decide)
    have eq : i22 = ⟨.shift .shl .q (.reg .rax) (.imm8 (4#8)), 4⟩ := by rfl
    rw [eq,hs]
    have hgr : s1.getReg .q .rax = s1.regs.get .rax := by simp [Cpu.getReg]
    simp only [Value.writeView_q, trunc_q, hgr]

abbrev Log := List (Val × Instr)

private def Runs (k : Source) (e : Env) (m : Memory) (a : Args) (s : Cpu) (tr : Log) (acc : List DataAccess) : Prop :=
  ∃ f, Run e.fetch s tr f ∧ closes 0 tr = true ∧
    (machine k).returned e f ∧ ((spec k).result m a (f.regs.get .rax).toNat f.mem.read ∧
    (∀ q, ¬(spec k).writable m a q → f.mem.read q = m q)) ∧ accessList (observe s (tr.map Prod.snd)) = acc ∧
    calls e (observe s (tr.map Prod.snd)) = [] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp)

private theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide)


private theorem loaded {e : Env} {a : Args} {m : Memory} (ha : admitted k e m a)
    {mem : Mem} (unchanged : ∀ p, ¬Writable a p → mem.read p = m p) :
    bytesLoaded (imageBytes k) e.base mem := by
  have hcode : bytesLoaded (imageBytes k) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  refine ⟨hcode.1,fun j => ⟨(hcode.2 j).1,?_⟩⟩
  have inCode : code e (e.base + addr j.val) := by
    unfold code
    rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans j.isLt (by cases k <;> decide : (imageBytes k).size < 2^64))]
    exact j.isLt
  rw [unchanged _ (fun hw => ha.2.dataApart _ hw inCode),← ha.2.memory]
  exact (hcode.2 j).2

private theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted k e m a)
    {s t : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) (bytes : bytesLoaded (imageBytes k) e.base s.mem)
    {op : Instr} (found : (instrAt k) i = some op)
    (fits : i + op.len ≤ (bodyLen k)) (ht : t = step op s)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    {items : List DataAccess} (acc : accessOf op s = items)
    {rest : Log} {remaining : List DataAccess}
    (tail : Runs k e m a t rest remaining) :
    Runs k e m a s ((e.base+addr i,op)::rest) (items ++ remaining) := by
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


private theorem done {e : Env} {m : Memory} {a : Args} (ha : admitted k e m a)
    (i : Nat) (op : (instrAt k) i = some returnInstr) (bound : i+1 ≤ (bodyLen k))
    (s : Cpu) {mem : Mem} (p : At e s i mem) (status : Val) (zero : s.regs.get .rax = status)
    (ok : Result k m a status.toNat mem.read ∧ (∀ q, ¬Writable a q → mem.read q = m q)) :
    Runs k e m a s [(e.base + addr i,returnInstr)] [⟨false,e.cpu.regs.get .rsp,8⟩] := by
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
    have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .r9 ∧ g ≠ .r10 ∧ g ≠ .r11 := by
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (gf g hr.1).trans (p.regs g hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2)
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
  exact ⟨h.same (len := 2) l pc m (fun x hx _ _ _ => g x hx) df (zeroFP h.live),v⟩

private theorem cc_eq (a b : Val) (f : Flags) :
    Cc.eval .e (Flags.sub .q a b f) = decide (a = b) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega

private theorem i3Step {s : Cpu} (h : s.ms = none) :
    X86.step i3 s =
      (s.setFlags (Flags.sub .q (s.regs.get .r9) (-1) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i3,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem i13Step {s : Cpu} (h : s.ms = none) :
    X86.step i13 s = (s.setReg .q .rax (s.regs.get .r10)).setRip (s.rip+3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step,i13,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,getReg_q]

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
    X86.step i71 s = ((s.setFlags (Flags.add .q (s.regs.get .r10) 1 s.flags)).setReg .q .r10 (s.regs.get .r10 + 1)).setRip (s.rip + 4) := by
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
      (s.regs.get .r9)).setRip (s.rip + addr 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,publish,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,getReg_q]
  <;> rfl


private theorem partStep {s : Cpu} (h : s.ms = none) :
    step (i56 k) s = (s.setReg .d .r9
      (s.mem.readSize .d (s.regs.get .rcx + addr (k.skip+16)))).setRip (s.rip+4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i56,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset]
  <;> rfl

private theorem failStep {s : Cpu} (h : s.ms = none) :
    step i82 s = (s.setReg .d .rax 4).setRip (s.rip+5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i82,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.writeOperand]
  <;> rfl

private theorem branch {e : Env} {m : Memory} {a : Args} {s t : Cpu}
    (ha : admitted k e m a) (h : At e s 7 e.cpu.mem) (ht : t = step (i7 k) s)
    (flag : Cc.eval .e s.flags = decide (¬a.number+1 < 2^64)) :
    At e t (if a.number+1 < 2^64 then 9 else cut k+38) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 9 := by rw [h.pc,BitVec.add_assoc];rfl
  have dest : s.rip + addr 2 + addr (cut k+29) = e.base + addr (cut k+38) := by
    rw [fall,BitVec.add_assoc];cases k <;> rfl
  have canon : canonical (s.rip + addr 2 + addr (cut k+29)) = true := by
    have bytes : bytesLoaded (imageBytes k) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
    rw [dest]
    exact (bytes.2 ⟨cut k+38,by rw [bodySize]; cases k <;> decide⟩).1
  rw [ht,i7,step_jcc .e _ h.live (fun _ => canon)]
  simp only [flag,decide_eq_true_eq]
  rw [show BitVec.ofNat 64 2 = addr 2 from rfl,dest,fall]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,h.fp⟩,trivial⟩
  rw [ite_not]
  split <;> rfl

variable {e : Env} {m : Memory} {a : Args} {s : Cpu} {n i : Nat}

private structure Ready (k : Source) (e : Env) (m : Memory) (a : Args) (n i : Nat) (s : Cpu) : Prop where
  cpu : At e s i s.mem
  dest : s.regs.get .rax = addr (base a)
  count : s.regs.get .r10 = addr a.count
  filled : Filled k m a n s.mem.read

private theorem store (ha : admitted k e m a) (he : Entry k m a)
    (h : Ready k e m a n i s) (hn : n < 6) (hi : i+4 ≤ bodyLen k)
    (fetch : instrAt k i = some (publish (24+n*8)))
    (val : s.regs.get .r9 = addr (value k m a n))
    (tr : Log) (acc : List DataAccess)
    (next : ∀ b, Ready k e m a (n+1) (i+4) b → Runs k e m a b tr acc) :
    Runs k e m a s ((e.base+addr i,publish (24+n*8))::tr)
      (⟨true,addr (dst a+n*8),8⟩::acc) := by
  obtain ⟨b,hb⟩ : ∃ b, b = step (publish (24+n*8)) s := ⟨_,rfl⟩
  let v := addr (value k m a n)
  have hf := he.wordFit hn
  have dest : s.regs.get .rax + addr (24+n*8) = addr (dst a+n*8) := by
    rw [h.dest,← BitVec.ofNat_add,← Nat.add_assoc]
  have B : Ready k e m a (n+1) (i+4) b := by
    rw [hb,writeStep h.cpu.live]
    constructor
    · refine ⟨h.cpu.live,?_,rfl,h.cpu.regs,h.cpu.direction,h.cpu.fp⟩
      change s.rip + addr 4 = _
      rw [h.cpu.pc,BitVec.add_assoc,← BitVec.ofNat_add]
    · exact h.dest
    · exact h.count
    · change Filled _ _ _ _ (s.mem.writeSize .q _ _).read
      rw [dest,val]
      exact h.filled.next (m'' := (s.mem.writeSize .q (addr (dst a+n*8)) v).read) he hn
        ⟨value_lt he _,(readLE_write8 s.mem _ v hf).trans (Nat.mod_eq_of_lt (value_lt he n))⟩
        (writeSize_q_unchanged s.mem _ v hf)
  refine prepend ha h.cpu (loaded ha h.filled.frame) fetch hi hb rfl rfl rfl
    (items := [⟨true,addr (dst a+n*8),8⟩]) ?_ (next b B)
  simp [accessOf,dataAccesses,operandAccess,publish,Ea.addr,Ea.offset,dest]

private theorem load (ha : admitted k e m a)
    (h : Ready k e m a n i s) (g : GPR) (d len p : Nat)
    (hi : i+len ≤ bodyLen k) (fetch : instrAt k i = some (readWord .r9 g d len))
    (ptr : s.regs.get g + addr d = addr p)
    (fit : Fits p 8) (val : u64At s.mem.read p = value k m a n)
    (tr : Log) (acc : List DataAccess)
    (next : ∀ b, Ready k e m a n (i+len) b → b.regs.get .r9 = addr (value k m a n) →
      Runs k e m a b tr acc) :
    Runs k e m a s ((e.base+addr i,readWord .r9 g d len)::tr) (⟨false,addr p,8⟩::acc) := by
  obtain ⟨b,hb⟩ : ∃ b, b = step (readWord .r9 g d len) s := ⟨_,rfl⟩
  have B : Ready k e m a n (i+len) b := by
    rw [hb,readStep h.cpu.live]
    refine ⟨?_,h.dest,h.count,h.filled⟩
    refine h.cpu.same (len := len) h.cpu.live rfl rfl ?_ rfl rfl
    intro x ha hx hd hi
    cases x <;> first | rfl | exact (hx rfl).elim
  have v : b.regs.get .r9 = addr (value k m a n) := by
    rw [hb,readStep h.cpu.live,Cpu.setRip_regs,setReg_q_same,ptr,
      readSize_q_eq_ofNat_u64At s.mem s.mem.read p (fun _ => rfl) fit,val]
  refine prepend ha h.cpu (loaded ha h.filled.frame) fetch hi hb rfl rfl rfl
    (items := [⟨false,addr p,8⟩]) ?_ (next b B v)
  simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset,ptr]

private theorem lastLoad (ha : admitted k e m a) (he : Entry k m a)
    (h : Ready k e m a 4 (cut k+12) s) (tr : Log) (acc : List DataAccess)
    (next : ∀ b, Ready k e m a 4 (cut k+16) b → b.regs.get .r9 = addr (value k m a 4) →
      Runs k e m a b tr acc) :
    Runs k e m a s ((e.base+addr (cut k+12),i56 k)::tr)
      (⟨false,addr (src k a+16),4⟩::acc) := by
  obtain ⟨b,hb⟩ : ∃ b, b = step (i56 k) s := ⟨_,rfl⟩
  have ptr : s.regs.get .rcx + addr (k.skip+16) = addr (src k a+16) := by
    have input : e.cpu.regs.get .rcx = addr a.source := ha.2.argValues 3 (by simp [argsList])
    rw [h.cpu.regs _ (by decide) (by decide) (by decide) (by decide),input,← BitVec.ofNat_add,← Nat.add_assoc]
  have B : Ready k e m a 4 (cut k+16) b := by
    rw [hb,partStep h.cpu.live]
    refine ⟨?_,h.dest,h.count,h.filled⟩
    refine h.cpu.same (len := 4) h.cpu.live rfl rfl ?_ rfl rfl
    intro x ha hx hd hi
    cases x <;> first | rfl | exact (hx rfl).elim
  have v : b.regs.get .r9 = addr (value k m a 4) := by
    have fit : Fits (src k a+16) 4 := by have := he.srcFit;unfold Fits at this ⊢;omega
    have v := readN_toNat_eq_readLE s.mem s.mem.read _ 4 (fun _ => rfl) fit (by decide)
    rw [h.filled.readSrc he (by decide : 16+4 ≤ 20)] at v
    have lt := Lantern.Proofs.X86_64.Helpers.Mem.readLE_lt m (src k a+16) 4
    rw [hb,partStep h.cpu.live,Cpu.setRip_regs,ptr]
    change Value.writeView .d (s.regs.get .r9) (s.mem.readN (addr (src k a+16)) 4) = addr (readLE m (src k a+16) 4)
    apply BitVec.eq_of_toNat_eq
    simp only [Value.writeView,Value.trunc,BitVec.toNat_and]
    change (s.mem.readN (addr (src k a+16)) 4).toNat &&& (2^32-1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod,v,BitVec.toNat_ofNat]
    omega
  refine prepend ha h.cpu (loaded ha h.filled.frame) (op := i56 k) (by cases k <;> rfl)
    (by cases k <;> decide) hb rfl rfl rfl (items := [⟨false,addr (src k a+16),4⟩]) ?_ (next b B v)
  simp [accessOf,dataAccesses,operandAccess,i56,Ea.addr,Ea.offset,ptr]

def normalLog (k : Source) (e : Env) : Log :=
  [(e.base+addr 9,i9), (e.base+addr 13,i13), (e.base+addr 16,i16),
    (e.base+addr 19,i19), (e.base+addr 22,i22), (e.base+addr 26,i26),
    (e.base+addr 29,i29), (e.base+addr 33,i33), (e.base+addr 36,i36),
    (e.base+addr 40,(i40 k)), (e.base+addr (cut k),i44), (e.base+addr (cut k+4),(i48 k)),
    (e.base+addr (cut k+8),i52), (e.base+addr (cut k+12),(i56 k)), (e.base+addr (cut k+16),i60),
    (e.base+addr (cut k+20),i64), (e.base+addr (cut k+23),i67), (e.base+addr (cut k+27),i71),
    (e.base+addr (cut k+31),i75), (e.base+addr (cut k+35),zeroStatus), (e.base+addr (cut k+37),returnInstr)]

def failLog (k : Source) (e : Env) : Log := [(e.base+addr (cut k+38),i82), (e.base+addr (cut k+43),returnInstr)]

def trace (k : Source) (e : Env) (a : Args) : Log :=
  (e.base+addr 0,i0)::(e.base+3,i3)::(e.base+7,i7 k)::
    if a.number+1 < 2^64 then normalLog k e else failLog k e

def normalData (k : Source) (e : Env) (a : Args) : List DataAccess :=
  [⟨false,addr (countPtr a),8⟩, ⟨true,addr (dst a+0),8⟩,
    ⟨false,addr (a.validatorIndex),8⟩, ⟨true,addr (dst a+8),8⟩,
    ⟨false,addr (src k a+0),8⟩, ⟨true,addr (dst a+16),8⟩,
    ⟨false,addr (src k a+8),8⟩, ⟨true,addr (dst a+24),8⟩,
    ⟨false,addr (src k a+16),4⟩, ⟨true,addr (dst a+32),8⟩,
    ⟨false,addr (a.amount),8⟩, ⟨true,addr (dst a+40),8⟩,
    ⟨true,addr (countPtr a),8⟩, ⟨false,e.cpu.regs.get .rsp,8⟩]

def accesses (k : Source) (e : Env) (a : Args) :=
  DataAccess.mk false (addr a.index) 8 ::
    if a.number+1 < 2^64 then normalData k e a else [⟨false,e.cpu.regs.get .rsp,8⟩]

private theorem finish {e : Env} {m : Memory} {a : Args} (he : Entry k m a) (ha : admitted k e m a) (valid : a.number+1 < 2^64)
    {s : Cpu} (h : Ready k e m a 6 (cut k+27) s) :
    Runs k e m a s [(e.base+addr (cut k+27),i71), (e.base+addr (cut k+31),i75), (e.base+addr (cut k+35),zeroStatus),
    (e.base+addr (cut k+37),returnInstr)]
      [⟨true,addr (countPtr a),8⟩,⟨false,e.cpu.regs.get .rsp,8⟩] := by
  obtain ⟨b,hb⟩ : ∃ b, b = step i71 s := ⟨_,rfl⟩
  obtain ⟨c,hc⟩ : ∃ c, c = step i75 b := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ : ∃ d, d = step zeroStatus c := ⟨_,rfl⟩
  let val := addr (a.count+1)
  let post := s.mem.writeSize .q (addr (countPtr a)) val
  have B : At e b (cut k+31) s.mem := by
    rw [hb,i71Step h.cpu.live]
    refine h.cpu.same (len := 4) h.cpu.live rfl rfl ?_ rfl rfl
    intro g ha hc hd hi
    cases g <;> first | rfl | exact (hd rfl).elim
  have out : b.regs.get .rdi + 16 = addr (countPtr a) := by
    have seen : e.cpu.regs.get .rdi = addr a.list := ha.2.argValues 0 (by simp [argsList])
    rw [B.regs _ (by decide) (by decide) (by decide) (by decide),seen]
    exact (BitVec.ofNat_add ..).symm
  have value : b.regs.get .r10 = val := by
    rw [hb,i71Step h.cpu.live]
    change s.regs.get .r10 + 1 = _
    rw [h.count]
    exact (BitVec.ofNat_add ..).symm
  have C : At e c (cut k+35) post := by
    rw [hc,i75Step B.live]
    refine ⟨B.live,?_,?_,B.regs,B.direction,B.fp⟩
    · change b.rip + addr 4 = _
      rw [B.pc,BitVec.add_assoc,← BitVec.ofNat_add]
    · change b.mem.writeSize .q _ _ = _
      rw [B.memory,out,value]
  have ok := h.filled.finish (m'' := post.read) he valid
    ⟨he.countLt,(readLE_write8 s.mem _ val he.countFit).trans (Nat.mod_eq_of_lt he.countLt)⟩
    (writeSize_q_unchanged s.mem _ val he.countFit)
  obtain ⟨D,zero⟩ := zeroed C hd
  have bytes := loaded ha h.filled.frame
  refine prepend ha h.cpu bytes (op := i71) (by cases k <;> rfl) (by cases k <;> decide) hb rfl rfl rfl (items := []) rfl ?_
  refine prepend ha B (B.memory.symm ▸ bytes) (op := i75) (by cases k <;> rfl) (by cases k <;> decide) hc rfl rfl rfl
    (items := [⟨true,addr (countPtr a),8⟩]) ?_ ?_
  · simp [accessOf,dataAccesses,operandAccess,i75,Ea.addr,Ea.offset];exact out
  exact prepend ha C (C.memory.symm ▸ loaded ha ok.2) (op := zeroStatus) (by cases k <;> rfl) (by cases k <;> decide) hd
    rfl rfl rfl (items := []) rfl (done ha (cut k+37) (by cases k <;> rfl) (by cases k <;> decide) d D 0 zero ok)

private theorem rows (ha : admitted k e m a) (he : Entry k m a) (ok : a.number+1 < 2^64)
    {s29 : Cpu} (H29 : Ready k e m a 0 29 s29) (num : s29.regs.get .r9 = addr a.number) :
    Runs k e m a s29 ((normalLog k e).drop 6) ((normalData k e a).drop 1) := by
  refine store ha he H29 (by decide) (by cases k <;> decide) (by cases k <;> rfl)
    num _ _ ?_
  intro s33 H33
  have ptr33 : s33.regs.get .rdx + addr 0 = addr (a.validatorIndex) := by
    have input : e.cpu.regs.get .rdx = addr a.validatorIndex := ha.2.argValues 2 (by simp [argsList])
    rw [H33.cpu.regs _ (by decide) (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
    <;> rfl
  refine load ha H33 .rdx 0 3 (a.validatorIndex) (by cases k <;> decide) (by cases k <;> rfl)
    ptr33 (he.validatorFit) (H33.filled.read he he.validatorFit he.validatorApart) _ _ ?_
  intro s36 H36 v36
  refine store ha he H36 (by decide) (by cases k <;> decide) (by cases k <;> rfl)
    v36 _ _ ?_
  intro s40 H40
  have ptr40 : s40.regs.get .rcx + addr k.skip = addr (src k a) := by
    have input : e.cpu.regs.get .rcx = addr a.source := ha.2.argValues 3 (by simp [argsList])
    rw [H40.cpu.regs _ (by decide) (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
    <;> rfl
  refine load ha H40 .rcx k.skip (width k) (src k a) (by cases k <;> decide) (by cases k <;> rfl)
    ptr40 (by have := he.srcFit;unfold Fits at this ⊢;omega) (H40.filled.readSrc he (by decide : 0+8 ≤ 20)) _ _ ?_
  intro s44 H44 v44
  refine store ha he H44 (by decide) (by cases k <;> decide) (by cases k <;> rfl)
    v44 _ _ ?_
  intro s48 H48
  have ptr48 : s48.regs.get .rcx + addr (k.skip+8) = addr (src k a+8) := by
    have input : e.cpu.regs.get .rcx = addr a.source := ha.2.argValues 3 (by simp [argsList])
    rw [H48.cpu.regs _ (by decide) (by decide) (by decide) (by decide),input,← BitVec.ofNat_add,← Nat.add_assoc]
    <;> rfl
  refine load ha H48 .rcx (k.skip+8) 4 (src k a+8) (by cases k <;> decide) (by cases k <;> rfl)
    ptr48 (by have := he.srcFit;unfold Fits at this ⊢;omega) (H48.filled.readSrc he (by decide : 8+8 ≤ 20)) _ _ ?_
  intro s52 H52 v52
  refine store ha he H52 (by decide) (by cases k <;> decide) (by cases k <;> rfl)
    v52 _ _ ?_
  intro s56 H56
  refine lastLoad ha he H56 _ _ ?_
  intro s60 H60 v60
  refine store ha he H60 (by decide) (by cases k <;> decide) (by cases k <;> rfl)
    v60 _ _ ?_
  intro s64 H64
  have ptr64 : s64.regs.get .r8 + addr 0 = addr (a.amount) := by
    have input : e.cpu.regs.get .r8 = addr a.amount := ha.2.argValues 4 (by simp [argsList])
    rw [H64.cpu.regs _ (by decide) (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
    <;> rfl
  refine load ha H64 .r8 0 3 (a.amount) (by cases k <;> decide) (by cases k <;> rfl)
    ptr64 (he.amountFit) (H64.filled.read he he.amountFit he.amountApart) _ _ ?_
  intro s67 H67 v67
  refine store ha he H67 (by decide) (by cases k <;> decide) (by cases k <;> rfl)
    v67 _ _ ?_
  intro s71 H71
  exact finish he ha ok H71

private theorem normal (ha : admitted k e m a) (he : Entry k m a) (ok : a.number+1 < 2^64)
    {s9 : Cpu} (p9 : At e s9 9 e.cpu.mem) (num : s9.regs.get .r9 = addr a.number) :
    Runs k e m a s9 (normalLog k e) (normalData k e a) := by
  have bytes : bytesLoaded (imageBytes k) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  have input : e.cpu.regs.get .rdi = addr a.list := ha.2.argValues 0 (by simp [argsList])
  obtain ⟨s13,h13⟩ : ∃ b, b = step i9 s9 := ⟨_,rfl⟩
  have step13 : step i9 s9 = _ := readStep p9.live .r10 .rdi 16 4
  have p13 : At e s13 13 e.cpu.mem := by
    rw [h13,step13]
    refine p9.same (len := 4) p9.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim
  obtain ⟨s16,h16⟩ : ∃ b, b = step i13 s13 := ⟨_,rfl⟩
  have step16 : step i13 s13 = _ := i13Step p13.live
  have p16 : At e s16 16 e.cpu.mem := by
    rw [h16,step16]
    refine p13.same (len := 3) p13.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim
  obtain ⟨s19,h19⟩ : ∃ b, b = step i16 s16 := ⟨_,rfl⟩
  have step19 : step i16 s16 = _ := i16Step p16.live
  have p19 : At e s19 19 e.cpu.mem := by
    rw [h19,step19]
    refine p16.same (len := 3) p16.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim
  obtain ⟨s22,h22⟩ : ∃ b, b = step i19 s19 := ⟨_,rfl⟩
  have step22 : step i19 s19 = _ := i16Step p19.live
  have p22 : At e s22 22 e.cpu.mem := by
    rw [h22,step22]
    refine p19.same (len := 3) p19.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim
  obtain ⟨s26,h26⟩ : ∃ b, b = step i22 s22 := ⟨_,rfl⟩
  have step26 : step i22 s22 = _ := i22Step p22.live
  have p26 : At e s26 26 e.cpu.mem := by
    rw [h26,step26]
    refine p22.same (len := 4) p22.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim
  obtain ⟨s29,h29⟩ : ∃ b, b = step i26 s26 := ⟨_,rfl⟩
  have step29 : step i26 s26 = _ := i26Step p26.live
  have p29 : At e s29 29 e.cpu.mem := by
    rw [h29,step29]
    refine p26.same (len := 3) p26.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim

  have ptr : s9.regs.get .rdi + addr 16 = addr (countPtr a) := by
    rw [p9.regs _ (by decide) (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have count : s13.regs.get .r10 = addr a.count := by
    rw [h13,step13,Cpu.setRip_regs,setReg_q_same,ptr,p9.memory,
      readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory he.countFit,he.countEq]
  have off : s22.regs.get .rax = addr a.count + addr a.count + addr a.count := by
    rw [h22,step22,h19,step19,h16,step16]
    change s13.regs.get .r10 + s13.regs.get .r10 + s13.regs.get .r10 = _
    rw [count]
  have dest : s29.regs.get .rax = addr (base a) := by
    rw [h29,step29,h26,step26]
    change (s22.regs.get .rax <<< 4) + s22.regs.get .rdi = _
    rw [off,p22.regs _ (by decide) (by decide) (by decide) (by decide),input,BitVec.add_comm,base_eq]
  have ready : Ready k e m a 0 29 s29 := by
    refine ⟨⟨p29.live,p29.pc,rfl,p29.regs,p29.direction,p29.fp⟩,dest,?_,initial k a ?_⟩
    · rw [h29,step29,h26,step26,h22,step22,h19,step19,h16,step16]
      exact count
    · rw [p29.memory];exact ha.2.memory
  have val : s29.regs.get .r9 = addr a.number := by
    rw [h29,step29,h26,step26,h22,step22,h19,step19,h16,step16,h13,step13]
    exact num
  refine prepend ha p9 (p9.memory.symm ▸ bytes) (op := i9) (by cases k <;> rfl)
    (by cases k <;> decide) h13 rfl rfl rfl (items := [⟨false,addr (countPtr a),8⟩]) ?_ ?_
  · simp [accessOf,dataAccesses,operandAccess,i9,readWord,Ea.addr,Ea.offset]
    <;> exact ptr
  refine prepend ha p13 (p13.memory.symm ▸ bytes) (op := i13) (by cases k <;> rfl)
    (by cases k <;> decide) h16 rfl rfl rfl (items := []) rfl ?_
  refine prepend ha p16 (p16.memory.symm ▸ bytes) (op := i16) (by cases k <;> rfl)
    (by cases k <;> decide) h19 rfl rfl rfl (items := []) rfl ?_
  refine prepend ha p19 (p19.memory.symm ▸ bytes) (op := i19) (by cases k <;> rfl)
    (by cases k <;> decide) h22 rfl rfl rfl (items := []) rfl ?_
  refine prepend ha p22 (p22.memory.symm ▸ bytes) (op := i22) (by cases k <;> rfl)
    (by cases k <;> decide) h26 rfl rfl rfl (items := []) rfl ?_
  refine prepend ha p26 (p26.memory.symm ▸ bytes) (op := i26) (by cases k <;> rfl)
    (by cases k <;> decide) h29 rfl rfl rfl (items := []) rfl ?_

  exact rows ha he ok ready val

private theorem fail (ha : admitted k e m a) (he : Entry k m a) (bad : ¬a.number+1 < 2^64)
    {s82 : Cpu} (p82 : At e s82 (cut k+38) e.cpu.mem) :
    Runs k e m a s82 (failLog k e) [⟨false,e.cpu.regs.get .rsp,8⟩] := by
  have bytes : bytesLoaded (imageBytes k) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  obtain ⟨s87,h87⟩ : ∃ b, b = step i82 s82 := ⟨_,rfl⟩
  have step87 : step i82 s82 = _ := failStep p82.live
  have p87 : At e s87 (cut k+43) e.cpu.mem := by
    rw [h87,step87]
    refine p82.same (len := 5) p82.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim
  refine prepend ha p82 (p82.memory.symm ▸ bytes) (op := i82) (by cases k <;> rfl)
    (by cases k <;> decide) h87 rfl rfl rfl (items := []) rfl ?_

  apply done ha (cut k+43) (by cases k <;> rfl) (by cases k <;> decide) s87 p87 4
  · rw [h87,step87];rfl
  · rw [show e.cpu.mem.read = m from funext ha.2.memory]
    exact ⟨overflow he bad,fun _ _ => rfl⟩

theorem execution (ha : admitted k e m a) (he : Entry k m a) :
    Runs k e m a e.cpu (trace k e a) (accesses k e a) := by
  let s0 := e.cpu
  have bytes : bytesLoaded (imageBytes k) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  have p0 : At e s0 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset];exact ha.2.pc,rfl,fun _ _ _ _ _ => rfl,ha.2.direction,rfl⟩
  have input : s0.regs.get .rsi = addr a.index := ha.2.argValues 1 (by simp [argsList])
  obtain ⟨s3,h3⟩ : ∃ b, b = step i0 s0 := ⟨_,rfl⟩
  have step3 : step i0 s0 = _ := readStep p0.live .r9 .rsi 0 3
  have p3 : At e s3 3 e.cpu.mem := by
    rw [h3,step3]
    refine p0.same (len := 3) p0.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim
  obtain ⟨s7,h7⟩ : ∃ b, b = step i3 s3 := ⟨_,rfl⟩
  have step7 : step i3 s3 = _ := i3Step p3.live
  have p7 : At e s7 7 e.cpu.mem := by
    rw [h7,step7]
    refine p3.same (len := 4) p3.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim

  obtain ⟨s9,h9⟩ : ∃ b, b = step (i7 k) s7 := ⟨_,rfl⟩
  have num : s3.regs.get .r9 = addr a.number := by
    rw [h3,step3,Cpu.setRip_regs,setReg_q_same,input,show addr 0 = 0#64 from rfl,BitVec.add_zero,
      p0.memory,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory he.indexFit,he.indexEq]
  have flag : Cc.eval .e s7.flags = decide (¬a.number+1 < 2^64) := by
    rw [h7,step7]
    change Cc.eval .e (Flags.sub .q (s3.regs.get .r9) (-1) s3.flags) = _
    rw [cc_eq,num]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt he.numberLt]
    have := he.numberLt
    change a.number = 18446744073709551615 ↔ _
    omega
  obtain ⟨p9,regs⟩ := branch ha p7 h9 flag
  refine prepend ha p0 (p0.memory.symm ▸ bytes) (op := i0) (by cases k <;> rfl)
    (by cases k <;> decide) h3 rfl rfl rfl (items := [⟨false,addr a.index,8⟩]) ?_ ?_
  · simp [accessOf,dataAccesses,operandAccess,i0,readWord,Ea.addr,Ea.offset,input]
  refine prepend ha p3 (p3.memory.symm ▸ bytes) (op := i3) (by cases k <;> rfl)
    (by cases k <;> decide) h7 rfl rfl rfl (items := []) rfl ?_
  refine prepend ha p7 (p7.memory.symm ▸ bytes) (op := (i7 k)) (by cases k <;> rfl)
    (by cases k <;> decide) h9 rfl rfl rfl (items := []) rfl ?_

  change Runs k e m a s9 (if a.number+1 < 2^64 then normalLog k e else failLog k e)
    (if a.number+1 < 2^64 then normalData k e a else [⟨false,e.cpu.regs.get .rsp,8⟩])
  by_cases ok : a.number+1 < 2^64
  · simp only [ite_eq_left ok] at p9 ⊢
    apply normal ha he ok p9
    rw [regs,h7,step7]
    exact num
  · simp only [ite_eq_right ok] at p9 ⊢
    exact fail ha he ok p9
private theorem accessInside {p n off len : Nat} {w : Bool} {q : Val}
    (fit : Fits p n) (limit : off+len ≤ n)
    (hp : q ∈ (DataAccess.mk w (addr (p+off)) len).addresses) : Within p n q := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  have hj' : j < len := List.mem_range.mp hj
  have hjn : off+j < n := by omega
  simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add fit hjn

private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image k e) (he : Entry k m a) (hacc : accessList obs = accesses k e a)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then (spec k).writable m a q else (spec k).readable m a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hraw := (List.mem_filter.mp hx).1
  clear hx hq

  unfold accesses at hraw
  split at hraw
  · simp only [normalData,List.mem_cons,List.not_mem_nil,or_false] at hraw
    rcases hraw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [← hwrite]
      exact Or.inr (Or.inl (accessInside (off := 0) (len := 8) (w := false) he.indexFit (by decide) hp))
    · rw [← hwrite]
      exact Or.inl (accessInside (off := 0) (len := 8) (w := false) he.countFit (by decide) hp)
    · rw [← hwrite]
      exact Or.inr (accessInside (off := 0) (len := 8) (w := true) he.outFit (by decide) hp)
    · rw [← hwrite]
      exact Or.inr (Or.inr (Or.inl (accessInside (off := 0) (len := 8) (w := false) he.validatorFit (by decide) hp)))
    · rw [← hwrite]
      exact Or.inr (accessInside (off := 8) (len := 8) (w := true) he.outFit (by decide) hp)
    · rw [← hwrite]
      exact Or.inr (Or.inr (Or.inr (Or.inl (accessInside (off := 0) (len := 8) (w := false) he.srcFit (by decide) hp))))
    · rw [← hwrite]
      exact Or.inr (accessInside (off := 16) (len := 8) (w := true) he.outFit (by decide) hp)
    · rw [← hwrite]
      exact Or.inr (Or.inr (Or.inr (Or.inl (accessInside (off := 8) (len := 8) (w := false) he.srcFit (by decide) hp))))
    · rw [← hwrite]
      exact Or.inr (accessInside (off := 24) (len := 8) (w := true) he.outFit (by decide) hp)
    · rw [← hwrite]
      exact Or.inr (Or.inr (Or.inr (Or.inl (accessInside (off := 16) (len := 4) (w := false) he.srcFit (by decide) hp))))
    · rw [← hwrite]
      exact Or.inr (accessInside (off := 32) (len := 8) (w := true) he.outFit (by decide) hp)
    · rw [← hwrite]
      exact Or.inr (Or.inr (Or.inr (Or.inr (accessInside (off := 0) (len := 8) (w := false) he.amountFit (by decide) hp))))
    · rw [← hwrite]
      exact Or.inr (accessInside (off := 40) (len := 8) (w := true) he.outFit (by decide) hp)
    · rw [← hwrite]
      exact Or.inl (accessInside (off := 0) (len := 8) (w := true) he.countFit (by decide) hp)
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
      have hstack := codeRetAddr e him j (List.mem_range.mp hj)
      simp [hstack] at outside
  · simp only [normalData,List.mem_cons,List.not_mem_nil,or_false] at hraw
    rcases hraw with rfl | rfl
    · rw [← hwrite]
      exact Or.inr (Or.inl (accessInside (off := 0) (len := 8) (w := false) he.indexFit (by decide) hp))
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

theorem equal (k : Source) : (spec k).Equal .x86_64 stepBound (machine k) := by
  intro e m a he ha
  obtain ⟨f, hr, hcl, habi, ⟨hres,hframe⟩, hacc, hc, hsp⟩ := execution ha he
  refine ⟨⟨f, project e f (trace k e a), ⟨trace k e a, hr, hcl, rfl⟩⟩, ?_⟩
  intro f' run ⟨tr', hr', hcl', hrun⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun]
  refine ⟨{ result := hres
            writes := fun q hq => Or.inl (dataAllowed ha.1 he hacc true q hq)
            reads := fun q hq => Or.inl (dataAllowed ha.1 he hacc false q hq)
            unchanged := fun q hq _ _ => hframe q hq
            rollback := fun h q _ => congrFun (Result.rollback hres h) q
            noFailedEffects := fun _ => rfl
            calls := by change ∀ _, _ ∈ calls e _ → _; rw [hc]; simp
            effects := rfl
            stack := by change stackUse e _ ≤ 8; rw [stackExact hsp (by simp [trace, observe])]
                        exact Nat.le_refl _
            steps := by
              change (trace k e a).length ≤ 24
              unfold trace
              split
              · exact Nat.le_refl 24
              · exact (by decide : 5 ≤ 24) }, habi⟩

private theorem sameData {e₁ e₂ : Env} {l₁ l₂ : List (Cpu × Instr)}
    (hpub : SamePublic e₁ e₂) (hacc : accessList l₁ = accessList l₂) (w : Bool) :
    dataBytes e₁ w l₁ = dataBytes e₂ w l₂ := by
  obtain ⟨base, text, _, bound, _, sp, _⟩ := hpub
  unfold dataBytes
  rw [hacc]
  simp only [stack, stackLow, code, base, text, bound, sp]
  rfl

theorem publicTrace (k : Source) : (spec k).PublicTrace (machine k) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub _ hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _, _, hacc₁, hc₁, _⟩ := execution ha₁ he₁
  obtain ⟨q₂, hw₂, hcl₂, _, _, hacc₂, hc₂, _⟩ := execution ha₂ he₂
  obtain ⟨l₁, hr₁, hclose₁, hp₁⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, hp₂⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  have accessesEq : accesses k e₁ a = accesses k e₂ a := by
    simp only [accesses, normalData, hpub.2.2.2.2.2.1]
  have heq := hacc₁.trans (accessesEq.trans hacc₂.symm)
  rw [hp₁, hp₂]
  refine ⟨sameData hpub heq false, sameData hpub heq true, hc₁.trans hc₂.symm, ?_, ?_⟩ <;> unfold trace <;> split <;> rfl

def controlExecution (e : Env) (f : Cpu) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ l, Run e.fetch e.cpu l f ∧ closes 0 l = true ∧ pcs = l.map Prod.fst

abbrev ControlTrace (k : Source) : Prop := Lantern.Reference.WithdrawalAppend.ControlTrace k (machine k) controlExecution

theorem controlTrace (k : Source) : ControlTrace k := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub _ hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _⟩ := execution ha₁ he₁
  obtain ⟨q₂, hw₂, hcl₂, _⟩ := execution ha₂ he₂
  obtain ⟨l₁, hr₁, hclose₁, rfl⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, rfl⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  simp only [trace, normalLog, failLog, hpub.1]

set_option maxHeartbeats 7000000 in
theorem nonVacuity (k : Source) : ∃ e m a, (spec k).entry m a ∧ (machine k).admissible e m a := by
  let base : Val := 0x1000
  let args : Args := ⟨.mainnet, 0x20000, 0x30000, 0x30008, 0x31000, 0x30010, 72, 0, 0⟩
  let mem : Mem := mkCodeMem base (imageBytes k)
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((((Regs.set default .rdi (addr args.list)).set .rsi (addr args.index)).set .rdx (addr args.validatorIndex)).set .rcx (addr args.source)).set .r8 (addr args.amount)).set .rsp 0x10008 }
  let e : Env := ⟨base, ((imageBytes k)).size, fetchAt ((imageBytes k)) ((instrAt k)) base, bytesLoaded ((imageBytes k)) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry k mem.read args := by
    cases k <;> constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | decide | (decide +kernel)
  have hload : bytesLoaded ((imageBytes k)) base mem := by
    cases k <;> exact ⟨by decide,by decide⟩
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
             argCount := by cases k <;> decide
             argFit := ?_
             argValues := ?_
             direction := rfl
             aligned := by cases k <;> decide
             stackFits := by cases k <;> decide
             returnCanonical := by cases k <;> decide
             stackApart := ?_
             dataApart := ?_
             codePerm := fun _ _ => ⟨trivial, trivial⟩
             stackPerm := fun _ _ => ⟨trivial, trivial⟩
             readPerm := fun _ _ => trivial
             writePerm := fun _ _ => ⟨trivial, trivial⟩ }
    · intro i hi; simp only [argsList, args, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by change i < 5 at hi; omega
      rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < ((imageBytes k)).size)
        rw [bodySize];cases k <;> simp [bodyLen,cut,width] <;> bv_omega
      · change ¬Readable k args p; unfold Readable Within countPtr src; dsimp [args]; omega
      · change ¬(Within 0x20010 8 p ∨ Within 0x20018 48 p); unfold Within; omega
    · intro p hp
      change (Within 0x20010 8 p ∨ Within 0x20018 48 p) at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < ((imageBytes k)).size)
      rw [bodySize];cases k <;> simp [bodyLen,cut,width] <;> bv_omega

end Lantern.X86_64.WithdrawalAppend
