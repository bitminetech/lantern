import LanternReference.NodeArchiveDone
import LanternModels.X86_64.lantern_node_archive_doneImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.lantern_node_archive_done

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeArchiveDone Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 5000000


set_option maxRecDepth 12000

abbrev stepBound (_ : Memory) (_ : Args) := 18

abbrev imageBytes := lantern_node_archive_done.bytes0
private abbrev bodyLen := 62

private def readWord (rd base : GPR) (d len : Nat) : Instr :=
  ⟨.mov .q (.reg rd) (.mem {base := some base,disp := addr d}),len⟩

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev next (s : Cpu) (k : Nat) : Cpu := {s with rip := s.rip + addr k}
private abbrev put (s : Cpu) (r : GPR) (v : Val) : Cpu := {s with regs := s.regs.set r v}
private abbrev clear (g : GPR) : Instr := ⟨.bin .xor .d (.reg g) (.reg g),3⟩
private abbrev cmpSlot : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .rcx),3⟩
private abbrev choose (cc : Cc) (d x : GPR) : Instr := ⟨.cmov cc .q d (.reg x),4⟩
private abbrev extendLen : Instr := ⟨.bin .add .q (.reg .r9) (.imm 87),4⟩
private abbrev alignLen : Instr := ⟨.bin .and .q (.reg .r9) (.imm (-8)),4⟩
private abbrev addOffset : Instr := ⟨.bin .add .q (.reg .r8) (.reg .r9),3⟩
private def shift : Instr := Lantern.Proofs.X86_64.lantern_app_fork.shift .rax 13
private def writeWord (r base : GPR) (off len : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some base,disp := addr off}) (.reg r),len⟩

def program : List (Nat × Instr × List UInt8) :=
  [(0, readWord .rax .rdi 0 3, [0x48, 0x8b, 0x07]),
   (3, readWord .rcx .rdi 8 4, [0x48, 0x8b, 0x4f, 0x08]),
   (7, readWord .r8 .rdi 16 4, [0x4c, 0x8b, 0x47, 0x10]),
   (11, readWord .r9 .rdi 24 4, [0x4c, 0x8b, 0x4f, 0x18]),
   (15, cmpSlot, [0x48, 0x39, 0xc8]),
   (18, choose .b .rcx .rax, [0x48, 0x0f, 0x42, 0xc8]),
   (22, extendLen, [0x49, 0x83, 0xc1, 0x57]),
   (26, alignLen, [0x49, 0x83, 0xe1, 0xf8]),
   (30, addOffset, [0x4d, 0x01, 0xc8]),
   (33, writeWord .rax .rsi 0 3, [0x48, 0x89, 0x06]),
   (36, writeWord .rcx .rsi 8 4, [0x48, 0x89, 0x4e, 0x08]),
   (40, shift, [0x48, 0xc1, 0xe8, 0x0d]),
   (44, writeWord .rax .rsi 16 4, [0x48, 0x89, 0x46, 0x10]),
   (48, writeWord .r8 .rsi 24 4, [0x4c, 0x89, 0x46, 0x18]),
   (52, clear .r9, [0x45, 0x31, 0xc9]),
   (55, writeWord .r9 .rsi 32 4, [0x4c, 0x89, 0x4e, 0x20]),
   (59, zeroStatus, [0x31, 0xc0]),
   (61, returnInstr, [0xc3])]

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
  regs : ∀ g, g ≠ .rax → g ≠ .rcx → (g ≠ .r8 ∧ g ≠ .r9) → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .rcx → (g ≠ .r8 ∧ g ≠ .r9) → t.regs.get g = s.regs.get g)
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
    have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .rcx ∧ (g ≠ .r8 ∧ g ≠ .r9) := by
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


private theorem readStep {s : Cpu} (h : s.ms = none) (rd base : GPR) (d len : Nat) :
    step (readWord rd base d len) s = (s.setReg .q rd
      (s.mem.readSize .q (s.regs.get base + addr d))).setRip (s.rip + addr len) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,readWord,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset]
  <;> rfl



private theorem writeStep {s : Cpu} (h : s.ms = none) (r base : GPR) (d len : Nat) :
    step (writeWord r base d len) s =
      (s.writeMem .q (s.regs.get base + addr d) (s.regs.get r)).setRip (s.rip + addr len) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,writeWord,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,getReg_q,addr] <;> rfl

private def xorClear (s : Cpu) (r : GPR) : Cpu :=
  next {put s r 0 with
    flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}} 3

private theorem clearStep (s : Cpu) (g : GPR) (h : Live s) : step (clear g) s = xorClear s g := by
  have alive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [step, alive, xorClear, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Oracle.draw, Value.writeView, Value.trunc]


private theorem shiftStep (s : Cpu) (h : s.ms = none) :
    let t := X86.step shift s
    t.ms = none ∧ t.mem = s.mem ∧ t.rip = s.rip + 4#64 ∧
      t.flags.df = s.flags.df ∧ t.regs.get .rax = s.regs.get .rax >>> 13 ∧
      (∀ g, g ≠ .rax → t.regs.get g = s.regs.get g) := by
  have live : X86.Live s := by simp [X86.Live, Cpu.stopped, h]
  have hs := X86.step_shift_reg_nonzero .shr .q .rax 13#8 (len := 4) live (by decide)
  change X86.step shift s = _ at hs
  rw [hs]
  simp only [show Flags.shiftCount .q 13#8 = 13 from rfl, trunc_q, getReg_q]
  refine ⟨h, trivial, trivial, rfl, ?_, ?_⟩
  · simp [Value.writeView, trunc_q, Regs.get_set_same]
  · intro g hg
    exact setReg_q_ne _ _ _ _ hg

private theorem shiftFP {s : Cpu} (h : s.ms = none) :
    floatingState (X86.step shift s) = floatingState s := by
  have hlive : X86.Live s := by simp [X86.Live, Cpu.stopped, h]
  have hs := X86.step_shift_reg_nonzero .shr .q .rax 13#8 (len := 4) hlive (by decide)
  change X86.step shift s = _ at hs
  rw [hs]
  rfl

private theorem cmpStep (s : Cpu) (h : Live s) :
    step cmpSlot s = next {s with flags := Flags.sub .q (s.regs.get .rax) (s.regs.get .rcx) s.flags} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
    Cpu.writeOperand,Cpu.setReg,Cpu.setFlags,Cpu.setRip,getReg_q,Value.writeView,trunc_q,
    Flags.subResult] <;> rfl

private theorem below (a b : Val) (f : Flags) :
    Cc.eval .b (Flags.sub .q a b f) = decide (a < b) := by
  simp only [Cc.eval, Flags.sub, Flags.subCF, uval_q, BitVec.lt_def]

private theorem extendStep (s : Cpu) (h : Live s) :
    step extendLen s = ((s.setFlags (Flags.add .q (s.regs.get .r9) 87 s.flags)).setReg
      .q .r9 (s.regs.get .r9 + 87)).setRip (s.rip + 4) := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
    Cpu.writeOperand,getReg_q,trunc_q,Flags.addResult] <;> rfl

private theorem alignStep (s : Cpu) (h : Live s) :
    step alignLen s = ((s.undefBit.snd.setFlags
      (Flags.logic .q (s.regs.get .r9 &&& (-8)) (s.oracle.bits s.oracle.cursor) s.flags)).setReg
      .q .r9 (s.regs.get .r9 &&& (-8))).setRip (s.rip + 4) := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
    Cpu.writeOperand,getReg_q,trunc_q] <;> rfl

private theorem offsetStep (s : Cpu) (h : Live s) :
    step addOffset s = ((s.setFlags (Flags.add .q (s.regs.get .r8) (s.regs.get .r9) s.flags)).setReg
      .q .r8 (s.regs.get .r8 + s.regs.get .r9)).setRip (s.rip + 3) := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
    Cpu.writeOperand,getReg_q,trunc_q,Flags.addResult] <;> rfl

private theorem chooseStep (s : Cpu) (h : Live s) (cc : Cc) (d x : GPR) :
    step (choose cc d x) s = next (put s d
       (if cc.eval s.flags then s.regs.get x else s.regs.get d)) 4 := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,choose,hlive,Op.lockIllegal,Cpu.readOperand,getReg_q,Cpu.setReg,Value.writeView,trunc_q]
  <;> rfl

variable {e : Env} {m : Memory} {a : Args}

private def trace (e : Env) : Log := program.map fun r => (e.base+addr r.1,r.2.1)

private def accesses (e : Env) (a : Args) : List DataAccess :=
  [⟨false,addr a.view,8⟩,
   ⟨false,addr (a.view+8),8⟩,
   ⟨false,addr (a.view+16),8⟩,
   ⟨false,addr (a.view+24),8⟩,
   ⟨true,addr a.out,8⟩,
   ⟨true,addr (a.out+8),8⟩,
   ⟨true,addr (a.out+16),8⟩,
   ⟨true,addr (a.out+24),8⟩,
   ⟨true,addr (a.out+32),8⟩,
   ⟨false,e.cpu.regs.get .rsp,8⟩]

theorem execution (ha : admitted e m a) (he : Entry m a) :
    Runs e m a e.cpu (trace e) (accesses e a) := by
  let s0 := e.cpu
  have bytes : bytesLoaded imageBytes e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  have H0 : At e s0 0 e.cpu.mem :=
    ⟨ha.2.live,by rw [← ha.1.offset];exact ha.2.pc,rfl,fun _ _ _ _ => rfl,ha.2.direction,rfl⟩
  have input : e.cpu.regs.get .rdi = addr a.view := ha.2.argValues 0 (by simp [argsList])


  have output : e.cpu.regs.get .rsi = addr a.out := ha.2.argValues 1 (by simp [argsList])
  let slot := addr (u64At m a.view)
  let first := addr (u64At m (a.view+8))
  let off := addr (u64At m (a.view+16))
  let len := addr (u64At m (a.view+24))
  obtain ⟨s1,S0⟩ : ∃ b, b = step (readWord .rax .rdi 0 3) s0 := ⟨_,rfl⟩
  have H1 : At e s1 3 e.cpu.mem := by
    rw [S0,readStep H0.live]
    refine H0.same (len := 3) H0.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have ptr0 : s0.regs.get .rdi + addr 0 = addr (a.view+0) := by
    rw [H0.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have V1_rax : s1.regs.get .rax = slot := by
    rw [S0,readStep H0.live,Cpu.setRip_regs,setReg_q_same,ptr0,H0.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (he.input (by decide : 0 < 4))
  have obs0 : accessOf (readWord .rax .rdi 0 3) s0 = [⟨false,addr (a.view+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact (H0.regs _ (by decide) (by decide) (by decide)).trans input
  obtain ⟨s2,S1⟩ : ∃ b, b = step (readWord .rcx .rdi 8 4) s1 := ⟨_,rfl⟩
  have H2 : At e s2 7 e.cpu.mem := by
    rw [S1,readStep H1.live]
    refine H1.same (len := 4) H1.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (y rfl).elim | rfl
  have V2_rax : s2.regs.get .rax = (slot) := by rw [S1,readStep H1.live];exact V1_rax
  have ptr1 : s1.regs.get .rdi + addr 8 = addr (a.view+8) := by
    rw [H1.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have V2_rcx : s2.regs.get .rcx = first := by
    rw [S1,readStep H1.live,Cpu.setRip_regs,setReg_q_same,ptr1,H1.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (he.input (by decide : 1 < 4))
  have obs1 : accessOf (readWord .rcx .rdi 8 4) s1 = [⟨false,addr (a.view+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact ptr1
  obtain ⟨s3,S2⟩ : ∃ b, b = step (readWord .r8 .rdi 16 4) s2 := ⟨_,rfl⟩
  have H3 : At e s3 11 e.cpu.mem := by
    rw [S2,readStep H2.live]
    refine H2.same (len := 4) H2.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.1 rfl).elim | rfl
  have V3_rax : s3.regs.get .rax = (slot) := by rw [S2,readStep H2.live];exact V2_rax
  have V3_rcx : s3.regs.get .rcx = (first) := by rw [S2,readStep H2.live];exact V2_rcx
  have ptr2 : s2.regs.get .rdi + addr 16 = addr (a.view+16) := by
    rw [H2.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have V3_r8 : s3.regs.get .r8 = off := by
    rw [S2,readStep H2.live,Cpu.setRip_regs,setReg_q_same,ptr2,H2.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (he.input (by decide : 2 < 4))
  have obs2 : accessOf (readWord .r8 .rdi 16 4) s2 = [⟨false,addr (a.view+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact ptr2
  obtain ⟨s4,S3⟩ : ∃ b, b = step (readWord .r9 .rdi 24 4) s3 := ⟨_,rfl⟩
  have H4 : At e s4 15 e.cpu.mem := by
    rw [S3,readStep H3.live]
    refine H3.same (len := 4) H3.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.2 rfl).elim | rfl
  have V4_rax : s4.regs.get .rax = (slot) := by rw [S3,readStep H3.live];exact V3_rax
  have V4_rcx : s4.regs.get .rcx = (first) := by rw [S3,readStep H3.live];exact V3_rcx
  have V4_r8 : s4.regs.get .r8 = (off) := by rw [S3,readStep H3.live];exact V3_r8
  have ptr3 : s3.regs.get .rdi + addr 24 = addr (a.view+24) := by
    rw [H3.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have V4_r9 : s4.regs.get .r9 = len := by
    rw [S3,readStep H3.live,Cpu.setRip_regs,setReg_q_same,ptr3,H3.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (he.input (by decide : 3 < 4))
  have obs3 : accessOf (readWord .r9 .rdi 24 4) s3 = [⟨false,addr (a.view+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact ptr3
  obtain ⟨s5,S4⟩ : ∃ b, b = step (cmpSlot) s4 := ⟨_,rfl⟩
  have H5 : At e s5 18 e.cpu.mem := by
    rw [S4,cmpStep _ H4.live]
    refine H4.same (len := 3) H4.live rfl rfl ?_ rfl rfl
    intro g x y z
    rfl
  have V5_rax : s5.regs.get .rax = (slot) := by rw [S4,cmpStep _ H4.live];exact V4_rax
  have V5_rcx : s5.regs.get .rcx = (first) := by rw [S4,cmpStep _ H4.live];exact V4_rcx
  have V5_r8 : s5.regs.get .r8 = (off) := by rw [S4,cmpStep _ H4.live];exact V4_r8
  have V5_r9 : s5.regs.get .r9 = (len) := by rw [S4,cmpStep _ H4.live];exact V4_r9
  have C5 : Cc.eval .b s5.flags = decide (slot < first) := by
    rw [S4,cmpStep _ H4.live]
    change Cc.eval .b (Flags.sub .q (s4.regs.get .rax) (s4.regs.get .rcx) s4.flags) = _
    rw [below,V4_rax,V4_rcx]
  obtain ⟨s6,S5⟩ : ∃ b, b = step (choose .b .rcx .rax) s5 := ⟨_,rfl⟩
  have H6 : At e s6 22 e.cpu.mem := by
    rw [S5,chooseStep _ H5.live]
    refine H5.same (len := 4) H5.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (y rfl).elim | rfl
  have V6_rax : s6.regs.get .rax = (slot) := by rw [S5,chooseStep _ H5.live];exact V5_rax
  have V6_r8 : s6.regs.get .r8 = (off) := by rw [S5,chooseStep _ H5.live];exact V5_r8
  have V6_r9 : s6.regs.get .r9 = (len) := by rw [S5,chooseStep _ H5.live];exact V5_r9
  have V6_rcx : s6.regs.get .rcx = if slot < first then slot else first := by
    rw [S5,chooseStep _ H5.live]
    change (if Cc.eval .b s5.flags then s5.regs.get .rax else s5.regs.get .rcx) = _
    rw [C5,V5_rax,V5_rcx];simp only [decide_eq_true_eq]
  obtain ⟨s7,S6⟩ : ∃ b, b = step (extendLen) s6 := ⟨_,rfl⟩
  have H7 : At e s7 26 e.cpu.mem := by
    rw [S6,extendStep _ H6.live]
    refine H6.same (len := 4) H6.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.2 rfl).elim | rfl
  have V7_rax : s7.regs.get .rax = (slot) := by rw [S6,extendStep _ H6.live];exact V6_rax
  have V7_rcx : s7.regs.get .rcx = (if slot < first then slot else first) := by rw [S6,extendStep _ H6.live];exact V6_rcx
  have V7_r8 : s7.regs.get .r8 = (off) := by rw [S6,extendStep _ H6.live];exact V6_r8
  have V7_r9 : s7.regs.get .r9 = len + 87 := by
    rw [S6,extendStep _ H6.live,Cpu.setRip_regs,setReg_q_same,V6_r9]
  obtain ⟨s8,S7⟩ : ∃ b, b = step (alignLen) s7 := ⟨_,rfl⟩
  have H8 : At e s8 30 e.cpu.mem := by
    rw [S7,alignStep _ H7.live]
    refine H7.same (len := 4) H7.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.2 rfl).elim | rfl
  have V8_rax : s8.regs.get .rax = (slot) := by rw [S7,alignStep _ H7.live];exact V7_rax
  have V8_rcx : s8.regs.get .rcx = (if slot < first then slot else first) := by rw [S7,alignStep _ H7.live];exact V7_rcx
  have V8_r8 : s8.regs.get .r8 = (off) := by rw [S7,alignStep _ H7.live];exact V7_r8
  have V8_r9 : s8.regs.get .r9 = (len + 87) &&& (-8) := by
    rw [S7,alignStep _ H7.live,Cpu.setRip_regs,setReg_q_same,V7_r9]
  obtain ⟨s9,S8⟩ : ∃ b, b = step (addOffset) s8 := ⟨_,rfl⟩
  have H9 : At e s9 33 e.cpu.mem := by
    rw [S8,offsetStep _ H8.live]
    refine H8.same (len := 3) H8.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.1 rfl).elim | rfl
  have V9_rax : s9.regs.get .rax = (slot) := by rw [S8,offsetStep _ H8.live];exact V8_rax
  have V9_rcx : s9.regs.get .rcx = (if slot < first then slot else first) := by rw [S8,offsetStep _ H8.live];exact V8_rcx
  have V9_r9 : s9.regs.get .r9 = ((len + 87) &&& (-8)) := by rw [S8,offsetStep _ H8.live];exact V8_r9
  have V9_r8 : s9.regs.get .r8 = off + ((len + 87) &&& (-8)) := by
    rw [S8,offsetStep _ H8.live,Cpu.setRip_regs,setReg_q_same,V8_r9,V8_r8]
  have f9 : Filled m a 0 s9.mem.read := by
    rw [H9.memory,show e.cpu.mem.read = m from funext ha.2.memory]
    exact empty ..
  obtain ⟨s10,S9⟩ : ∃ b, b = step (writeWord .rax .rsi 0 3) s9 := ⟨_,rfl⟩
  have ptr9 : s9.regs.get .rsi + addr 0 = addr (cell a 0) := by
    rw [H9.regs _ (by decide) (by decide) (by decide),output,← BitVec.ofNat_add];rfl
  have H10 : At e s10 36 s10.mem := by
    rw [S9,writeStep H9.live]
    refine ⟨H9.live,?_,rfl,H9.regs,H9.direction,H9.fp⟩
    change s9.rip + addr 3 = _
    rw [H9.pc,BitVec.add_assoc];rfl
  have W9 : s9.regs.get .rax = addr (value m a 0) := by
    rw [V9_rax]
    simp only [value,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition,slot,first,off,len]
  have f10 : Filled m a 1 s10.mem.read := by
    rw [S9,writeStep H9.live]
    change Filled _ _ _ (s9.mem.writeSize .q _ _).read
    rw [ptr9,W9]
    have hf := he.wordFit (by decide : 0 < 5)
    exact f9.next he (by decide)
      ⟨valueLt m a _,(readLE_write8 s9.mem _ (addr (value m a 0)) hf).trans (Nat.mod_eq_of_lt (valueLt m a 0))⟩
      (writeSize_q_unchanged s9.mem _ _ hf)
  have obs9 : accessOf (writeWord .rax .rsi 0 3) s9 = [⟨true,addr (a.out+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,writeWord,Ea.addr,Ea.offset]
    <;> exact (H9.regs _ (by decide) (by decide) (by decide)).trans output
  have V10_rax : s10.regs.get .rax = (slot) := by rw [S9,writeStep H9.live];exact V9_rax
  have V10_rcx : s10.regs.get .rcx = (if slot < first then slot else first) := by rw [S9,writeStep H9.live];exact V9_rcx
  have V10_r8 : s10.regs.get .r8 = (off + ((len + 87) &&& (-8))) := by rw [S9,writeStep H9.live];exact V9_r8
  obtain ⟨s11,S10⟩ : ∃ b, b = step (writeWord .rcx .rsi 8 4) s10 := ⟨_,rfl⟩
  have ptr10 : s10.regs.get .rsi + addr 8 = addr (cell a 1) := by
    rw [H10.regs _ (by decide) (by decide) (by decide),output,← BitVec.ofNat_add];rfl
  have H11 : At e s11 40 s11.mem := by
    rw [S10,writeStep H10.live]
    refine ⟨H10.live,?_,rfl,H10.regs,H10.direction,H10.fp⟩
    change s10.rip + addr 4 = _
    rw [H10.pc,BitVec.add_assoc];rfl
  have W10 : s10.regs.get .rcx = addr (value m a 1) := by
    rw [V10_rcx]
    simp only [value,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition,slot,first,off,len]
  have f11 : Filled m a 2 s11.mem.read := by
    rw [S10,writeStep H10.live]
    change Filled _ _ _ (s10.mem.writeSize .q _ _).read
    rw [ptr10,W10]
    have hf := he.wordFit (by decide : 1 < 5)
    exact f10.next he (by decide)
      ⟨valueLt m a _,(readLE_write8 s10.mem _ (addr (value m a 1)) hf).trans (Nat.mod_eq_of_lt (valueLt m a 1))⟩
      (writeSize_q_unchanged s10.mem _ _ hf)
  have obs10 : accessOf (writeWord .rcx .rsi 8 4) s10 = [⟨true,addr (a.out+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,writeWord,Ea.addr,Ea.offset]
    <;> exact ptr10
  have V11_rax : s11.regs.get .rax = (slot) := by rw [S10,writeStep H10.live];exact V10_rax
  have V11_r8 : s11.regs.get .r8 = (off + ((len + 87) &&& (-8))) := by rw [S10,writeStep H10.live];exact V10_r8
  obtain ⟨s12,S11⟩ : ∃ b, b = step (shift) s11 := ⟨_,rfl⟩
  obtain ⟨live,mm,pc,df,word,keep⟩ := shiftStep s11 H11.live
  have H12 : At e s12 44 s11.mem := by
    rw [S11]
    exact H11.same (len := 4) live pc mm (fun g x _ _ => keep g x) df (shiftFP H11.live)
  have f12 : Filled m a 2 s12.mem.read := H12.memory.symm ▸ f11
  have V12_rax : s12.regs.get .rax = slot >>> 13 := by rw [S11,word,V11_rax]
  have V12_r8 : s12.regs.get .r8 = off + ((len + 87) &&& (-8)) := by
    rw [S11,keep _ (by decide),V11_r8]
  obtain ⟨s13,S12⟩ : ∃ b, b = step (writeWord .rax .rsi 16 4) s12 := ⟨_,rfl⟩
  have ptr12 : s12.regs.get .rsi + addr 16 = addr (cell a 2) := by
    rw [H12.regs _ (by decide) (by decide) (by decide),output,← BitVec.ofNat_add];rfl
  have H13 : At e s13 48 s13.mem := by
    rw [S12,writeStep H12.live]
    refine ⟨H12.live,?_,rfl,H12.regs,H12.direction,H12.fp⟩
    change s12.rip + addr 4 = _
    rw [H12.pc,BitVec.add_assoc];rfl
  have W12 : s12.regs.get .rax = addr (value m a 2) := by
    rw [V12_rax]
    simp only [value,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition,slot,first,off,len]
  have f13 : Filled m a 3 s13.mem.read := by
    rw [S12,writeStep H12.live]
    change Filled _ _ _ (s12.mem.writeSize .q _ _).read
    rw [ptr12,W12]
    have hf := he.wordFit (by decide : 2 < 5)
    exact f12.next he (by decide)
      ⟨valueLt m a _,(readLE_write8 s12.mem _ (addr (value m a 2)) hf).trans (Nat.mod_eq_of_lt (valueLt m a 2))⟩
      (writeSize_q_unchanged s12.mem _ _ hf)
  have obs12 : accessOf (writeWord .rax .rsi 16 4) s12 = [⟨true,addr (a.out+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,writeWord,Ea.addr,Ea.offset]
    <;> exact ptr12
  have V13_r8 : s13.regs.get .r8 = (off + ((len + 87) &&& (-8))) := by rw [S12,writeStep H12.live];exact V12_r8
  obtain ⟨s14,S13⟩ : ∃ b, b = step (writeWord .r8 .rsi 24 4) s13 := ⟨_,rfl⟩
  have ptr13 : s13.regs.get .rsi + addr 24 = addr (cell a 3) := by
    rw [H13.regs _ (by decide) (by decide) (by decide),output,← BitVec.ofNat_add];rfl
  have H14 : At e s14 52 s14.mem := by
    rw [S13,writeStep H13.live]
    refine ⟨H13.live,?_,rfl,H13.regs,H13.direction,H13.fp⟩
    change s13.rip + addr 4 = _
    rw [H13.pc,BitVec.add_assoc];rfl
  have W13 : s13.regs.get .r8 = addr (value m a 3) := by
    rw [V13_r8]
    simp only [value,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition,slot,first,off,len]
  have f14 : Filled m a 4 s14.mem.read := by
    rw [S13,writeStep H13.live]
    change Filled _ _ _ (s13.mem.writeSize .q _ _).read
    rw [ptr13,W13]
    have hf := he.wordFit (by decide : 3 < 5)
    exact f13.next he (by decide)
      ⟨valueLt m a _,(readLE_write8 s13.mem _ (addr (value m a 3)) hf).trans (Nat.mod_eq_of_lt (valueLt m a 3))⟩
      (writeSize_q_unchanged s13.mem _ _ hf)
  have obs13 : accessOf (writeWord .r8 .rsi 24 4) s13 = [⟨true,addr (a.out+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,writeWord,Ea.addr,Ea.offset]
    <;> exact ptr13
  obtain ⟨s15,S14⟩ : ∃ b, b = step (clear .r9) s14 := ⟨_,rfl⟩
  have H15 : At e s15 55 s14.mem := by
    rw [S14,clearStep _ _ H14.live]
    refine H14.same (len := 3) H14.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.2 rfl).elim | rfl
  have f15 : Filled m a 4 s15.mem.read := H15.memory.symm ▸ f14
  have V15_r9 : s15.regs.get .r9 = 0 := by rw [S14,clearStep _ _ H14.live];rfl
  obtain ⟨s16,S15⟩ : ∃ b, b = step (writeWord .r9 .rsi 32 4) s15 := ⟨_,rfl⟩
  have ptr15 : s15.regs.get .rsi + addr 32 = addr (cell a 4) := by
    rw [H15.regs _ (by decide) (by decide) (by decide),output,← BitVec.ofNat_add];rfl
  have H16 : At e s16 59 s16.mem := by
    rw [S15,writeStep H15.live]
    refine ⟨H15.live,?_,rfl,H15.regs,H15.direction,H15.fp⟩
    change s15.rip + addr 4 = _
    rw [H15.pc,BitVec.add_assoc];rfl
  have W15 : s15.regs.get .r9 = addr (value m a 4) := by
    rw [V15_r9]
    simp only [value,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition,slot,first,off,len]
  have f16 : Filled m a 5 s16.mem.read := by
    rw [S15,writeStep H15.live]
    change Filled _ _ _ (s15.mem.writeSize .q _ _).read
    rw [ptr15,W15]
    have hf := he.wordFit (by decide : 4 < 5)
    exact f15.next he (by decide)
      ⟨valueLt m a _,(readLE_write8 s15.mem _ (addr (value m a 4)) hf).trans (Nat.mod_eq_of_lt (valueLt m a 4))⟩
      (writeSize_q_unchanged s15.mem _ _ hf)
  have obs15 : accessOf (writeWord .r9 .rsi 32 4) s15 = [⟨true,addr (a.out+32),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,writeWord,Ea.addr,Ea.offset]
    <;> exact ptr15
  refine prepend ha H0 bytes (op := readWord .rax .rdi 0 3) rfl (by decide) S0
    rfl rfl rfl (items := [⟨false,addr (a.view+0),8⟩]) obs0 ?_
  refine prepend ha H1 (H1.memory.symm ▸ bytes) (op := readWord .rcx .rdi 8 4) rfl (by decide) S1
    rfl rfl rfl (items := [⟨false,addr (a.view+8),8⟩]) obs1 ?_
  refine prepend ha H2 (H2.memory.symm ▸ bytes) (op := readWord .r8 .rdi 16 4) rfl (by decide) S2
    rfl rfl rfl (items := [⟨false,addr (a.view+16),8⟩]) obs2 ?_
  refine prepend ha H3 (H3.memory.symm ▸ bytes) (op := readWord .r9 .rdi 24 4) rfl (by decide) S3
    rfl rfl rfl (items := [⟨false,addr (a.view+24),8⟩]) obs3 ?_
  refine prepend ha H4 (H4.memory.symm ▸ bytes) (op := cmpSlot) rfl (by decide) S4
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H5 (H5.memory.symm ▸ bytes) (op := choose .b .rcx .rax) rfl (by decide) S5
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H6 (H6.memory.symm ▸ bytes) (op := extendLen) rfl (by decide) S6
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H7 (H7.memory.symm ▸ bytes) (op := alignLen) rfl (by decide) S7
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H8 (H8.memory.symm ▸ bytes) (op := addOffset) rfl (by decide) S8
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H9 (H9.memory.symm ▸ bytes) (op := writeWord .rax .rsi 0 3) rfl (by decide) S9
    rfl rfl rfl (items := [⟨true,addr (a.out+0),8⟩]) obs9 ?_
  refine prepend ha H10 (loaded ha f10.frame) (op := writeWord .rcx .rsi 8 4) rfl (by decide) S10
    rfl rfl rfl (items := [⟨true,addr (a.out+8),8⟩]) obs10 ?_
  refine prepend ha H11 (loaded ha f11.frame) (op := shift) rfl (by decide) S11
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H12 (loaded ha f12.frame) (op := writeWord .rax .rsi 16 4) rfl (by decide) S12
    rfl rfl rfl (items := [⟨true,addr (a.out+16),8⟩]) obs12 ?_
  refine prepend ha H13 (loaded ha f13.frame) (op := writeWord .r8 .rsi 24 4) rfl (by decide) S13
    rfl rfl rfl (items := [⟨true,addr (a.out+24),8⟩]) obs13 ?_
  refine prepend ha H14 (loaded ha f14.frame) (op := clear .r9) rfl (by decide) S14
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H15 (loaded ha f15.frame) (op := writeWord .r9 .rsi 32 4) rfl (by decide) S15
    rfl rfl rfl (items := [⟨true,addr (a.out+32),8⟩]) obs15 ?_
  obtain ⟨s17,S16⟩ : ∃ b, b = step zeroStatus s16 := ⟨_,rfl⟩
  obtain ⟨H17,v17⟩ := zeroed H16 S16
  exact prepend ha H16 (loaded ha f16.frame) (op := zeroStatus) rfl (by decide) S16
    rfl rfl rfl (items := []) rfl (done ha 61 rfl (by decide) s17 H17 0 v17 ⟨f16.finish he,f16.frame⟩)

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


  rcases hraw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [← hwrite];exact  (accessInside (off := 0) (len := 8) (w := false) (he.viewFit) (by decide) hp)
  · rw [← hwrite];exact  (accessInside (off := 8) (len := 8) (w := false) (he.viewFit) (by decide) hp)
  · rw [← hwrite];exact  (accessInside (off := 16) (len := 8) (w := false) (he.viewFit) (by decide) hp)
  · rw [← hwrite];exact  (accessInside (off := 24) (len := 8) (w := false) (he.viewFit) (by decide) hp)
  · rw [← hwrite];exact (accessInside (off := 0) (len := 8) (w := true) (he.outFit) (by decide) hp)
  · rw [← hwrite];exact (accessInside (off := 8) (len := 8) (w := true) (he.outFit) (by decide) hp)
  · rw [← hwrite];exact (accessInside (off := 16) (len := 8) (w := true) (he.outFit) (by decide) hp)
  · rw [← hwrite];exact (accessInside (off := 24) (len := 8) (w := true) (he.outFit) (by decide) hp)
  · rw [← hwrite];exact (accessInside (off := 32) (len := 8) (w := true) (he.outFit) (by decide) hp)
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
            stack := by change stackUse e _ ≤ 8; rw [stackExact hsp (by simp [trace, program, observe])]
                        exact Nat.le_refl _
            steps := Nat.le_refl 18 }, habi⟩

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

abbrev ControlTrace : Prop := Lantern.Reference.NodeArchiveDone.ControlTrace (machine) controlExecution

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

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000
  let args : Args := ⟨0x20038, 0x30000⟩
  let mem : Mem := mkCodeMem base imageBytes
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((Regs.set default .rdi (addr args.view)).set .rsi (addr args.out)).set .rsp 0x10008 }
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
      rcases hi with rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
      rcases h with rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes).size)
        rw [bodySize]; unfold bodyLen; bv_omega
      · change ¬Within 0x20038 32 p; unfold Within; omega
      · change ¬(Within 0x30000 40 p); unfold Within; omega
    · intro p hp
      change Within 0x30000 40 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; unfold bodyLen; bv_omega

end Lantern.X86_64.lantern_node_archive_done
