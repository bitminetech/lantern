import LanternProofs.X86_64.lantern_validator_room.Steps
import LanternReference.AppBase64url
import LanternModels.X86_64.lantern_app_base64urlImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.lantern_app_base64url

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppBase64url Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 5000000


set_option maxRecDepth 12000

abbrev stepBound (_ : Memory) (_ : Args)   := 33

abbrev imageBytes := lantern_app_base64url.bytes0
private abbrev bodyLen := 118

private def readWord (rd base : GPR) (d len : Nat) : Instr :=
  ⟨.mov .q (.reg rd) (.mem {base := some base,disp := addr d}),len⟩

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev next (s : Cpu) (k : Nat) : Cpu := {s with rip := s.rip + addr k}
private abbrev put (s : Cpu) (r : GPR) (v : Val) : Cpu := {s with regs := s.regs.set r v}
open Lantern.Proofs.X86_64.lantern_validator_room (fixed shlStep shrStep shifted)
private abbrev duplicate : Instr := ⟨.mov .q (.reg .rax) (.reg .r8),3⟩
private abbrev plus : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rsi),3⟩
private abbrev mask : Instr := ⟨.bin .and .q (.reg .rax) (.imm 255),6⟩
private def writeWord (r base : GPR) (off len : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some base,disp := addr off}) (.reg r),len⟩


def program : List (Nat × Instr × List UInt8) :=
  [(0, readWord .r8 .rdi 0 3, [0x4c,0x8b,0x07]),
   (3, duplicate, [0x4c,0x89,0xc0]),
   (6, fixed .shr .rax 24 4, [0x48,0xc1,0xe8,0x18]),
   (10, mask, [0x48,0x25,0xff,0x00,0x00,0x00]),
   (16, fixed .shl .rax 3 4, [0x48,0xc1,0xe0,0x03]),
   (20, plus, [0x48,0x01,0xf0]),
   (23, readWord .rcx .rax 0 3, [0x48,0x8b,0x08]),
   (26, duplicate, [0x4c,0x89,0xc0]),
   (29, fixed .shr .rax 16 4, [0x48,0xc1,0xe8,0x10]),
   (33, mask, [0x48,0x25,0xff,0x00,0x00,0x00]),
   (39, fixed .shl .rax 3 4, [0x48,0xc1,0xe0,0x03]),
   (43, plus, [0x48,0x01,0xf0]),
   (46, readWord .rax .rax 0 3, [0x48,0x8b,0x00]),
   (49, fixed .shl .rax 6 4, [0x48,0xc1,0xe0,0x06]),
   (53, ⟨.bin .or .q (.reg .rcx) (.reg .rax),3⟩, [0x48,0x09,0xc1]),
   (56, duplicate, [0x4c,0x89,0xc0]),
   (59, fixed .shr .rax 8 4, [0x48,0xc1,0xe8,0x08]),
   (63, mask, [0x48,0x25,0xff,0x00,0x00,0x00]),
   (69, fixed .shl .rax 3 4, [0x48,0xc1,0xe0,0x03]),
   (73, plus, [0x48,0x01,0xf0]),
   (76, readWord .rax .rax 0 3, [0x48,0x8b,0x00]),
   (79, fixed .shl .rax 12 4, [0x48,0xc1,0xe0,0x0c]),
   (83, ⟨.bin .or .q (.reg .rcx) (.reg .rax),3⟩, [0x48,0x09,0xc1]),
   (86, duplicate, [0x4c,0x89,0xc0]),
   (89, mask, [0x48,0x25,0xff,0x00,0x00,0x00]),
   (95, fixed .shl .rax 3 4, [0x48,0xc1,0xe0,0x03]),
   (99, plus, [0x48,0x01,0xf0]),
   (102, readWord .rax .rax 0 3, [0x48,0x8b,0x00]),
   (105, fixed .shl .rax 18 4, [0x48,0xc1,0xe0,0x12]),
   (109, ⟨.bin .or .q (.reg .rcx) (.reg .rax),3⟩, [0x48,0x09,0xc1]),
   (112, writeWord .rcx .rdx 0 3, [0x48,0x89,0x0a]),
   (115, zeroStatus, [0x31,0xc0]),
   (117, returnInstr, [0xc3])]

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
  have inCode : Lantern.Proofs.X86_64.Contract.code e (e.base + addr j.val) := by
    unfold Lantern.Proofs.X86_64.Contract.code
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

private theorem duplicateStep (s : Cpu) (h : Live s) :
    step duplicate s = (s.setReg .q .rax (s.regs.get .r8)).setRip (s.rip+3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,duplicate,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q]

private theorem plusStep (s : Cpu) (h : Live s) :
    step plus s =
      ((s.setFlags (Flags.add .q (s.regs.get .rax) (s.regs.get .rsi) s.flags)).setReg .q .rax
        (s.regs.get .rax + s.regs.get .rsi)).setRip (s.rip+3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,plus,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult]

private theorem maskStep (s : Cpu) (h : Live s) :
    step mask s =
      ((s.undefBit.snd.setFlags
        (Flags.logic .q (s.regs.get .rax &&& 255) (s.oracle.bits s.oracle.cursor) s.flags)).setReg
          .q .rax (s.regs.get .rax &&& 255)).setRip (s.rip + addr 6) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,mask,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q] <;> rfl

private theorem orStep (s : Cpu) (h : Live s) (d b : GPR) :
    step ⟨.bin .or .q (.reg d) (.reg b),3⟩ s =
      ((s.undefBit.snd.setFlags
        (Flags.logic .q (s.regs.get d ||| s.regs.get b) (s.oracle.bits s.oracle.cursor) s.flags)).setReg
          .q d (s.regs.get d ||| s.regs.get b)).setRip (s.rip + addr 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q] <;> rfl

private theorem shiftKeep (s : Cpu) (kind : ShiftKind) (k : Nat) (v : Val) (r : GPR) (hr : r ≠ .rax) :
    (shifted s kind .rax k v 4).regs.get r = s.regs.get r := by
  cases r <;> first | exact (hr rfl).elim | rfl

private theorem shiftResult (s : Cpu) (kind : ShiftKind) (k : Nat) (v : Val) :
    (shifted s kind .rax k v 4).regs.get .rax = v := rfl

private theorem At.shift {e : Env} {s : Cpu} {off : Nat} {mem : Mem}
    (h : At e s off mem) (kind : ShiftKind) (k : Nat) (v : Val) :
    At e (shifted s kind .rax k v 4) (off + 4) mem := by
  refine h.same (len := 4) h.live rfl rfl ?_ rfl rfl
  intro g x y z
  cases g <;> first | exact (x rfl).elim | rfl

private def trace (e : Env) : Log := program.map fun r => (e.base+addr r.1,r.2.1)


private def accesses (e : Env) (a : Args) : List DataAccess :=
  [⟨false,addr (a.view+0),8⟩,
   ⟨false,addr (loc a 24),8⟩,
   ⟨false,addr (loc a 16),8⟩,
   ⟨false,addr (loc a 8),8⟩,
   ⟨false,addr (loc a 0),8⟩,
   ⟨true,addr (a.out+0),8⟩,
   ⟨false,e.cpu.regs.get .rsp,8⟩]

theorem execution (ha : admitted e m a) (he : Entry m a) :
    Runs e m a e.cpu (trace e) (accesses e a) := by
  let s0 := e.cpu
  have bytes : bytesLoaded imageBytes e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  have H0 : At e s0 0 e.cpu.mem :=
    ⟨ha.2.live,by rw [← ha.1.offset];exact ha.2.pc,rfl,fun _ _ _ _ => rfl,ha.2.direction,rfl⟩
  have input : e.cpu.regs.get .rdi = addr a.view := ha.2.argValues 0 (by simp [argsList])



  have tablePtr : e.cpu.regs.get .rsi = addr a.table := ha.2.argValues 1 (by simp [argsList])
  have outputPtr : e.cpu.regs.get .rdx = addr a.out := ha.2.argValues 2 (by simp [argsList])
  obtain ⟨s1,S0⟩ : ∃ b, b = step (readWord .r8 .rdi 0 3) s0 := ⟨_,rfl⟩
  have H1 : At e s1 3 e.cpu.mem := by
    rewrite [S0,readStep H0.live]
    refine H0.same (len := 3) H0.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (z.1 rfl).elim | rfl
  have ptr0 : s0.regs.get .rdi + addr 0 = addr (a.view+0) := by
    rw [H0.regs _ (by decide) (by decide) (by decide),input,← BitVec.ofNat_add]
  have V1_r8 : s1.regs.get .r8 = addr a.bits := by
    rewrite [S0,readStep H0.live,Cpu.setRip_regs,setReg_q_same,ptr0,H0.memory]
    rw [← he.group];exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory he.viewFit
  have obs0 : accessOf (readWord .r8 .rdi 0 3) s0 = [⟨false,addr (a.view+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset]
    <;> exact (H0.regs _ (by decide) (by decide) (by decide)).trans input
  obtain ⟨s2,S1⟩ : ∃ b, b = step (duplicate) s1 := ⟨_,rfl⟩
  have H2 : At e s2 6 e.cpu.mem := by
    rewrite [S1,duplicateStep _ H1.live]
    refine H1.same (len := 3) H1.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have V2_r8 : s2.regs.get .r8 = addr a.bits := by
    rewrite [S1,duplicateStep _ H1.live];exact V1_r8
  have V2_rax : s2.regs.get .rax = addr a.bits := by
    rewrite [S1,duplicateStep _ H1.live]
    rw [Cpu.setRip_regs,setReg_q_same,V1_r8]
  obtain ⟨s3,S2⟩ : ∃ b, b = step (fixed .shr .rax 24 4) s2 := ⟨_,rfl⟩
  have H3 : At e s3 10 e.cpu.mem := by
    rewrite [S2,shrStep _ .rax 24 24 4 H2.live (by decide) (by decide)]
    exact H2.shift _ _ _
  have V3_r8 : s3.regs.get .r8 = addr a.bits := by
    rewrite [S2,shrStep _ .rax 24 24 4 H2.live (by decide) (by decide)];rewrite [shiftKeep _ _ _ _ _ (by decide)];exact V2_r8
  have V3_rax : s3.regs.get .rax = addr a.bits >>> 24 := by
    rewrite [S2,shrStep _ .rax 24 24 4 H2.live (by decide) (by decide)]
    rewrite [shiftResult]
    change s2.regs.get .rax >>> 24 = _
    rw [V2_rax]
  obtain ⟨s4,S3⟩ : ∃ b, b = step (mask) s3 := ⟨_,rfl⟩
  have H4 : At e s4 16 e.cpu.mem := by
    rewrite [S3,maskStep _ H3.live]
    refine H3.same (len := 6) H3.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have V4_r8 : s4.regs.get .r8 = addr a.bits := by
    rewrite [S3,maskStep _ H3.live];exact V3_r8
  have V4_rax : s4.regs.get .rax = (addr a.bits >>> 24) &&& 255 := by
    rewrite [S3,maskStep _ H3.live]
    rw [Cpu.setRip_regs,setReg_q_same,V3_rax]
  obtain ⟨s5,S4⟩ : ∃ b, b = step (fixed .shl .rax 3 4) s4 := ⟨_,rfl⟩
  have H5 : At e s5 20 e.cpu.mem := by
    rewrite [S4,shlStep _ .rax 3 3 4 H4.live (by decide) (by decide)]
    exact H4.shift _ _ _
  have V5_r8 : s5.regs.get .r8 = addr a.bits := by
    rewrite [S4,shlStep _ .rax 3 3 4 H4.live (by decide) (by decide)];rewrite [shiftKeep _ _ _ _ _ (by decide)];exact V4_r8
  have V5_rax : s5.regs.get .rax = ((addr a.bits >>> 24) &&& 255) <<< 3 := by
    rewrite [S4,shlStep _ .rax 3 3 4 H4.live (by decide) (by decide)]
    rewrite [shiftResult]
    change s4.regs.get .rax <<< 3 = _
    rw [V4_rax]
  obtain ⟨s6,S5⟩ : ∃ b, b = step (plus) s5 := ⟨_,rfl⟩
  have H6 : At e s6 23 e.cpu.mem := by
    rewrite [S5,plusStep _ H5.live]
    refine H5.same (len := 3) H5.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have V6_r8 : s6.regs.get .r8 = addr a.bits := by
    rewrite [S5,plusStep _ H5.live];exact V5_r8
  have V6_rax : s6.regs.get .rax = addr (loc a 24) := by
    rewrite [S5,plusStep _ H5.live]
    rw [Cpu.setRip_regs,setReg_q_same,V5_rax,H5.regs .rsi (by decide) (by decide) (by decide),tablePtr,BitVec.add_comm]
    exact tableAddr he 24
  obtain ⟨s7,S6⟩ : ∃ b, b = step (readWord .rcx .rax 0 3) s6 := ⟨_,rfl⟩
  have H7 : At e s7 26 e.cpu.mem := by
    rewrite [S6,readStep H6.live]
    refine H6.same (len := 3) H6.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (y rfl).elim | rfl
  have ptr6 : s6.regs.get .rax + addr 0 = addr (loc a 24) := by
    rw [V6_rax];exact BitVec.add_zero _
  have obs6 : accessOf (readWord .rcx .rax 0 3) s6 = [⟨false,addr (loc a 24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset,V6_rax]
  have V7_r8 : s7.regs.get .r8 = addr a.bits := by
    rewrite [S6,readStep H6.live];exact V6_r8
  have V7_rax : s7.regs.get .rax = addr (loc a 24) := by
    rewrite [S6,readStep H6.live];exact V6_rax
  have V7_rcx : s7.regs.get .rcx = word m (loc a 24) := by
    rewrite [S6,readStep H6.live]
    rw [Cpu.setRip_regs,setReg_q_same,ptr6,H6.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (he.locFit 24)
  obtain ⟨s8,S7⟩ : ∃ b, b = step (duplicate) s7 := ⟨_,rfl⟩
  have H8 : At e s8 29 e.cpu.mem := by
    rewrite [S7,duplicateStep _ H7.live]
    refine H7.same (len := 3) H7.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have V8_r8 : s8.regs.get .r8 = addr a.bits := by
    rewrite [S7,duplicateStep _ H7.live];exact V7_r8
  have V8_rax : s8.regs.get .rax = addr a.bits := by
    rewrite [S7,duplicateStep _ H7.live]
    rw [Cpu.setRip_regs,setReg_q_same,V7_r8]
  have V8_rcx : s8.regs.get .rcx = word m (loc a 24) := by
    rewrite [S7,duplicateStep _ H7.live];exact V7_rcx
  obtain ⟨s9,S8⟩ : ∃ b, b = step (fixed .shr .rax 16 4) s8 := ⟨_,rfl⟩
  have H9 : At e s9 33 e.cpu.mem := by
    rewrite [S8,shrStep _ .rax 16 16 4 H8.live (by decide) (by decide)]
    exact H8.shift _ _ _
  have V9_r8 : s9.regs.get .r8 = addr a.bits := by
    rewrite [S8,shrStep _ .rax 16 16 4 H8.live (by decide) (by decide)];rewrite [shiftKeep _ _ _ _ _ (by decide)];exact V8_r8
  have V9_rax : s9.regs.get .rax = addr a.bits >>> 16 := by
    rewrite [S8,shrStep _ .rax 16 16 4 H8.live (by decide) (by decide)]
    rewrite [shiftResult]
    change s8.regs.get .rax >>> 16 = _
    rw [V8_rax]
  have V9_rcx : s9.regs.get .rcx = word m (loc a 24) := by
    rewrite [S8,shrStep _ .rax 16 16 4 H8.live (by decide) (by decide)];rewrite [shiftKeep _ _ _ _ _ (by decide)];exact V8_rcx
  obtain ⟨s10,S9⟩ : ∃ b, b = step (mask) s9 := ⟨_,rfl⟩
  have H10 : At e s10 39 e.cpu.mem := by
    rewrite [S9,maskStep _ H9.live]
    refine H9.same (len := 6) H9.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have V10_r8 : s10.regs.get .r8 = addr a.bits := by
    rewrite [S9,maskStep _ H9.live];exact V9_r8
  have V10_rax : s10.regs.get .rax = (addr a.bits >>> 16) &&& 255 := by
    rewrite [S9,maskStep _ H9.live]
    rw [Cpu.setRip_regs,setReg_q_same,V9_rax]
  have V10_rcx : s10.regs.get .rcx = word m (loc a 24) := by
    rewrite [S9,maskStep _ H9.live];exact V9_rcx
  obtain ⟨s11,S10⟩ : ∃ b, b = step (fixed .shl .rax 3 4) s10 := ⟨_,rfl⟩
  have H11 : At e s11 43 e.cpu.mem := by
    rewrite [S10,shlStep _ .rax 3 3 4 H10.live (by decide) (by decide)]
    exact H10.shift _ _ _
  have V11_r8 : s11.regs.get .r8 = addr a.bits := by
    rewrite [S10,shlStep _ .rax 3 3 4 H10.live (by decide) (by decide)];rewrite [shiftKeep _ _ _ _ _ (by decide)];exact V10_r8
  have V11_rax : s11.regs.get .rax = ((addr a.bits >>> 16) &&& 255) <<< 3 := by
    rewrite [S10,shlStep _ .rax 3 3 4 H10.live (by decide) (by decide)]
    rewrite [shiftResult]
    change s10.regs.get .rax <<< 3 = _
    rw [V10_rax]
  have V11_rcx : s11.regs.get .rcx = word m (loc a 24) := by
    rewrite [S10,shlStep _ .rax 3 3 4 H10.live (by decide) (by decide)];rewrite [shiftKeep _ _ _ _ _ (by decide)];exact V10_rcx
  obtain ⟨s12,S11⟩ : ∃ b, b = step (plus) s11 := ⟨_,rfl⟩
  have H12 : At e s12 46 e.cpu.mem := by
    rewrite [S11,plusStep _ H11.live]
    refine H11.same (len := 3) H11.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have V12_r8 : s12.regs.get .r8 = addr a.bits := by
    rewrite [S11,plusStep _ H11.live];exact V11_r8
  have V12_rax : s12.regs.get .rax = addr (loc a 16) := by
    rewrite [S11,plusStep _ H11.live]
    rw [Cpu.setRip_regs,setReg_q_same,V11_rax,H11.regs .rsi (by decide) (by decide) (by decide),tablePtr,BitVec.add_comm]
    exact tableAddr he 16
  have V12_rcx : s12.regs.get .rcx = word m (loc a 24) := by
    rewrite [S11,plusStep _ H11.live];exact V11_rcx
  obtain ⟨s13,S12⟩ : ∃ b, b = step (readWord .rax .rax 0 3) s12 := ⟨_,rfl⟩
  have H13 : At e s13 49 e.cpu.mem := by
    rewrite [S12,readStep H12.live]
    refine H12.same (len := 3) H12.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have ptr12 : s12.regs.get .rax + addr 0 = addr (loc a 16) := by
    rw [V12_rax];exact BitVec.add_zero _
  have obs12 : accessOf (readWord .rax .rax 0 3) s12 = [⟨false,addr (loc a 16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset,V12_rax]
  have V13_r8 : s13.regs.get .r8 = addr a.bits := by
    rewrite [S12,readStep H12.live];exact V12_r8
  have V13_rax : s13.regs.get .rax = word m (loc a 16) := by
    rewrite [S12,readStep H12.live]
    rw [Cpu.setRip_regs,setReg_q_same,ptr12,H12.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (he.locFit 16)
  have V13_rcx : s13.regs.get .rcx = word m (loc a 24) := by
    rewrite [S12,readStep H12.live];exact V12_rcx
  obtain ⟨s14,S13⟩ : ∃ b, b = step (fixed .shl .rax 6 4) s13 := ⟨_,rfl⟩
  have H14 : At e s14 53 e.cpu.mem := by
    rewrite [S13,shlStep _ .rax 6 6 4 H13.live (by decide) (by decide)]
    exact H13.shift _ _ _
  have V14_r8 : s14.regs.get .r8 = addr a.bits := by
    rewrite [S13,shlStep _ .rax 6 6 4 H13.live (by decide) (by decide)];rewrite [shiftKeep _ _ _ _ _ (by decide)];exact V13_r8
  have V14_rax : s14.regs.get .rax = word m (loc a 16) <<< 6 := by
    rewrite [S13,shlStep _ .rax 6 6 4 H13.live (by decide) (by decide)]
    rewrite [shiftResult]
    change s13.regs.get .rax <<< 6 = _
    rw [V13_rax]
  have V14_rcx : s14.regs.get .rcx = word m (loc a 24) := by
    rewrite [S13,shlStep _ .rax 6 6 4 H13.live (by decide) (by decide)];rewrite [shiftKeep _ _ _ _ _ (by decide)];exact V13_rcx
  obtain ⟨s15,S14⟩ : ∃ b, b = step (⟨.bin .or .q (.reg .rcx) (.reg .rax),3⟩) s14 := ⟨_,rfl⟩
  have H15 : At e s15 56 e.cpu.mem := by
    rewrite [S14,orStep _ H14.live]
    refine H14.same (len := 3) H14.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (y rfl).elim | rfl
  have V15_r8 : s15.regs.get .r8 = addr a.bits := by
    rewrite [S14,orStep _ H14.live];exact V14_r8
  have V15_rax : s15.regs.get .rax = word m (loc a 16) <<< 6 := by
    rewrite [S14,orStep _ H14.live];exact V14_rax
  have V15_rcx : s15.regs.get .rcx = word m (loc a 24) ||| (word m (loc a 16) <<< 6) := by
    rewrite [S14,orStep _ H14.live]
    rw [Cpu.setRip_regs,setReg_q_same,V14_rcx,V14_rax]
  obtain ⟨s16,S15⟩ : ∃ b, b = step (duplicate) s15 := ⟨_,rfl⟩
  have H16 : At e s16 59 e.cpu.mem := by
    rewrite [S15,duplicateStep _ H15.live]
    refine H15.same (len := 3) H15.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have V16_r8 : s16.regs.get .r8 = addr a.bits := by
    rewrite [S15,duplicateStep _ H15.live];exact V15_r8
  have V16_rax : s16.regs.get .rax = addr a.bits := by
    rewrite [S15,duplicateStep _ H15.live]
    rw [Cpu.setRip_regs,setReg_q_same,V15_r8]
  have V16_rcx : s16.regs.get .rcx = word m (loc a 24) ||| (word m (loc a 16) <<< 6) := by
    rewrite [S15,duplicateStep _ H15.live];exact V15_rcx
  obtain ⟨s17,S16⟩ : ∃ b, b = step (fixed .shr .rax 8 4) s16 := ⟨_,rfl⟩
  have H17 : At e s17 63 e.cpu.mem := by
    rewrite [S16,shrStep _ .rax 8 8 4 H16.live (by decide) (by decide)]
    exact H16.shift _ _ _
  have V17_r8 : s17.regs.get .r8 = addr a.bits := by
    rewrite [S16,shrStep _ .rax 8 8 4 H16.live (by decide) (by decide)];rewrite [shiftKeep _ _ _ _ _ (by decide)];exact V16_r8
  have V17_rax : s17.regs.get .rax = addr a.bits >>> 8 := by
    rewrite [S16,shrStep _ .rax 8 8 4 H16.live (by decide) (by decide)]
    rewrite [shiftResult]
    change s16.regs.get .rax >>> 8 = _
    rw [V16_rax]
  have V17_rcx : s17.regs.get .rcx = word m (loc a 24) ||| (word m (loc a 16) <<< 6) := by
    rewrite [S16,shrStep _ .rax 8 8 4 H16.live (by decide) (by decide)];rewrite [shiftKeep _ _ _ _ _ (by decide)];exact V16_rcx
  obtain ⟨s18,S17⟩ : ∃ b, b = step (mask) s17 := ⟨_,rfl⟩
  have H18 : At e s18 69 e.cpu.mem := by
    rewrite [S17,maskStep _ H17.live]
    refine H17.same (len := 6) H17.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have V18_r8 : s18.regs.get .r8 = addr a.bits := by
    rewrite [S17,maskStep _ H17.live];exact V17_r8
  have V18_rax : s18.regs.get .rax = (addr a.bits >>> 8) &&& 255 := by
    rewrite [S17,maskStep _ H17.live]
    rw [Cpu.setRip_regs,setReg_q_same,V17_rax]
  have V18_rcx : s18.regs.get .rcx = word m (loc a 24) ||| (word m (loc a 16) <<< 6) := by
    rewrite [S17,maskStep _ H17.live];exact V17_rcx
  obtain ⟨s19,S18⟩ : ∃ b, b = step (fixed .shl .rax 3 4) s18 := ⟨_,rfl⟩
  have H19 : At e s19 73 e.cpu.mem := by
    rewrite [S18,shlStep _ .rax 3 3 4 H18.live (by decide) (by decide)]
    exact H18.shift _ _ _
  have V19_r8 : s19.regs.get .r8 = addr a.bits := by
    rewrite [S18,shlStep _ .rax 3 3 4 H18.live (by decide) (by decide)];rewrite [shiftKeep _ _ _ _ _ (by decide)];exact V18_r8
  have V19_rax : s19.regs.get .rax = ((addr a.bits >>> 8) &&& 255) <<< 3 := by
    rewrite [S18,shlStep _ .rax 3 3 4 H18.live (by decide) (by decide)]
    rewrite [shiftResult]
    change s18.regs.get .rax <<< 3 = _
    rw [V18_rax]
  have V19_rcx : s19.regs.get .rcx = word m (loc a 24) ||| (word m (loc a 16) <<< 6) := by
    rewrite [S18,shlStep _ .rax 3 3 4 H18.live (by decide) (by decide)];rewrite [shiftKeep _ _ _ _ _ (by decide)];exact V18_rcx
  obtain ⟨s20,S19⟩ : ∃ b, b = step (plus) s19 := ⟨_,rfl⟩
  have H20 : At e s20 76 e.cpu.mem := by
    rewrite [S19,plusStep _ H19.live]
    refine H19.same (len := 3) H19.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have V20_r8 : s20.regs.get .r8 = addr a.bits := by
    rewrite [S19,plusStep _ H19.live];exact V19_r8
  have V20_rax : s20.regs.get .rax = addr (loc a 8) := by
    rewrite [S19,plusStep _ H19.live]
    rw [Cpu.setRip_regs,setReg_q_same,V19_rax,H19.regs .rsi (by decide) (by decide) (by decide),tablePtr,BitVec.add_comm]
    exact tableAddr he 8
  have V20_rcx : s20.regs.get .rcx = word m (loc a 24) ||| (word m (loc a 16) <<< 6) := by
    rewrite [S19,plusStep _ H19.live];exact V19_rcx
  obtain ⟨s21,S20⟩ : ∃ b, b = step (readWord .rax .rax 0 3) s20 := ⟨_,rfl⟩
  have H21 : At e s21 79 e.cpu.mem := by
    rewrite [S20,readStep H20.live]
    refine H20.same (len := 3) H20.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have ptr20 : s20.regs.get .rax + addr 0 = addr (loc a 8) := by
    rw [V20_rax];exact BitVec.add_zero _
  have obs20 : accessOf (readWord .rax .rax 0 3) s20 = [⟨false,addr (loc a 8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset,V20_rax]
  have V21_r8 : s21.regs.get .r8 = addr a.bits := by
    rewrite [S20,readStep H20.live];exact V20_r8
  have V21_rax : s21.regs.get .rax = word m (loc a 8) := by
    rewrite [S20,readStep H20.live]
    rw [Cpu.setRip_regs,setReg_q_same,ptr20,H20.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (he.locFit 8)
  have V21_rcx : s21.regs.get .rcx = word m (loc a 24) ||| (word m (loc a 16) <<< 6) := by
    rewrite [S20,readStep H20.live];exact V20_rcx
  obtain ⟨s22,S21⟩ : ∃ b, b = step (fixed .shl .rax 12 4) s21 := ⟨_,rfl⟩
  have H22 : At e s22 83 e.cpu.mem := by
    rewrite [S21,shlStep _ .rax 12 12 4 H21.live (by decide) (by decide)]
    exact H21.shift _ _ _
  have V22_r8 : s22.regs.get .r8 = addr a.bits := by
    rewrite [S21,shlStep _ .rax 12 12 4 H21.live (by decide) (by decide)];rewrite [shiftKeep _ _ _ _ _ (by decide)];exact V21_r8
  have V22_rax : s22.regs.get .rax = word m (loc a 8) <<< 12 := by
    rewrite [S21,shlStep _ .rax 12 12 4 H21.live (by decide) (by decide)]
    rewrite [shiftResult]
    change s21.regs.get .rax <<< 12 = _
    rw [V21_rax]
  have V22_rcx : s22.regs.get .rcx = word m (loc a 24) ||| (word m (loc a 16) <<< 6) := by
    rewrite [S21,shlStep _ .rax 12 12 4 H21.live (by decide) (by decide)];rewrite [shiftKeep _ _ _ _ _ (by decide)];exact V21_rcx
  obtain ⟨s23,S22⟩ : ∃ b, b = step (⟨.bin .or .q (.reg .rcx) (.reg .rax),3⟩) s22 := ⟨_,rfl⟩
  have H23 : At e s23 86 e.cpu.mem := by
    rewrite [S22,orStep _ H22.live]
    refine H22.same (len := 3) H22.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (y rfl).elim | rfl
  have V23_r8 : s23.regs.get .r8 = addr a.bits := by
    rewrite [S22,orStep _ H22.live];exact V22_r8
  have V23_rax : s23.regs.get .rax = word m (loc a 8) <<< 12 := by
    rewrite [S22,orStep _ H22.live];exact V22_rax
  have V23_rcx : s23.regs.get .rcx = word m (loc a 24) ||| (word m (loc a 16) <<< 6) ||| (word m (loc a 8) <<< 12) := by
    rewrite [S22,orStep _ H22.live]
    rw [Cpu.setRip_regs,setReg_q_same,V22_rcx,V22_rax]
  obtain ⟨s24,S23⟩ : ∃ b, b = step (duplicate) s23 := ⟨_,rfl⟩
  have H24 : At e s24 89 e.cpu.mem := by
    rewrite [S23,duplicateStep _ H23.live]
    refine H23.same (len := 3) H23.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have V24_rax : s24.regs.get .rax = addr a.bits := by
    rewrite [S23,duplicateStep _ H23.live]
    rw [Cpu.setRip_regs,setReg_q_same,V23_r8]
  have V24_rcx : s24.regs.get .rcx = word m (loc a 24) ||| (word m (loc a 16) <<< 6) ||| (word m (loc a 8) <<< 12) := by
    rewrite [S23,duplicateStep _ H23.live];exact V23_rcx
  obtain ⟨s25,S24⟩ : ∃ b, b = step (mask) s24 := ⟨_,rfl⟩
  have H25 : At e s25 95 e.cpu.mem := by
    rewrite [S24,maskStep _ H24.live]
    refine H24.same (len := 6) H24.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have V25_rax : s25.regs.get .rax = (addr a.bits) &&& 255 := by
    rewrite [S24,maskStep _ H24.live]
    rw [Cpu.setRip_regs,setReg_q_same,V24_rax]
  have V25_rcx : s25.regs.get .rcx = word m (loc a 24) ||| (word m (loc a 16) <<< 6) ||| (word m (loc a 8) <<< 12) := by
    rewrite [S24,maskStep _ H24.live];exact V24_rcx
  obtain ⟨s26,S25⟩ : ∃ b, b = step (fixed .shl .rax 3 4) s25 := ⟨_,rfl⟩
  have H26 : At e s26 99 e.cpu.mem := by
    rewrite [S25,shlStep _ .rax 3 3 4 H25.live (by decide) (by decide)]
    exact H25.shift _ _ _
  have V26_rax : s26.regs.get .rax = ((addr a.bits) &&& 255) <<< 3 := by
    rewrite [S25,shlStep _ .rax 3 3 4 H25.live (by decide) (by decide)]
    rewrite [shiftResult]
    change s25.regs.get .rax <<< 3 = _
    rw [V25_rax]
  have V26_rcx : s26.regs.get .rcx = word m (loc a 24) ||| (word m (loc a 16) <<< 6) ||| (word m (loc a 8) <<< 12) := by
    rewrite [S25,shlStep _ .rax 3 3 4 H25.live (by decide) (by decide)];rewrite [shiftKeep _ _ _ _ _ (by decide)];exact V25_rcx
  obtain ⟨s27,S26⟩ : ∃ b, b = step (plus) s26 := ⟨_,rfl⟩
  have H27 : At e s27 102 e.cpu.mem := by
    rewrite [S26,plusStep _ H26.live]
    refine H26.same (len := 3) H26.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have V27_rax : s27.regs.get .rax = addr (loc a 0) := by
    rewrite [S26,plusStep _ H26.live]
    rw [Cpu.setRip_regs,setReg_q_same,V26_rax,H26.regs .rsi (by decide) (by decide) (by decide),tablePtr,BitVec.add_comm]
    exact tableAddr he 0
  have V27_rcx : s27.regs.get .rcx = word m (loc a 24) ||| (word m (loc a 16) <<< 6) ||| (word m (loc a 8) <<< 12) := by
    rewrite [S26,plusStep _ H26.live];exact V26_rcx
  obtain ⟨s28,S27⟩ : ∃ b, b = step (readWord .rax .rax 0 3) s27 := ⟨_,rfl⟩
  have H28 : At e s28 105 e.cpu.mem := by
    rewrite [S27,readStep H27.live]
    refine H27.same (len := 3) H27.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (x rfl).elim | rfl
  have ptr27 : s27.regs.get .rax + addr 0 = addr (loc a 0) := by
    rw [V27_rax];exact BitVec.add_zero _
  have obs27 : accessOf (readWord .rax .rax 0 3) s27 = [⟨false,addr (loc a 0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset,V27_rax]
  have V28_rax : s28.regs.get .rax = word m (loc a 0) := by
    rewrite [S27,readStep H27.live]
    rw [Cpu.setRip_regs,setReg_q_same,ptr27,H27.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (he.locFit 0)
  have V28_rcx : s28.regs.get .rcx = word m (loc a 24) ||| (word m (loc a 16) <<< 6) ||| (word m (loc a 8) <<< 12) := by
    rewrite [S27,readStep H27.live];exact V27_rcx
  obtain ⟨s29,S28⟩ : ∃ b, b = step (fixed .shl .rax 18 4) s28 := ⟨_,rfl⟩
  have H29 : At e s29 109 e.cpu.mem := by
    rewrite [S28,shlStep _ .rax 18 18 4 H28.live (by decide) (by decide)]
    exact H28.shift _ _ _
  have V29_rax : s29.regs.get .rax = word m (loc a 0) <<< 18 := by
    rewrite [S28,shlStep _ .rax 18 18 4 H28.live (by decide) (by decide)]
    rewrite [shiftResult]
    change s28.regs.get .rax <<< 18 = _
    rw [V28_rax]
  have V29_rcx : s29.regs.get .rcx = word m (loc a 24) ||| (word m (loc a 16) <<< 6) ||| (word m (loc a 8) <<< 12) := by
    rewrite [S28,shlStep _ .rax 18 18 4 H28.live (by decide) (by decide)];rewrite [shiftKeep _ _ _ _ _ (by decide)];exact V28_rcx
  obtain ⟨s30,S29⟩ : ∃ b, b = step (⟨.bin .or .q (.reg .rcx) (.reg .rax),3⟩) s29 := ⟨_,rfl⟩
  have H30 : At e s30 112 e.cpu.mem := by
    rewrite [S29,orStep _ H29.live]
    refine H29.same (len := 3) H29.live rfl rfl ?_ rfl rfl
    intro g x y z
    cases g <;> first | exact (y rfl).elim | rfl
  have V30_rax : s30.regs.get .rax = word m (loc a 0) <<< 18 := by
    rewrite [S29,orStep _ H29.live];exact V29_rax
  have V30_rcx : s30.regs.get .rcx = word m (loc a 24) ||| (word m (loc a 16) <<< 6) ||| (word m (loc a 8) <<< 12) ||| (word m (loc a 0) <<< 18) := by
    rewrite [S29,orStep _ H29.live]
    rw [Cpu.setRip_regs,setReg_q_same,V29_rcx,V29_rax]
  refine prepend ha H0 bytes (op := readWord .r8 .rdi 0 3) rfl (by decide) S0
    rfl rfl rfl (items := [⟨false,addr (a.view+0),8⟩]) obs0 ?_
  refine prepend ha H1 (H1.memory.symm ▸ bytes) (op := duplicate) rfl (by decide) S1
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H2 (H2.memory.symm ▸ bytes) (op := fixed .shr .rax 24 4) rfl (by decide) S2
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H3 (H3.memory.symm ▸ bytes) (op := mask) rfl (by decide) S3
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H4 (H4.memory.symm ▸ bytes) (op := fixed .shl .rax 3 4) rfl (by decide) S4
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H5 (H5.memory.symm ▸ bytes) (op := plus) rfl (by decide) S5
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H6 (H6.memory.symm ▸ bytes) (op := readWord .rcx .rax 0 3) rfl (by decide) S6
    rfl rfl rfl (items := [⟨false,addr (loc a 24),8⟩]) obs6 ?_
  refine prepend ha H7 (H7.memory.symm ▸ bytes) (op := duplicate) rfl (by decide) S7
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H8 (H8.memory.symm ▸ bytes) (op := fixed .shr .rax 16 4) rfl (by decide) S8
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H9 (H9.memory.symm ▸ bytes) (op := mask) rfl (by decide) S9
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H10 (H10.memory.symm ▸ bytes) (op := fixed .shl .rax 3 4) rfl (by decide) S10
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H11 (H11.memory.symm ▸ bytes) (op := plus) rfl (by decide) S11
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H12 (H12.memory.symm ▸ bytes) (op := readWord .rax .rax 0 3) rfl (by decide) S12
    rfl rfl rfl (items := [⟨false,addr (loc a 16),8⟩]) obs12 ?_
  refine prepend ha H13 (H13.memory.symm ▸ bytes) (op := fixed .shl .rax 6 4) rfl (by decide) S13
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H14 (H14.memory.symm ▸ bytes) (op := ⟨.bin .or .q (.reg .rcx) (.reg .rax),3⟩) rfl (by decide) S14
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H15 (H15.memory.symm ▸ bytes) (op := duplicate) rfl (by decide) S15
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H16 (H16.memory.symm ▸ bytes) (op := fixed .shr .rax 8 4) rfl (by decide) S16
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H17 (H17.memory.symm ▸ bytes) (op := mask) rfl (by decide) S17
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H18 (H18.memory.symm ▸ bytes) (op := fixed .shl .rax 3 4) rfl (by decide) S18
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H19 (H19.memory.symm ▸ bytes) (op := plus) rfl (by decide) S19
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H20 (H20.memory.symm ▸ bytes) (op := readWord .rax .rax 0 3) rfl (by decide) S20
    rfl rfl rfl (items := [⟨false,addr (loc a 8),8⟩]) obs20 ?_
  refine prepend ha H21 (H21.memory.symm ▸ bytes) (op := fixed .shl .rax 12 4) rfl (by decide) S21
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H22 (H22.memory.symm ▸ bytes) (op := ⟨.bin .or .q (.reg .rcx) (.reg .rax),3⟩) rfl (by decide) S22
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H23 (H23.memory.symm ▸ bytes) (op := duplicate) rfl (by decide) S23
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H24 (H24.memory.symm ▸ bytes) (op := mask) rfl (by decide) S24
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H25 (H25.memory.symm ▸ bytes) (op := fixed .shl .rax 3 4) rfl (by decide) S25
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H26 (H26.memory.symm ▸ bytes) (op := plus) rfl (by decide) S26
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H27 (H27.memory.symm ▸ bytes) (op := readWord .rax .rax 0 3) rfl (by decide) S27
    rfl rfl rfl (items := [⟨false,addr (loc a 0),8⟩]) obs27 ?_
  refine prepend ha H28 (H28.memory.symm ▸ bytes) (op := fixed .shl .rax 18 4) rfl (by decide) S28
    rfl rfl rfl (items := []) rfl ?_
  refine prepend ha H29 (H29.memory.symm ▸ bytes) (op := ⟨.bin .or .q (.reg .rcx) (.reg .rax),3⟩) rfl (by decide) S29
    rfl rfl rfl (items := []) rfl ?_
  have f30 : Filled m a 0 s30.mem.read := by
    rw [H30.memory,show e.cpu.mem.read = m from funext ha.2.memory]
    exact empty ..
  have ptr30 : s30.regs.get .rdx + addr 0 = addr (a.out+0) := by
    rw [H30.regs _ (by decide) (by decide) (by decide),outputPtr,← BitVec.ofNat_add]
  obtain ⟨s31,S30⟩ : ∃ t, t = step (writeWord .rcx .rdx 0 3) s30 := ⟨_,rfl⟩
  have H31 : At e s31 115 s31.mem := by
    rewrite [S30,writeStep H30.live]
    refine ⟨H30.live,?_,rfl,H30.regs,H30.direction,H30.fp⟩
    change s30.rip + addr 3 = _
    rw [H30.pc,BitVec.add_assoc];rfl
  have val30 : s30.regs.get .rcx = addr (value m a 0) := by
    simp only [value,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    exact V30_rcx
  have f31 : Filled m a 1 s31.mem.read := by
    rewrite [S30,writeStep H30.live,ptr30,val30]
    have hf := he.wordFit (by decide : 0 < 1)
    exact f30.next he (by decide)
      ⟨valueLt m a _,(readLE_write8 s30.mem _ (addr (value m a 0)) hf).trans (Nat.mod_eq_of_lt (valueLt m a 0))⟩
      (writeSize_q_unchanged s30.mem _ _ hf)
  have obs30 : accessOf (writeWord .rcx .rdx 0 3) s30 = [⟨true,addr (a.out+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,writeWord,Ea.addr,Ea.offset]
    <;> exact (H30.regs _ (by decide) (by decide) (by decide)).trans outputPtr
  refine prepend ha H30 (H30.memory.symm ▸ bytes) (op := writeWord .rcx .rdx 0 3) rfl (by decide) S30
    rfl rfl rfl (items := [⟨true,addr (a.out+0),8⟩]) obs30 ?_
  obtain ⟨s32,S31⟩ : ∃ t, t = step zeroStatus s31 := ⟨_,rfl⟩
  obtain ⟨H32,v32⟩ := zeroed H31 S31
  exact prepend ha H31 (loaded ha f31.frame) (op := zeroStatus) rfl (by decide) S31
    rfl rfl rfl (items := []) rfl (done ha 117 rfl (by decide) s32 H32 0 v32 ⟨f31.finish he,f31.frame⟩)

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


  rcases hraw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [← hwrite];exact Or.inl (accessInside (off := 0) (len := 8) (w := false) (he.viewFit) (by decide) hp)
  · rw [← hwrite];exact tableRead (k := 24) (accessInside (off := 0) (len := 8) (w := false) (he.locFit 24) (by decide) hp)
  · rw [← hwrite];exact tableRead (k := 16) (accessInside (off := 0) (len := 8) (w := false) (he.locFit 16) (by decide) hp)
  · rw [← hwrite];exact tableRead (k := 8) (accessInside (off := 0) (len := 8) (w := false) (he.locFit 8) (by decide) hp)
  · rw [← hwrite];exact tableRead (k := 0) (accessInside (off := 0) (len := 8) (w := false) (he.locFit 0) (by decide) hp)
  · rw [← hwrite];exact (accessInside (off := 0) (len := 8) (w := true) (he.outFit) (by decide) hp)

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
            steps := Nat.le_refl 33 }, habi⟩

private theorem sameData {e₁ e₂ : Env} {l₁ l₂ : List (Cpu × Instr)}
    (hpub : SamePublic e₁ e₂) (hacc : accessList l₁ = accessList l₂) (w : Bool) :
    dataBytes e₁ w l₁ = dataBytes e₂ w l₂ := by
  obtain ⟨base, text, _, bound, _, sp, _⟩ := hpub
  unfold dataBytes
  rw [hacc]
  simp only [stack, stackLow, Lantern.Proofs.X86_64.Contract.code, base, text, bound, sp]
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

abbrev ControlTrace : Prop := Lantern.Reference.AppBase64url.ControlTrace (machine) controlExecution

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
  let args : Args := ⟨0x20038, 0x21000, 0x30000,0⟩
  let mem : Mem := { bytes := (0x21003,1) :: (mkCodeMem base imageBytes).bytes }
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((Regs.set default .rdi (addr args.view)).set .rsi (addr args.table)).set .rdx (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes).size, fetchAt (imageBytes) (instrAt) base, bytesLoaded (imageBytes) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first | (unfold alphabet loc digit; decide +kernel) | (unfold Fits; decide) | (unfold Apart; decide) | decide | (decide +kernel)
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
        rw [bodySize]; unfold bodyLen; bv_omega
      · change ¬(Within 0x20038 8 p ∨ Within 0x21000 2048 p); unfold Within; omega
      · change ¬(Within 0x30000 8 p); unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; unfold bodyLen; bv_omega

end Lantern.X86_64.lantern_app_base64url
