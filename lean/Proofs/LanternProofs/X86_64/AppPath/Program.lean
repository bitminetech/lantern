import LanternReference.AppPath
import LanternModels.X86_64.lantern_app_pathImage

import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.AppPath

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppPath Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000



abbrev imageBytes (_ : Preset) := lantern_app_path.bytes0
abbrev stepBound (_ : Memory) (a : Args) := 17 + 10 * count a
def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

abbrev readAt (dest base : GPR) (off n : Nat) : Instr :=
  ⟨.mov .q (.reg dest) (.mem {base := some base,disp := addr off}), n⟩
abbrev storeAt (base : GPR) (off : Nat) (value : Operand) (n : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some base,disp := addr off}) value,n⟩

abbrev op0 : Instr := readAt .rax .rsi 8 4
abbrev op4 : Instr := ⟨.mov .d (.reg .r9) (.imm 4096),6⟩
abbrev op10 : Instr := ⟨.bin .cmp .q (.reg .r9) (.reg .rax),3⟩
abbrev op13 : Instr := ⟨.jcc .be 73,2⟩
abbrev op15 : Instr := ⟨.bin .sub .q (.reg .r9) (.reg .rax),3⟩
abbrev op18 : Instr := readAt .r10 .rcx 8 4
abbrev op22 : Instr := ⟨.bin .cmp .q (.reg .r9) (.reg .r10),3⟩
abbrev op25 : Instr := ⟨.jcc .be 61,2⟩
abbrev op27 : Instr := ⟨.bin .add .q (.reg .r10) (.imm 1),4⟩
abbrev op31 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r10),3⟩
abbrev op34 : Instr := storeAt .r8 0 (.reg .rax) 3
abbrev op37 : Instr := readAt .rsi .rsi 0 3
abbrev op40 : Instr := ⟨.bin .add .q (.reg .rdi) (.reg .rsi),3⟩
abbrev op43 : Instr := readAt .rcx .rcx 0 3
abbrev op46 : Instr := ⟨.bin .add .q (.reg .rdx) (.reg .rcx),3⟩
abbrev op49 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r10),3⟩
abbrev op52 : Instr := ⟨.jcc .e 9,2⟩
abbrev op54 : Instr := ⟨.movx .zero .d .b .rcx (.mem {base := some .rdi}),3⟩
abbrev op57 : Instr := ⟨.bin .add .q (.reg .rdi) (.imm 1),4⟩
abbrev op61 : Instr := ⟨.jmp (.rel 8),2⟩
abbrev op63 : Instr := ⟨.mov .d (.reg .rcx) (.imm 47),5⟩
abbrev op68 : Instr := ⟨.mov .q (.reg .rdi) (.reg .rdx),3⟩
abbrev op71 : Instr := ⟨.mov .b (.mem {base := some .r8,disp := 8}) (.reg .rcx),4⟩
abbrev op75 : Instr := ⟨.bin .add .q (.reg .r8) (.imm 1),4⟩
abbrev op79 : Instr := ⟨.bin .sub .q (.reg .rax) (.imm 1),4⟩
abbrev op83 : Instr := ⟨.jcc .ne (-36),2⟩
abbrev op88 : Instr := ⟨.mov .d (.reg .rax) (.imm 4097),5⟩
abbrev op93 : Instr := storeAt .r8 0 (.reg .rax) 3
abbrev length (_ : Preset) := 99
theorem small (p : Preset) : length p ≤ 99 := Nat.le_refl _

def program (_ : Preset) : List (Nat × Instr × List UInt8) :=
  [(0, op0, [0x48, 0x8b, 0x46, 0x8]),
   (4, op4, [0x41, 0xb9, 0x0, 0x10, 0x0, 0x0]),
   (10, op10, [0x49, 0x39, 0xc1]),
   (13, op13, [0x76, 0x49]),
   (15, op15, [0x49, 0x29, 0xc1]),
   (18, op18, [0x4c, 0x8b, 0x51, 0x8]),
   (22, op22, [0x4d, 0x39, 0xd1]),
   (25, op25, [0x76, 0x3d]),
   (27, op27, [0x49, 0x83, 0xc2, 0x1]),
   (31, op31, [0x4c, 0x1, 0xd0]),
   (34, op34, [0x49, 0x89, 0x0]),
   (37, op37, [0x48, 0x8b, 0x36]),
   (40, op40, [0x48, 0x1, 0xf7]),
   (43, op43, [0x48, 0x8b, 0x9]),
   (46, op46, [0x48, 0x1, 0xca]),
   (49, op49, [0x4c, 0x39, 0xd0]),
   (52, op52, [0x74, 0x9]),
   (54, op54, [0xf, 0xb6, 0xf]),
   (57, op57, [0x48, 0x83, 0xc7, 0x1]),
   (61, op61, [0xeb, 0x8]),
   (63, op63, [0xb9, 0x2f, 0x0, 0x0, 0x0]),
   (68, op68, [0x48, 0x89, 0xd7]),
   (71, op71, [0x41, 0x88, 0x48, 0x8]),
   (75, op75, [0x49, 0x83, 0xc0, 0x1]),
   (79, op79, [0x48, 0x83, 0xe8, 0x1]),
   (83, op83, [0x75, 0xdc]),
   (85, zeroStatus, [0x31, 0xc0]),
   (87, returnInstr, [0xc3]),
   (88, op88, [0xb8, 0x1, 0x10, 0x0, 0x0]),
   (93, op93, [0x49, 0x89, 0x0]),
   (96, zeroStatus, [0x31, 0xc0]),
   (98, returnInstr, [0xc3])]

theorem encodingMatches (p : Preset) : (program p).flatMap (·.2.2) = (imageBytes p).data.toList := by cases p <;> decide

def instrAt (p : Preset) (offset : Nat) : Option Instr :=
  ((program p).find? (·.1 == offset)).map (·.2.1)

theorem bodySize (p : Preset) : (imageBytes p).size = length p := by cases p <;> decide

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
  regs : ∀ g, g ≠ .rax → g ≠ .rsi → g ≠ .rcx → g ≠ .r8 → g ≠ .rdi → g ≠ .rdx → g ≠ .r9 → g ≠ .r10 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .rsi → g ≠ .rcx → g ≠ .r8 → g ≠ .rdi → g ≠ .rdx → g ≠ .r9 → g ≠ .r10 → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd he8 h10 hs h9 hten => (regs g hg hc hd he8 h10 hs h9 hten).trans (h.regs g hg hc hd he8 h10 hs h9 hten),
    direction.trans h.direction, fp.trans h.fp⟩

theorem zeroFP {s : Cpu} (h : s.ms = none) :
    floatingState (X86.step zeroStatus s) = floatingState s := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, zeroStatus, Lantern.Proofs.X86_64.lantern_app_fork.i34,
    hlive, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand]
  rfl

theorem returnFP {s : Cpu} (h : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    floatingState (X86.step returnInstr s) = floatingState s := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, returnInstr, Lantern.Proofs.X86_64.lantern_app_fork.i36,
    Op.lockIllegal, Cpu.readMem, hlive, hcan, floatingState]
  constructor <;> rfl

theorem encodedFetch {e : Env} {s : Cpu} {off : Nat} {i : Instr}
    {p : Preset} (h : Image e p) (hl : bytesLoaded (imageBytes p) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : (instrAt p) off = some i)
    (fits : off + i.len ≤ (imageBytes p).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded (imageBytes p) (instrAt p) e.base s off i hl pc hi fits (by have z := bodySize p;have := small p;omega)

theorem codeRetAddr (e : Env) {p : Preset} (h : Image e p) (j : Nat) (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp + addr j) := by
  unfold stack stackLow
  rw [h.bound]
  change ((e.cpu.regs.get .rsp + addr j) - (e.cpu.regs.get .rsp + 8#64 - 8#64)).toNat < 8
  rw [BitVec.add_sub_cancel, BitVec.add_comm (e.cpu.regs.get .rsp), BitVec.add_sub_cancel]
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] using hj


abbrev Log := List (Val × Instr)

def Runs (e : Env) (m : Memory) (a : Args) (s : Cpu) (tr : Log) (acc : List DataAccess) : Prop :=
  ∃ f, Run e.fetch s tr f ∧ closes 0 tr = true ∧
    Post m a (f.regs.get .rax).toNat f.mem.read ∧
    machine.returned e f ∧ accessList (observe s (tr.map Prod.snd)) = acc ∧
    calls e (observe s (tr.map Prod.snd)) = [] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp)

theorem loaded {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) :
    bytesLoaded (imageBytes a.preset) e.base s.mem := by
  rw [h.memory, ← ha.1.loaded]
  exact ha.2.loaded

theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)


theorem writeWord {a : Args} {e : Env} {m : Memory} (ha : admitted e m a)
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

theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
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


theorem done {e : Env} {m : Memory} {a : Args} (_he : Entry m a) (ha : admitted e m a)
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

theorem i66Step {s : Cpu} (h : s.ms = none) :
    X86.step zeroStatus s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,zeroStatus,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

theorem i66Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = (0) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i66Step h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hrsi _ _
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


theorem storeStep {s : Cpu} (i n : Nat) (h : s.ms = none) :
    step (storeAt .r8 i (.reg .rax) n) s =
      (s.writeMem .q (s.regs.get .r8 + addr i) (s.regs.get .rax)).setRip (s.rip + addr n) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,storeAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl


abbrev Enc (p : Preset) (pc : Nat) (op : Instr) :=
  instrAt p pc = some op ∧ pc+op.len ≤ length p

theorem enc0 (p : Preset) : Enc p 0 (op0) := by cases p <;> decide
theorem enc4 (p : Preset) : Enc p 4 (op4) := by cases p <;> decide
theorem enc10 (p : Preset) : Enc p 10 (op10) := by cases p <;> decide
theorem enc13 (p : Preset) : Enc p 13 (op13) := by cases p <;> decide
theorem enc15 (p : Preset) : Enc p 15 (op15) := by cases p <;> decide
theorem enc18 (p : Preset) : Enc p 18 (op18) := by cases p <;> decide
theorem enc22 (p : Preset) : Enc p 22 (op22) := by cases p <;> decide
theorem enc25 (p : Preset) : Enc p 25 (op25) := by cases p <;> decide
theorem enc27 (p : Preset) : Enc p 27 (op27) := by cases p <;> decide
theorem enc31 (p : Preset) : Enc p 31 (op31) := by cases p <;> decide
theorem enc34 (p : Preset) : Enc p 34 (op34) := by cases p <;> decide
theorem enc37 (p : Preset) : Enc p 37 (op37) := by cases p <;> decide
theorem enc40 (p : Preset) : Enc p 40 (op40) := by cases p <;> decide
theorem enc43 (p : Preset) : Enc p 43 (op43) := by cases p <;> decide
theorem enc46 (p : Preset) : Enc p 46 (op46) := by cases p <;> decide
theorem enc49 (p : Preset) : Enc p 49 (op49) := by cases p <;> decide
theorem enc52 (p : Preset) : Enc p 52 (op52) := by cases p <;> decide
theorem enc54 (p : Preset) : Enc p 54 (op54) := by cases p <;> decide
theorem enc57 (p : Preset) : Enc p 57 (op57) := by cases p <;> decide
theorem enc61 (p : Preset) : Enc p 61 (op61) := by cases p <;> decide
theorem enc63 (p : Preset) : Enc p 63 (op63) := by cases p <;> decide
theorem enc68 (p : Preset) : Enc p 68 (op68) := by cases p <;> decide
theorem enc71 (p : Preset) : Enc p 71 (op71) := by cases p <;> decide
theorem enc75 (p : Preset) : Enc p 75 (op75) := by cases p <;> decide
theorem enc79 (p : Preset) : Enc p 79 (op79) := by cases p <;> decide
theorem enc83 (p : Preset) : Enc p 83 (op83) := by cases p <;> decide
theorem enc85 (p : Preset) : Enc p 85 (zeroStatus) := by cases p <;> decide
theorem enc87 (p : Preset) : Enc p 87 (returnInstr) := by cases p <;> decide
theorem enc88 (p : Preset) : Enc p 88 (op88) := by cases p <;> decide
theorem enc93 (p : Preset) : Enc p 93 (op93) := by cases p <;> decide
theorem enc96 (p : Preset) : Enc p 96 (zeroStatus) := by cases p <;> decide
theorem enc98 (p : Preset) : Enc p 98 (returnInstr) := by cases p <;> decide

end Lantern.X86_64.AppPath
