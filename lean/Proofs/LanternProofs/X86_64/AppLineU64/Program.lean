import LanternReference.AppLineU64
import LanternModels.X86_64.lantern_app_line_u64Image

import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.AppLineU64

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppLineU64 Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000



abbrev imageBytes (_ : Preset) := lantern_app_line_u64.bytes0
abbrev stepBound (_ : Memory) (a : Args) := 16 + 13*width a.num
def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

abbrev readAt (dest base : GPR) (off n : Nat) : Instr :=
  ⟨.mov .q (.reg dest) (.mem {base := some base,disp := addr off}), n⟩
abbrev storeAt (base : GPR) (off : Nat) (value : Operand) (n : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some base,disp := addr off}) value,n⟩

def op0 : Instr := readAt .rax .rdi 0 3
def op3 : Instr := readAt .r8 .rsi 0 3
def op6 : Instr := ⟨.mov .d (.reg .rcx) (.imm 10),5⟩
def op11 : Instr := ⟨.mov .d (.reg .r9) (.imm 0),6⟩
def op17 : Instr := ⟨.bin .add .q (.reg .r9) (.imm 1),4⟩
def op21 : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx),2⟩
def op23 : Instr := ⟨.muldiv .div .q (.reg .rcx),3⟩
def op26 : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩
def op29 : Instr := ⟨.jcc .ne (-14),2⟩
def op31 : Instr := op0
def op34 : Instr := ⟨.mov .d (.reg .rdi) (.imm 512),5⟩
def op39 : Instr := ⟨.bin .sub .q (.reg .rdi) (.reg .r8),3⟩
def op42 : Instr := ⟨.bin .cmp .q (.reg .rdi) (.reg .r9),3⟩
def op45 : Instr := ⟨.cmov .a .q .rdi (.reg .r9),4⟩
def op49 : Instr := ⟨.mov .q (.reg .rdx) (.reg .r8),3⟩
def op52 : Instr := ⟨.bin .add .q (.reg .rdx) (.reg .rdi),3⟩
def op55 : Instr := storeAt .rsi 0 (.reg .rdx) 3
def op58 : Instr := ⟨.bin .add .q (.reg .r8) (.reg .rsi),3⟩
def op61 : Instr := op21
def op63 : Instr := op23
def op66 : Instr := op42
def op69 : Instr := ⟨.jcc .b 9,2⟩
def op71 : Instr := ⟨.bin .add .q (.reg .rdx) (.imm 48),4⟩
def op75 : Instr := ⟨.mov .b (.mem {base := some .r8,index := some .r9,scale := .s1,disp := 7}) (.reg .rdx),5⟩
def op80 : Instr := ⟨.bin .sub .q (.reg .r9) (.imm 1),4⟩
def op84 : Instr := ⟨.jcc .ne (-25),2⟩

abbrev length (_ : Preset) := 89
theorem small (p : Preset) : length p ≤ 89 := Nat.le_refl _

def program (_ : Preset) : List (Nat × Instr × List UInt8) :=
  [(0, op0, [0x48, 0x8b, 0x7]),
   (3, op3, [0x4c, 0x8b, 0x6]),
   (6, op6, [0xb9, 0xa, 0x0, 0x0, 0x0]),
   (11, op11, [0x41, 0xb9, 0x0, 0x0, 0x0, 0x0]),
   (17, op17, [0x49, 0x83, 0xc1, 0x1]),
   (21, op21, [0x31, 0xd2]),
   (23, op23, [0x48, 0xf7, 0xf1]),
   (26, op26, [0x48, 0x85, 0xc0]),
   (29, op29, [0x75, 0xf2]),
   (31, op31, [0x48, 0x8b, 0x7]),
   (34, op34, [0xbf, 0x0, 0x2, 0x0, 0x0]),
   (39, op39, [0x4c, 0x29, 0xc7]),
   (42, op42, [0x4c, 0x39, 0xcf]),
   (45, op45, [0x49, 0xf, 0x47, 0xf9]),
   (49, op49, [0x4c, 0x89, 0xc2]),
   (52, op52, [0x48, 0x1, 0xfa]),
   (55, op55, [0x48, 0x89, 0x16]),
   (58, op58, [0x49, 0x1, 0xf0]),
   (61, op61, [0x31, 0xd2]),
   (63, op63, [0x48, 0xf7, 0xf1]),
   (66, op66, [0x4c, 0x39, 0xcf]),
   (69, op69, [0x72, 0x9]),
   (71, op71, [0x48, 0x83, 0xc2, 0x30]),
   (75, op75, [0x43, 0x88, 0x54, 0x8, 0x7]),
   (80, op80, [0x49, 0x83, 0xe9, 0x1]),
   (84, op84, [0x75, 0xe7]),
   (86, zeroStatus, [0x31, 0xc0]),
   (88, returnInstr, [0xc3])]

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
  regs : ∀ g, g ≠ .rax → g ≠ .rsi → g ≠ .rcx → g ≠ .r8 → g ≠ .rdi → g ≠ .rdx → g ≠ .r9 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .rsi → g ≠ .rcx → g ≠ .r8 → g ≠ .rdi → g ≠ .rdx → g ≠ .r9 → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd he8 h10 hs hn => (regs g hg hc hd he8 h10 hs hn).trans (h.regs g hg hc hd he8 h10 hs hn),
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
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)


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
  · intro g hrax hr9 hrdx hr8 hr10 hrsi _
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
theorem enc3 (p : Preset) : Enc p 3 (op3) := by cases p <;> decide
theorem enc6 (p : Preset) : Enc p 6 (op6) := by cases p <;> decide
theorem enc11 (p : Preset) : Enc p 11 (op11) := by cases p <;> decide
theorem enc17 (p : Preset) : Enc p 17 (op17) := by cases p <;> decide
theorem enc21 (p : Preset) : Enc p 21 (op21) := by cases p <;> decide
theorem enc23 (p : Preset) : Enc p 23 (op23) := by cases p <;> decide
theorem enc26 (p : Preset) : Enc p 26 (op26) := by cases p <;> decide
theorem enc29 (p : Preset) : Enc p 29 (op29) := by cases p <;> decide
theorem enc31 (p : Preset) : Enc p 31 (op31) := by cases p <;> decide
theorem enc34 (p : Preset) : Enc p 34 (op34) := by cases p <;> decide
theorem enc39 (p : Preset) : Enc p 39 (op39) := by cases p <;> decide
theorem enc42 (p : Preset) : Enc p 42 (op42) := by cases p <;> decide
theorem enc45 (p : Preset) : Enc p 45 (op45) := by cases p <;> decide
theorem enc49 (p : Preset) : Enc p 49 (op49) := by cases p <;> decide
theorem enc52 (p : Preset) : Enc p 52 (op52) := by cases p <;> decide
theorem enc55 (p : Preset) : Enc p 55 (op55) := by cases p <;> decide
theorem enc58 (p : Preset) : Enc p 58 (op58) := by cases p <;> decide
theorem enc61 (p : Preset) : Enc p 61 (op61) := by cases p <;> decide
theorem enc63 (p : Preset) : Enc p 63 (op63) := by cases p <;> decide
theorem enc66 (p : Preset) : Enc p 66 (op66) := by cases p <;> decide
theorem enc69 (p : Preset) : Enc p 69 (op69) := by cases p <;> decide
theorem enc71 (p : Preset) : Enc p 71 (op71) := by cases p <;> decide
theorem enc75 (p : Preset) : Enc p 75 (op75) := by cases p <;> decide
theorem enc80 (p : Preset) : Enc p 80 (op80) := by cases p <;> decide
theorem enc84 (p : Preset) : Enc p 84 (op84) := by cases p <;> decide
theorem enc86 (p : Preset) : Enc p 86 (zeroStatus) := by cases p <;> decide
theorem enc88 (p : Preset) : Enc p 88 (returnInstr) := by cases p <;> decide

end Lantern.X86_64.AppLineU64
