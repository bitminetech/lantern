import LanternReference.AppLineHex
import LanternModels.X86_64.lantern_app_line_hexImage

import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.AppLineHex

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppLineHex Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000



abbrev imageBytes (_ : Preset) := lantern_app_line_hex.bytes0
abbrev stepBound (_ : Memory) (a : Args) := 17 + 15*count a
def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

abbrev readAt (dest base : GPR) (off n : Nat) : Instr :=
  ⟨.mov .q (.reg dest) (.mem {base := some base,disp := addr off}), n⟩
abbrev storeAt (base : GPR) (off : Nat) (value : Operand) (n : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some base,disp := addr off}) value,n⟩

abbrev op0 := readAt .rax .rsi 8 4
abbrev op4 := readAt .r8 .rdx 0 3
def op7 : Instr := ⟨.mov .d (.reg .rcx) (.imm 512),5⟩
def op12 : Instr := ⟨.bin .sub .q (.reg .rcx) (.reg .r8),3⟩
def compare : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .rcx),3⟩
def op18 : Instr := ⟨.cmov .a .q .rax (.reg .rcx),4⟩
def op22 : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩
def op25 : Instr := ⟨.jcc .e 78,2⟩
abbrev op27 := readAt .rcx .rsi 0 3
def op30 : Instr := ⟨.bin .add .q (.reg .rdi) (.reg .rcx),3⟩
def op33 : Instr := ⟨.mov .q (.reg .rcx) (.reg .rax),3⟩
def op36 : Instr := ⟨.bin .add .q (.reg .rcx) (.reg .r8),3⟩
abbrev op39 := storeAt .rdx 0 (.reg .rcx) 3
def op42 : Instr := ⟨.bin .add .q (.reg .rdx) (.reg .r8),3⟩
def op45 : Instr := ⟨.mov .d (.reg .rcx) (.imm 4),5⟩
def op50 : Instr := ⟨.movx .zero .d .b .r8 (.mem {base := some .rdi}),4⟩
def op54 : Instr := ⟨.shift .shr .q (.reg .r8) .cl,3⟩
def op57 : Instr := ⟨.bin .and .q (.reg .r8) (.imm 15),4⟩
def op61 : Instr := ⟨.lea .q .rsi {base := some .r8,disp := 39},4⟩
def op65 : Instr := ⟨.bin .cmp .q (.reg .r8) (.imm 10),4⟩
def op69 : Instr := ⟨.cmov .ae .q .r8 (.reg .rsi),4⟩
def op73 : Instr := ⟨.bin .add .q (.reg .r8) (.imm 48),4⟩
def op77 : Instr := ⟨.mov .b (.mem {base := some .rdx,disp := 8}) (.reg .r8),4⟩
def op81 : Instr := ⟨.bin .xor .q (.reg .rcx) (.imm 4),4⟩
def op85 : Instr := ⟨.mov .q (.reg .r8) (.reg .rcx),3⟩
def op88 : Instr := ⟨.shift .shr .q (.reg .r8) (.imm8 2),4⟩
def op92 : Instr := ⟨.bin .add .q (.reg .rdi) (.reg .r8),3⟩
def op95 : Instr := ⟨.bin .add .q (.reg .rdx) (.imm 1),4⟩
def decrement : Instr := ⟨.bin .sub .q (.reg .rax) (.imm 1),4⟩
def back : Instr := ⟨.jcc .ne (-55),2⟩

abbrev length (_ : Preset) := 108
theorem small (p : Preset) : length p ≤ 108 := Nat.le_refl _

def program (_ : Preset) : List (Nat × Instr × List UInt8) :=
  [(0, op0, [0x48, 0x8b, 0x46, 0x8]),
   (4, op4, [0x4c, 0x8b, 0x2]),
   (7, op7, [0xb9, 0x0, 0x2, 0x0, 0x0]),
   (12, op12, [0x4c, 0x29, 0xc1]),
   (15, compare, [0x48, 0x39, 0xc8]),
   (18, op18, [0x48, 0xf, 0x47, 0xc1]),
   (22, op22, [0x48, 0x85, 0xc0]),
   (25, op25, [0x74, 0x4e]),
   (27, op27, [0x48, 0x8b, 0xe]),
   (30, op30, [0x48, 0x1, 0xcf]),
   (33, op33, [0x48, 0x89, 0xc1]),
   (36, op36, [0x4c, 0x1, 0xc1]),
   (39, op39, [0x48, 0x89, 0xa]),
   (42, op42, [0x4c, 0x1, 0xc2]),
   (45, op45, [0xb9, 0x4, 0x0, 0x0, 0x0]),
   (50, op50, [0x44, 0xf, 0xb6, 0x7]),
   (54, op54, [0x49, 0xd3, 0xe8]),
   (57, op57, [0x49, 0x83, 0xe0, 0xf]),
   (61, op61, [0x49, 0x8d, 0x70, 0x27]),
   (65, op65, [0x49, 0x83, 0xf8, 0xa]),
   (69, op69, [0x4c, 0xf, 0x43, 0xc6]),
   (73, op73, [0x49, 0x83, 0xc0, 0x30]),
   (77, op77, [0x44, 0x88, 0x42, 0x8]),
   (81, op81, [0x48, 0x83, 0xf1, 0x4]),
   (85, op85, [0x49, 0x89, 0xc8]),
   (88, op88, [0x49, 0xc1, 0xe8, 0x2]),
   (92, op92, [0x4c, 0x1, 0xc7]),
   (95, op95, [0x48, 0x83, 0xc2, 0x1]),
   (99, decrement, [0x48, 0x83, 0xe8, 0x1]),
   (103, back, [0x75, 0xc9]),
   (105, zeroStatus, [0x31, 0xc0]),
   (107, returnInstr, [0xc3])]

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
  regs : ∀ g, g ≠ .rax → g ≠ .rsi → g ≠ .rcx → g ≠ .r8 → g ≠ .rdi → g ≠ .rdx → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .rsi → g ≠ .rcx → g ≠ .r8 → g ≠ .rdi → g ≠ .rdx → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd he8 h10 hs => (regs g hg hc hd he8 h10 hs).trans (h.regs g hg hc hd he8 h10 hs),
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
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)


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
  · intro g hrax hr9 hrdx hr8 hr10 hrsi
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
theorem enc7 (p : Preset) : Enc p 7 (op7) := by cases p <;> decide
theorem enc12 (p : Preset) : Enc p 12 (op12) := by cases p <;> decide
theorem enc15 (p : Preset) : Enc p 15 (compare) := by cases p <;> decide
theorem enc18 (p : Preset) : Enc p 18 (op18) := by cases p <;> decide
theorem enc22 (p : Preset) : Enc p 22 (op22) := by cases p <;> decide
theorem enc25 (p : Preset) : Enc p 25 (op25) := by cases p <;> decide
theorem enc27 (p : Preset) : Enc p 27 (op27) := by cases p <;> decide
theorem enc30 (p : Preset) : Enc p 30 (op30) := by cases p <;> decide
theorem enc33 (p : Preset) : Enc p 33 (op33) := by cases p <;> decide
theorem enc36 (p : Preset) : Enc p 36 (op36) := by cases p <;> decide
theorem enc39 (p : Preset) : Enc p 39 (op39) := by cases p <;> decide
theorem enc42 (p : Preset) : Enc p 42 (op42) := by cases p <;> decide
theorem enc45 (p : Preset) : Enc p 45 (op45) := by cases p <;> decide
theorem enc50 (p : Preset) : Enc p 50 (op50) := by cases p <;> decide
theorem enc54 (p : Preset) : Enc p 54 (op54) := by cases p <;> decide
theorem enc57 (p : Preset) : Enc p 57 (op57) := by cases p <;> decide
theorem enc61 (p : Preset) : Enc p 61 (op61) := by cases p <;> decide
theorem enc65 (p : Preset) : Enc p 65 (op65) := by cases p <;> decide
theorem enc69 (p : Preset) : Enc p 69 (op69) := by cases p <;> decide
theorem enc73 (p : Preset) : Enc p 73 (op73) := by cases p <;> decide
theorem enc77 (p : Preset) : Enc p 77 (op77) := by cases p <;> decide
theorem enc81 (p : Preset) : Enc p 81 (op81) := by cases p <;> decide
theorem enc85 (p : Preset) : Enc p 85 (op85) := by cases p <;> decide
theorem enc88 (p : Preset) : Enc p 88 (op88) := by cases p <;> decide
theorem enc92 (p : Preset) : Enc p 92 (op92) := by cases p <;> decide
theorem enc95 (p : Preset) : Enc p 95 (op95) := by cases p <;> decide
theorem enc99 (p : Preset) : Enc p 99 (decrement) := by cases p <;> decide
theorem enc103 (p : Preset) : Enc p 103 (back) := by cases p <;> decide
theorem enc105 (p : Preset) : Enc p 105 (zeroStatus) := by cases p <;> decide
theorem enc107 (p : Preset) : Enc p 107 (returnInstr) := by cases p <;> decide

end Lantern.X86_64.AppLineHex
