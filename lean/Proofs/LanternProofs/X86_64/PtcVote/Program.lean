import LanternReference.PtcVote
import LanternModels.X86_64.lantern_ptc_voteImage

import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.PtcVote

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.PtcVote Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000



open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)

def imageBytes (p : Preset) := if p = .minimal then lantern_ptc_vote.bytes1 else lantern_ptc_vote.bytes0
abbrev stepBound (_ : Memory) (a : Args) := 12 + 19 * size a
def extra (p : Preset) := if p = .minimal then 0 else 3
def limit (p : Preset) : Nat := if p = .minimal then 16 else 512
def disp (p : Preset) (k : Nat) := 288 + k * (limit p / 8)
theorem sizeLimit (a : Args) : limit a.preset = size a := by
  rcases a with ⟨p,_,_,_,_⟩; cases p <;> rfl
abbrev off (p : Preset) (j : Nat) := extra p + j
abbrev length (p : Preset) := off p 112
theorem small (p : Preset) : length p ≤ 115 := by cases p <;> decide
def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

abbrev readAt (dest base : GPR) (off n : Nat) : Instr :=
  ⟨.mov .q (.reg dest) (.mem {base := some base,disp := addr off}), n⟩
abbrev storeAt (base : GPR) (off : Nat) (value : Operand) (n : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some base,disp := addr off}) value,n⟩


def bitOp (set : Bool) (n : Nat) : Instr :=
  ⟨.bit (if set then .bts else .btr) .q (.mem {base := some .rdi,disp := addr n}) (.reg .r10),8⟩
abbrev op0 : Instr := ⟨.mov .q (.reg .r11) (.reg .rcx),3⟩
abbrev op3 : Instr := readAt .rcx .rdx 8 4
abbrev op7 : Instr := readAt .r8 .rdx 16 4
abbrev op11 : Instr := readAt .r9 .rdx 24 4
abbrev op15 : Instr := readAt .rdx .rdx 0 3
abbrev op18 : Instr := zeroStatus
abbrev op20 : Instr := ⟨.bin .xor .d (.reg .r10) (.reg .r10),3⟩
abbrev op23 (p : Preset) : Instr := ⟨.bin .cmp .q (.reg .r10) (.imm (addr (limit p))),4 + extra p⟩
abbrev op27 : Instr := ⟨.jcc .ae 77,2⟩
abbrev op29 : Instr := ⟨.bin .cmp .q (.mem {base := some .rsi,index := some .r10,scale := .s8}) (.reg .rdx),4⟩
abbrev op33 : Instr := ⟨.jcc .ne 66,2⟩
abbrev op35 : Instr := ⟨.un .inc .q (.reg .rax),3⟩
abbrev op38 : Instr := ⟨.bin .test .q (.reg .r9) (.reg .r9),3⟩
abbrev op41 : Instr := ⟨.jcc .e 58,2⟩
abbrev op43 (p : Preset) : Instr := bitOp true (disp p 0)
abbrev op51 (p : Preset) : Instr := bitOp true (disp p 2)
abbrev op59 (p : Preset) : Instr := bitOp false (disp p 1)
abbrev op67 : Instr := ⟨.bin .test .q (.reg .rcx) (.reg .rcx),3⟩
abbrev op70 : Instr := ⟨.jcc .e 8,2⟩
abbrev op72 (p : Preset) : Instr := bitOp true (disp p 1)
abbrev op80 (p : Preset) : Instr := bitOp false (disp p 3)
abbrev op88 : Instr := ⟨.bin .test .q (.reg .r8) (.reg .r8),3⟩
abbrev op91 : Instr := ⟨.jcc .e 8,2⟩
abbrev op93 (p : Preset) : Instr := bitOp true (disp p 3)
abbrev op101 : Instr := ⟨.un .inc .q (.reg .r10),3⟩
abbrev op104 (p : Preset) : Instr := ⟨.jmp (.rel (if p = .minimal then -83 else -86)),2⟩
abbrev op106 : Instr := storeAt .r11 0 (.reg .rax) 3
abbrev op109 : Instr := zeroStatus
abbrev op111 : Instr := returnInstr

def program (p : Preset) : List (Nat × Instr × List UInt8) :=
  [(0, op0, [73,137,203]),
   (3, op3, [72,139,74,8]),
   (7, op7, [76,139,66,16]),
   (11, op11, [76,139,74,24]),
   (15, op15, [72,139,18]),
   (18, op18, [49,192]),
   (20, op20, [69,49,210]),
   (23, op23 p, if p = .minimal then [73,131,250,16] else [73,129,250,0,2,0,0]),
   ((off p 27), op27, [115,77]),
   ((off p 29), op29, [74,57,20,214]),
   ((off p 33), op33, [117,66]),
   ((off p 35), op35, [72,255,192]),
   ((off p 38), op38, [77,133,201]),
   ((off p 41), op41, [116,58]),
   ((off p 43), op43 p, [76,15,171,151,32,1,0,0]),
   ((off p 51), op51 p, if p = .minimal then [76,15,171,151,36,1,0,0] else [76,15,171,151,160,1,0,0]),
   ((off p 59), op59 p, if p = .minimal then [76,15,179,151,34,1,0,0] else [76,15,179,151,96,1,0,0]),
   ((off p 67), op67, [72,133,201]),
   ((off p 70), op70, [116,8]),
   ((off p 72), op72 p, if p = .minimal then [76,15,171,151,34,1,0,0] else [76,15,171,151,96,1,0,0]),
   ((off p 80), op80 p, if p = .minimal then [76,15,179,151,38,1,0,0] else [76,15,179,151,224,1,0,0]),
   ((off p 88), op88, [77,133,192]),
   ((off p 91), op91, [116,8]),
   ((off p 93), op93 p, if p = .minimal then [76,15,171,151,38,1,0,0] else [76,15,171,151,224,1,0,0]),
   ((off p 101), op101, [73,255,194]),
   ((off p 104), op104 p, if p = .minimal then [235,173] else [235,170]),
   ((off p 106), op106, [73,137,3]),
   ((off p 109), op109, [49,192]),
   ((off p 111), op111, [195])]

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
  Image e a.preset ∧
  (∀ q, StateBytes a q → canonical q = true) ∧
  Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m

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
  regs : ∀ g, g ≠ .rax → g ≠ .rsi → g ≠ .rcx → g ≠ .r8 → g ≠ .rdi → g ≠ .rdx → g ≠ .r9 → g ≠ .r10 → g ≠ .r11 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .rsi → g ≠ .rcx → g ≠ .r8 → g ≠ .rdi → g ≠ .rdx → g ≠ .r9 → g ≠ .r10 → g ≠ .r11 → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd he8 h10 hs hn hi hj => (regs g hg hc hd he8 h10 hs hn hi hj).trans (h.regs g hg hc hd he8 h10 hs hn hi hj),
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
  exact ha.2.2.loaded

theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)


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
  rw [outside _ (fun hw => ha.2.2.dataApart _ (allow _ hw) inCode)]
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
    rw [ok.2 _ (ha.2.2.stackApart _ (codeRetAddr e ha.1 j hj)).2.2,ha.2.2.memory]
  have can : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true := mem.symm ▸ ha.2.2.returnCanonical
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

theorem storeStep {s : Cpu} (i n : Nat) (h : s.ms = none) :
    step (storeAt .r11 i (.reg .rax) n) s =
      (s.writeMem .q (s.regs.get .r11 + addr i) (s.regs.get .rax)).setRip (s.rip + addr n) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,storeAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl


abbrev Enc (p : Preset) (pc : Nat) (op : Instr) :=
  instrAt p pc = some op ∧ pc+op.len ≤ length p

theorem enc0 (p : Preset) : Enc p 0 (op0) := by cases p <;> decide
theorem enc3 (p : Preset) : Enc p 3 (op3) := by cases p <;> decide
theorem enc7 (p : Preset) : Enc p 7 (op7) := by cases p <;> decide
theorem enc11 (p : Preset) : Enc p 11 (op11) := by cases p <;> decide
theorem enc15 (p : Preset) : Enc p 15 (op15) := by cases p <;> decide
theorem enc18 (p : Preset) : Enc p 18 (op18) := by cases p <;> decide
theorem enc20 (p : Preset) : Enc p 20 (op20) := by cases p <;> decide
theorem enc23 (p : Preset) : Enc p 23 (op23 p) := by cases p <;> decide
theorem enc27 (p : Preset) : Enc p (off p 27) (op27) := by cases p <;> decide
theorem enc29 (p : Preset) : Enc p (off p 29) (op29) := by cases p <;> decide
theorem enc33 (p : Preset) : Enc p (off p 33) (op33) := by cases p <;> decide
theorem enc35 (p : Preset) : Enc p (off p 35) (op35) := by cases p <;> decide
theorem enc38 (p : Preset) : Enc p (off p 38) (op38) := by cases p <;> decide
theorem enc41 (p : Preset) : Enc p (off p 41) (op41) := by cases p <;> decide
theorem enc43 (p : Preset) : Enc p (off p 43) (op43 p) := by cases p <;> decide
theorem enc51 (p : Preset) : Enc p (off p 51) (op51 p) := by cases p <;> decide
theorem enc59 (p : Preset) : Enc p (off p 59) (op59 p) := by cases p <;> decide
theorem enc67 (p : Preset) : Enc p (off p 67) (op67) := by cases p <;> decide
theorem enc70 (p : Preset) : Enc p (off p 70) (op70) := by cases p <;> decide
theorem enc72 (p : Preset) : Enc p (off p 72) (op72 p) := by cases p <;> decide
theorem enc80 (p : Preset) : Enc p (off p 80) (op80 p) := by cases p <;> decide
theorem enc88 (p : Preset) : Enc p (off p 88) (op88) := by cases p <;> decide
theorem enc91 (p : Preset) : Enc p (off p 91) (op91) := by cases p <;> decide
theorem enc93 (p : Preset) : Enc p (off p 93) (op93 p) := by cases p <;> decide
theorem enc101 (p : Preset) : Enc p (off p 101) (op101) := by cases p <;> decide
theorem enc104 (p : Preset) : Enc p (off p 104) (op104 p) := by cases p <;> decide
theorem enc106 (p : Preset) : Enc p (off p 106) (op106) := by cases p <;> decide
theorem enc109 (p : Preset) : Enc p (off p 109) (op109) := by cases p <;> decide
theorem enc111 (p : Preset) : Enc p (off p 111) (op111) := by cases p <;> decide

end Lantern.X86_64.PtcVote
