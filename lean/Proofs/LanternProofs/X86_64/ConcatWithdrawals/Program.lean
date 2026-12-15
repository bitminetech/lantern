import LanternReference.ConcatWithdrawals
import LanternModels.X86_64.lantern_concat_withdrawalsImage

import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.ConcatWithdrawals

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ConcatWithdrawals Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000



def imageBytes (p : Preset) := match p with
  | .mainnet => lantern_concat_withdrawals.bytes0
  | .minimal => lantern_concat_withdrawals.bytes1

abbrev stepBound (_m : Memory) (a : Args) := 18 + 16 * total a
def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

abbrev readAt (dest base : GPR) (off n : Nat) : Instr :=
  ⟨.mov .q (.reg dest) (.mem {base := some base,disp := addr off}), n⟩
abbrev storeAt (base : GPR) (off : Nat) (value : Operand) (n : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some base,disp := addr off}) value,n⟩

abbrev entryPC (side : Bool) : Nat := if side then 122 else 46
abbrev bumpPC (side : Bool) := entryPC side+46
abbrev op0 (p : Preset) := storeAt .rdx 0 (.imm (addr (room p))) 7
abbrev op7 := storeAt .rdx 8 (.imm 24) 8
abbrev op15 := readAt .rcx .rdi 16 4
abbrev op19 := readAt .rax .rsi 16 4
def op23 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rcx),3⟩
abbrev op26 := storeAt .rdx 16 (.reg .rax) 4
def op30 : Instr := ⟨.mov .q (.reg .r8) (.reg .rdx),3⟩
def addHeader (r : GPR) : Instr := ⟨.bin .add .q (.reg r) (.imm 24),4⟩
def testCount : Instr := ⟨.bin .test .q (.reg .rcx) (.reg .rcx),3⟩
def skipLoop : Instr := ⟨.jcc .e 60,2⟩
def increment (r : GPR) : Instr := ⟨.bin .add .q (.reg r) (.imm 48),4⟩
def decrement : Instr := ⟨.bin .sub .q (.reg .rcx) (.imm 1),4⟩
def back : Instr := ⟨.jcc .ne (-60),2⟩
abbrev op106 := readAt .rcx .rsi 16 4
def op110 : Instr := ⟨.mov .q (.reg .rdi) (.reg .rsi),3⟩

abbrev length (_ : Preset) := 185
theorem small (p : Preset) : length p ≤ 185 := Nat.le_refl _

def program (p : Preset) : List (Nat × Instr × List UInt8) := match p with
  | .mainnet =>
    [(0, op0 .mainnet, [0x48, 0xc7, 0x2, 0x18, 0x3, 0x0, 0x0]),
     (7, op7, [0x48, 0xc7, 0x42, 0x8, 0x18, 0x0, 0x0, 0x0]),
     (15, op15, [0x48, 0x8b, 0x4f, 0x10]),
     (19, op19, [0x48, 0x8b, 0x46, 0x10]),
     (23, op23, [0x48, 0x1, 0xc8]),
     (26, op26, [0x48, 0x89, 0x42, 0x10]),
     (30, op30, [0x49, 0x89, 0xd0]),
     (33, addHeader .r8, [0x49, 0x83, 0xc0, 0x18]),
     (37, addHeader .rdi, [0x48, 0x83, 0xc7, 0x18]),
     (41, testCount, [0x48, 0x85, 0xc9]),
     (44, skipLoop, [0x74, 0x3c]),
     (46, readAt .rax .rdi 0 3, [0x48, 0x8b, 0x7]),
     (49, storeAt .r8 0 (.reg .rax) 3, [0x49, 0x89, 0x0]),
     (52, readAt .rax .rdi 8 4, [0x48, 0x8b, 0x47, 0x8]),
     (56, storeAt .r8 8 (.reg .rax) 4, [0x49, 0x89, 0x40, 0x8]),
     (60, readAt .rax .rdi 16 4, [0x48, 0x8b, 0x47, 0x10]),
     (64, storeAt .r8 16 (.reg .rax) 4, [0x49, 0x89, 0x40, 0x10]),
     (68, readAt .rax .rdi 24 4, [0x48, 0x8b, 0x47, 0x18]),
     (72, storeAt .r8 24 (.reg .rax) 4, [0x49, 0x89, 0x40, 0x18]),
     (76, readAt .rax .rdi 32 4, [0x48, 0x8b, 0x47, 0x20]),
     (80, storeAt .r8 32 (.reg .rax) 4, [0x49, 0x89, 0x40, 0x20]),
     (84, readAt .rax .rdi 40 4, [0x48, 0x8b, 0x47, 0x28]),
     (88, storeAt .r8 40 (.reg .rax) 4, [0x49, 0x89, 0x40, 0x28]),
     (92, increment .rdi, [0x48, 0x83, 0xc7, 0x30]),
     (96, increment .r8, [0x49, 0x83, 0xc0, 0x30]),
     (100, decrement, [0x48, 0x83, 0xe9, 0x1]),
     (104, back, [0x75, 0xc4]),
     (106, op106, [0x48, 0x8b, 0x4e, 0x10]),
     (110, op110, [0x48, 0x89, 0xf7]),
     (113, addHeader .rdi, [0x48, 0x83, 0xc7, 0x18]),
     (117, testCount, [0x48, 0x85, 0xc9]),
     (120, skipLoop, [0x74, 0x3c]),
     (122, readAt .rax .rdi 0 3, [0x48, 0x8b, 0x7]),
     (125, storeAt .r8 0 (.reg .rax) 3, [0x49, 0x89, 0x0]),
     (128, readAt .rax .rdi 8 4, [0x48, 0x8b, 0x47, 0x8]),
     (132, storeAt .r8 8 (.reg .rax) 4, [0x49, 0x89, 0x40, 0x8]),
     (136, readAt .rax .rdi 16 4, [0x48, 0x8b, 0x47, 0x10]),
     (140, storeAt .r8 16 (.reg .rax) 4, [0x49, 0x89, 0x40, 0x10]),
     (144, readAt .rax .rdi 24 4, [0x48, 0x8b, 0x47, 0x18]),
     (148, storeAt .r8 24 (.reg .rax) 4, [0x49, 0x89, 0x40, 0x18]),
     (152, readAt .rax .rdi 32 4, [0x48, 0x8b, 0x47, 0x20]),
     (156, storeAt .r8 32 (.reg .rax) 4, [0x49, 0x89, 0x40, 0x20]),
     (160, readAt .rax .rdi 40 4, [0x48, 0x8b, 0x47, 0x28]),
     (164, storeAt .r8 40 (.reg .rax) 4, [0x49, 0x89, 0x40, 0x28]),
     (168, increment .rdi, [0x48, 0x83, 0xc7, 0x30]),
     (172, increment .r8, [0x49, 0x83, 0xc0, 0x30]),
     (176, decrement, [0x48, 0x83, 0xe9, 0x1]),
     (180, back, [0x75, 0xc4]),
     (182, zeroStatus, [0x31, 0xc0]),
     (184, returnInstr, [0xc3])]
  | .minimal =>
    [(0, op0 .minimal, [0x48, 0xc7, 0x2, 0xd8, 0x0, 0x0, 0x0]),
     (7, op7, [0x48, 0xc7, 0x42, 0x8, 0x18, 0x0, 0x0, 0x0]),
     (15, op15, [0x48, 0x8b, 0x4f, 0x10]),
     (19, op19, [0x48, 0x8b, 0x46, 0x10]),
     (23, op23, [0x48, 0x1, 0xc8]),
     (26, op26, [0x48, 0x89, 0x42, 0x10]),
     (30, op30, [0x49, 0x89, 0xd0]),
     (33, addHeader .r8, [0x49, 0x83, 0xc0, 0x18]),
     (37, addHeader .rdi, [0x48, 0x83, 0xc7, 0x18]),
     (41, testCount, [0x48, 0x85, 0xc9]),
     (44, skipLoop, [0x74, 0x3c]),
     (46, readAt .rax .rdi 0 3, [0x48, 0x8b, 0x7]),
     (49, storeAt .r8 0 (.reg .rax) 3, [0x49, 0x89, 0x0]),
     (52, readAt .rax .rdi 8 4, [0x48, 0x8b, 0x47, 0x8]),
     (56, storeAt .r8 8 (.reg .rax) 4, [0x49, 0x89, 0x40, 0x8]),
     (60, readAt .rax .rdi 16 4, [0x48, 0x8b, 0x47, 0x10]),
     (64, storeAt .r8 16 (.reg .rax) 4, [0x49, 0x89, 0x40, 0x10]),
     (68, readAt .rax .rdi 24 4, [0x48, 0x8b, 0x47, 0x18]),
     (72, storeAt .r8 24 (.reg .rax) 4, [0x49, 0x89, 0x40, 0x18]),
     (76, readAt .rax .rdi 32 4, [0x48, 0x8b, 0x47, 0x20]),
     (80, storeAt .r8 32 (.reg .rax) 4, [0x49, 0x89, 0x40, 0x20]),
     (84, readAt .rax .rdi 40 4, [0x48, 0x8b, 0x47, 0x28]),
     (88, storeAt .r8 40 (.reg .rax) 4, [0x49, 0x89, 0x40, 0x28]),
     (92, increment .rdi, [0x48, 0x83, 0xc7, 0x30]),
     (96, increment .r8, [0x49, 0x83, 0xc0, 0x30]),
     (100, decrement, [0x48, 0x83, 0xe9, 0x1]),
     (104, back, [0x75, 0xc4]),
     (106, op106, [0x48, 0x8b, 0x4e, 0x10]),
     (110, op110, [0x48, 0x89, 0xf7]),
     (113, addHeader .rdi, [0x48, 0x83, 0xc7, 0x18]),
     (117, testCount, [0x48, 0x85, 0xc9]),
     (120, skipLoop, [0x74, 0x3c]),
     (122, readAt .rax .rdi 0 3, [0x48, 0x8b, 0x7]),
     (125, storeAt .r8 0 (.reg .rax) 3, [0x49, 0x89, 0x0]),
     (128, readAt .rax .rdi 8 4, [0x48, 0x8b, 0x47, 0x8]),
     (132, storeAt .r8 8 (.reg .rax) 4, [0x49, 0x89, 0x40, 0x8]),
     (136, readAt .rax .rdi 16 4, [0x48, 0x8b, 0x47, 0x10]),
     (140, storeAt .r8 16 (.reg .rax) 4, [0x49, 0x89, 0x40, 0x10]),
     (144, readAt .rax .rdi 24 4, [0x48, 0x8b, 0x47, 0x18]),
     (148, storeAt .r8 24 (.reg .rax) 4, [0x49, 0x89, 0x40, 0x18]),
     (152, readAt .rax .rdi 32 4, [0x48, 0x8b, 0x47, 0x20]),
     (156, storeAt .r8 32 (.reg .rax) 4, [0x49, 0x89, 0x40, 0x20]),
     (160, readAt .rax .rdi 40 4, [0x48, 0x8b, 0x47, 0x28]),
     (164, storeAt .r8 40 (.reg .rax) 4, [0x49, 0x89, 0x40, 0x28]),
     (168, increment .rdi, [0x48, 0x83, 0xc7, 0x30]),
     (172, increment .r8, [0x49, 0x83, 0xc0, 0x30]),
     (176, decrement, [0x48, 0x83, 0xe9, 0x1]),
     (180, back, [0x75, 0xc4]),
     (182, zeroStatus, [0x31, 0xc0]),
     (184, returnInstr, [0xc3])]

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
  regs : ∀ g, g ≠ .rax → g ≠ .rdi → g ≠ .rcx → g ≠ .r8 → g ≠ .r10 → g ≠ .r11 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .rdi → g ≠ .rcx → g ≠ .r8 → g ≠ .r10 → g ≠ .r11 → t.regs.get g = s.regs.get g)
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


theorem loadStep {s : Cpu} (i n : Nat) (h : s.ms = none) :
    step (readAt .rax .rdi i n) s =
      (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi + addr (i)))).setRip (s.rip + addr n) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl


theorem storeStep {s : Cpu} (i n : Nat) (h : s.ms = none) :
    step (storeAt .r8 i (.reg .rax) n) s =
      (s.writeMem .q (s.regs.get .r8 + addr i) (s.regs.get .rax)).setRip (s.rip + addr n) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,storeAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl


structure Ready (e : Env) (m : Memory) (a : Args) (side : Bool) (z i pc left : Nat) (s : Cpu) : Prop where
  atPC : At e s pc s.mem
  bytes : bytesLoaded (imageBytes a.preset) e.base s.mem
  base : s.regs.get .rdi = addr (src a side+z)
  out : s.regs.get .r8 = addr (dst a side+z)
  counter : s.regs.get .rcx = addr left
  copied : Copied m a s.mem.read side (z+i)

theorem setReady (n : Nat) {e : Env} {s : Cpu} {pc : Nat} (h : At e s pc s.mem) (v : Val) :
    At e ((s.setReg .q .rax v).setRip (s.rip+addr n)) (pc+n) s.mem := by
  refine h.same (len := n) h.live rfl rfl ?_ rfl rfl
  intro g hrax _ _ _ _ _
  cases g <;> first | rfl | exact (hrax rfl).elim

theorem writtenRax (n : Nat) (s : Cpu) (v : Val) :
    ((s.setReg .q .rax v).setRip (s.rip+addr n)).regs.get .rax = v := rfl

theorem pair {e : Env} {m : Memory} {a : Args} (he : Entry m a) {side : Bool} (ha : admitted e m a)
    {s : Cpu} {z i pc left : Nat} (h : Ready e m a side z i pc left s) (n : Nat)
    (le : z+i+8 ≤ span a side) (bound : pc+n+n ≤ length a.preset)
    (op : instrAt a.preset pc = some (readAt .rax .rdi i n))
    (op' : instrAt a.preset (pc+n) = some (storeAt .r8 i (.reg .rax) n)) :
    ∃ b, Ready e m a side z (i+8) (pc+n+n) left b ∧ ∀ l acc, Runs e m a b l acc →
      Runs e m a s ((e.base+addr pc,readAt .rax .rdi i n)::(e.base+addr (pc+n),storeAt .r8 i (.reg .rax) n)::l)
        (⟨false,addr (src a side+(z+i)),8⟩::⟨true,addr (dst a side+(z+i)),8⟩::acc) := by
  have H := h.atPC
  have hr := bounds he
  have hs := inputs he side
  have hfit := hs.fits
  unfold Fits at hfit
  have cap := hs.extent
  have lim : src a side+span a side ≤ 2^64 := by unfold src span;omega
  have spanFit := outs he side
  have hf : Fits (src a side+(z+i)) 8 := by unfold Fits;omega
  have ho : Fits (dst a side+(z+i)) 8 := by unfold Fits;omega
  have loc : s.regs.get .rdi + addr (i) = addr (src a side+(z+i)) := by
    rw [h.base,← BitVec.ofNat_add,Nat.add_assoc]
  have value : s.mem.readSize .q (s.regs.get .rdi + addr (i)) =
      addr (u64At m (src a side+(z+i))) := by
    rw [loc,readSize_q_eq_ofNat_u64At s.mem s.mem.read _ (fun _ => rfl) hf]
    rw [dataWord he h.copied le]
  obtain ⟨t,hl⟩ : ∃ t, t = step (readAt .rax .rdi i n) s := ⟨_,rfl⟩
  have eq : t = (s.setReg .q .rax (addr (u64At m (src a side+(z+i))))).setRip (s.rip+addr n) := by
    rw [hl,loadStep _ _ H.live,value]
  have T : At e t (pc+n) s.mem := by rw [eq]; exact setReady n H _
  have vt : t.regs.get .rax = addr (u64At m (src a side+(z+i))) := by
    rw [eq]; exact writtenRax n _ _
  have out : t.regs.get .r8 + addr i = addr (dst a side+(z+i)) := by
    rw [eq]
    change s.regs.get .r8 + addr i = _
    rw [h.out,← BitVec.ofNat_add,Nat.add_assoc]
  obtain ⟨b,hb⟩ : ∃ b, b = step (storeAt .r8 i (.reg .rax) n) t := ⟨_,rfl⟩
  have B : At e b (pc+n+n) b.mem := by
    rw [hb,storeStep _ _ T.live]
    exact ⟨T.live,by rw [Cpu.setRip_rip,T.pc,BitVec.add_assoc];exact congrArg _ (BitVec.ofNat_add ..).symm,
      rfl,T.regs,T.direction,T.fp⟩
  have bm : b.mem = s.mem.writeSize .q (addr (dst a side+(z+i))) (addr (u64At m (src a side+(z+i)))) := by
    rw [hb,storeStep _ _ T.live,out,vt]
    exact congrArg (fun mem : Mem => mem.writeSize .q _ _) T.memory
  obtain ⟨img,w⟩ := writeWord ha h.bytes (dst a side+(z+i)) (u64At m (src a side+(z+i))) ho (GetBalanceAfterWithdrawals.u64At_lt _ _) (allow he le)
  refine ⟨b,⟨B,by rw [bm];exact img,by rw [hb,storeStep _ _ T.live,eq];exact h.base,
    by rw [hb,storeStep _ _ T.live,eq];exact h.out,by rw [hb,storeStep _ _ T.live,eq];exact h.counter,
    by rw [bm];exact extend he h.copied le w⟩,?_⟩
  intro l acc rest
  have a1 : accessOf (readAt .rax .rdi i n) s = [⟨false,addr (src a side+(z+i)),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,readAt,Ea.addr,Ea.offset,loc]
  have a2 : accessOf (storeAt .r8 i (.reg .rax) n) t = [⟨true,addr (dst a side+(z+i)),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,storeAt,Ea.addr,Ea.offset,out]
  have last := prepend ha T (T.memory.symm ▸ h.bytes) op' bound hb rfl rfl rfl a2 rest
  exact prepend ha H h.bytes op (by change pc+n ≤ length a.preset;omega) hl rfl rfl rfl a1 last



abbrev Enc (p : Preset) (pc : Nat) (op : Instr) :=
  instrAt p pc = some op ∧ pc+op.len ≤ length p

theorem enc0 (p : Preset) : Enc p 0 (op0 p) := by cases p <;> decide
theorem enc7 (p : Preset) : Enc p 7 (op7) := by cases p <;> decide
theorem enc15 (p : Preset) : Enc p 15 (op15) := by cases p <;> decide
theorem enc19 (p : Preset) : Enc p 19 (op19) := by cases p <;> decide
theorem enc23 (p : Preset) : Enc p 23 (op23) := by cases p <;> decide
theorem enc26 (p : Preset) : Enc p 26 (op26) := by cases p <;> decide
theorem enc30 (p : Preset) : Enc p 30 (op30) := by cases p <;> decide
theorem enc33 (p : Preset) : Enc p 33 (addHeader .r8) := by cases p <;> decide
theorem enc37 (p : Preset) : Enc p 37 (addHeader .rdi) := by cases p <;> decide
theorem enc41 (p : Preset) : Enc p 41 (testCount) := by cases p <;> decide
theorem enc44 (p : Preset) : Enc p 44 (skipLoop) := by cases p <;> decide
theorem enc46 (p : Preset) : Enc p 46 (readAt .rax .rdi 0 3) := by cases p <;> decide
theorem enc49 (p : Preset) : Enc p 49 (storeAt .r8 0 (.reg .rax) 3) := by cases p <;> decide
theorem enc52 (p : Preset) : Enc p 52 (readAt .rax .rdi 8 4) := by cases p <;> decide
theorem enc56 (p : Preset) : Enc p 56 (storeAt .r8 8 (.reg .rax) 4) := by cases p <;> decide
theorem enc60 (p : Preset) : Enc p 60 (readAt .rax .rdi 16 4) := by cases p <;> decide
theorem enc64 (p : Preset) : Enc p 64 (storeAt .r8 16 (.reg .rax) 4) := by cases p <;> decide
theorem enc68 (p : Preset) : Enc p 68 (readAt .rax .rdi 24 4) := by cases p <;> decide
theorem enc72 (p : Preset) : Enc p 72 (storeAt .r8 24 (.reg .rax) 4) := by cases p <;> decide
theorem enc76 (p : Preset) : Enc p 76 (readAt .rax .rdi 32 4) := by cases p <;> decide
theorem enc80 (p : Preset) : Enc p 80 (storeAt .r8 32 (.reg .rax) 4) := by cases p <;> decide
theorem enc84 (p : Preset) : Enc p 84 (readAt .rax .rdi 40 4) := by cases p <;> decide
theorem enc88 (p : Preset) : Enc p 88 (storeAt .r8 40 (.reg .rax) 4) := by cases p <;> decide
theorem enc92 (p : Preset) : Enc p 92 (increment .rdi) := by cases p <;> decide
theorem enc96 (p : Preset) : Enc p 96 (increment .r8) := by cases p <;> decide
theorem enc100 (p : Preset) : Enc p 100 (decrement) := by cases p <;> decide
theorem enc104 (p : Preset) : Enc p 104 (back) := by cases p <;> decide
theorem enc106 (p : Preset) : Enc p 106 (op106) := by cases p <;> decide
theorem enc110 (p : Preset) : Enc p 110 (op110) := by cases p <;> decide
theorem enc113 (p : Preset) : Enc p 113 (addHeader .rdi) := by cases p <;> decide
theorem enc117 (p : Preset) : Enc p 117 (testCount) := by cases p <;> decide
theorem enc120 (p : Preset) : Enc p 120 (skipLoop) := by cases p <;> decide
theorem enc122 (p : Preset) : Enc p 122 (readAt .rax .rdi 0 3) := by cases p <;> decide
theorem enc125 (p : Preset) : Enc p 125 (storeAt .r8 0 (.reg .rax) 3) := by cases p <;> decide
theorem enc128 (p : Preset) : Enc p 128 (readAt .rax .rdi 8 4) := by cases p <;> decide
theorem enc132 (p : Preset) : Enc p 132 (storeAt .r8 8 (.reg .rax) 4) := by cases p <;> decide
theorem enc136 (p : Preset) : Enc p 136 (readAt .rax .rdi 16 4) := by cases p <;> decide
theorem enc140 (p : Preset) : Enc p 140 (storeAt .r8 16 (.reg .rax) 4) := by cases p <;> decide
theorem enc144 (p : Preset) : Enc p 144 (readAt .rax .rdi 24 4) := by cases p <;> decide
theorem enc148 (p : Preset) : Enc p 148 (storeAt .r8 24 (.reg .rax) 4) := by cases p <;> decide
theorem enc152 (p : Preset) : Enc p 152 (readAt .rax .rdi 32 4) := by cases p <;> decide
theorem enc156 (p : Preset) : Enc p 156 (storeAt .r8 32 (.reg .rax) 4) := by cases p <;> decide
theorem enc160 (p : Preset) : Enc p 160 (readAt .rax .rdi 40 4) := by cases p <;> decide
theorem enc164 (p : Preset) : Enc p 164 (storeAt .r8 40 (.reg .rax) 4) := by cases p <;> decide
theorem enc168 (p : Preset) : Enc p 168 (increment .rdi) := by cases p <;> decide
theorem enc172 (p : Preset) : Enc p 172 (increment .r8) := by cases p <;> decide
theorem enc176 (p : Preset) : Enc p 176 (decrement) := by cases p <;> decide
theorem enc180 (p : Preset) : Enc p 180 (back) := by cases p <;> decide
theorem enc182 (p : Preset) : Enc p 182 (zeroStatus) := by cases p <;> decide
theorem enc184 (p : Preset) : Enc p 184 (returnInstr) := by cases p <;> decide

end Lantern.X86_64.ConcatWithdrawals
