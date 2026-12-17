import LanternProofs.X86_64.lantern_db_size.Execution
import LanternProofs.SetOrAppendList
import LanternModels.X86_64.lantern_set_or_append_listImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.Proofs.X86_64.lantern_set_or_append_list

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SetOrAppendList Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

def imageBytes (p : Bool) := if p then lantern_set_or_append_list.bytes0 else lantern_set_or_append_list.bytes1
def lengthOf (_ : Bool) := 94
abbrev stepBound (_ : Memory) (a : Args) : Nat := 30 + a.stride

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev contract := spec

private def i0 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rdx, disp := addr 0}), 3⟩
private def i3 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := addr 0}), 3⟩
private def i6 : Instr := ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩
private def i9 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .r8, disp := addr 0}), 3⟩
private def i12 : Instr := ⟨.mov .q (.reg .r10) (.mem {base := some .r8, disp := addr 8}), 4⟩
private def i16 : Instr := ⟨.mov .q (.reg .r11) (.mem {base := some .rsi, disp := addr 16}), 4⟩
private def i20 : Instr := ⟨.mov .q (.reg .rax) (.reg .rdx), 3⟩
private def i23 : Instr := ⟨.imulr .q .rax (.reg .r11) none, 4⟩
private def i27 : Instr := ⟨.bin .add .q (.reg .r9) (.reg .rax), 3⟩
private def i30 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .r10), 3⟩
private def i33 : Instr := ⟨.jcc .ne 39, 2⟩
private def i35 (p : Bool) : Instr := ⟨.mov .q (.reg .rax) (.imm (addr (bound p))), 10⟩
private def i45 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .rax), 3⟩
private def i48 : Instr := ⟨.jcc .ae 38, 2⟩
private def i50 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := addr 8}), 4⟩
private def i54 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, index := some .rax}), 4⟩
private def i58 : Instr := ⟨.bin .sub .q (.reg .rax) (.reg .r9), 3⟩
private def i61 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r11), 3⟩
private def i64 : Instr := ⟨.jcc .b 22, 2⟩
private def i66 : Instr := ⟨.bin .add .q (.reg .rdx) (.imm 1), 4⟩
private def i70 : Instr := ⟨.mov .q (.mem {base := some .r8, disp := addr 8}) (.reg .rdx), 4⟩
private def i74 : Instr := ⟨.bin .add .q (.reg .rdi) (.reg .r9), 3⟩
private def i77 : Instr := ⟨.mov .q (.reg .rsi) (.reg .rcx), 3⟩
private def i80 : Instr := ⟨.mov .q (.reg .rcx) (.reg .r11), 3⟩
private abbrev i83 : Instr := ⟨.repstrop .rep .movs .b, 2⟩
private def i88 : Instr := ⟨.mov .d (.reg .rax) (.imm 1), 5⟩

def program (p : Bool) : List (Nat × Instr × List UInt8) := match p with
  | true =>
    [(0, i0, [0x48, 0x8b, 0x12]),
     (3, i3, [0x4c, 0x8b, 0x06]),
     (6, i6, [0x49, 0x01, 0xf8]),
     (9, i9, [0x4d, 0x8b, 0x08]),
     (12, i12, [0x4d, 0x8b, 0x50, 0x08]),
     (16, i16, [0x4c, 0x8b, 0x5e, 0x10]),
     (20, i20, [0x48, 0x89, 0xd0]),
     (23, i23, [0x49, 0x0f, 0xaf, 0xc3]),
     (27, i27, [0x49, 0x01, 0xc1]),
     (30, i30, [0x4c, 0x39, 0xd2]),
     (33, i33, [0x75, 0x27]),
     (35, (i35 p), [0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00]),
     (45, i45, [0x48, 0x39, 0xc2]),
     (48, i48, [0x73, 0x26]),
     (50, i50, [0x48, 0x8b, 0x46, 0x08]),
     (54, i54, [0x48, 0x8b, 0x04, 0x07]),
     (58, i58, [0x4c, 0x29, 0xc8]),
     (61, i61, [0x4c, 0x39, 0xd8]),
     (64, i64, [0x72, 0x16]),
     (66, i66, [0x48, 0x83, 0xc2, 0x01]),
     (70, i70, [0x49, 0x89, 0x50, 0x08]),
     (74, i74, [0x4c, 0x01, 0xcf]),
     (77, i77, [0x48, 0x89, 0xce]),
     (80, i80, [0x4c, 0x89, 0xd9]),
     (83, i83, [0xf3, 0xa4]),
     (85, zeroStatus, [0x31, 0xc0]),
     (87, returnInstr, [0xc3]),
     (88, i88, [0xb8, 0x01, 0x00, 0x00, 0x00]),
     (93, returnInstr, [0xc3])]
  | false =>
    [(0, i0, [0x48, 0x8b, 0x12]),
     (3, i3, [0x4c, 0x8b, 0x06]),
     (6, i6, [0x49, 0x01, 0xf8]),
     (9, i9, [0x4d, 0x8b, 0x08]),
     (12, i12, [0x4d, 0x8b, 0x50, 0x08]),
     (16, i16, [0x4c, 0x8b, 0x5e, 0x10]),
     (20, i20, [0x48, 0x89, 0xd0]),
     (23, i23, [0x49, 0x0f, 0xaf, 0xc3]),
     (27, i27, [0x49, 0x01, 0xc1]),
     (30, i30, [0x4c, 0x39, 0xd2]),
     (33, i33, [0x75, 0x27]),
     (35, (i35 p), [0x48, 0xb8, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]),
     (45, i45, [0x48, 0x39, 0xc2]),
     (48, i48, [0x73, 0x26]),
     (50, i50, [0x48, 0x8b, 0x46, 0x08]),
     (54, i54, [0x48, 0x8b, 0x04, 0x07]),
     (58, i58, [0x4c, 0x29, 0xc8]),
     (61, i61, [0x4c, 0x39, 0xd8]),
     (64, i64, [0x72, 0x16]),
     (66, i66, [0x48, 0x83, 0xc2, 0x01]),
     (70, i70, [0x49, 0x89, 0x50, 0x08]),
     (74, i74, [0x4c, 0x01, 0xcf]),
     (77, i77, [0x48, 0x89, 0xce]),
     (80, i80, [0x4c, 0x89, 0xd9]),
     (83, i83, [0xf3, 0xa4]),
     (85, zeroStatus, [0x31, 0xc0]),
     (87, returnInstr, [0xc3]),
     (88, i88, [0xb8, 0x01, 0x00, 0x00, 0x00]),
     (93, returnInstr, [0xc3])]

theorem encodingMatches (p : Bool) : (program p).flatMap (·.2.2) = (imageBytes p).data.toList := by cases p <;> decide

def instrAt (p : Bool) (offset : Nat) : Option Instr :=
  ((program p).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize (p : Bool) : (imageBytes p).size = lengthOf p := by cases p <;> decide

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (e : Env) (p : Bool) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = (imageBytes p).size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt (imageBytes p) (instrAt p) e.base
  loaded : e.loaded = bytesLoaded (imageBytes p) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image e (capped a) ∧ Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m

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
  regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdi → g ≠ .r8 → g ≠ .r10 → g ≠ .rsi → g ≠ .rcx → g ≠ .rdx → g ≠ .r11 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdi → g ≠ .r8 → g ≠ .r10 → g ≠ .rsi → g ≠ .rcx → g ≠ .rdx → g ≠ .r11 → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd he8 h10 hs hj hk h11 => (regs g hg hc hd he8 h10 hs hj hk h11).trans (h.regs g hg hc hd he8 h10 hs hj hk h11),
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
    {p : Bool} (h : Image e p) (hl : bytesLoaded (imageBytes p) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : (instrAt p) off = some i)
    (fits : off + i.len ≤ (imageBytes p).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded (imageBytes p) (instrAt p) e.base s off i hl pc hi fits (by have := bodySize p;unfold lengthOf at *;omega)

private theorem codeRetAddr (e : Env) {p : Bool} (h : Image e p) (j : Nat) (hj : j < 8) :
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
    (machine.returned e f ∧ f.ms = none) ∧ accessList (observe s (tr.map Prod.snd)) = acc ∧
    calls e (observe s (tr.map Prod.snd)) = [] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp)

private theorem loaded {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) :
    bytesLoaded (imageBytes (capped a)) e.base s.mem := by
  rw [h.memory, ← ha.1.loaded]
  exact ha.2.loaded

private theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem write {a : Args} {e : Env} {m : Memory} (ha : admitted e m a)
    {old : Mem} (codeOK : bytesLoaded (imageBytes (capped a)) e.base old) (p v : Nat) (hf : Fits p 8) (hv : v < 2^64)
    (allow : ∀ q, Within p 8 q → Writable a q) :
    let post := old.writeSize .q (addr p) (addr v)
    bytesLoaded (imageBytes (capped a)) e.base post ∧ Write old.read p v post.read := by
  intro post
  have outside : ∀ q, ¬Within p 8 q → post.read q = old.read q :=
    writeSize_q_unchanged _ _ _ hf
  refine ⟨⟨codeOK.1,fun j => ⟨(codeOK.2 j).1,?_⟩⟩,
    ⟨⟨hv,(readLE_write8 old p (addr v) hf).trans (Nat.mod_eq_of_lt hv)⟩,outside⟩⟩
  have inCode : Lantern.Proofs.X86_64.Contract.code e (e.base + addr j.val) := by
    unfold Lantern.Proofs.X86_64.Contract.code
    rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have : j.val < (imageBytes (capped a)).size := j.isLt; have := bodySize (capped a);unfold lengthOf at *;omega)]
    exact j.isLt
  rw [outside _ (fun hw => ha.2.dataApart _ (allow _ hw) inCode)]
  exact (codeOK.2 j).2

private theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) (bytes : bytesLoaded (imageBytes (capped a)) e.base s.mem)
    {op : Instr} (found : instrAt (capped a) i = some op)
    (fits : i + op.len ≤ lengthOf (capped a)) (ht : t = step op s)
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
    (i : Nat) (op : instrAt (capped a) i = some returnInstr) (bound : i+1 ≤ lengthOf (capped a))
    (s : Cpu) {mem : Mem} (p : At e s i mem) (bytes : bytesLoaded (imageBytes (capped a)) e.base mem)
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
  obtain ⟨live,mf,pcf,dff,spf,gf⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 s p.live can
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
  refine ⟨f,?_,rfl,post,⟨⟨preserved,(returnFP p.live can).trans p.fp⟩,live⟩,?_,rfl,?_⟩
  · rw [← p.pc]
    exact .step p.live (encodedFetch ha.1 (p.memory.symm ▸ bytes) p.pc op
      (by rw [bodySize]; exact bound)) (.nil _)
  · rw [← p.sp]; rfl
  · intro x hx
    change x ∈ [(s,returnInstr)] at hx
    rw [List.mem_singleton.mp hx]
    exact p.sp

private theorem i0Step {s : Cpu} (h : s.ms = none) :
    X86.step i0 s = (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rdx + addr 0))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i0Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i0 s) :
    At e b (i+3) mem ∧ b.regs.get .rdx = (s.mem.readSize .q (s.regs.get .rdx + addr 0)) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i0Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i3Step {s : Cpu} (h : s.ms = none) :
    X86.step i3 s = (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rsi + addr 0))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i3,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i3Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i3 s) :
    At e b (i+3) mem ∧ b.regs.get .r8 = (s.mem.readSize .q (s.regs.get .rsi + addr 0)) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i3Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i9Step {s : Cpu} (h : s.ms = none) :
    X86.step i9 s = (s.setReg .q .r9 (s.mem.readSize .q (s.regs.get .r8 + addr 0))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i9,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i9Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i9 s) :
    At e b (i+3) mem ∧ b.regs.get .r9 = (s.mem.readSize .q (s.regs.get .r8 + addr 0)) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i9Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i12Step {s : Cpu} (h : s.ms = none) :
    X86.step i12 s = (s.setReg .q .r10 (s.mem.readSize .q (s.regs.get .r8 + addr 8))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i12,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i12Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i12 s) :
    At e b (i+4) mem ∧ b.regs.get .r10 = (s.mem.readSize .q (s.regs.get .r8 + addr 8)) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i12Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i16Step {s : Cpu} (h : s.ms = none) :
    X86.step i16 s = (s.setReg .q .r11 (s.mem.readSize .q (s.regs.get .rsi + addr 16))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i16,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i16Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i16 s) :
    At e b (i+4) mem ∧ b.regs.get .r11 = (s.mem.readSize .q (s.regs.get .rsi + addr 16)) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i16Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (h11 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i50Step {s : Cpu} (h : s.ms = none) :
    X86.step i50 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi + addr 8))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i50,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i50Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i50 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi + addr 8)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i50Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i54Step {s : Cpu} (h : s.ms = none) :
    X86.step i54 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .rax))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i54,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i54Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i54 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .rax)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i54Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i6Step {s : Cpu} (h : s.ms = none) :
    X86.step i6 s = ((s.setFlags (Flags.add .q (s.regs.get .r8) (s.regs.get .rdi) s.flags)).setReg .q .r8 (s.regs.get .r8 + s.regs.get .rdi)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i6,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i6Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i6 s) :
    At e b (i+3) mem ∧ b.regs.get .r8 = (s.regs.get .r8 + s.regs.get .rdi) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i6Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i27Step {s : Cpu} (h : s.ms = none) :
    X86.step i27 s = ((s.setFlags (Flags.add .q (s.regs.get .r9) (s.regs.get .rax) s.flags)).setReg .q .r9 (s.regs.get .r9 + s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i27,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i27Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i27 s) :
    At e b (i+3) mem ∧ b.regs.get .r9 = (s.regs.get .r9 + s.regs.get .rax) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i27Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i58Step {s : Cpu} (h : s.ms = none) :
    X86.step i58 s = ((s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .r9) s.flags)).setReg .q .rax (s.regs.get .rax - s.regs.get .r9)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i58,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i58Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i58 s) :
    At e b (i+3) mem ∧ b.regs.get .rax = (s.regs.get .rax - s.regs.get .r9) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i58Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i66Step {s : Cpu} (h : s.ms = none) :
    X86.step i66 s = ((s.setFlags (Flags.add .q (s.regs.get .rdx) (1) s.flags)).setReg .q .rdx (s.regs.get .rdx + 1)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i66,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i66Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i66 s) :
    At e b (i+4) mem ∧ b.regs.get .rdx = (s.regs.get .rdx + 1) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i66Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i74Step {s : Cpu} (h : s.ms = none) :
    X86.step i74 s = ((s.setFlags (Flags.add .q (s.regs.get .rdi) (s.regs.get .r9) s.flags)).setReg .q .rdi (s.regs.get .rdi + s.regs.get .r9)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i74,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i74Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i74 s) :
    At e b (i+3) mem ∧ b.regs.get .rdi = (s.regs.get .rdi + s.regs.get .r9) ∧
      ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  rw [hb,i74Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrdi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i20Step {s : Cpu} (h : s.ms = none) :
    X86.step i20 s = (s.setReg .q .rax (s.regs.get .rdx)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i20,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i20Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i20 s) :
    At e b (i+3) mem ∧ b.regs.get .rax = (s.regs.get .rdx) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i20Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i77Step {s : Cpu} (h : s.ms = none) :
    X86.step i77 s = (s.setReg .q .rsi (s.regs.get .rcx)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i77,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i77Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i77 s) :
    At e b (i+3) mem ∧ b.regs.get .rsi = (s.regs.get .rcx) ∧
      ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  rw [hb,i77Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrsi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i80Step {s : Cpu} (h : s.ms = none) :
    X86.step i80 s = (s.setReg .q .rcx (s.regs.get .r11)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i80,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i80Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i80 s) :
    At e b (i+3) mem ∧ b.regs.get .rcx = (s.regs.get .r11) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i80Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hj rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i35Step (p : Bool) {s : Cpu} (h : s.ms = none) :
    X86.step (i35 p) s = (s.setReg .q .rax (addr (bound p))).setRip (s.rip + 10) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i35,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i35Write (p : Bool) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i35 p) s) :
    At e b (i+10) mem ∧ b.regs.get .rax = (addr (bound p)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i35Step p h.live]
  refine ⟨h.same (len := 10) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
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
private theorem i23Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i23 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = s.regs.get .rax * s.regs.get .r11 ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i23,step_imulr .q .rax _ none (show Live s from h.live) rfl rfl]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hg _ _ _ _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Cpu.readOperand,getReg_q,Value.writeView,Regs.get_set_same,mulExact,trunc_q]
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i30Step {s : Cpu} (h : s.ms = none) :
    X86.step i30 s = (s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.regs.get .r10) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i30,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i30Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i30 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.regs.get .r10) s.flags)).flags := by
  rw [hb,i30Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩
private theorem i45Step {s : Cpu} (h : s.ms = none) :
    X86.step i45 s = (s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.regs.get .rax) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i45,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i45Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i45 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.regs.get .rax) s.flags)).flags := by
  rw [hb,i45Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩
private theorem i61Step {s : Cpu} (h : s.ms = none) :
    X86.step i61 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .r11) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i61,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i61Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i61 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .r11) s.flags)).flags := by
  rw [hb,i61Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩
private theorem jump33 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 33 e.cpu.mem) (ht : t = step i33 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 74 else 35) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 35 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (39) = e.base + addr 74 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (39)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨74,by rw [bodySize];cases capped a <;> decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 74 else e.base+addr 35} := by
    rw [ht,i33,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump48 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 48 e.cpu.mem) (ht : t = step i48 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ae s.flags = decide P) :
    At e t (if P then 88 else 50) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 50 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (38) = e.base + addr 88 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (38)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨88,by rw [bodySize];cases capped a <;> decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 88 else e.base+addr 50} := by
    rw [ht,i48,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump64 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 64 e.cpu.mem) (ht : t = step i64 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .b s.flags = decide P) :
    At e t (if P then 88 else 66) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 66 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (22) = e.base + addr 88 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (22)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨88,by rw [bodySize];cases capped a <;> decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 88 else e.base+addr 66} := by
    rw [ht,i64,step_jcc .b _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem i70Step {s : Cpu} (h : s.ms = none) :
    X86.step i70 s = (s.writeMem .q (s.regs.get .r8 + addr 8) (s.regs.get .rdx)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i70,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i88Step {s : Cpu} (h : s.ms = none) :
    X86.step i88 s =
      (s.setReg .d .rax (1#64)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i88,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i88Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i88 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (1#64) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i88Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hrsi hj hk h11
    cases g <;> first | contradiction | rfl
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i85Step {s : Cpu} (h : s.ms = none) :
    X86.step zeroStatus s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,zeroStatus,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i85Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = (0) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i85Step h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | contradiction
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem step_i83_iter (s : Cpu) (live : s.ms = none)
    (nz : s.regs.get .rcx ≠ 0) (df : s.flags.df = false) :
    X86.step i83 s =
      { s with
        regs := ((s.regs.set .rsi (s.regs.get .rsi + 1#64)).set .rdi (s.regs.get .rdi + 1#64)).set .rcx
          (s.regs.get .rcx - 1#64)
        mem := s.mem.writeSize .b (s.regs.get .rdi) (s.mem.readSize .b (s.regs.get .rsi)) } := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, live]
  have nz' : (s.regs.get .rcx == 0#64) = false := beq_false_of_ne nz
  simp (config := {decide := true}) [X86.step, hstop, nz',
    stringIter, RepPrefix.terminates, df, Cpu.readMem, Cpu.writeMem, Cpu.setReg, Cpu.setRip,
    Value.writeView, Size.bytes]

private theorem step_i83_done (s : Cpu) (live : s.ms = none) (z : s.regs.get .rcx = 0) :
    X86.step i83 s = { s with rip := s.rip + 2#64 } := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, live]
  have z' : (s.regs.get .rcx == 0#64) = true := beq_iff_eq.mpr z
  simp (config := {decide := true}) [X86.step, hstop, z', Cpu.setRip]

private theorem write_b_read_same (mem : Mem) (a : Val) (v : BitVec 8) :
    (mem.writeSize .b a (v.zeroExtend 64)).read a = v := by
  simp only [Mem.writeSize, Mem.writeN, Size.bytes, Mem.read_write_same]
  apply BitVec.eq_of_toNat_eq
  simp

private theorem write_b_read_ne (mem : Mem) (a p v : Val) (hne : p ≠ a) :
    (mem.writeSize .b a v).read p = mem.read p := by
  simp only [Mem.writeSize, Mem.writeN, Size.bytes]
  exact Mem.read_write_ne mem a p (v.setWidth 8) hne

private theorem bytesLoaded_write_b {bytes : ByteArray} {base : Val} {mem : Mem}
    (hload : bytesLoaded bytes base mem) (a v : Val)
    (hnc : ¬((a - base).toNat < bytes.size)) :
    bytesLoaded bytes base (mem.writeSize .b a v) := by
  refine ⟨hload.1, fun k => ⟨(hload.2 k).1, ?_⟩⟩
  have hne : base + BitVec.ofNat 64 k.val ≠ a := by
    intro heq
    apply hnc
    rw [← heq, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := k.isLt; omega)]
    exact k.isLt
  rw [write_b_read_ne mem a _ v hne]
  exact (hload.2 k).2

def returnData (e : Env) : List DataAccess := [⟨false,e.cpu.regs.get .rsp,8⟩]

def loopLog (e : Env) : Nat → Log
  | 0 => [(e.base+addr 83,i83),(e.base+addr 85,zeroStatus),(e.base+addr 87,returnInstr)]
  | n+1 => (e.base+addr 83,i83)::loopLog e n

def loopData (e : Env) (a : Args) (k : Nat) : Nat → List DataAccess
  | 0 => returnData e
  | n+1 => ⟨false,addr (a.value+k),1⟩ :: ⟨true,addr (dst a+k),1⟩ :: loopData e a (k+1) n

private theorem preserveImage {e : Env} {m : Memory} {a : Args} {k : Nat} (ha : admitted e m a)
    (he : Entry m a) {b : Mem} (hload : bytesLoaded (imageBytes (capped a)) e.base b)
    (ok : sufficient a) (lt : k < a.stride) (v : Val) :
    bytesLoaded (imageBytes (capped a)) e.base (b.writeSize .b (addr (dst a+k)) v) := by
  apply bytesLoaded_write_b hload
  intro hlt
  have hw : spec.writable m a (addr (dst a+k)) := by
    refine ⟨ok,.inr ?_⟩
    have fit := he.dstFit ok
    unfold Fits at fit
    unfold Within
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  apply ha.2.dataApart _ hw
  unfold Contract.code
  rw [ha.1.size]
  exact hlt
private theorem copyLoop {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hit : sufficient a) (rem k : Nat) (hsum : rem+k = a.stride)
    (s : Cpu) (h : At e s 83 s.mem)
    (hrcx : s.regs.get .rcx = addr rem) (hrdi : s.regs.get .rdi = addr (dst a+k))
    (hrsi : s.regs.get .rsi = addr (a.value+k))
    (hload : bytesLoaded (imageBytes (capped a)) e.base s.mem)
    (pref : Filled m a k s.mem.read) :
    Runs e m a s (loopLog e rem) (loopData e a k rem) := by
  have lim := he.bounds
  have := he.enough hit
  induction rem generalizing k s with
  | zero =>
    have hk : k = a.stride := by omega
    have hz : s.regs.get .rcx = 0 := hrcx
    have data : accessOf i83 s = [] := by simp [accessOf,dataAccesses,hz]
    let t := {s with rip := s.rip + 2#64}
    have ht : t = step i83 s := (step_i83_done s h.live hz).symm
    have H : At e t 85 s.mem := h.same (len := 2) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl
    subst k
    obtain ⟨b,hb⟩ : ∃ b, b = step zeroStatus t := ⟨_,rfl⟩
    obtain ⟨H87,status,_⟩ := i85Write H hb
    have close := done he ha 87 (by cases capped a <;> rfl) (by cases capped a <;> decide) b H87 hload (by rw [status];exact pref.finish hit)
    have ret := prepend ha H hload (op := zeroStatus) (by cases capped a <;> rfl) (by cases capped a <;> decide) hb rfl rfl rfl (items := []) rfl close
    exact prepend ha h hload (op := i83) (by cases capped a <;> rfl) (by cases capped a <;> decide) ht rfl rfl rfl data ret
  | succ rem ih =>
    have hms := h.live
    have hdf := h.direction
    have hrip := h.pc
    have hk_lt : k < a.stride := by omega
    have hrem_lt : rem + 1 < 2 ^ 64 := by omega
    have hnz : s.regs.get .rcx ≠ 0 := by
      rw [hrcx]
      intro heq
      have ht := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt] at ht
    have hstep := step_i83_iter s hms hnz hdf
    let s1 := X86.step i83 s
    have hs1_ms : s1.ms = none := by dsimp [s1]; rw [hstep]; exact hms
    have hs1_rip : s1.rip = e.base + addr 83 := by dsimp [s1]; rw [hstep]; exact hrip
    have hs1_df : s1.flags = s.flags := by dsimp [s1]; rw [hstep]
    have hs1_rcx : s1.regs.get .rcx = BitVec.ofNat 64 rem := by
      dsimp [s1]; rw [hstep]; simp only [regs_set_same, hrcx]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hrem_lt, Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64)]
      omega
    have hs1_rsi : s1.regs.get .rsi = addr (a.value + (k + 1)) := by
      dsimp [s1]; rw [hstep]
      rw [regs_set_ne _ .rcx .rsi (by decide), regs_set_ne _ .rdi .rsi (by decide),
        regs_set_same, hrsi]
      change BitVec.ofNat 64 (a.value + k) + BitVec.ofNat 64 1 = BitVec.ofNat 64 (a.value + (k + 1))
      rw [← BitVec.ofNat_add, Nat.add_assoc]
    have hs1_rdi : s1.regs.get .rdi = addr (dst a + (k + 1)) := by
      dsimp [s1]; rw [hstep]
      rw [regs_set_ne _ .rcx .rdi (by decide), regs_set_same, hrdi]
      change BitVec.ofNat 64 (dst a + k) + BitVec.ofNat 64 1 = BitVec.ofNat 64 (dst a + (k + 1))
      rw [← BitVec.ofNat_add, Nat.add_assoc]
    have src : s.mem.read (addr (a.value+k)) = m (addr (a.value+k)) := by
      exact pref.source he hk_lt
    have hread_src : s.mem.readSize .b (s.regs.get .rsi) = (m (addr (a.value + k))).zeroExtend 64 := by
      rw [hrsi]
      simp only [Mem.readSize, Size.bytes, Mem.readN]
      rw [src]
      simp [BitVec.zeroExtend]
    have hs1_mem_eq : s1.mem = s.mem.writeSize .b (addr (dst a + k)) ((m (addr (a.value + k))).zeroExtend 64) := by
      dsimp [s1]; rw [hstep, hrdi, hread_src]
    have hs1 : At e s1 83 s1.mem := by
      refine ⟨hs1_ms,hs1_rip,rfl,?_,hs1_df ▸ hdf,?_⟩
      · intro g h0 h9 hd h8 h10 hsi hc hx h11
        dsimp [s1];rw [hstep]
        rw [regs_set_ne _ .rcx g hc.symm,regs_set_ne _ .rdi g hd.symm,regs_set_ne _ .rsi g hsi.symm]
        exact h.regs g h0 h9 hd h8 h10 hsi hc hx h11
      · dsimp [s1];rw [hstep];exact h.fp
    have next : Filled m a (k+1) s1.mem.read := by
      apply pref.more he hit (by omega : k+1 ≤ a.stride)
      · intro x hx
        have : x = 0 := by omega
        subst x
        simp only [Nat.add_zero,hs1_mem_eq,write_b_read_same]
      · intro q hq
        rw [hs1_mem_eq]
        apply write_b_read_ne
        intro eq
        have := he.dstFit hit
        unfold Fits at this
        apply hq
        unfold Within
        rw [eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
        omega
    have tail := ih (k+1) (by omega) s1 hs1 hs1_rcx hs1_rdi hs1_rsi
      (by rw [hs1_mem_eq];exact preserveImage ha he hload hit hk_lt _)
      next
    have data : accessOf i83 s =
        ([⟨false,addr (a.value+k),1⟩,⟨true,addr (dst a+k),1⟩] : List DataAccess) := by
      simp [accessOf,dataAccesses,hrsi,hrdi,Size.bytes,show (s.regs.get .rcx = 0#64) ↔ False from iff_false_intro hnz]
    exact prepend ha h hload (op := i83) (by cases capped a <;> rfl) (by cases capped a <;> decide)
      (show s1 = _ from rfl) rfl rfl rfl data tail

def copyLog (e : Env) (a : Args) : Log :=
  (e.base+addr 74,i74) :: (e.base+addr 77,i77) :: (e.base+addr 80,i80) :: loopLog e a.stride
def missLog (e : Env) : Log := (e.base+addr 88,i88) :: (e.base+addr 93,returnInstr) :: []
def commitLog (e : Env) (a : Args) : Log :=
  (e.base+addr 66,i66) :: (e.base+addr 70,i70) :: copyLog e a
def roomLog (e : Env) (a : Args) : Log :=
  (e.base+addr 50,i50) :: (e.base+addr 54,i54) :: (e.base+addr 58,i58) :: (e.base+addr 61,i61) :: (e.base+addr 64,i64) ::
    (if room a < a.stride then missLog e else commitLog e a)
def appendLog (e : Env) (a : Args) : Log :=
  (e.base+addr 35,(i35 (capped a))) :: (e.base+addr 45,i45) :: (e.base+addr 48,i48) ::
    (if bound (capped a) ≤ a.pos then missLog e else roomLog e a)
def trace (e : Env) (_ : Memory) (a : Args) : Log :=
  (e.base+addr 0,i0) :: (e.base+addr 3,i3) :: (e.base+addr 6,i6) :: (e.base+addr 9,i9) :: (e.base+addr 12,i12) :: (e.base+addr 16,i16) :: (e.base+addr 20,i20) :: (e.base+addr 23,i23) :: (e.base+addr 27,i27) :: (e.base+addr 30,i30) :: (e.base+addr 33,i33) ::
    (if a.pos ≠ a.count then copyLog e a else appendLog e a)
def copyData (e : Env) (a : Args) := loopData e a 0 a.stride
def roomData (e : Env) (a : Args) : List DataAccess :=
  ⟨false,addr (a.part+8),8⟩ :: ⟨false,addr (endRef a),8⟩ ::
    (if room a < a.stride then returnData e else ⟨true,addr (header a+8),8⟩ :: copyData e a)
def appendData (e : Env) (a : Args) :=
  if bound (capped a) ≤ a.pos then returnData e else roomData e a
def accesses (e : Env) (_ : Memory) (a : Args) : List DataAccess :=
  ⟨false,addr (a.index),8⟩ :: ⟨false,addr (a.part),8⟩ :: ⟨false,addr (header a),8⟩ :: ⟨false,addr (header a+8),8⟩ :: ⟨false,addr (a.part+16),8⟩ ::
    (if a.pos ≠ a.count then copyData e a else appendData e a)

private theorem copy {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s74 : Cpu) (H74 : At e s74 74 s74.mem)
    (state : s74.regs.get .rdi = addr (a.state))
    (val : s74.regs.get .rcx = addr (a.value))
    (stride : s74.regs.get .r11 = addr (a.stride))
    (off : s74.regs.get .r9 = addr (offset a))
    (hit : sufficient a) (img74 : bytesLoaded (imageBytes (capped a)) e.base s74.mem)
    (pref : Filled m a 0 s74.mem.read)
    : Runs e m a s74 (copyLog e a) (copyData e a) := by
  obtain ⟨s77,eq74⟩ : ∃ t, t = step i74 s74 := ⟨_,rfl⟩
  obtain ⟨H77,set74,keep74⟩ := i74Write H74 eq74
  have img77 : bytesLoaded (imageBytes (capped a)) e.base s77.mem := by rw [H77.memory];exact img74
  obtain ⟨s80,eq77⟩ : ∃ t, t = step i77 s77 := ⟨_,rfl⟩
  obtain ⟨H80,set77,keep77⟩ := i77Write H77 eq77
  have img80 : bytesLoaded (imageBytes (capped a)) e.base s80.mem := by rw [H80.memory];exact img74
  obtain ⟨s83,eq80⟩ : ∃ t, t = step i80 s80 := ⟨_,rfl⟩
  obtain ⟨H83,set80,keep80⟩ := i80Write H80 eq80
  have tail : Runs e m a s83 (loopLog e a.stride) (loopData e a 0 a.stride) := by
    apply copyLoop he ha hit a.stride 0 rfl s83 (by rw [H83.memory];exact H83)
    · rw [set80,keep77 .r11 (by decide),keep74 .r11 (by decide),stride]
    · rw [keep80 .rdi (by decide),keep77 .rdi (by decide),set74,state,off,← BitVec.ofNat_add];rfl
    · rw [keep80 _ (by decide),set77,keep74 _ (by decide),val,Nat.add_zero]
    · rw [H83.memory];exact img74
    · rw [H83.memory];exact pref
  have rest := tail
  have run80 := prepend ha H80 img80 (op := i80) (by cases capped a <;> rfl) (by cases capped a <;> decide) eq80 rfl rfl rfl (items := []) rfl rest
  have run77 := prepend ha H77 img77 (op := i77) (by cases capped a <;> rfl) (by cases capped a <;> decide) eq77 rfl rfl rfl (items := []) rfl run80
  have run74 := prepend ha H74 img74 (op := i74) (by cases capped a <;> rfl) (by cases capped a <;> decide) eq74 rfl rfl rfl (items := []) rfl run77
  exact run74

private theorem miss {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s88 : Cpu) (H88 : At e s88 88 e.cpu.mem)
    (no : ¬sufficient a)
    : Runs e m a s88 (missLog e) (returnData e) := by
  obtain ⟨s93,eq88⟩ : ∃ t, t = step i88 s88 := ⟨_,rfl⟩
  obtain ⟨H93,set88,keep88⟩ := i88Write H88 eq88
  have post : Post m a (s93.regs.get .rax).toNat e.cpu.mem.read := by
    rw [set88]
    exact failed no ha.2.memory
  have rest := done he ha 93 (by cases capped a <;> rfl) (by cases capped a <;> decide) s93 H93 (by rw [← ha.1.loaded];exact ha.2.loaded) post
  have run88 := prepend ha H88 (loaded ha H88) (op := i88) (by cases capped a <;> rfl) (by cases capped a <;> decide) eq88 rfl rfl rfl (items := []) rfl rest
  exact run88

private theorem commit {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s66 : Cpu) (H66 : At e s66 66 e.cpu.mem)
    (state : s66.regs.get .rdi = addr (a.state))
    (val : s66.regs.get .rcx = addr (a.value))
    (stride : s66.regs.get .r11 = addr (a.stride))
    (off : s66.regs.get .r9 = addr (offset a))
    (hdr : s66.regs.get .r8 = addr (header a))
    (pos : s66.regs.get .rdx = addr (a.pos))
    (last : a.pos = a.count) (hit : sufficient a)
    : Runs e m a s66 (commitLog e a) (⟨true,addr (header a+8),8⟩ :: copyData e a) := by
  obtain ⟨s70,eq66⟩ : ∃ t, t = step i66 s66 := ⟨_,rfl⟩
  obtain ⟨H70,set66,keep66⟩ := i66Write H66 eq66
  have img70 := loaded ha H70
  have := he.bounds
  obtain ⟨s74,eq70⟩ : ∃ t, t = step i70 s70 := ⟨_,rfl⟩
  have loc70 : s70.regs.get .r8 + addr (8) = addr (header a+8) := by rw [keep66 _ (by decide),hdr,← BitVec.ofNat_add]
  have obs70 : accessOf i70 s70 = [⟨true,addr (header a+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i70,Ea.addr,Ea.offset] <;> simpa [addr] using loc70
  have val70 : s70.regs.get .rdx = addr (a.count+1) := by rw [set66,pos,last];unfold addr;rw [BitVec.ofNat_add];rfl
  have regs70 : s74.regs = s70.regs := by rw [eq70,i70Step H70.live];rfl
  have H74 : At e s74 74 s74.mem := by
    rw [eq70,i70Step H70.live]
    exact ⟨H70.live,by rw [Cpu.setRip_rip,H70.pc,BitVec.add_assoc];cases capped a <;> rfl,rfl,H70.regs,H70.direction,H70.fp⟩
  have mem70 : s74.mem = s70.mem.writeSize .q (addr (header a+8)) (addr (a.count+1)) := by
    rw [eq70,i70Step H70.live,loc70,val70];rfl
  obtain ⟨img74,w70⟩ := write ha img70 (header a+8) (a.count+1) (by unfold Fits header;omega)
    (by omega) (fun _ h => ⟨hit,Or.inl ⟨last,h⟩⟩)
  rw [← mem70] at img74 w70
  have tail : Runs e m a s74 (copyLog e a) (copyData e a) := by
    apply copy he ha _ H74
    · rw [regs70,keep66 _ (by decide),state]
    · rw [regs70,keep66 _ (by decide),val]
    · rw [regs70,keep66 _ (by decide),stride]
    · rw [regs70,keep66 _ (by decide),off]
    · exact hit
    · exact img74
    · rw [H70.memory,show e.cpu.mem.read = m from funext ha.2.memory] at w70
      exact appendStart hit last w70
  have rest := tail
  have run70 := prepend ha H70 (loaded ha H70) (op := i70) (by cases capped a <;> rfl) (by cases capped a <;> decide) eq70 rfl rfl rfl obs70 rest
  have run66 := prepend ha H66 (loaded ha H66) (op := i66) (by cases capped a <;> rfl) (by cases capped a <;> decide) eq66 rfl rfl rfl (items := []) rfl run70
  exact run66

private theorem checkSpace {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s50 : Cpu) (H50 : At e s50 50 e.cpu.mem)
    (state : s50.regs.get .rdi = addr (a.state))
    (val : s50.regs.get .rcx = addr (a.value))
    (stride : s50.regs.get .r11 = addr (a.stride))
    (off : s50.regs.get .r9 = addr (offset a))
    (hdr : s50.regs.get .r8 = addr (header a))
    (pos : s50.regs.get .rdx = addr (a.pos))
    (part : s50.regs.get .rsi = addr (a.part))
    (last : a.pos = a.count) (cap : a.pos < bound (capped a))
    : Runs e m a s50 (roomLog e a) (roomData e a) := by
  have lim := he.bounds
  unfold roomLog roomData
  obtain ⟨s54,eq50⟩ : ∃ t, t = step i50 s50 := ⟨_,rfl⟩
  obtain ⟨H54,set50,keep50⟩ := i50Write H50 eq50
  have loc50 : s50.regs.get .rsi + addr 8 = addr (a.part+8) := by rw [part,← BitVec.ofNat_add] <;> rfl
  have obs50 : accessOf i50 s50 = [⟨false,addr (a.part+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i50,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc50
  have rd50 : s54.regs.get .rax = addr (a.nextField) := by
    rw [set50,loc50,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by have := he.partFit;unfold Fits at *;omega)]
    exact congrArg addr (by rw [H50.memory,show e.cpu.mem.read = m from funext ha.2.memory];exact he.nextEq)
  obtain ⟨s58,eq54⟩ : ∃ t, t = step i54 s54 := ⟨_,rfl⟩
  obtain ⟨H58,set54,keep54⟩ := i54Write H54 eq54
  have loc54 : s54.regs.get .rdi + s54.regs.get .rax = addr (endRef a) := by rw [keep50 _ (by decide),state,rd50,← BitVec.ofNat_add];rfl <;> rfl
  have obs54 : accessOf i54 s54 = [⟨false,addr (endRef a),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i54,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc54
  have rd54 : s58.regs.get .rax = addr (a.stop) := by
    rw [set54,loc54,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold endRef Fits;omega)]
    exact congrArg addr (by rw [H54.memory,show e.cpu.mem.read = m from funext ha.2.memory];exact he.stopEq)
  obtain ⟨s61,eq58⟩ : ∃ t, t = step i58 s58 := ⟨_,rfl⟩
  obtain ⟨H61,set58,keep58⟩ := i58Write H58 eq58
  obtain ⟨s64,eq61⟩ : ∃ t, t = step i61 s61 := ⟨_,rfl⟩
  obtain ⟨H64,regs61,flags61⟩ := i61Write H61 eq61
  obtain ⟨s66,eq64⟩ : ∃ t, t = step i64 s64 := ⟨_,rfl⟩
  have left : s61.regs.get .rax = addr (room a) := by
    rw [set58,rd54,keep54 _ (by decide),keep50 _ (by decide),off,he.roomEq]
  have right : s61.regs.get .r11 = addr a.stride := by
    rw [keep58 _ (by decide),keep54 _ (by decide),keep50 _ (by decide),stride]
  have test : Cc.eval .b s64.flags = decide (room a < a.stride) := by
    rw [flags61]
    have hz : room a < 2^64 := by unfold room;omega
    have hw : a.stride < 2^64 := by rw [← he.strideEq];exact SetOrAppendList.u64At_lt ..
    simp only [Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,left,right,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt hz,Nat.mod_eq_of_lt hw]
  obtain ⟨H66,regs64⟩ := jump64 ha H64 eq64 _ test
  have tail : Runs e m a s66 (if room a < a.stride then missLog e else commitLog e a)
      (if room a < a.stride then returnData e else ⟨true,addr (header a+8),8⟩ :: copyData e a) := by
    by_cases short : room a < a.stride
    · rw [ite_eq_left short] at H66 ⊢
      rw [ite_eq_left short]
      exact miss he ha _ H66 (by unfold sufficient;omega)
    rw [ite_eq_right short] at H66 ⊢
    rw [ite_eq_right short]
    apply commit he ha _ H66
    · rw [regs64,regs61,keep58 .rdi (by decide),keep54 .rdi (by decide),keep50 .rdi (by decide),state]
    · rw [regs64,regs61,keep58 .rcx (by decide),keep54 .rcx (by decide),keep50 .rcx (by decide),val]
    · rw [regs64,regs61,keep58 .r11 (by decide),keep54 .r11 (by decide),keep50 .r11 (by decide),stride]
    · rw [regs64,regs61,keep58 .r9 (by decide),keep54 .r9 (by decide),keep50 .r9 (by decide),off]
    · rw [regs64,regs61,keep58 .r8 (by decide),keep54 .r8 (by decide),keep50 .r8 (by decide),hdr]
    · rw [regs64,regs61,keep58 .rdx (by decide),keep54 .rdx (by decide),keep50 .rdx (by decide),pos]
    · exact last
    · exact Or.inr ⟨cap,by omega⟩
  have rest := tail
  have run64 := prepend ha H64 (loaded ha H64) (op := i64) (by cases capped a <;> rfl) (by cases capped a <;> decide) eq64 rfl rfl rfl (items := []) rfl rest
  have run61 := prepend ha H61 (loaded ha H61) (op := i61) (by cases capped a <;> rfl) (by cases capped a <;> decide) eq61 rfl rfl rfl (items := []) rfl run64
  have run58 := prepend ha H58 (loaded ha H58) (op := i58) (by cases capped a <;> rfl) (by cases capped a <;> decide) eq58 rfl rfl rfl (items := []) rfl run61
  have run54 := prepend ha H54 (loaded ha H54) (op := i54) (by cases capped a <;> rfl) (by cases capped a <;> decide) eq54 rfl rfl rfl obs54 run58
  have run50 := prepend ha H50 (loaded ha H50) (op := i50) (by cases capped a <;> rfl) (by cases capped a <;> decide) eq50 rfl rfl rfl obs50 run54
  exact run50

private theorem checkBound {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s35 : Cpu) (H35 : At e s35 35 e.cpu.mem)
    (state : s35.regs.get .rdi = addr (a.state))
    (val : s35.regs.get .rcx = addr (a.value))
    (stride : s35.regs.get .r11 = addr (a.stride))
    (off : s35.regs.get .r9 = addr (offset a))
    (hdr : s35.regs.get .r8 = addr (header a))
    (pos : s35.regs.get .rdx = addr (a.pos))
    (part : s35.regs.get .rsi = addr (a.part))
    (last : a.pos = a.count)
    : Runs e m a s35 (appendLog e a) (appendData e a) := by
  unfold appendLog appendData
  obtain ⟨s45,eq35⟩ : ∃ t, t = step (i35 (capped a)) s35 := ⟨_,rfl⟩
  obtain ⟨H45,set35,keep35⟩ := i35Write (capped a) H35 eq35
  obtain ⟨s48,eq45⟩ : ∃ t, t = step i45 s45 := ⟨_,rfl⟩
  obtain ⟨H48,regs45,flags45⟩ := i45Write H45 eq45
  obtain ⟨s50,eq48⟩ : ∃ t, t = step i48 s48 := ⟨_,rfl⟩
  have test : Cc.eval .ae s48.flags = decide (bound (capped a) ≤ a.pos) := by
    rw [flags45]
    have hp : a.pos < 2^64 := by rw [← he.posEq];exact SetOrAppendList.u64At_lt ..
    have hb : bound (capped a) < 2^64 := by cases capped a <;> decide
    have left := (keep35 .rdx (by decide)).trans pos
    simp only [Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,left,set35,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt hp,Nat.mod_eq_of_lt hb]
    by_cases h : bound (capped a) ≤ a.pos
    · simp [h,Nat.not_lt.mpr h]
    · simp [h,Nat.lt_of_not_ge h]
  obtain ⟨H50,regs48⟩ := jump48 ha H48 eq48 _ test
  have tail : Runs e m a s50 (if bound (capped a) ≤ a.pos then missLog e else roomLog e a)
      (if bound (capped a) ≤ a.pos then returnData e else roomData e a) := by
    by_cases full : bound (capped a) ≤ a.pos
    · rw [ite_eq_left full] at H50 ⊢
      rw [ite_eq_left full]
      exact miss he ha _ H50 (by unfold sufficient;omega)
    rw [ite_eq_right full] at H50 ⊢
    rw [ite_eq_right full]
    apply checkSpace he ha _ H50
    · rw [regs48,regs45,keep35 .rdi (by decide),state]
    · rw [regs48,regs45,keep35 .rcx (by decide),val]
    · rw [regs48,regs45,keep35 .r11 (by decide),stride]
    · rw [regs48,regs45,keep35 .r9 (by decide),off]
    · rw [regs48,regs45,keep35 .r8 (by decide),hdr]
    · rw [regs48,regs45,keep35 .rdx (by decide),pos]
    · rw [regs48,regs45,keep35 .rsi (by decide),part]
    · exact last
    · omega
  have rest := tail
  have run48 := prepend ha H48 (loaded ha H48) (op := i48) (by cases capped a <;> rfl) (by cases capped a <;> decide) eq48 rfl rfl rfl (items := []) rfl rest
  have run45 := prepend ha H45 (loaded ha H45) (op := i45) (by cases capped a <;> rfl) (by cases capped a <;> decide) eq45 rfl rfl rfl (items := []) rfl run48
  have run35 := prepend ha H35 (loaded ha H35) (op := (i35 (capped a))) (by cases capped a <;> rfl) (by cases capped a <;> decide) eq35 rfl rfl rfl (items := []) rfl run45
  exact run35
private theorem cc_eq (a b : Val) (f : Flags) :
    Cc.eval .e (Flags.sub .q a b f) = decide (a = b) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega
theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  let s0 := e.cpu
  have state : s0.regs.get .rdi = addr a.state := ha.2.argValues 0 (by simp [argsList])
  have part : s0.regs.get .rsi = addr a.part := ha.2.argValues 1 (by simp [argsList])
  have idx : s0.regs.get .rdx = addr a.index := ha.2.argValues 2 (by simp [argsList])
  have val : s0.regs.get .rcx = addr a.value := ha.2.argValues 3 (by simp [argsList])
  have lim := he.bounds
  unfold trace accesses
  obtain ⟨s3,eq0⟩ : ∃ t, t = step i0 s0 := ⟨_,rfl⟩
  obtain ⟨H3,set0,keep0⟩ := i0Write H0 eq0
  have loc0 : s0.regs.get .rdx + addr 0 = addr (a.index) := by rw [idx,← BitVec.ofNat_add] <;> rfl
  have obs0 : accessOf i0 s0 = [⟨false,addr (a.index),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc0
  have rd0 : s3.regs.get .rdx = addr (a.pos) := by
    rw [set0,loc0,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (he.indexFit)]
    exact congrArg addr (by rw [H0.memory,show e.cpu.mem.read = m from funext ha.2.memory];exact he.posEq)
  obtain ⟨s6,eq3⟩ : ∃ t, t = step i3 s3 := ⟨_,rfl⟩
  obtain ⟨H6,set3,keep3⟩ := i3Write H3 eq3
  have loc3 : s3.regs.get .rsi + addr 0 = addr (a.part) := by rw [keep0 _ (by decide),part,← BitVec.ofNat_add] <;> rfl
  have obs3 : accessOf i3 s3 = [⟨false,addr (a.part),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i3,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc3
  have rd3 : s6.regs.get .r8 = addr (a.field) := by
    rw [set3,loc3,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by have := he.partFit;unfold Fits at *;omega)]
    exact congrArg addr (by rw [H3.memory,show e.cpu.mem.read = m from funext ha.2.memory];exact he.fieldEq)
  obtain ⟨s9,eq6⟩ : ∃ t, t = step i6 s6 := ⟨_,rfl⟩
  obtain ⟨H9,set6,keep6⟩ := i6Write H6 eq6
  have hdr : s9.regs.get .r8 = addr (header a) := by rw [set6,rd3,keep3 _ (by decide),keep0 _ (by decide),state,BitVec.add_comm,← BitVec.ofNat_add];rfl
  obtain ⟨s12,eq9⟩ : ∃ t, t = step i9 s9 := ⟨_,rfl⟩
  obtain ⟨H12,set9,keep9⟩ := i9Write H9 eq9
  have loc9 : s9.regs.get .r8 + addr 0 = addr (header a) := by rw [hdr,← BitVec.ofNat_add] <;> rfl
  have obs9 : accessOf i9 s9 = [⟨false,addr (header a),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i9,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc9
  have rd9 : s12.regs.get .r9 = addr (a.start) := by
    rw [set9,loc9,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold header Fits;omega)]
    exact congrArg addr (by rw [H9.memory,show e.cpu.mem.read = m from funext ha.2.memory];exact he.startEq)
  obtain ⟨s16,eq12⟩ : ∃ t, t = step i12 s12 := ⟨_,rfl⟩
  obtain ⟨H16,set12,keep12⟩ := i12Write H12 eq12
  have loc12 : s12.regs.get .r8 + addr 8 = addr (header a+8) := by rw [keep9 _ (by decide),hdr,← BitVec.ofNat_add] <;> rfl
  have obs12 : accessOf i12 s12 = [⟨false,addr (header a+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i12,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc12
  have rd12 : s16.regs.get .r10 = addr (a.count) := by
    rw [set12,loc12,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold header Fits;omega)]
    exact congrArg addr (by rw [H12.memory,show e.cpu.mem.read = m from funext ha.2.memory];exact he.countEq)
  obtain ⟨s20,eq16⟩ : ∃ t, t = step i16 s16 := ⟨_,rfl⟩
  obtain ⟨H20,set16,keep16⟩ := i16Write H16 eq16
  have loc16 : s16.regs.get .rsi + addr 16 = addr (a.part+16) := by rw [keep12 .rsi (by decide),keep9 .rsi (by decide),keep6 .rsi (by decide),keep3 .rsi (by decide),keep0 .rsi (by decide),part,← BitVec.ofNat_add] <;> rfl
  have obs16 : accessOf i16 s16 = [⟨false,addr (a.part+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i16,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc16
  have rd16 : s20.regs.get .r11 = addr (a.stride) := by
    rw [set16,loc16,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by have := he.partFit;unfold Fits at *;omega)]
    exact congrArg addr (by rw [H16.memory,show e.cpu.mem.read = m from funext ha.2.memory];exact he.strideEq)
  obtain ⟨s23,eq20⟩ : ∃ t, t = step i20 s20 := ⟨_,rfl⟩
  obtain ⟨H23,set20,keep20⟩ := i20Write H20 eq20
  obtain ⟨s27,eq23⟩ : ∃ t, t = step i23 s23 := ⟨_,rfl⟩
  obtain ⟨H27,set23,keep23⟩ := i23Write H23 eq23
  obtain ⟨s30,eq27⟩ : ∃ t, t = step i27 s27 := ⟨_,rfl⟩
  obtain ⟨H30,set27,keep27⟩ := i27Write H27 eq27
  obtain ⟨s33,eq30⟩ : ∃ t, t = step i30 s30 := ⟨_,rfl⟩
  obtain ⟨H33,regs30,flags30⟩ := i30Write H30 eq30
  obtain ⟨s35,eq33⟩ : ∃ t, t = step i33 s33 := ⟨_,rfl⟩
  have off : s30.regs.get .r9 = addr (offset a) := by
    have mul : s27.regs.get .rax = addr a.pos * addr a.stride := by
      rw [set23,set20,keep16 .rdx (by decide),keep12 .rdx (by decide),keep9 .rdx (by decide),keep6 .rdx (by decide),keep3 .rdx (by decide),rd0,keep20 _ (by decide),rd16]
    rw [set27,mul,keep23 .r9 (by decide),keep20 .r9 (by decide),keep16 .r9 (by decide),keep12 .r9 (by decide),rd9,← BitVec.ofNat_mul,← BitVec.ofNat_add];rfl
  have pos : s30.regs.get .rdx = addr a.pos := by rw [keep27 .rdx (by decide),keep23 .rdx (by decide),keep20 .rdx (by decide),keep16 .rdx (by decide),keep12 .rdx (by decide),keep9 .rdx (by decide),keep6 .rdx (by decide),keep3 .rdx (by decide),rd0]
  have cnt : s30.regs.get .r10 = addr a.count := by rw [keep27 .r10 (by decide),keep23 .r10 (by decide),keep20 .r10 (by decide),keep16 .r10 (by decide),rd12]
  have test : Cc.eval .ne s33.flags = decide (a.pos ≠ a.count) := by
    rw [flags30]
    change (!Cc.eval .e (Flags.sub .q _ _ _)) = _
    rw [cc_eq,pos,cnt]
    have hp := he.position
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.pos < 2^64),Nat.mod_eq_of_lt (by omega : a.count < 2^64)]
  obtain ⟨H35,regs33⟩ := jump33 ha H33 eq33 _ test
  have tail : Runs e m a s35 (if a.pos ≠ a.count then copyLog e a else appendLog e a)
      (if a.pos ≠ a.count then copyData e a else appendData e a) := by
    by_cases last : a.pos = a.count
    · rw [ite_eq_right (fun h => h last)] at H35 ⊢
      rw [ite_eq_right (fun h => h last)]
      apply checkBound he ha _ H35
      · rw [regs33,regs30,keep27 .rdi (by decide),keep23 .rdi (by decide),keep20 .rdi (by decide),keep16 .rdi (by decide),keep12 .rdi (by decide),keep9 .rdi (by decide),keep6 .rdi (by decide),keep3 .rdi (by decide),keep0 .rdi (by decide),state]
      · rw [regs33,regs30,keep27 .rcx (by decide),keep23 .rcx (by decide),keep20 .rcx (by decide),keep16 .rcx (by decide),keep12 .rcx (by decide),keep9 .rcx (by decide),keep6 .rcx (by decide),keep3 .rcx (by decide),keep0 .rcx (by decide),val]
      · rw [regs33,regs30,keep27 .r11 (by decide),keep23 .r11 (by decide),keep20 .r11 (by decide),rd16]
      · rw [regs33,regs30,off]
      · rw [regs33,regs30,keep27 .r8 (by decide),keep23 .r8 (by decide),keep20 .r8 (by decide),keep16 .r8 (by decide),keep12 .r8 (by decide),keep9 .r8 (by decide),hdr]
      · rw [regs33,regs30,pos]
      · rw [regs33,regs30,keep27 .rsi (by decide),keep23 .rsi (by decide),keep20 .rsi (by decide),keep16 .rsi (by decide),keep12 .rsi (by decide),keep9 .rsi (by decide),keep6 .rsi (by decide),keep3 .rsi (by decide),keep0 .rsi (by decide),part]
      · exact last
    rw [ite_eq_left last] at H35 ⊢
    rw [ite_eq_left last]
    have hm : s35.mem.read = m := by rw [H35.memory];exact funext ha.2.memory
    apply copy he ha _ (by rw [H35.memory];exact H35)
    · rw [regs33,regs30,keep27 .rdi (by decide),keep23 .rdi (by decide),keep20 .rdi (by decide),keep16 .rdi (by decide),keep12 .rdi (by decide),keep9 .rdi (by decide),keep6 .rdi (by decide),keep3 .rdi (by decide),keep0 .rdi (by decide),state]
    · rw [regs33,regs30,keep27 .rcx (by decide),keep23 .rcx (by decide),keep20 .rcx (by decide),keep16 .rcx (by decide),keep12 .rcx (by decide),keep9 .rcx (by decide),keep6 .rcx (by decide),keep3 .rcx (by decide),keep0 .rcx (by decide),val]
    · rw [regs33,regs30,keep27 .r11 (by decide),keep23 .r11 (by decide),keep20 .r11 (by decide),rd16]
    · rw [regs33,regs30,off]
    · exact Or.inl last
    · exact loaded ha H35
    · rw [hm];exact replaceStart he last
  have rest := tail
  have run33 := prepend ha H33 (loaded ha H33) (op := i33) (by cases capped a <;> rfl) (by cases capped a <;> decide) eq33 rfl rfl rfl (items := []) rfl rest
  have run30 := prepend ha H30 (loaded ha H30) (op := i30) (by cases capped a <;> rfl) (by cases capped a <;> decide) eq30 rfl rfl rfl (items := []) rfl run33
  have run27 := prepend ha H27 (loaded ha H27) (op := i27) (by cases capped a <;> rfl) (by cases capped a <;> decide) eq27 rfl rfl rfl (items := []) rfl run30
  have run23 := prepend ha H23 (loaded ha H23) (op := i23) (by cases capped a <;> rfl) (by cases capped a <;> decide) eq23 rfl rfl rfl (items := []) rfl run27
  have run20 := prepend ha H20 (loaded ha H20) (op := i20) (by cases capped a <;> rfl) (by cases capped a <;> decide) eq20 rfl rfl rfl (items := []) rfl run23
  have run16 := prepend ha H16 (loaded ha H16) (op := i16) (by cases capped a <;> rfl) (by cases capped a <;> decide) eq16 rfl rfl rfl obs16 run20
  have run12 := prepend ha H12 (loaded ha H12) (op := i12) (by cases capped a <;> rfl) (by cases capped a <;> decide) eq12 rfl rfl rfl obs12 run16
  have run9 := prepend ha H9 (loaded ha H9) (op := i9) (by cases capped a <;> rfl) (by cases capped a <;> decide) eq9 rfl rfl rfl obs9 run12
  have run6 := prepend ha H6 (loaded ha H6) (op := i6) (by cases capped a <;> rfl) (by cases capped a <;> decide) eq6 rfl rfl rfl (items := []) rfl run9
  have run3 := prepend ha H3 (loaded ha H3) (op := i3) (by cases capped a <;> rfl) (by cases capped a <;> decide) eq3 rfl rfl rfl obs3 run6
  have run0 := prepend ha H0 (loaded ha H0) (op := i0) (by cases capped a <;> rfl) (by cases capped a <;> decide) eq0 rfl rfl rfl obs0 run3
  exact run0

def okAccess (e : Env) (a : Args) (x : DataAccess) : Prop :=
  x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨
  (∃ p n, Fits p n ∧ (∀ q, Within p n q → Readable a q) ∧ x = ⟨false,addr p,n⟩) ∨
  (∃ p n, Fits p n ∧ (∀ q, Within p n q → Writable a q) ∧ x = ⟨true,addr p,n⟩)

private def Good (e : Env) (a : Args) (xs : List DataAccess) := ∀ x ∈ xs, okAccess e a x

theorem allowed (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    Good e a (accesses e m a) := by
  have hb := he.bounds
  have ret : Good e a (returnData e) := fun _ h => .inl (List.mem_singleton.mp h)
  have loop (ok : sufficient a) (n k : Nat) (lim : n+k = a.stride) :
      Good e a (loopData e a k n) := by
    induction n generalizing k with
    | zero => exact ret
    | succ n ih =>
      have src := he.valueFit
      have dstFit := he.dstFit ok
      unfold Fits at src dstFit
      simp only [Good,loopData,List.forall_mem_cons]
      refine ⟨.inr (.inl ⟨_,_,by unfold Fits;omega,?_,rfl⟩),
        .inr (.inr ⟨_,_,by unfold Fits;omega,fun _ h => offsetWrite ok (by omega : k+1 ≤ a.stride) h,rfl⟩),ih (k+1) (by omega)⟩
      intro q hq
      exact .inr (.inr (.inr (by unfold Within at *;omega)))
  have copy (ok : sufficient a) : Good e a (copyData e a) := loop ok a.stride 0 rfl
  have part (j : Nat) (hj : j+8 ≤ 24) : okAccess e a ⟨false,addr (a.part+j),8⟩ := by
    have := he.partFit
    unfold Fits at this
    exact .inr (.inl ⟨_,_,by unfold Fits;omega,fun _ h => .inr (.inl (by unfold Within at *;omega)),rfl⟩)
  have state (p : Nat) (lo : a.state ≤ p) (hi : p+8 ≤ a.state+a.extent) :
      okAccess e a ⟨false,addr p,8⟩ :=
    .inr (.inl ⟨_,_,by unfold Fits;omega,fun _ h => .inl (by unfold Within at *;omega),rfl⟩)
  simp only [Good,accesses,List.forall_mem_cons]
  refine ⟨.inr (.inl ⟨_,_,he.indexFit,fun _ h => .inr (.inr (.inl h)),rfl⟩),
    part 0 (by decide),state _ (by unfold header;omega) (by unfold header;omega),
    state _ (by unfold header;omega) (by unfold header;omega),part 16 (by decide),?_⟩
  by_cases last : a.pos = a.count
  · rw [ite_eq_right (fun h => h last),appendData]
    split
    · exact ret
    · next cap =>
      simp only [roomData,List.forall_mem_cons]
      refine ⟨part 8 (by decide),state _ (by unfold endRef;omega) (by unfold endRef;omega),?_⟩
      split
      · exact ret
      · next space =>
        have ok : sufficient a := .inr ⟨by omega,by omega⟩
        rw [List.forall_mem_cons]
        exact ⟨.inr (.inr ⟨_,_,by unfold Fits header;omega,
          fun _ h => ⟨ok,.inl ⟨last,h⟩⟩,rfl⟩),copy ok⟩
  · rw [ite_eq_left last]
    exact copy (.inl last)
private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e (capped a)) (he : Entry m a) (hacc : accessList obs = accesses e m a)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then contract.writable m a q else contract.readable m a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hraw := (List.mem_filter.mp hx).1
  clear hx hq
  rcases allowed e m a he x hraw with rfl | ⟨d,n,fit,perm,rfl⟩ | ⟨d,n,fit,perm,rfl⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside
  all_goals
    rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have h : j < n := List.mem_range.mp hj
    apply perm
    unfold Fits at fit
    unfold Within
    rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn

theorem short (e : Env) (m : Memory) (a : Args) :
    (trace e m a).length ≤ stepBound m a ∧ observe e.cpu ((trace e m a).map Prod.snd) ≠ [] := by
  have len (n : Nat) : (loopLog e n).length = n+3 := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [loopLog,List.length_cons,ih]
  constructor
  · simp only [trace,roomLog,missLog,commitLog,appendLog,copyLog,len,List.length_cons,
        List.length_nil,stepBound]
    repeat' split
    all_goals simp only [List.length_cons,List.length_nil,len] <;> omega
  · simp only [trace,List.map_cons,observe,ne_eq,List.cons_ne_nil,not_false_eq_true]
attribute [local irreducible] result

private theorem contractAt (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a)
    (tr : Log) (hlen : tr.length ≤ stepBound m a) (hn : observe e.cpu (tr.map Prod.snd) ≠ [])
    (h : Runs e m a e.cpu tr (accesses e m a)) :
    (∃ f run, machine.exec e f run) ∧
    ∀ f run, machine.exec e f run → spec.Guarantees .x86_64 stepBound (machine.stack e) m a run ∧ machine.returned e f := by
  obtain ⟨f, hr, hcl, hs, habi, hacc, hc, hsp⟩ := h
  refine ⟨⟨f, project e f tr, ⟨tr, hr, hcl, rfl⟩⟩, ?_⟩
  intro f' run ⟨tr', hr', hcl', hrun⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun]
  have w := dataAllowed ha.1 he hacc true
  have r := dataAllowed ha.1 he hacc false
  have hh := stackExact hsp hn
  refine ⟨⟨?_,fun q hq => Or.inl (w q hq),fun q hq => Or.inl (r q hq),
    fun q hq _ _ => hs.2 q hq, rollback hs, fun _ => rfl, ?_, Nat.le_of_eq hh, hlen,rfl⟩,habi.1⟩
  · change result m a (f.regs.get .rax).toNat f.mem.read
    exact hs.1
  · intro c hmem
    change c ∈ calls e (observe e.cpu (tr.map Prod.snd)) at hmem
    rw [hc] at hmem
    exact (List.not_mem_nil hmem).elim

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  obtain ⟨hlen,hn⟩ := short e m a
  exact contractAt e m a he ha _ hlen hn (execution e m a he ha)

private theorem sameData {e₁ e₂ : Env} {l₁ l₂ : List (Cpu × Instr)}
    (hpub : SamePublic e₁ e₂) (hacc : accessList l₁ = accessList l₂) (w : Bool) :
    dataBytes e₁ w l₁ = dataBytes e₂ w l₂ := by
  obtain ⟨base, text, _, bound, _, sp, _⟩ := hpub
  unfold dataBytes
  rw [hacc]
  simp only [stack, stackLow, Lantern.Proofs.X86_64.Contract.code, base, text, bound, sp]
  rfl
private theorem samePath {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (_he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (_hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a := by
  have data (k i : Nat) : loopData e₁ a k i = loopData e₂ a k i := by
    induction i generalizing k with
    | zero => simp only [loopData,returnData,hp.2.2.2.2.2.1]
    | succ i ih => simp only [loopData,ih]
  have loop (i : Nat) : loopLog e₁ i = loopLog e₂ i := by
    induction i with
    | zero => simp only [loopLog,hp.1]
    | succ i ih => simp only [loopLog,ih,hp.1]
  simp only [trace,accesses,roomLog,copyLog,missLog,loop,roomData,appendData,appendLog,copyData,commitLog,data,returnData,
    hp.1,hp.2.2.2.2.2.1] <;> constructor <;> first | rfl | trivial

theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂

  have u := execution e₁ m₁ a he₁ ha₁
  have v := execution e₂ m₂ a he₂ ha₂
  obtain ⟨ht,hd⟩ := samePath he₁ hpub hm
  generalize trace e₁ m₁ a = t₁ at u ht
  generalize trace e₂ m₂ a = t₂ at v ht
  generalize accesses e₁ m₁ a = x₁ at u hd
  generalize accesses e₂ m₂ a = x₂ at v hd
  obtain ⟨_,hw₁,hcl₁,_,_,hacc₁,hc₁,_⟩ := u
  obtain ⟨_,hw₂,hcl₂,_,_,hacc₂,hc₂,_⟩ := v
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

abbrev ControlTrace : Prop := Lantern.Reference.SetOrAppendList.ControlTrace machine controlExecution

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
theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000
  let args : Args := ⟨0x20000,0x30000,0x40000,0x50000,.minimal,.phase0,0x8000,
    4392,4408,128,0x4000,0,0x8000,0⟩
  let mem : Mem := ((((((((mkCodeMem base (imageBytes true)).write 0x20001 128).write 0x21129 64).write 0x21139 128).write
    0x30000 40).write 0x30001 17).write 0x30008 56).write 0x30009 17).write 0x30010 128
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((((Regs.set default .rdi (addr args.state)).set .rsi (addr args.part)).set .rdx (addr args.index)).set .rcx (addr args.value)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes true).size, fetchAt (imageBytes true) (instrAt true) base, bytesLoaded (imageBytes true) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (decide +kernel)
  have hload : bytesLoaded (imageBytes true) base mem := by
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
      · change ¬((p - 0x1000#64).toNat < (imageBytes true).size)
        rw [bodySize,show lengthOf true = 94 by decide]; bv_omega
      · change ¬(Within 0x20000 0x8000 p ∨ Within 0x30000 24 p ∨ Within 0x40000 8 p ∨ Within 0x50000 128 p)
        unfold Within
        omega
      · intro w;have hw := ent.written w; change Within 0x20000 0x8000 p at hw;unfold Within at hw;omega
    · intro p hp
      have hw := ent.written hp
      change Within 0x20000 0x8000 p at hw
      unfold Within at hw
      change ¬((p - 0x1000#64).toNat < (imageBytes true).size)
      rw [bodySize,show lengthOf true = 94 by decide]; bv_omega

end Lantern.Proofs.X86_64.lantern_set_or_append_list

namespace Lantern.X86_64.lantern_set_or_append_list

abbrev machine := Lantern.Proofs.X86_64.lantern_set_or_append_list.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_set_or_append_list.stepBound

theorem equal : Lantern.Reference.SetOrAppendList.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_set_or_append_list.equal

theorem publicTrace : Lantern.Reference.SetOrAppendList.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_set_or_append_list.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SetOrAppendList.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_set_or_append_list.nonVacuity

theorem controlTrace : Lantern.Proofs.X86_64.lantern_set_or_append_list.ControlTrace :=
  Lantern.Proofs.X86_64.lantern_set_or_append_list.controlTrace

end Lantern.X86_64.lantern_set_or_append_list
