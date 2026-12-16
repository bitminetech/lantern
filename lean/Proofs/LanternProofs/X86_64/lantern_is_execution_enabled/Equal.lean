import LanternProofs.X86_64.lantern_db_size.Execution
import LanternProofs.ExecutionEnabled
import LanternModels.X86_64.lantern_is_execution_enabledImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.Proofs.X86_64.lantern_is_execution_enabled

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ExecutionEnabled Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000


def imageBytes (p : Preset) := match p with
  | .mainnet => lantern_is_execution_enabled.bytes0
  | .minimal => lantern_is_execution_enabled.bytes1


abbrev stepBound (_m : Memory) (_a : Args) : Nat := 500

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev contract := spec

private def i0 (p : Preset) : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := addr (headerPart p) }), 7⟩
private def i7 : Instr := ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩
private def i12 : Instr := ⟨.mov .q (.reg .r9) (.mem { base := some .r8, disp := 528 }), 7⟩
private def i19 : Instr := ⟨.bin .or .q (.reg .r9) (.mem { base := some .r8, disp := 544 }), 7⟩
private def i26 : Instr := ⟨.bin .or .q (.reg .r9) (.mem { base := some .r8, disp := 552 }), 7⟩
private def i33 : Instr := ⟨.mov .q (.reg .r10) (.mem { base := some .r8, disp := 408 }), 7⟩
private def i40 : Instr := ⟨.shift .shl .q (.reg .r10) (.imm8 (BitVec.ofNat 8 32)), 4⟩
private def i44 : Instr := ⟨.bin .or .q (.reg .r9) (.reg .r10), 3⟩
private def i47 : Instr := ⟨.bin .or .q (.reg .r9) (.mem { base := some .r8, disp := 416 }), 7⟩
private def i54 : Instr := ⟨.bin .or .q (.reg .r9) (.mem { base := some .r8, disp := 424 }), 7⟩
private def i61 : Instr := ⟨.bin .or .q (.reg .r9) (.mem { base := some .r8, disp := 432 }), 7⟩
private def i68 : Instr := ⟨.bin .or .q (.reg .r9) (.mem { base := some .r8, disp := 440 }), 7⟩
private def i75 : Instr := ⟨.bin .or .q (.reg .r9) (.mem { base := some .r8, disp := 456 }), 7⟩
private def i82 : Instr := ⟨.bin .or .q (.reg .r9) (.mem { base := some .r8, disp := 464 }), 7⟩
private def i89 : Instr := ⟨.bin .or .q (.reg .r9) (.mem { base := some .r8, disp := 472 }), 7⟩
private def i96 : Instr := ⟨.bin .or .q (.reg .r9) (.mem { base := some .r8, disp := 480 }), 7⟩
private def i103 : Instr := ⟨.bin .or .q (.reg .r9) (.mem { base := some .r8, disp := 488 }), 7⟩
private def i110 : Instr := ⟨.bin .or .q (.reg .r9) (.mem { base := some .r8, disp := 496 }), 7⟩
private def i117 : Instr := ⟨.bin .or .q (.reg .r9) (.mem { base := some .r8, disp := 504 }), 7⟩
private def i124 : Instr := ⟨.bin .or .q (.reg .r9) (.mem { base := some .r8, disp := 512 }), 7⟩
private def i131 : Instr := ⟨.bin .or .q (.reg .r9) (.mem { base := some .r8, disp := 520 }), 7⟩
private def i138 : Instr := ⟨.bin .or .q (.reg .r9) (.mem { base := some .r8, disp := 536 }), 7⟩
private def i145 : Instr := ⟨.mov .d (.reg .rcx) (.imm 50), 5⟩
private def i150 : Instr := ⟨.bin .or .q (.reg .r9) (.mem { base := some .r8, disp := 8 }), 4⟩
private def i154 : Instr := ⟨.bin .add .q (.reg .r8) (.imm 8), 4⟩
private def i158 : Instr := ⟨.bin .sub .q (.reg .rcx) (.imm 1), 4⟩
private def i162 : Instr := ⟨.jcc .ne (-14), 2⟩
private def i164 : Instr := ⟨.bin .test .q (.reg .r9) (.reg .r9), 3⟩
private def i167 : Instr := ⟨.jcc .ne 32, 2⟩
private def i169 : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
private def i172 : Instr := ⟨.jcc .ne 23, 2⟩
private def i174 (p : Preset) : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rsi, disp := addr (payloadPart p) }), 7⟩
private def i181 : Instr := ⟨.bin .add .q (.reg .r8) (.reg .rsi), 3⟩
private def i184 : Instr := ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
private def i189 : Instr := ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩
private def i192 : Instr := ⟨.jmp (.rel (-164)), 5⟩
private def i199 : Instr := ⟨.jmp (.rel 5), 2⟩
private def i201 : Instr := ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
private def i206 : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.reg .rax), 3⟩

def program (p : Preset) : List (Nat × Instr × List UInt8) :=
  [(0, (i0 p), if p = .mainnet then [0x4c, 0x8b, 0x87, 0x58, 0xc2, 0x29, 0x00] else [0x4c, 0x8b, 0x87, 0x58, 0x28, 0x00, 0x00]),
   (7, i7, [0x49, 0x01, 0xf8]),
   (10, zeroStatus, [0x31, 0xc0]),
   (12, i12, [0x4d, 0x8b, 0x88, 0x10, 0x02, 0x00, 0x00]),
   (19, i19, [0x4d, 0x0b, 0x88, 0x20, 0x02, 0x00, 0x00]),
   (26, i26, [0x4d, 0x0b, 0x88, 0x28, 0x02, 0x00, 0x00]),
   (33, i33, [0x4d, 0x8b, 0x90, 0x98, 0x01, 0x00, 0x00]),
   (40, i40, [0x49, 0xc1, 0xe2, 0x20]),
   (44, i44, [0x4d, 0x09, 0xd1]),
   (47, i47, [0x4d, 0x0b, 0x88, 0xa0, 0x01, 0x00, 0x00]),
   (54, i54, [0x4d, 0x0b, 0x88, 0xa8, 0x01, 0x00, 0x00]),
   (61, i61, [0x4d, 0x0b, 0x88, 0xb0, 0x01, 0x00, 0x00]),
   (68, i68, [0x4d, 0x0b, 0x88, 0xb8, 0x01, 0x00, 0x00]),
   (75, i75, [0x4d, 0x0b, 0x88, 0xc8, 0x01, 0x00, 0x00]),
   (82, i82, [0x4d, 0x0b, 0x88, 0xd0, 0x01, 0x00, 0x00]),
   (89, i89, [0x4d, 0x0b, 0x88, 0xd8, 0x01, 0x00, 0x00]),
   (96, i96, [0x4d, 0x0b, 0x88, 0xe0, 0x01, 0x00, 0x00]),
   (103, i103, [0x4d, 0x0b, 0x88, 0xe8, 0x01, 0x00, 0x00]),
   (110, i110, [0x4d, 0x0b, 0x88, 0xf0, 0x01, 0x00, 0x00]),
   (117, i117, [0x4d, 0x0b, 0x88, 0xf8, 0x01, 0x00, 0x00]),
   (124, i124, [0x4d, 0x0b, 0x88, 0x00, 0x02, 0x00, 0x00]),
   (131, i131, [0x4d, 0x0b, 0x88, 0x08, 0x02, 0x00, 0x00]),
   (138, i138, [0x4d, 0x0b, 0x88, 0x18, 0x02, 0x00, 0x00]),
   (145, i145, [0xb9, 0x32, 0x00, 0x00, 0x00]),
   (150, i150, [0x4d, 0x0b, 0x48, 0x08]),
   (154, i154, [0x49, 0x83, 0xc0, 0x08]),
   (158, i158, [0x48, 0x83, 0xe9, 0x01]),
   (162, i162, [0x75, 0xf2]),
   (164, i164, [0x4d, 0x85, 0xc9]),
   (167, i167, [0x75, 0x20]),
   (169, i169, [0x48, 0x85, 0xc0]),
   (172, i172, [0x75, 0x17]),
   (174, (i174 p), if p = .mainnet then [0x4c, 0x8b, 0x86, 0xc0, 0x01, 0x00, 0x00] else [0x4c, 0x8b, 0x86, 0x88, 0x01, 0x00, 0x00]),
   (181, i181, [0x49, 0x01, 0xf0]),
   (184, i184, [0xb8, 0x01, 0x00, 0x00, 0x00]),
   (189, i189, [0x45, 0x31, 0xc9]),
   (192, i192, [0xe9, 0x5c, 0xff, 0xff, 0xff]),
   (197, zeroStatus, [0x31, 0xc0]),
   (199, i199, [0xeb, 0x05]),
   (201, i201, [0xb8, 0x01, 0x00, 0x00, 0x00]),
   (206, i206, [0x48, 0x89, 0x02]),
   (209, zeroStatus, [0x31, 0xc0]),
   (211, returnInstr, [0xc3])]

theorem encodingMatches (p : Preset) : (program p).flatMap (·.2.2) = (imageBytes p).data.toList := by cases p <;> decide

def instrAt (p : Preset) (offset : Nat) : Option Instr :=
  ((program p).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize (p : Preset) : (imageBytes p).size = 212 := by cases p <;> decide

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
  regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdi → g ≠ .r8 → g ≠ .r10 → g ≠ .rcx → g ≠ .r11 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdi → g ≠ .r8 → g ≠ .r10 → g ≠ .rcx → g ≠ .r11 → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd he8 h10 hs hj => (regs g hg hc hd he8 h10 hs hj).trans (h.regs g hg hc hd he8 h10 hs hj),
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
    {p : Preset} (h : Image e p) (hl : bytesLoaded (imageBytes p) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : (instrAt p) off = some i)
    (fits : off + i.len ≤ (imageBytes p).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded (imageBytes p) (instrAt p) e.base s off i hl pc hi fits (by have := bodySize p; omega)

private theorem codeRetAddr (e : Env) {p : Preset} (h : Image e p) (j : Nat) (hj : j < 8) :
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
    bytesLoaded (imageBytes a.preset) e.base s.mem := by
  rw [h.memory, ← ha.1.loaded]
  exact ha.2.loaded

private theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)


private theorem write {a : Args} {e : Env} {m : Memory} (ha : admitted e m a)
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
      Nat.mod_eq_of_lt (by have : j.val < (imageBytes a.preset).size := j.isLt; have := bodySize a.preset; omega)]
    exact j.isLt
  rw [outside _ (fun hw => ha.2.dataApart _ (allow _ hw) inCode)]
  exact (codeOK.2 j).2

private theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) (bytes : bytesLoaded (imageBytes a.preset) e.base s.mem)
    {op : Instr} (found : instrAt a.preset i = some op)
    (fits : i + op.len ≤ 212) (ht : t = step op s)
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
    (i : Nat) (op : instrAt a.preset i = some returnInstr) (bound : i+1 ≤ 212)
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

def returnData (e : Env) : List DataAccess := [⟨false,e.cpu.regs.get .rsp,8⟩]
private theorem i206Step {s : Cpu} (h : s.ms = none) :
    X86.step i206 s = (s.writeMem .q (s.regs.get .rdx) (s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i206,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

open lantern_db_size (put next)
def shifted (s : Cpu) (kind : ShiftKind) (reg : GPR) (count : Nat) (value : Val) : Cpu :=
  next { put s reg value with
    flags := Flags.shiftFlags kind .q (s.regs.get reg) value count
      (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
      (s.oracle.bits (s.oracle.cursor + 2)) s.flags
    oracle := { s.oracle with cursor := s.oracle.cursor + 3 } } 4

private theorem setResult {e : Env} {s b : Cpu} {i : Nat} {mem : Mem} {dst : GPR}
    (h : At e s i mem) (n : Nat) (v : Val)
    (notSaved : dst = .rax ∨ dst = .r9 ∨ dst = .rdi ∨ dst = .rcx ∨ dst = .r11)
    (base : Cpu) (same : base.regs = s.regs) (live : base.ms = s.ms)
    (hm : base.mem = s.mem) (df : base.flags.df = s.flags.df) (fp : floatingState base = floatingState s)
    (hb : b = (base.setReg .q dst v).setRip (s.rip + addr n)) :
    At e b (i+n) mem ∧ b.regs.get dst = v ∧ ∀ g, g ≠ dst → b.regs.get g = s.regs.get g := by
  rw [hb]
  refine ⟨h.same (len := n) (live.trans h.live) rfl hm ?_ df fp,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    rw [← same]
    rcases notSaved with rfl|rfl|rfl|rfl|rfl <;> cases g <;> first | contradiction | rfl
  · cases dst <;> rfl
  · intro g hg
    rw [← same]
    rcases notSaved with rfl|rfl|rfl|rfl|rfl <;> cases g <;> first | contradiction | rfl


private theorem i0Step (p : Preset) {s : Cpu} (h : s.ms = none) :
    X86.step (i0 p) s = (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rdi + addr (headerPart p)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i0Write (p : Preset) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i0 p) s) :
    At e b (i+7) mem ∧ b.regs.get .r8 = (s.mem.readSize .q (s.regs.get .rdi + addr (headerPart p))) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i0Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i12Step {s : Cpu} (h : s.ms = none) :
    X86.step i12 s = (s.setReg .q .r9 (s.mem.readSize .q (s.regs.get .r8 + addr 528))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i12,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i12Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i12 s) :
    At e b (i+7) mem ∧ b.regs.get .r9 = (s.mem.readSize .q (s.regs.get .r8 + addr 528)) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i12Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i19Step {s : Cpu} (h : s.ms = none) :
    X86.step i19 s = ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 544)) s.undefBit.1 s.flags)).setReg .q .r9 (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 544))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i19,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i19Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i19 s) :
    At e b (i+7) mem ∧ b.regs.get .r9 = (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 544)) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i19Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i26Step {s : Cpu} (h : s.ms = none) :
    X86.step i26 s = ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 552)) s.undefBit.1 s.flags)).setReg .q .r9 (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 552))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i26,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i26Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i26 s) :
    At e b (i+7) mem ∧ b.regs.get .r9 = (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 552)) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i26Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i33Step {s : Cpu} (h : s.ms = none) :
    X86.step i33 s = (s.setReg .q .r10 (s.mem.readSize .q (s.regs.get .r8 + addr 408))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i33,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i33Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i33 s) :
    At e b (i+7) mem ∧ b.regs.get .r10 = (s.mem.readSize .q (s.regs.get .r8 + addr 408)) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i33Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i47Step {s : Cpu} (h : s.ms = none) :
    X86.step i47 s = ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 416)) s.undefBit.1 s.flags)).setReg .q .r9 (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 416))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i47,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i47Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i47 s) :
    At e b (i+7) mem ∧ b.regs.get .r9 = (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 416)) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i47Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i54Step {s : Cpu} (h : s.ms = none) :
    X86.step i54 s = ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 424)) s.undefBit.1 s.flags)).setReg .q .r9 (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 424))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i54,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i54Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i54 s) :
    At e b (i+7) mem ∧ b.regs.get .r9 = (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 424)) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i54Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i61Step {s : Cpu} (h : s.ms = none) :
    X86.step i61 s = ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 432)) s.undefBit.1 s.flags)).setReg .q .r9 (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 432))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i61,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i61Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i61 s) :
    At e b (i+7) mem ∧ b.regs.get .r9 = (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 432)) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i61Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i68Step {s : Cpu} (h : s.ms = none) :
    X86.step i68 s = ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 440)) s.undefBit.1 s.flags)).setReg .q .r9 (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 440))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i68,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i68Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i68 s) :
    At e b (i+7) mem ∧ b.regs.get .r9 = (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 440)) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i68Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i75Step {s : Cpu} (h : s.ms = none) :
    X86.step i75 s = ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 456)) s.undefBit.1 s.flags)).setReg .q .r9 (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 456))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i75,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i75Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i75 s) :
    At e b (i+7) mem ∧ b.regs.get .r9 = (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 456)) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i75Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i82Step {s : Cpu} (h : s.ms = none) :
    X86.step i82 s = ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 464)) s.undefBit.1 s.flags)).setReg .q .r9 (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 464))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i82,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i82Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i82 s) :
    At e b (i+7) mem ∧ b.regs.get .r9 = (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 464)) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i82Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i89Step {s : Cpu} (h : s.ms = none) :
    X86.step i89 s = ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 472)) s.undefBit.1 s.flags)).setReg .q .r9 (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 472))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i89,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i89Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i89 s) :
    At e b (i+7) mem ∧ b.regs.get .r9 = (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 472)) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i89Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i96Step {s : Cpu} (h : s.ms = none) :
    X86.step i96 s = ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 480)) s.undefBit.1 s.flags)).setReg .q .r9 (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 480))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i96,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i96Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i96 s) :
    At e b (i+7) mem ∧ b.regs.get .r9 = (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 480)) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i96Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i103Step {s : Cpu} (h : s.ms = none) :
    X86.step i103 s = ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 488)) s.undefBit.1 s.flags)).setReg .q .r9 (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 488))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i103,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i103Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i103 s) :
    At e b (i+7) mem ∧ b.regs.get .r9 = (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 488)) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i103Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i110Step {s : Cpu} (h : s.ms = none) :
    X86.step i110 s = ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 496)) s.undefBit.1 s.flags)).setReg .q .r9 (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 496))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i110,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i110Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i110 s) :
    At e b (i+7) mem ∧ b.regs.get .r9 = (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 496)) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i110Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i117Step {s : Cpu} (h : s.ms = none) :
    X86.step i117 s = ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 504)) s.undefBit.1 s.flags)).setReg .q .r9 (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 504))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i117,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i117Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i117 s) :
    At e b (i+7) mem ∧ b.regs.get .r9 = (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 504)) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i117Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i124Step {s : Cpu} (h : s.ms = none) :
    X86.step i124 s = ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 512)) s.undefBit.1 s.flags)).setReg .q .r9 (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 512))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i124,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i124Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i124 s) :
    At e b (i+7) mem ∧ b.regs.get .r9 = (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 512)) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i124Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i131Step {s : Cpu} (h : s.ms = none) :
    X86.step i131 s = ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 520)) s.undefBit.1 s.flags)).setReg .q .r9 (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 520))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i131,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i131Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i131 s) :
    At e b (i+7) mem ∧ b.regs.get .r9 = (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 520)) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i131Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i138Step {s : Cpu} (h : s.ms = none) :
    X86.step i138 s = ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 536)) s.undefBit.1 s.flags)).setReg .q .r9 (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 536))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i138,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i138Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i138 s) :
    At e b (i+7) mem ∧ b.regs.get .r9 = (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 536)) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i138Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i150Step {s : Cpu} (h : s.ms = none) :
    X86.step i150 s = ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 8)) s.undefBit.1 s.flags)).setReg .q .r9 (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 8))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i150,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i150Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i150 s) :
    At e b (i+4) mem ∧ b.regs.get .r9 = (s.regs.get .r9 ||| s.mem.readSize .q (s.regs.get .r8 + addr 8)) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i150Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i174Step (p : Preset) {s : Cpu} (h : s.ms = none) :
    X86.step (i174 p) s = (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rsi + addr (payloadPart p)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i174,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i174Write (p : Preset) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i174 p) s) :
    At e b (i+7) mem ∧ b.regs.get .r8 = (s.mem.readSize .q (s.regs.get .rsi + addr (payloadPart p))) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i174Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i7Step {s : Cpu} (h : s.ms = none) :
    X86.step i7 s = ((s.setFlags (Flags.add .q (s.regs.get .r8) (s.regs.get .rdi) s.flags)).setReg .q .r8 (s.regs.get .r8 + s.regs.get .rdi)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i7,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i7Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i7 s) :
    At e b (i+3) mem ∧ b.regs.get .r8 = (s.regs.get .r8 + s.regs.get .rdi) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i7Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i181Step {s : Cpu} (h : s.ms = none) :
    X86.step i181 s = ((s.setFlags (Flags.add .q (s.regs.get .r8) (s.regs.get .rsi) s.flags)).setReg .q .r8 (s.regs.get .r8 + s.regs.get .rsi)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i181,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i181Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i181 s) :
    At e b (i+3) mem ∧ b.regs.get .r8 = (s.regs.get .r8 + s.regs.get .rsi) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i181Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i154Step {s : Cpu} (h : s.ms = none) :
    X86.step i154 s = ((s.setFlags (Flags.add .q (s.regs.get .r8) (8) s.flags)).setReg .q .r8 (s.regs.get .r8 + 8)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i154,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i154Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i154 s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = (s.regs.get .r8 + 8) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i154Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i158Step {s : Cpu} (h : s.ms = none) :
    X86.step i158 s = ((s.setFlags (Flags.sub .q (s.regs.get .rcx) 1 s.flags)).setReg .q .rcx (s.regs.get .rcx - 1)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i158,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i158Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i158 s) :
    At e b (i+4) mem ∧ b.regs.get .rcx = (s.regs.get .rcx - 1) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i158Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hrsi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i44Step {s : Cpu} (h : s.ms = none) :
    X86.step i44 s = ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r9 ||| s.regs.get .r10) s.undefBit.1 s.flags)).setReg .q .r9 (s.regs.get .r9 ||| s.regs.get .r10)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i44,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i44Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i44 s) :
    At e b (i+3) mem ∧ b.regs.get .r9 = (s.regs.get .r9 ||| s.regs.get .r10) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i44Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i189Step {s : Cpu} (h : s.ms = none) :
    X86.step i189 s = ((s.undefBit.2.setFlags (Flags.logic .d (Value.trunc .d (s.regs.get .r9) ^^^ Value.trunc .d (s.regs.get .r9)) s.undefBit.1 s.flags)).setReg .q .r9 (0)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i189,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i189Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i189 s) :
    At e b (i+3) mem ∧ b.regs.get .r9 = (0) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i189Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i184Step {s : Cpu} (h : s.ms = none) :
    X86.step i184 s =
      (s.setReg .d .rax (1#64)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i184,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i184Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i184 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (1#64) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i184Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i145Step {s : Cpu} (h : s.ms = none) :
    X86.step i145 s =
      (s.setReg .d .rcx (50#64)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i145,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i145Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i145 s) :
    At e b (i+5) mem ∧ b.regs.get .rcx = (50#64) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i145Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hrsi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i164Step {s : Cpu} (h : s.ms = none) :
    X86.step i164 s = (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r9 &&& s.regs.get .r9) s.undefBit.1 s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i164,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i164Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i164 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r9 &&& s.regs.get .r9) s.undefBit.1 s.flags)).flags := by
  rw [hb,i164Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem i169Step {s : Cpu} (h : s.ms = none) :
    X86.step i169 s = (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rax &&& s.regs.get .rax) s.undefBit.1 s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i169,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i169Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i169 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rax &&& s.regs.get .rax) s.undefBit.1 s.flags)).flags := by
  rw [hb,i169Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩
private theorem jump162 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 162 e.cpu.mem) (ht : t = step i162 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 150 else 164) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 164 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (-14) = e.base + addr 150 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-14)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨150,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 150 else e.base+addr 164} := by
    rw [ht,i162,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump167 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 167 e.cpu.mem) (ht : t = step i167 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 201 else 169) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 169 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (32) = e.base + addr 201 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (32)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨201,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 201 else e.base+addr 169} := by
    rw [ht,i167,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump172 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 172 e.cpu.mem) (ht : t = step i172 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 197 else 174) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 174 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (23) = e.base + addr 197 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (23)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨197,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 197 else e.base+addr 174} := by
    rw [ht,i172,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
theorem scaleStep40 (s : Cpu) (h : Live s) :
    step i40 s = shifted s .shl .r10 32 (s.regs.get .r10 <<< 32) := by
  have hc : Flags.shiftCount .q (BitVec.ofNat 8 32) = 32 := by decide
  have hn : Flags.shiftCount .q (BitVec.ofNat 8 32) ≠ 0 := by decide
  rw [i40, step_shift_reg_nonzero .shl .q .r10 _ h hn]
  simp only [hc, getReg_q, trunc_q, Value.writeView]
  rfl

private theorem i40Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i40 s) :
    At e b (i+4) mem ∧ b.regs.get .r10 = s.regs.get .r10 <<< 32 ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,scaleStep40 _ h.live]
  generalize (32 : Nat) = n
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | contradiction | rfl
  · intro g hg; cases g <;> first | contradiction | rfl
private theorem i113Step {s : Cpu} (h : s.ms = none) :
    X86.step zeroStatus s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,zeroStatus,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i113Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = (0) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i113Step h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem writeFlag {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {b : Cpu} (B : At e b 206 e.cpu.mem) (n : Nat) (bnd : n ≤ 1)
    (value : b.regs.get .rax = addr n)
    (hit : ref m a = n) :
    Runs e m a b [(e.base+addr 206,i206),(e.base+addr 209,zeroStatus),(e.base+addr 211,returnInstr)]
      [⟨true,addr a.out,8⟩,⟨false,e.cpu.regs.get .rsp,8⟩] := by
  obtain ⟨c,hc⟩ : ∃ c, c = step i206 b := ⟨_,rfl⟩
  obtain ⟨f,hf⟩ : ∃ f, f = step zeroStatus c := ⟨_,rfl⟩
  have out : b.regs.get .rdx = addr a.out :=
    (B.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.argValues 2 (by simp [argsList]))
  let first := e.cpu.mem.writeSize .q (addr a.out) (addr n)
  have C : At e c 209 first := by
    rw [hc,i206Step B.live,out,value]
    exact ⟨B.live,by rw [Cpu.setRip_rip,B.pc,BitVec.add_assoc];rfl,
      by change b.mem.writeSize _ _ _ = _;rw [B.memory] <;> rfl,B.regs,B.direction,B.fp⟩
  obtain ⟨img,w⟩ := write ha (old := e.cpu.mem) (ha.1.loaded ▸ ha.2.loaded) a.out n
    he.outFits (by have := bnd;omega) (fun _ h => h)
  obtain ⟨F,v,_⟩ := i113Write C hf
  have last := done he ha 211 rfl (by decide) f F img (by
    rw [v]
    rw [show e.cpu.mem.read = m from funext ha.2.memory] at w
    exact postHit he hit w)
  have clear := prepend ha C (C.memory.symm ▸ img) rfl (by decide) hf rfl rfl rfl (items := []) rfl last
  have w1 : accessOf i206 b = [⟨true,addr a.out,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i206,Ea.addr,Ea.offset,out]
  exact prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl w1 clear
private theorem i201Step {s : Cpu} (h : s.ms = none) :
    X86.step i201 s =
      (s.setReg .d .rax (1#64)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i201,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i201Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i201 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (1#64) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i201Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

def outputLog (e : Env) : Log := [(e.base+addr 206,i206),(e.base+addr 209,zeroStatus),(e.base+addr 211,returnInstr)]
def outputData (e : Env) (a : Args) := ⟨true,addr a.out,8⟩ :: returnData e

def loopLog (e : Env) (tail : Log) : Nat → Log
  | 0 => tail
  | n+1 => (e.base+addr 150,i150) :: (e.base+addr 154,i154) :: (e.base+addr 158,i158) :: (e.base+addr 162,i162) :: loopLog e tail n

def loopData (b : Nat) (tail : List DataAccess) : Nat → List DataAccess
  | 0 => tail
  | n+1 => ⟨false,addr (b+8),8⟩ :: loopData (b+8) tail n

def suffixLog (e : Env) (tail : Log) :=
  (e.base+addr 33,i33) :: (e.base+addr 40,i40) :: (e.base+addr 44,i44) :: (e.base+addr 47,i47) :: (e.base+addr 54,i54) :: (e.base+addr 61,i61) :: (e.base+addr 68,i68) :: (e.base+addr 75,i75) :: (e.base+addr 82,i82) :: (e.base+addr 89,i89) :: (e.base+addr 96,i96) :: (e.base+addr 103,i103) :: (e.base+addr 110,i110) :: (e.base+addr 117,i117) :: (e.base+addr 124,i124) :: (e.base+addr 131,i131) :: (e.base+addr 138,i138) :: (e.base+addr 145,i145) :: loopLog e tail 50

def suffixData (b : Nat) (tail : List DataAccess) :=
  ⟨false,addr (b+408),8⟩ :: ⟨false,addr (b+416),8⟩ :: ⟨false,addr (b+424),8⟩ :: ⟨false,addr (b+432),8⟩ :: ⟨false,addr (b+440),8⟩ :: ⟨false,addr (b+456),8⟩ :: ⟨false,addr (b+464),8⟩ :: ⟨false,addr (b+472),8⟩ :: ⟨false,addr (b+480),8⟩ :: ⟨false,addr (b+488),8⟩ :: ⟨false,addr (b+496),8⟩ :: ⟨false,addr (b+504),8⟩ :: ⟨false,addr (b+512),8⟩ :: ⟨false,addr (b+520),8⟩ :: ⟨false,addr (b+536),8⟩ :: loopData b tail 50

def secondLog (e : Env) (m : Memory) (a : Args) :=
  (e.base+addr 174,(i174 a.preset)) :: (e.base+addr 181,i181) :: (e.base+addr 184,i184) :: (e.base+addr 189,i189) :: (e.base+addr 192,i192) :: suffixLog e
    ((e.base+addr 164,i164) :: (e.base+addr 167,i167) :: if payloadFold m a = 0 then (e.base+addr 169,i169) :: (e.base+addr 172,i172) ::
      (e.base+addr 197,zeroStatus) :: (e.base+addr 199,i199) :: outputLog e else (e.base+addr 201,i201) :: outputLog e)

def secondData (e : Env) (m : Memory) (a : Args) :=
  ⟨false,addr (a.body+payloadPart a.preset),8⟩ :: suffixData (payloadBase m a) (outputData e a)

def trace (e : Env) (m : Memory) (a : Args) :=
  (e.base+addr 0,(i0 a.preset)) :: (e.base+addr 7,i7) :: (e.base+addr 10,zeroStatus) :: (e.base+addr 12,i12) :: (e.base+addr 19,i19) :: (e.base+addr 26,i26) :: suffixLog e
    ((e.base+addr 164,i164) :: (e.base+addr 167,i167) :: if headerFold m a = 0 then (e.base+addr 169,i169) :: (e.base+addr 172,i172) ::
      secondLog e m a else (e.base+addr 201,i201) :: outputLog e)

def accesses (e : Env) (m : Memory) (a : Args) :=
  ⟨false,addr (a.state+headerPart a.preset),8⟩ :: ⟨false,addr (hbase m a+528),8⟩ :: ⟨false,addr (hbase m a+544),8⟩ :: ⟨false,addr (hbase m a+552),8⟩ :: suffixData (hbase m a)
    (if headerFold m a = 0 then secondData e m a else outputData e a)

private theorem fits {m : Memory} {a : Args} (he : Entry m a) {p : Nat} (h : Inside a p 8) :
    Fits p 8 := by
  have hs := he.stateFits
  have hb := he.bodyFits
  unfold Inside at h
  unfold Fits at *
  omega

private theorem iterate {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (mode : Val) (tail : Log) (data : List DataAccess) (n b : Nat) (v : Val)
    (limit : n < 50) (hs : Inside a b (8+8*(n+1)))
    (s150 : Cpu) (H150 : At e s150 150 e.cpu.mem)
    (ptr : s150.regs.get .r8 = addr b) (acc : s150.regs.get .r9 = v)
    (md : s150.regs.get .rax = mode) (cnt : s150.regs.get .rcx = addr (n+1))
    (next : ∀ t, At e t 164 e.cpu.mem → t.regs.get .rax = mode →
      t.regs.get .r9 = scan m b v (n+1) → Runs e m a t tail data) :
    Runs e m a s150 (loopLog e tail (n+1)) (loopData b data (n+1)) := by
  induction n using Nat.strongRecOn generalizing b v s150 with
  | ind n ih =>
  rw [loopLog,loopData]
  rw [scan] at next
  obtain ⟨s154,eq150⟩ : ∃ t, t = step i150 s150 := ⟨_,rfl⟩
  obtain ⟨H154,set150,keep150⟩ := i150Write H150 eq150
  have loc150 : s150.regs.get .r8 + addr 8 = addr (b+8) := by
    rw [ptr,← BitVec.ofNat_add] <;> rfl
  have load150 : s150.mem.readSize .q (s150.regs.get .r8 + addr 8) = addr (u64At m (b+8)) := by
    rw [loc150,H150.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (b+8) 8 by
      exact fits he (hs.sub (by omega) (by omega)))
  have obs150 : accessOf i150 s150 = [⟨false,addr (b+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i150,Ea.addr,Ea.offset] <;> simpa [addr] using loc150
  obtain ⟨s158,eq154⟩ : ∃ t, t = step i154 s154 := ⟨_,rfl⟩
  obtain ⟨H158,set154,keep154⟩ := i154Write H154 eq154
  obtain ⟨s162,eq158⟩ : ∃ t, t = step i158 s158 := ⟨_,rfl⟩
  obtain ⟨H162,set158,keep158⟩ := i158Write H158 eq158
  obtain ⟨s164,eq162⟩ : ∃ t, t = step i162 s162 := ⟨_,rfl⟩
  have dec : s158.regs.get .rcx - 1 = addr n := by
    rw [keep154 .rcx (by decide),keep150 .rcx (by decide),cnt,predecessor]
  obtain ⟨H164,regs162⟩ := jump162 ha H162 eq162 (n ≠ 0) (by
    rw [eq158,i158Step H158.live]
    change Cc.eval .ne (Flags.sub .q (s158.regs.get .rcx) 1 s158.flags) = _
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,← nz (by omega : n ≤ 50)]
    simp only [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,trunc_q,dec]
    simp <;> rfl)
  have mode' : s164.regs.get .rax = mode := by
    rw [regs162,keep158 .rax (by decide),keep154 .rax (by decide),keep150 .rax (by decide),md]
  have new : s164.regs.get .r9 = v ||| limb m b 8 := by
    rw [regs162,keep158 .r9 (by decide),keep154 .r9 (by decide),set150,load150,acc];rfl
  have more : Runs e m a s164 (loopLog e tail n) (loopData (b+8) data n) := by
    cases n with
    | zero =>
      rw [ite_eq_right (by decide)] at H164
      exact next s164 H164 mode' new
    | succ k =>
      rw [ite_eq_left (by omega)] at H164
      apply ih k (by omega) (b+8) (v ||| limb m b 8) (by omega)
        (hs.sub (by omega) (by omega)) _ H164 _ new mode' _ next
      · rw [regs162,keep158 .r8 (by decide),set154,keep150 .r8 (by decide),ptr]
        exact (BitVec.ofNat_add ..).symm
      · rw [regs162,set158,dec]
  have rest := more
  have run162 := prepend ha H162 (loaded ha H162) (op := i162) rfl (by change 162 + 2 ≤ 212;decide) eq162 rfl rfl rfl (items := []) rfl rest
  have run158 := prepend ha H158 (loaded ha H158) (op := i158) rfl (by change 158 + 4 ≤ 212;decide) eq158 rfl rfl rfl (items := []) rfl run162
  have run154 := prepend ha H154 (loaded ha H154) (op := i154) rfl (by change 154 + 4 ≤ 212;decide) eq154 rfl rfl rfl (items := []) rfl run158
  have run150 := prepend ha H150 (loaded ha H150) (op := i150) rfl (by change 150 + 4 ≤ 212;decide) eq150 rfl rfl rfl obs150 run154
  exact run150

private theorem sweep {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (mode : Val) (tail : Log) (data : List DataAccess) (b : Nat) (v : Val)
    (hs : Inside a b 544) (s33 : Cpu) (H33 : At e s33 33 e.cpu.mem)
    (ptr : s33.regs.get .r8 = addr b) (acc : s33.regs.get .r9 = v)
    (md : s33.regs.get .rax = mode)
    (next : ∀ t, At e t 164 e.cpu.mem → t.regs.get .rax = mode →
      t.regs.get .r9 = scan m b (suffix m b v) 50 → Runs e m a t tail data) :
    Runs e m a s33 (suffixLog e tail) (suffixData b data) := by
  obtain ⟨s40,eq33⟩ : ∃ t, t = step i33 s33 := ⟨_,rfl⟩
  obtain ⟨H40,set33,keep33⟩ := i33Write H33 eq33
  have loc33 : s33.regs.get .r8 + addr 408 = addr (b+408) := by
    rw [ptr,← BitVec.ofNat_add] <;> rfl
  have load33 : s33.mem.readSize .q (s33.regs.get .r8 + addr 408) = addr (u64At m (b+408)) := by
    rw [loc33,H33.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (b+408) 8 by
      exact fits he (hs.sub (by omega) (by omega)))
  have obs33 : accessOf i33 s33 = [⟨false,addr (b+408),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i33,Ea.addr,Ea.offset] <;> simpa [addr] using loc33
  obtain ⟨s44,eq40⟩ : ∃ t, t = step i40 s40 := ⟨_,rfl⟩
  obtain ⟨H44,set40,keep40⟩ := i40Write H40 eq40
  obtain ⟨s47,eq44⟩ : ∃ t, t = step i44 s44 := ⟨_,rfl⟩
  obtain ⟨H47,set44,keep44⟩ := i44Write H44 eq44
  obtain ⟨s54,eq47⟩ : ∃ t, t = step i47 s47 := ⟨_,rfl⟩
  obtain ⟨H54,set47,keep47⟩ := i47Write H47 eq47
  have loc47 : s47.regs.get .r8 + addr 416 = addr (b+416) := by
    rw [keep44 .r8 (by decide), keep40 .r8 (by decide), keep33 .r8 (by decide), ptr,← BitVec.ofNat_add] <;> rfl
  have load47 : s47.mem.readSize .q (s47.regs.get .r8 + addr 416) = addr (u64At m (b+416)) := by
    rw [loc47,H47.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (b+416) 8 by
      exact fits he (hs.sub (by omega) (by omega)))
  have obs47 : accessOf i47 s47 = [⟨false,addr (b+416),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i47,Ea.addr,Ea.offset] <;> simpa [addr] using loc47
  obtain ⟨s61,eq54⟩ : ∃ t, t = step i54 s54 := ⟨_,rfl⟩
  obtain ⟨H61,set54,keep54⟩ := i54Write H54 eq54
  have loc54 : s54.regs.get .r8 + addr 424 = addr (b+424) := by
    rw [keep47 .r8 (by decide), keep44 .r8 (by decide), keep40 .r8 (by decide), keep33 .r8 (by decide), ptr,← BitVec.ofNat_add] <;> rfl
  have load54 : s54.mem.readSize .q (s54.regs.get .r8 + addr 424) = addr (u64At m (b+424)) := by
    rw [loc54,H54.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (b+424) 8 by
      exact fits he (hs.sub (by omega) (by omega)))
  have obs54 : accessOf i54 s54 = [⟨false,addr (b+424),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i54,Ea.addr,Ea.offset] <;> simpa [addr] using loc54
  obtain ⟨s68,eq61⟩ : ∃ t, t = step i61 s61 := ⟨_,rfl⟩
  obtain ⟨H68,set61,keep61⟩ := i61Write H61 eq61
  have loc61 : s61.regs.get .r8 + addr 432 = addr (b+432) := by
    rw [keep54 .r8 (by decide), keep47 .r8 (by decide), keep44 .r8 (by decide), keep40 .r8 (by decide), keep33 .r8 (by decide), ptr,← BitVec.ofNat_add] <;> rfl
  have load61 : s61.mem.readSize .q (s61.regs.get .r8 + addr 432) = addr (u64At m (b+432)) := by
    rw [loc61,H61.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (b+432) 8 by
      exact fits he (hs.sub (by omega) (by omega)))
  have obs61 : accessOf i61 s61 = [⟨false,addr (b+432),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i61,Ea.addr,Ea.offset] <;> simpa [addr] using loc61
  obtain ⟨s75,eq68⟩ : ∃ t, t = step i68 s68 := ⟨_,rfl⟩
  obtain ⟨H75,set68,keep68⟩ := i68Write H68 eq68
  have loc68 : s68.regs.get .r8 + addr 440 = addr (b+440) := by
    rw [keep61 .r8 (by decide), keep54 .r8 (by decide), keep47 .r8 (by decide), keep44 .r8 (by decide), keep40 .r8 (by decide), keep33 .r8 (by decide), ptr,← BitVec.ofNat_add] <;> rfl
  have load68 : s68.mem.readSize .q (s68.regs.get .r8 + addr 440) = addr (u64At m (b+440)) := by
    rw [loc68,H68.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (b+440) 8 by
      exact fits he (hs.sub (by omega) (by omega)))
  have obs68 : accessOf i68 s68 = [⟨false,addr (b+440),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i68,Ea.addr,Ea.offset] <;> simpa [addr] using loc68
  obtain ⟨s82,eq75⟩ : ∃ t, t = step i75 s75 := ⟨_,rfl⟩
  obtain ⟨H82,set75,keep75⟩ := i75Write H75 eq75
  have loc75 : s75.regs.get .r8 + addr 456 = addr (b+456) := by
    rw [keep68 .r8 (by decide), keep61 .r8 (by decide), keep54 .r8 (by decide), keep47 .r8 (by decide), keep44 .r8 (by decide), keep40 .r8 (by decide), keep33 .r8 (by decide), ptr,← BitVec.ofNat_add] <;> rfl
  have load75 : s75.mem.readSize .q (s75.regs.get .r8 + addr 456) = addr (u64At m (b+456)) := by
    rw [loc75,H75.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (b+456) 8 by
      exact fits he (hs.sub (by omega) (by omega)))
  have obs75 : accessOf i75 s75 = [⟨false,addr (b+456),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i75,Ea.addr,Ea.offset] <;> simpa [addr] using loc75
  obtain ⟨s89,eq82⟩ : ∃ t, t = step i82 s82 := ⟨_,rfl⟩
  obtain ⟨H89,set82,keep82⟩ := i82Write H82 eq82
  have loc82 : s82.regs.get .r8 + addr 464 = addr (b+464) := by
    rw [keep75 .r8 (by decide), keep68 .r8 (by decide), keep61 .r8 (by decide), keep54 .r8 (by decide), keep47 .r8 (by decide), keep44 .r8 (by decide), keep40 .r8 (by decide), keep33 .r8 (by decide), ptr,← BitVec.ofNat_add] <;> rfl
  have load82 : s82.mem.readSize .q (s82.regs.get .r8 + addr 464) = addr (u64At m (b+464)) := by
    rw [loc82,H82.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (b+464) 8 by
      exact fits he (hs.sub (by omega) (by omega)))
  have obs82 : accessOf i82 s82 = [⟨false,addr (b+464),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i82,Ea.addr,Ea.offset] <;> simpa [addr] using loc82
  obtain ⟨s96,eq89⟩ : ∃ t, t = step i89 s89 := ⟨_,rfl⟩
  obtain ⟨H96,set89,keep89⟩ := i89Write H89 eq89
  have loc89 : s89.regs.get .r8 + addr 472 = addr (b+472) := by
    rw [keep82 .r8 (by decide), keep75 .r8 (by decide), keep68 .r8 (by decide), keep61 .r8 (by decide), keep54 .r8 (by decide), keep47 .r8 (by decide), keep44 .r8 (by decide), keep40 .r8 (by decide), keep33 .r8 (by decide), ptr,← BitVec.ofNat_add] <;> rfl
  have load89 : s89.mem.readSize .q (s89.regs.get .r8 + addr 472) = addr (u64At m (b+472)) := by
    rw [loc89,H89.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (b+472) 8 by
      exact fits he (hs.sub (by omega) (by omega)))
  have obs89 : accessOf i89 s89 = [⟨false,addr (b+472),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i89,Ea.addr,Ea.offset] <;> simpa [addr] using loc89
  obtain ⟨s103,eq96⟩ : ∃ t, t = step i96 s96 := ⟨_,rfl⟩
  obtain ⟨H103,set96,keep96⟩ := i96Write H96 eq96
  have loc96 : s96.regs.get .r8 + addr 480 = addr (b+480) := by
    rw [keep89 .r8 (by decide), keep82 .r8 (by decide), keep75 .r8 (by decide), keep68 .r8 (by decide), keep61 .r8 (by decide), keep54 .r8 (by decide), keep47 .r8 (by decide), keep44 .r8 (by decide), keep40 .r8 (by decide), keep33 .r8 (by decide), ptr,← BitVec.ofNat_add] <;> rfl
  have load96 : s96.mem.readSize .q (s96.regs.get .r8 + addr 480) = addr (u64At m (b+480)) := by
    rw [loc96,H96.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (b+480) 8 by
      exact fits he (hs.sub (by omega) (by omega)))
  have obs96 : accessOf i96 s96 = [⟨false,addr (b+480),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i96,Ea.addr,Ea.offset] <;> simpa [addr] using loc96
  obtain ⟨s110,eq103⟩ : ∃ t, t = step i103 s103 := ⟨_,rfl⟩
  obtain ⟨H110,set103,keep103⟩ := i103Write H103 eq103
  have loc103 : s103.regs.get .r8 + addr 488 = addr (b+488) := by
    rw [keep96 .r8 (by decide), keep89 .r8 (by decide), keep82 .r8 (by decide), keep75 .r8 (by decide), keep68 .r8 (by decide), keep61 .r8 (by decide), keep54 .r8 (by decide), keep47 .r8 (by decide), keep44 .r8 (by decide), keep40 .r8 (by decide), keep33 .r8 (by decide), ptr,← BitVec.ofNat_add] <;> rfl
  have load103 : s103.mem.readSize .q (s103.regs.get .r8 + addr 488) = addr (u64At m (b+488)) := by
    rw [loc103,H103.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (b+488) 8 by
      exact fits he (hs.sub (by omega) (by omega)))
  have obs103 : accessOf i103 s103 = [⟨false,addr (b+488),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i103,Ea.addr,Ea.offset] <;> simpa [addr] using loc103
  obtain ⟨s117,eq110⟩ : ∃ t, t = step i110 s110 := ⟨_,rfl⟩
  obtain ⟨H117,set110,keep110⟩ := i110Write H110 eq110
  have loc110 : s110.regs.get .r8 + addr 496 = addr (b+496) := by
    rw [keep103 .r8 (by decide), keep96 .r8 (by decide), keep89 .r8 (by decide), keep82 .r8 (by decide), keep75 .r8 (by decide), keep68 .r8 (by decide), keep61 .r8 (by decide), keep54 .r8 (by decide), keep47 .r8 (by decide), keep44 .r8 (by decide), keep40 .r8 (by decide), keep33 .r8 (by decide), ptr,← BitVec.ofNat_add] <;> rfl
  have load110 : s110.mem.readSize .q (s110.regs.get .r8 + addr 496) = addr (u64At m (b+496)) := by
    rw [loc110,H110.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (b+496) 8 by
      exact fits he (hs.sub (by omega) (by omega)))
  have obs110 : accessOf i110 s110 = [⟨false,addr (b+496),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i110,Ea.addr,Ea.offset] <;> simpa [addr] using loc110
  obtain ⟨s124,eq117⟩ : ∃ t, t = step i117 s117 := ⟨_,rfl⟩
  obtain ⟨H124,set117,keep117⟩ := i117Write H117 eq117
  have loc117 : s117.regs.get .r8 + addr 504 = addr (b+504) := by
    rw [keep110 .r8 (by decide), keep103 .r8 (by decide), keep96 .r8 (by decide), keep89 .r8 (by decide), keep82 .r8 (by decide), keep75 .r8 (by decide), keep68 .r8 (by decide), keep61 .r8 (by decide), keep54 .r8 (by decide), keep47 .r8 (by decide), keep44 .r8 (by decide), keep40 .r8 (by decide), keep33 .r8 (by decide), ptr,← BitVec.ofNat_add] <;> rfl
  have load117 : s117.mem.readSize .q (s117.regs.get .r8 + addr 504) = addr (u64At m (b+504)) := by
    rw [loc117,H117.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (b+504) 8 by
      exact fits he (hs.sub (by omega) (by omega)))
  have obs117 : accessOf i117 s117 = [⟨false,addr (b+504),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i117,Ea.addr,Ea.offset] <;> simpa [addr] using loc117
  obtain ⟨s131,eq124⟩ : ∃ t, t = step i124 s124 := ⟨_,rfl⟩
  obtain ⟨H131,set124,keep124⟩ := i124Write H124 eq124
  have loc124 : s124.regs.get .r8 + addr 512 = addr (b+512) := by
    rw [keep117 .r8 (by decide), keep110 .r8 (by decide), keep103 .r8 (by decide), keep96 .r8 (by decide), keep89 .r8 (by decide), keep82 .r8 (by decide), keep75 .r8 (by decide), keep68 .r8 (by decide), keep61 .r8 (by decide), keep54 .r8 (by decide), keep47 .r8 (by decide), keep44 .r8 (by decide), keep40 .r8 (by decide), keep33 .r8 (by decide), ptr,← BitVec.ofNat_add] <;> rfl
  have load124 : s124.mem.readSize .q (s124.regs.get .r8 + addr 512) = addr (u64At m (b+512)) := by
    rw [loc124,H124.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (b+512) 8 by
      exact fits he (hs.sub (by omega) (by omega)))
  have obs124 : accessOf i124 s124 = [⟨false,addr (b+512),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i124,Ea.addr,Ea.offset] <;> simpa [addr] using loc124
  obtain ⟨s138,eq131⟩ : ∃ t, t = step i131 s131 := ⟨_,rfl⟩
  obtain ⟨H138,set131,keep131⟩ := i131Write H131 eq131
  have loc131 : s131.regs.get .r8 + addr 520 = addr (b+520) := by
    rw [keep124 .r8 (by decide), keep117 .r8 (by decide), keep110 .r8 (by decide), keep103 .r8 (by decide), keep96 .r8 (by decide), keep89 .r8 (by decide), keep82 .r8 (by decide), keep75 .r8 (by decide), keep68 .r8 (by decide), keep61 .r8 (by decide), keep54 .r8 (by decide), keep47 .r8 (by decide), keep44 .r8 (by decide), keep40 .r8 (by decide), keep33 .r8 (by decide), ptr,← BitVec.ofNat_add] <;> rfl
  have load131 : s131.mem.readSize .q (s131.regs.get .r8 + addr 520) = addr (u64At m (b+520)) := by
    rw [loc131,H131.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (b+520) 8 by
      exact fits he (hs.sub (by omega) (by omega)))
  have obs131 : accessOf i131 s131 = [⟨false,addr (b+520),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i131,Ea.addr,Ea.offset] <;> simpa [addr] using loc131
  obtain ⟨s145,eq138⟩ : ∃ t, t = step i138 s138 := ⟨_,rfl⟩
  obtain ⟨H145,set138,keep138⟩ := i138Write H138 eq138
  have loc138 : s138.regs.get .r8 + addr 536 = addr (b+536) := by
    rw [keep131 .r8 (by decide), keep124 .r8 (by decide), keep117 .r8 (by decide), keep110 .r8 (by decide), keep103 .r8 (by decide), keep96 .r8 (by decide), keep89 .r8 (by decide), keep82 .r8 (by decide), keep75 .r8 (by decide), keep68 .r8 (by decide), keep61 .r8 (by decide), keep54 .r8 (by decide), keep47 .r8 (by decide), keep44 .r8 (by decide), keep40 .r8 (by decide), keep33 .r8 (by decide), ptr,← BitVec.ofNat_add] <;> rfl
  have load138 : s138.mem.readSize .q (s138.regs.get .r8 + addr 536) = addr (u64At m (b+536)) := by
    rw [loc138,H138.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (b+536) 8 by
      exact fits he (hs.sub (by omega) (by omega)))
  have obs138 : accessOf i138 s138 = [⟨false,addr (b+536),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i138,Ea.addr,Ea.offset] <;> simpa [addr] using loc138
  obtain ⟨s150,eq145⟩ : ∃ t, t = step i145 s145 := ⟨_,rfl⟩
  obtain ⟨H150,set145,keep145⟩ := i145Write H145 eq145
  have total : s150.regs.get .r9 = suffix m b v := by
    rw [keep145 .r9 (by decide),set138,load138,set131,load131,set124,load124,set117,load117,set110,load110,set103,load103,set96,load96,set89,load89,set82,load82,set75,load75,set68,load68,set61,load61,set54,load54,set47,load47,
      set44,set40,set33,load33,keep40 .r9 (by decide),keep33 .r9 (by decide),acc];rfl
  have rest := iterate he ha mode tail data 49 b (suffix m b v) (by decide)
    (hs.sub (by omega) (by omega)) s150 H150
    (by rw [keep145 .r8 (by decide), keep138 .r8 (by decide), keep131 .r8 (by decide), keep124 .r8 (by decide), keep117 .r8 (by decide), keep110 .r8 (by decide), keep103 .r8 (by decide), keep96 .r8 (by decide), keep89 .r8 (by decide), keep82 .r8 (by decide), keep75 .r8 (by decide), keep68 .r8 (by decide), keep61 .r8 (by decide), keep54 .r8 (by decide), keep47 .r8 (by decide), keep44 .r8 (by decide), keep40 .r8 (by decide), keep33 .r8 (by decide), ptr]) total
    (by rw [keep145 .rax (by decide), keep138 .rax (by decide), keep131 .rax (by decide), keep124 .rax (by decide), keep117 .rax (by decide), keep110 .rax (by decide), keep103 .rax (by decide), keep96 .rax (by decide), keep89 .rax (by decide), keep82 .rax (by decide), keep75 .rax (by decide), keep68 .rax (by decide), keep61 .rax (by decide), keep54 .rax (by decide), keep47 .rax (by decide), keep44 .rax (by decide), keep40 .rax (by decide), keep33 .rax (by decide), md]) set145 next
  have run145 := prepend ha H145 (loaded ha H145) (op := i145) rfl (by change 145 + 5 ≤ 212;decide) eq145 rfl rfl rfl (items := []) rfl rest
  have run138 := prepend ha H138 (loaded ha H138) (op := i138) rfl (by change 138 + 7 ≤ 212;decide) eq138 rfl rfl rfl obs138 run145
  have run131 := prepend ha H131 (loaded ha H131) (op := i131) rfl (by change 131 + 7 ≤ 212;decide) eq131 rfl rfl rfl obs131 run138
  have run124 := prepend ha H124 (loaded ha H124) (op := i124) rfl (by change 124 + 7 ≤ 212;decide) eq124 rfl rfl rfl obs124 run131
  have run117 := prepend ha H117 (loaded ha H117) (op := i117) rfl (by change 117 + 7 ≤ 212;decide) eq117 rfl rfl rfl obs117 run124
  have run110 := prepend ha H110 (loaded ha H110) (op := i110) rfl (by change 110 + 7 ≤ 212;decide) eq110 rfl rfl rfl obs110 run117
  have run103 := prepend ha H103 (loaded ha H103) (op := i103) rfl (by change 103 + 7 ≤ 212;decide) eq103 rfl rfl rfl obs103 run110
  have run96 := prepend ha H96 (loaded ha H96) (op := i96) rfl (by change 96 + 7 ≤ 212;decide) eq96 rfl rfl rfl obs96 run103
  have run89 := prepend ha H89 (loaded ha H89) (op := i89) rfl (by change 89 + 7 ≤ 212;decide) eq89 rfl rfl rfl obs89 run96
  have run82 := prepend ha H82 (loaded ha H82) (op := i82) rfl (by change 82 + 7 ≤ 212;decide) eq82 rfl rfl rfl obs82 run89
  have run75 := prepend ha H75 (loaded ha H75) (op := i75) rfl (by change 75 + 7 ≤ 212;decide) eq75 rfl rfl rfl obs75 run82
  have run68 := prepend ha H68 (loaded ha H68) (op := i68) rfl (by change 68 + 7 ≤ 212;decide) eq68 rfl rfl rfl obs68 run75
  have run61 := prepend ha H61 (loaded ha H61) (op := i61) rfl (by change 61 + 7 ≤ 212;decide) eq61 rfl rfl rfl obs61 run68
  have run54 := prepend ha H54 (loaded ha H54) (op := i54) rfl (by change 54 + 7 ≤ 212;decide) eq54 rfl rfl rfl obs54 run61
  have run47 := prepend ha H47 (loaded ha H47) (op := i47) rfl (by change 47 + 7 ≤ 212;decide) eq47 rfl rfl rfl obs47 run54
  have run44 := prepend ha H44 (loaded ha H44) (op := i44) rfl (by change 44 + 3 ≤ 212;decide) eq44 rfl rfl rfl (items := []) rfl run47
  have run40 := prepend ha H40 (loaded ha H40) (op := i40) rfl (by change 40 + 4 ≤ 212;decide) eq40 rfl rfl rfl (items := []) rfl run44
  have run33 := prepend ha H33 (loaded ha H33) (op := i33) rfl (by change 33 + 7 ≤ 212;decide) eq33 rfl rfl rfl obs33 run40
  exact run33

private theorem again {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 192 e.cpu.mem) (ht : t = step i192 s) :
    At e t 33 e.cpu.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 5 + (-164) = e.base + addr 33 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have canon : canonical (s.rip + addr 5 + (-164)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨33,by rw [bodySize];decide⟩).1
  rw [ht,i192,step_jmp_rel (-164) h.live canon]
  refine ⟨⟨h.live,jump,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp

private theorem testNZ (s : Cpu) (g : GPR) :
    Cc.eval .ne (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get g &&& s.regs.get g)
      s.undefBit.1 s.flags)).flags = decide (s.regs.get g ≠ 0) := by
  simp [Cpu.setFlags,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q]
  <;> try rfl

private theorem skipFlag {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 199 e.cpu.mem) (ht : t = step i199 s) :
    At e t 206 e.cpu.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + 5 = e.base + addr 206 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have canon : canonical (s.rip + addr 2 + 5) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨206,by rw [bodySize];decide⟩).1
  rw [ht,i199,step_jmp_rel 5 h.live canon]
  refine ⟨⟨h.live,jump,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp

private theorem payloadExit {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hh : headerFold m a = 0) (s164 : Cpu) (H164 : At e s164 164 e.cpu.mem)
    (md : s164.regs.get .rax = 1) (acc : s164.regs.get .r9 = payloadFold m a) :
    Runs e m a s164 ((e.base+addr 164,i164) :: (e.base+addr 167,i167) :: if payloadFold m a = 0 then
      (e.base+addr 169,i169) :: (e.base+addr 172,i172) :: (e.base+addr 197,zeroStatus) :: (e.base+addr 199,i199) :: outputLog e else (e.base+addr 201,i201) :: outputLog e)
      (outputData e a) := by
  obtain ⟨s167,eq164⟩ : ∃ t, t = step i164 s164 := ⟨_,rfl⟩
  obtain ⟨H167,regs164,flags164⟩ := i164Write H164 eq164
  obtain ⟨s169,eq167⟩ : ∃ t, t = step i167 s167 := ⟨_,rfl⟩
  obtain ⟨H169,regs167⟩ := jump167 ha H167 eq167 (payloadFold m a ≠ 0) (by
    rw [flags164,testNZ,acc])
  have mode : s169.regs.get .rax = 1 := by rw [regs167,regs164,md]
  by_cases h : payloadFold m a = 0
  case neg =>
    rw [ite_eq_left h] at H169
    simp only [ite_eq_right h]
    obtain ⟨s206,eq201⟩ : ∃ t, t = step i201 s169 := ⟨_,rfl⟩
    obtain ⟨H206,set201,_⟩ := i201Write H169 eq201
    have rest := prepend ha H169 (loaded ha H169) (op := i201) rfl (by decide) eq201 rfl rfl rfl (items := []) rfl (writeFlag he ha H206 1 (by decide) set201 (by rw [equation he,ite_eq_left hh,ite_eq_right h]))
    have run167 := prepend ha H167 (loaded ha H167) (op := i167) rfl (by change 167 + 2 ≤ 212;decide) eq167 rfl rfl rfl (items := []) rfl rest
    have run164 := prepend ha H164 (loaded ha H164) (op := i164) rfl (by change 164 + 3 ≤ 212;decide) eq164 rfl rfl rfl (items := []) rfl run167
    exact run164
  rw [ite_eq_right (fun hn => hn h)] at H169
  simp only [ite_eq_left h]
  obtain ⟨s172,eq169⟩ : ∃ t, t = step i169 s169 := ⟨_,rfl⟩
  obtain ⟨H172,regs169,flags169⟩ := i169Write H169 eq169
  obtain ⟨s174,eq172⟩ : ∃ t, t = step i172 s172 := ⟨_,rfl⟩
  obtain ⟨H174,regs172⟩ := jump172 ha H172 eq172 ((1 : Val) ≠ 0) (by
    rw [flags169,testNZ,mode])
  rw [ite_eq_left (by decide)] at H174
  let s197 := s174
  have H197 : At e s197 197 e.cpu.mem := H174
  obtain ⟨s199,eq197⟩ : ∃ t, t = step zeroStatus s197 := ⟨_,rfl⟩
  obtain ⟨H199,set197,keep197⟩ := i113Write H197 eq197
  obtain ⟨s201,eq199⟩ : ∃ t, t = step i199 s199 := ⟨_,rfl⟩
  obtain ⟨H201,regs199⟩ := skipFlag ha H199 eq199
  have last := writeFlag he ha H201 0 (by decide) (by rw [regs199,set197];rfl) (by rw [equation he,ite_eq_left hh,ite_eq_left h])
  have rest := prepend ha H197 (loaded ha H197) (op := zeroStatus) rfl (by decide) eq197 rfl rfl rfl (items := []) rfl (prepend ha H199 (loaded ha H199) (op := i199) rfl (by decide) eq199 rfl rfl rfl (items := []) rfl last)
  have run172 := prepend ha H172 (loaded ha H172) (op := i172) rfl (by change 172 + 2 ≤ 212;decide) eq172 rfl rfl rfl (items := []) rfl rest
  have run169 := prepend ha H169 (loaded ha H169) (op := i169) rfl (by change 169 + 3 ≤ 212;decide) eq169 rfl rfl rfl (items := []) rfl run172
  have run167 := prepend ha H167 (loaded ha H167) (op := i167) rfl (by change 167 + 2 ≤ 212;decide) eq167 rfl rfl rfl (items := []) rfl run169
  have run164 := prepend ha H164 (loaded ha H164) (op := i164) rfl (by change 164 + 3 ≤ 212;decide) eq164 rfl rfl rfl (items := []) rfl run167
  exact run164

private theorem second {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (hh : headerFold m a = 0) {s174 : Cpu} (H174 : At e s174 174 e.cpu.mem) :
    Runs e m a s174 (secondLog e m a) (secondData e m a) := by
  have body : s174.regs.get .rsi = addr a.body :=
    (H174.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.argValues 1 (by simp [argsList]))
  obtain ⟨s181,eq174⟩ : ∃ t, t = step (i174 a.preset) s174 := ⟨_,rfl⟩
  obtain ⟨H181,set174,keep174⟩ := i174Write a.preset H174 eq174
  have loc174 : s174.regs.get .rsi + addr (payloadPart a.preset) = addr (a.body+payloadPart a.preset) := by
    rw [body,← BitVec.ofNat_add] <;> rfl
  have load174 : s174.mem.readSize .q (s174.regs.get .rsi + addr (payloadPart a.preset)) = addr (u64At m (a.body+payloadPart a.preset)) := by
    rw [loc174,H174.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.body+payloadPart a.preset) 8 by
      exact fits he (pptr he))
  have obs174 : accessOf (i174 a.preset) s174 = [⟨false,addr (a.body+payloadPart a.preset),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i174,Ea.addr,Ea.offset] <;> simpa [addr] using loc174
  obtain ⟨s184,eq181⟩ : ∃ t, t = step i181 s181 := ⟨_,rfl⟩
  obtain ⟨H184,set181,keep181⟩ := i181Write H181 eq181
  obtain ⟨s189,eq184⟩ : ∃ t, t = step i184 s184 := ⟨_,rfl⟩
  obtain ⟨H189,set184,keep184⟩ := i184Write H184 eq184
  obtain ⟨s192,eq189⟩ : ∃ t, t = step i189 s189 := ⟨_,rfl⟩
  obtain ⟨H192,set189,keep189⟩ := i189Write H189 eq189
  obtain ⟨s197,eq192⟩ : ∃ t, t = step i192 s192 := ⟨_,rfl⟩
  obtain ⟨H197,regs192⟩ := again ha H192 eq192
  have ptr : s197.regs.get .r8 = addr (payloadBase m a) := by
    rw [regs192,keep189 .r8 (by decide),keep184 .r8 (by decide),set181,
      keep174 .rsi (by decide),body,set174,load174,BitVec.add_comm,← BitVec.ofNat_add];rfl
  have zero : s197.regs.get .r9 = 0 := by rw [regs192,set189]
  have one : s197.regs.get .rax = 1 := by rw [regs192,keep189 .rax (by decide),set184];rfl
  have rest := sweep he ha 1 ((e.base+addr 164,i164) :: (e.base+addr 167,i167) :: if payloadFold m a = 0 then
      (e.base+addr 169,i169) :: (e.base+addr 172,i172) :: (e.base+addr 197,zeroStatus) :: (e.base+addr 199,i199) :: outputLog e else (e.base+addr 201,i201) :: outputLog e)
    (outputData e a) (payloadBase m a) 0 (pspan he) s197 H197 ptr zero one (payloadExit he ha hh)
  have run192 := prepend ha H192 (loaded ha H192) (op := i192) rfl (by change 192 + 5 ≤ 212;decide) eq192 rfl rfl rfl (items := []) rfl rest
  have run189 := prepend ha H189 (loaded ha H189) (op := i189) rfl (by change 189 + 3 ≤ 212;decide) eq189 rfl rfl rfl (items := []) rfl run192
  have run184 := prepend ha H184 (loaded ha H184) (op := i184) rfl (by change 184 + 5 ≤ 212;decide) eq184 rfl rfl rfl (items := []) rfl run189
  have run181 := prepend ha H181 (loaded ha H181) (op := i181) rfl (by change 181 + 3 ≤ 212;decide) eq181 rfl rfl rfl (items := []) rfl run184
  have run174 := prepend ha H174 (loaded ha H174) (op := (i174 a.preset)) rfl (by change 174 + 7 ≤ 212;decide) eq174 rfl rfl rfl obs174 run181
  exact run174

private theorem headerExit {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s164 : Cpu) (H164 : At e s164 164 e.cpu.mem)
    (md : s164.regs.get .rax = 0) (acc : s164.regs.get .r9 = headerFold m a) :
    Runs e m a s164 ((e.base+addr 164,i164) :: (e.base+addr 167,i167) :: if headerFold m a = 0 then
      (e.base+addr 169,i169) :: (e.base+addr 172,i172) :: secondLog e m a else (e.base+addr 201,i201) :: outputLog e)
      (if headerFold m a = 0 then secondData e m a else outputData e a) := by
  obtain ⟨s167,eq164⟩ : ∃ t, t = step i164 s164 := ⟨_,rfl⟩
  obtain ⟨H167,regs164,flags164⟩ := i164Write H164 eq164
  obtain ⟨s169,eq167⟩ : ∃ t, t = step i167 s167 := ⟨_,rfl⟩
  obtain ⟨H169,regs167⟩ := jump167 ha H167 eq167 (headerFold m a ≠ 0) (by
    rw [flags164,testNZ,acc])
  have mode : s169.regs.get .rax = 0 := by rw [regs167,regs164,md]
  by_cases h : headerFold m a = 0
  case neg =>
    rw [ite_eq_left h] at H169
    simp only [ite_eq_right h]
    obtain ⟨s206,eq201⟩ : ∃ t, t = step i201 s169 := ⟨_,rfl⟩
    obtain ⟨H206,set201,_⟩ := i201Write H169 eq201
    have rest := prepend ha H169 (loaded ha H169) (op := i201) rfl (by decide) eq201 rfl rfl rfl (items := []) rfl (writeFlag he ha H206 1 (by decide) set201 (by rw [equation he,ite_eq_right h]))
    have run167 := prepend ha H167 (loaded ha H167) (op := i167) rfl (by change 167 + 2 ≤ 212;decide) eq167 rfl rfl rfl (items := []) rfl rest
    have run164 := prepend ha H164 (loaded ha H164) (op := i164) rfl (by change 164 + 3 ≤ 212;decide) eq164 rfl rfl rfl (items := []) rfl run167
    exact run164
  rw [ite_eq_right (fun hn => hn h)] at H169
  simp only [ite_eq_left h]
  obtain ⟨s172,eq169⟩ : ∃ t, t = step i169 s169 := ⟨_,rfl⟩
  obtain ⟨H172,regs169,flags169⟩ := i169Write H169 eq169
  obtain ⟨s174,eq172⟩ : ∃ t, t = step i172 s172 := ⟨_,rfl⟩
  obtain ⟨H174,regs172⟩ := jump172 ha H172 eq172 ((0 : Val) ≠ 0) (by
    rw [flags169,testNZ,mode])
  rw [ite_eq_right (by decide)] at H174
  have rest := second he ha h H174
  have run172 := prepend ha H172 (loaded ha H172) (op := i172) rfl (by change 172 + 2 ≤ 212;decide) eq172 rfl rfl rfl (items := []) rfl rest
  have run169 := prepend ha H169 (loaded ha H169) (op := i169) rfl (by change 169 + 3 ≤ 212;decide) eq169 rfl rfl rfl (items := []) rfl run172
  have run167 := prepend ha H167 (loaded ha H167) (op := i167) rfl (by change 167 + 2 ≤ 212;decide) eq167 rfl rfl rfl (items := []) rfl run169
  have run164 := prepend ha H164 (loaded ha H164) (op := i164) rfl (by change 164 + 3 ≤ 212;decide) eq164 rfl rfl rfl (items := []) rfl run167
  exact run164
theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  let s0 := e.cpu
  have state : s0.regs.get .rdi = addr a.state := ha.2.argValues 0 (by simp [argsList])
  obtain ⟨s7,eq0⟩ : ∃ t, t = step (i0 a.preset) s0 := ⟨_,rfl⟩
  obtain ⟨H7,set0,keep0⟩ := i0Write a.preset H0 eq0
  have loc0 : s0.regs.get .rdi + addr (headerPart a.preset) = addr (a.state+headerPart a.preset) := by
    rw [state,← BitVec.ofNat_add] <;> rfl
  have load0 : s0.mem.readSize .q (s0.regs.get .rdi + addr (headerPart a.preset)) = addr (u64At m (a.state+headerPart a.preset)) := by
    rw [loc0,H0.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.state+headerPart a.preset) 8 by
      exact fits he (hptr he))
  have obs0 : accessOf (i0 a.preset) s0 = [⟨false,addr (a.state+headerPart a.preset),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset] <;> simpa [addr] using loc0
  obtain ⟨s10,eq7⟩ : ∃ t, t = step i7 s7 := ⟨_,rfl⟩
  obtain ⟨H10,set7,keep7⟩ := i7Write H7 eq7
  obtain ⟨s12,eq10⟩ : ∃ t, t = step zeroStatus s10 := ⟨_,rfl⟩
  obtain ⟨H12,set10,keep10⟩ := i113Write H10 eq10
  have ptr : s12.regs.get .r8 = addr (hbase m a) := by
    rw [keep10 .r8 (by decide),set7,keep0 .rdi (by decide),state,set0,load0,BitVec.add_comm,← BitVec.ofNat_add];rfl
  obtain ⟨s19,eq12⟩ : ∃ t, t = step i12 s12 := ⟨_,rfl⟩
  obtain ⟨H19,set12,keep12⟩ := i12Write H12 eq12
  have loc12 : s12.regs.get .r8 + addr 528 = addr (hbase m a+528) := by
    rw [ptr,← BitVec.ofNat_add] <;> rfl
  have load12 : s12.mem.readSize .q (s12.regs.get .r8 + addr 528) = addr (u64At m (hbase m a+528)) := by
    rw [loc12,H12.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (hbase m a+528) 8 by
      exact fits he ((hspan he).sub (by omega) (by omega)))
  have obs12 : accessOf i12 s12 = [⟨false,addr (hbase m a+528),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i12,Ea.addr,Ea.offset] <;> simpa [addr] using loc12
  obtain ⟨s26,eq19⟩ : ∃ t, t = step i19 s19 := ⟨_,rfl⟩
  obtain ⟨H26,set19,keep19⟩ := i19Write H19 eq19
  have loc19 : s19.regs.get .r8 + addr 544 = addr (hbase m a+544) := by
    rw [keep12 .r8 (by decide), ptr,← BitVec.ofNat_add] <;> rfl
  have load19 : s19.mem.readSize .q (s19.regs.get .r8 + addr 544) = addr (u64At m (hbase m a+544)) := by
    rw [loc19,H19.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (hbase m a+544) 8 by
      exact fits he ((hspan he).sub (by omega) (by omega)))
  have obs19 : accessOf i19 s19 = [⟨false,addr (hbase m a+544),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i19,Ea.addr,Ea.offset] <;> simpa [addr] using loc19
  obtain ⟨s33,eq26⟩ : ∃ t, t = step i26 s26 := ⟨_,rfl⟩
  obtain ⟨H33,set26,keep26⟩ := i26Write H26 eq26
  have loc26 : s26.regs.get .r8 + addr 552 = addr (hbase m a+552) := by
    rw [keep19 .r8 (by decide), keep12 .r8 (by decide), ptr,← BitVec.ofNat_add] <;> rfl
  have load26 : s26.mem.readSize .q (s26.regs.get .r8 + addr 552) = addr (u64At m (hbase m a+552)) := by
    rw [loc26,H26.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (hbase m a+552) 8 by
      exact fits he ((hspan he).sub (by omega) (by omega)))
  have obs26 : accessOf i26 s26 = [⟨false,addr (hbase m a+552),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i26,Ea.addr,Ea.offset] <;> simpa [addr] using loc26
  have init : s33.regs.get .r9 = seed m (hbase m a) := by
    rw [set26,load26,set19,load19,set12,load12];rfl
  have rest := sweep he ha 0 ((e.base+addr 164,i164) :: (e.base+addr 167,i167) :: if headerFold m a = 0 then
      (e.base+addr 169,i169) :: (e.base+addr 172,i172) :: secondLog e m a else (e.base+addr 201,i201) :: outputLog e)
    (if headerFold m a = 0 then secondData e m a else outputData e a) (hbase m a)
    (seed m (hbase m a)) ((hspan he).sub (by omega) (by omega)) s33 H33
    (by rw [keep26 .r8 (by decide), keep19 .r8 (by decide), keep12 .r8 (by decide), ptr]) init (by rw [keep26 .rax (by decide), keep19 .rax (by decide), keep12 .rax (by decide), set10]) (headerExit he ha)
  have run26 := prepend ha H26 (loaded ha H26) (op := i26) rfl (by change 26 + 7 ≤ 212;decide) eq26 rfl rfl rfl obs26 rest
  have run19 := prepend ha H19 (loaded ha H19) (op := i19) rfl (by change 19 + 7 ≤ 212;decide) eq19 rfl rfl rfl obs19 run26
  have run12 := prepend ha H12 (loaded ha H12) (op := i12) rfl (by change 12 + 7 ≤ 212;decide) eq12 rfl rfl rfl obs12 run19
  have run10 := prepend ha H10 (loaded ha H10) (op := zeroStatus) rfl (by change 10 + 2 ≤ 212;decide) eq10 rfl rfl rfl (items := []) rfl run12
  have run7 := prepend ha H7 (loaded ha H7) (op := i7) rfl (by change 7 + 3 ≤ 212;decide) eq7 rfl rfl rfl (items := []) rfl run10
  have run0 := prepend ha H0 (loaded ha H0) (op := (i0 a.preset)) rfl (by change 0 + 7 ≤ 212;decide) eq0 rfl rfl rfl obs0 run7
  exact run0
private theorem fieldWithin {p n off i : Nat} (hf : Fits p n) (ho : off + 8 ≤ n) (hi : i < 8) :
    Within p n (addr (p + off) + addr i) := by
  have hin : off + i < n := by omega
  simpa only [← BitVec.ofNat_add, Nat.add_assoc] using within_of_add hf hin

def okAccess (e : Env) (a : Args) (x : DataAccess) : Prop :=
    x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ (∃ d, d+8 ≤ 8 ∧ x = ⟨true,addr (a.out+d),8⟩) ∨
      (∃ p, Inside a p 8 ∧ x = ⟨false,addr p,8⟩)

private def Good (e : Env) (a : Args) (xs : List DataAccess) := ∀ x ∈ xs, okAccess e a x

private theorem Good.read {e : Env} {a : Args} {xs : List DataAccess} {p : Nat}
    (h : Good e a xs) (ok : Inside a p 8) : Good e a (⟨false,addr p,8⟩::xs) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hx
  · exact Or.inr (Or.inr ⟨p,ok,rfl⟩)
  · exact h x hx

private theorem loopGood {e : Env} {a : Args} {tail : List DataAccess}
    (ht : Good e a tail) (b n : Nat) (hs : Inside a b (8+8*n)) : Good e a (loopData b tail n) := by
  induction n generalizing b with
  | zero => exact ht
  | succ n ih =>
    rw [loopData]
    exact (ih (b+8) (hs.sub (by omega) (by omega))).read (hs.sub (by omega) (by omega))

private theorem suffixGood {e : Env} {a : Args} {tail : List DataAccess}
    (ht : Good e a tail) {b : Nat} (hs : Inside a b 544) : Good e a (suffixData b tail) := by
  have r := loopGood ht b 50 (hs.sub (by omega) (by omega))
  unfold suffixData
  exact (((((((((((((((r.read
    (hs.sub (by omega) (by omega) : Inside a (b+536) 8)).read
    (hs.sub (by omega) (by omega) : Inside a (b+520) 8)).read
    (hs.sub (by omega) (by omega) : Inside a (b+512) 8)).read
    (hs.sub (by omega) (by omega) : Inside a (b+504) 8)).read
    (hs.sub (by omega) (by omega) : Inside a (b+496) 8)).read
    (hs.sub (by omega) (by omega) : Inside a (b+488) 8)).read
    (hs.sub (by omega) (by omega) : Inside a (b+480) 8)).read
    (hs.sub (by omega) (by omega) : Inside a (b+472) 8)).read
    (hs.sub (by omega) (by omega) : Inside a (b+464) 8)).read
    (hs.sub (by omega) (by omega) : Inside a (b+456) 8)).read
    (hs.sub (by omega) (by omega) : Inside a (b+440) 8)).read
    (hs.sub (by omega) (by omega) : Inside a (b+432) 8)).read
    (hs.sub (by omega) (by omega) : Inside a (b+424) 8)).read
    (hs.sub (by omega) (by omega) : Inside a (b+416) 8)).read
    (hs.sub (by omega) (by omega) : Inside a (b+408) 8))

theorem allowed (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    Good e a (accesses e m a) := by
  have out : Good e a (outputData e a) := by
    intro x hx
    simp only [outputData,returnData,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact Or.inr (Or.inl ⟨0,by decide,rfl⟩)
    · exact Or.inl rfl
  have endh : Good e a (if headerFold m a = 0 then secondData e m a else outputData e a) := by
    split
    · exact (suffixGood out (pspan he)).read (pptr he)
    · exact out
  have r := suffixGood endh (b := hbase m a) ((hspan he).sub (by omega) (by omega))
  exact (((r.read
    ((hspan he).sub (by omega) (by omega) : Inside a (hbase m a+552) 8)).read
    ((hspan he).sub (by omega) (by omega) : Inside a (hbase m a+544) 8)).read
    ((hspan he).sub (by omega) (by omega) : Inside a (hbase m a+528) 8)).read (hptr he)
private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e a.preset) (he : Entry m a) (hacc : accessList obs = accesses e m a)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then contract.writable m a q else contract.readable m a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hraw := (List.mem_filter.mp hx).1
  clear hx hq


  rcases allowed e m a he x hraw with rfl | ⟨d,fit,rfl⟩ | ⟨d,fit,rfl⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact (fieldWithin he.outFits fit (List.mem_range.mp hj))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact fit.read he (List.mem_range.mp hj)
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
  have len (tail : Log) (n : Nat) : (loopLog e tail n).length = tail.length + 4*n := by
    induction n with
    | zero => simp [loopLog]
    | succ n ih => simp only [loopLog,List.length_cons,ih];omega
  constructor
  · by_cases h : headerFold m a = 0 <;> by_cases p : payloadFold m a = 0 <;>
      simp only [trace,h,p,ite_true,ite_false,suffixLog,secondLog,len,outputLog,List.length_cons,
        List.length_nil,stepBound] <;> decide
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
    fun q hq _ _ => hs.2 q hq, fun _ _ hh => hh.elim, fun _ => rfl, ?_, Nat.le_of_eq hh, hlen,rfl⟩,habi.1⟩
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
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a := by
  obtain ⟨h,p,u,v⟩ := same he hm
  have loop (l : Log) (n : Nat) : loopLog e₁ l n = loopLog e₂ l n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [loopLog,ih,hp.1]
  simp only [trace,accesses,secondLog,secondData,suffixLog,h,p,u,v,loop,outputLog,outputData,
    returnData,hp.1,hp.2.2.2.2.2.1,and_self]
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

abbrev ControlTrace : Prop := Lantern.Reference.ExecutionEnabled.ControlTrace machine controlExecution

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
  let args : Args := ⟨⟨.minimal, 0x20038, 0x30000, 0x2a98⟩, 0x28000, 0x3b8⟩
  let mem : Mem := {bytes := [(0x20038,152),
    (0x20039,42),
    (0x22890,104),
    (0x22891,40),
    (0x22898,1),
    (0x228a0,48),
    (0x228a1,2),
    (0x22a60,48),
    (0x22a61,2),
    (0x28000,184),
    (0x28001,3),
    (0x28188,152),
    (0x28189,1),
    (0x28190,1),
    (0x28198,32),
    (0x28199,2)] ++ (mkCodeMem base (imageBytes .minimal)).bytes}
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((Regs.set default .rdi (addr args.state)).set .rsi (addr args.body)).set .rdx
      (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .minimal).size, fetchAt (imageBytes .minimal) (instrAt .minimal) base, bytesLoaded (imageBytes .minimal) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (decide +kernel)
  have hload : bytesLoaded (imageBytes .minimal) base mem := by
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
      · change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
        rw [bodySize]; bv_omega
      · change ¬(Within 0x20038 0x2a98 p ∨ Within 0x28000 0x3b8 p)
        unfold Within
        omega
      · change ¬Within 0x30000 8 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
      rw [bodySize]; bv_omega

end Lantern.Proofs.X86_64.lantern_is_execution_enabled

namespace Lantern.X86_64.lantern_is_execution_enabled

abbrev machine := Lantern.Proofs.X86_64.lantern_is_execution_enabled.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_is_execution_enabled.stepBound

theorem equal : Lantern.Reference.ExecutionEnabled.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_is_execution_enabled.equal

theorem publicTrace : Lantern.Reference.ExecutionEnabled.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_is_execution_enabled.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ExecutionEnabled.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_is_execution_enabled.nonVacuity

theorem controlTrace : Lantern.Proofs.X86_64.lantern_is_execution_enabled.ControlTrace :=
  Lantern.Proofs.X86_64.lantern_is_execution_enabled.controlTrace

end Lantern.X86_64.lantern_is_execution_enabled
