import LanternProofs.X86_64.lantern_db_size.Execution
import LanternProofs.GetCheckpointBlock
import LanternModels.X86_64.lantern_get_checkpoint_blockImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.Proofs.X86_64.lantern_get_checkpoint_block

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.GetCheckpointBlock Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000


def imageBytes (p : Shape) := match p with
  | .mainnet => lantern_get_checkpoint_block.bytes0
  | .mainnetG => lantern_get_checkpoint_block.bytes0
  | .minimal => lantern_get_checkpoint_block.bytes1
  | .minimalG => lantern_get_checkpoint_block.bytes1


abbrev stepBound (_m : Memory) (a : Args) : Nat := 24*a.size+22

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev contract := spec

def amount (p : Shape) : Nat := if p.bytes = 576 then 5 else 3

theorem amountEq (a : Args) : amount a.shape = ComputeStartSlotAtEpoch.log2SlotsPerEpoch a.preset := by
  unfold amount
  rw [shapeBytes]
  cases a.preset <;> rfl

private def i0 : Instr := ⟨.mov .q (.reg .r9) (.mem { base := some .rdx }), 3⟩
private def i3 : Instr := ⟨.mov .q (.reg .rax) (.reg .r9), 3⟩
private def i6 (p : Shape) : Instr := ⟨.shift .shl .q (.reg .r9) (.imm8 (BitVec.ofNat 8 (amount p))), 4⟩
private def i10 (p : Shape) : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 (BitVec.ofNat 8 (64 - amount p))), 4⟩
private def i14 : Instr := ⟨.jcc .ne 111, 2⟩
private def i16 : Instr := ⟨.mov .q (.reg .r10) (.mem { base := some .rdi, disp := 264 }), 7⟩
private def i23 : Instr := ⟨.bin .add .q (.reg .r10) (.reg .rdi), 3⟩
private def i26 : Instr := ⟨.mov .q (.reg .r11) (.reg .rsi), 3⟩
private def i29 : Instr := ⟨.mov .q (.reg .rsi) (.mem { base := some .rdi, disp := 272 }), 7⟩
private def i36 : Instr := ⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩
private def i39 : Instr := ⟨.jcc .e 80, 2⟩
private def i41 : Instr := ⟨.un .dec .q (.reg .rsi), 3⟩
private def i44 (p : Shape) : Instr := ⟨.imulr .q .r8 (.reg .rsi) (some (addr p.bytes)), 7⟩
private def i51 : Instr := ⟨.bin .add .q (.reg .r8) (.reg .r10), 3⟩
private def i54 : Instr := ⟨.mov .q (.reg .rdx) (.mem { base := some .r8, disp := 0 }), 3⟩
private def i57 : Instr := ⟨.bin .xor .q (.reg .rdx) (.mem { base := some .r11, disp := 0 }), 3⟩
private def i60 : Instr := ⟨.mov .q (.reg .rdi) (.mem { base := some .r8, disp := 8 }), 4⟩
private def i64 : Instr := ⟨.bin .xor .q (.reg .rdi) (.mem { base := some .r11, disp := 8 }), 4⟩
private def i68 : Instr := ⟨.bin .or .q (.reg .rdx) (.reg .rdi), 3⟩
private def i71 : Instr := ⟨.mov .q (.reg .rdi) (.mem { base := some .r8, disp := 16 }), 4⟩
private def i75 : Instr := ⟨.bin .xor .q (.reg .rdi) (.mem { base := some .r11, disp := 16 }), 4⟩
private def i79 : Instr := ⟨.bin .or .q (.reg .rdx) (.reg .rdi), 3⟩
private def i82 : Instr := ⟨.mov .q (.reg .rdi) (.mem { base := some .r8, disp := 24 }), 4⟩
private def i86 : Instr := ⟨.bin .xor .q (.reg .rdi) (.mem { base := some .r11, disp := 24 }), 4⟩
private def i90 : Instr := ⟨.bin .or .q (.reg .rdx) (.reg .rdi), 3⟩
private def i93 : Instr := ⟨.jcc .ne (-59), 2⟩
private def i95 (p : Shape) : Instr := ⟨.imulr .q .r8 (.reg .rsi) (some (addr p.bytes)), 7⟩
private def i102 : Instr := ⟨.bin .add .q (.reg .r8) (.reg .r10), 3⟩
private def i105 : Instr := ⟨.bin .cmp .q (.mem { base := some .r8, disp := 64 }) (.reg .r9), 4⟩
private def i109 : Instr := ⟨.jcc .be (22), 2⟩
private def i111 : Instr := ⟨.mov .q (.reg .rsi) (.mem { base := some .r8, disp := 80 }), 4⟩
private def i115 : Instr := ⟨.bin .cmp .q (.reg .rsi) (.imm (-1)), 4⟩
private def i119 : Instr := ⟨.jcc .ne (-26), 2⟩
private def i121 : Instr := ⟨.mov .d (.reg .rax) (.imm (33)), 5⟩
private def i127 : Instr := ⟨.mov .d (.reg .rax) (.imm (4)), 5⟩
private def i133 : Instr := ⟨.mov .q (.reg .rsi) (.mem { base := some .r8, disp := 0 }), 3⟩
private def i136 : Instr := ⟨.mov .q (.reg .rdi) (.mem { base := some .r8, disp := 8 }), 4⟩
private def i140 : Instr := ⟨.mov .q (.reg .rdx) (.mem { base := some .r8, disp := 16 }), 4⟩
private def i144 : Instr := ⟨.mov .q (.reg .r9) (.mem { base := some .r8, disp := 24 }), 4⟩
private def i148 : Instr := ⟨.mov .q (.mem { base := some .rcx, disp := 0 }) (.reg .rsi), 3⟩
private def i151 : Instr := ⟨.mov .q (.mem { base := some .rcx, disp := 8 }) (.reg .rdi), 4⟩
private def i155 : Instr := ⟨.mov .q (.mem { base := some .rcx, disp := 16 }) (.reg .rdx), 4⟩
private def i159 : Instr := ⟨.mov .q (.mem { base := some .rcx, disp := 24 }) (.reg .r9), 4⟩

def program (p : Shape) : List (Nat × Instr × List UInt8) :=
  [(0, i0, [0x4c, 0x8b, 0x0a]),
   (3, i3, [0x4c, 0x89, 0xc8]),
   (6, (i6 p), if p.bytes = 576 then [0x49, 0xc1, 0xe1, 0x05] else [0x49, 0xc1, 0xe1, 0x03]),
   (10, (i10 p), if p.bytes = 576 then [0x48, 0xc1, 0xe8, 0x3b] else [0x48, 0xc1, 0xe8, 0x3d]),
   (14, i14, [0x75, 0x6f]),
   (16, i16, [0x4c, 0x8b, 0x97, 0x08, 0x01, 0x00, 0x00]),
   (23, i23, [0x49, 0x01, 0xfa]),
   (26, i26, [0x49, 0x89, 0xf3]),
   (29, i29, [0x48, 0x8b, 0xb7, 0x10, 0x01, 0x00, 0x00]),
   (36, i36, [0x48, 0x85, 0xf6]),
   (39, i39, [0x74, 0x50]),
   (41, i41, [0x48, 0xff, 0xce]),
   (44, (i44 p), if p.bytes = 576 then [0x4c, 0x69, 0xc6, 0x40, 0x02, 0x00, 0x00] else [0x4c, 0x69, 0xc6, 0x48, 0x01, 0x00, 0x00]),
   (51, i51, [0x4d, 0x01, 0xd0]),
   (54, i54, [0x49, 0x8b, 0x10]),
   (57, i57, [0x49, 0x33, 0x13]),
   (60, i60, [0x49, 0x8b, 0x78, 0x08]),
   (64, i64, [0x49, 0x33, 0x7b, 0x08]),
   (68, i68, [0x48, 0x09, 0xfa]),
   (71, i71, [0x49, 0x8b, 0x78, 0x10]),
   (75, i75, [0x49, 0x33, 0x7b, 0x10]),
   (79, i79, [0x48, 0x09, 0xfa]),
   (82, i82, [0x49, 0x8b, 0x78, 0x18]),
   (86, i86, [0x49, 0x33, 0x7b, 0x18]),
   (90, i90, [0x48, 0x09, 0xfa]),
   (93, i93, [0x75, 0xc5]),
   (95, (i95 p), if p.bytes = 576 then [0x4c, 0x69, 0xc6, 0x40, 0x02, 0x00, 0x00] else [0x4c, 0x69, 0xc6, 0x48, 0x01, 0x00, 0x00]),
   (102, i102, [0x4d, 0x01, 0xd0]),
   (105, i105, [0x4d, 0x39, 0x48, 0x40]),
   (109, i109, [0x76, 0x16]),
   (111, i111, [0x49, 0x8b, 0x70, 0x50]),
   (115, i115, [0x48, 0x83, 0xfe, 0xff]),
   (119, i119, [0x75, 0xe6]),
   (121, i121, [0xb8, 0x21, 0x00, 0x00, 0x00]),
   (126, returnInstr, [0xc3]),
   (127, i127, [0xb8, 0x04, 0x00, 0x00, 0x00]),
   (132, returnInstr, [0xc3]),
   (133, i133, [0x49, 0x8b, 0x30]),
   (136, i136, [0x49, 0x8b, 0x78, 0x08]),
   (140, i140, [0x49, 0x8b, 0x50, 0x10]),
   (144, i144, [0x4d, 0x8b, 0x48, 0x18]),
   (148, i148, [0x48, 0x89, 0x31]),
   (151, i151, [0x48, 0x89, 0x79, 0x08]),
   (155, i155, [0x48, 0x89, 0x51, 0x10]),
   (159, i159, [0x4c, 0x89, 0x49, 0x18]),
   (163, zeroStatus, [0x31, 0xc0]),
   (165, returnInstr, [0xc3])]

theorem encodingMatches (p : Shape) : (program p).flatMap (·.2.2) = (imageBytes p).data.toList := by cases p <;> decide

def instrAt (p : Shape) (offset : Nat) : Option Instr :=
  ((program p).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize (p : Shape) : (imageBytes p).size = 166 := by cases p <;> decide

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (e : Env) (p : Shape) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = (imageBytes p).size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt (imageBytes p) (instrAt p) e.base
  loaded : e.loaded = bytesLoaded (imageBytes p) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image e a.shape ∧ Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m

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
  regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdi → g ≠ .r8 → g ≠ .r10 → g ≠ .rsi → g ≠ .rdx → g ≠ .r11 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdi → g ≠ .r8 → g ≠ .r10 → g ≠ .rsi → g ≠ .rdx → g ≠ .r11 → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd he8 h10 hs hx hy => (regs g hg hc hd he8 h10 hs hx hy).trans (h.regs g hg hc hd he8 h10 hs hx hy),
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
    {p : Shape} (h : Image e p) (hl : bytesLoaded (imageBytes p) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : (instrAt p) off = some i)
    (fits : off + i.len ≤ (imageBytes p).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded (imageBytes p) (instrAt p) e.base s off i hl pc hi fits (by have := bodySize p; omega)

private theorem codeRetAddr (e : Env) {p : Shape} (h : Image e p) (j : Nat) (hj : j < 8) :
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
    bytesLoaded (imageBytes a.shape) e.base s.mem := by
  rw [h.memory, ← ha.1.loaded]
  exact ha.2.loaded

private theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)


private theorem write {a : Args} {e : Env} {m : Memory} (ha : admitted e m a)
    {old : Mem} (codeOK : bytesLoaded (imageBytes a.shape) e.base old) (p v : Nat) (hf : Fits p 8) (hv : v < 2^64)
    (allow : ∀ q, Within p 8 q → Writable a q) :
    let post := old.writeSize .q (addr p) (addr v)
    bytesLoaded (imageBytes a.shape) e.base post ∧ Write old.read p v post.read := by
  intro post
  have outside : ∀ q, ¬Within p 8 q → post.read q = old.read q :=
    writeSize_q_unchanged _ _ _ hf
  refine ⟨⟨codeOK.1,fun j => ⟨(codeOK.2 j).1,?_⟩⟩,
    ⟨⟨hv,(readLE_write8 old p (addr v) hf).trans (Nat.mod_eq_of_lt hv)⟩,outside⟩⟩
  have inCode : Lantern.Proofs.X86_64.Contract.code e (e.base + addr j.val) := by
    unfold Lantern.Proofs.X86_64.Contract.code
    rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have : j.val < (imageBytes a.shape).size := j.isLt; have := bodySize a.shape; omega)]
    exact j.isLt
  rw [outside _ (fun hw => ha.2.dataApart _ (allow _ hw) inCode)]
  exact (codeOK.2 j).2

private theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) (bytes : bytesLoaded (imageBytes a.shape) e.base s.mem)
    {op : Instr} (found : instrAt a.shape i = some op)
    (fits : i + op.len ≤ 166) (ht : t = step op s)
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
    (i : Nat) (op : instrAt a.shape i = some returnInstr) (bound : i+1 ≤ 166)
    (s : Cpu) {mem : Mem} (p : At e s i mem) (bytes : bytesLoaded (imageBytes a.shape) e.base mem)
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

private theorem i16Step {s : Cpu} (h : s.ms = none) :
    X86.step i16 s =
      (s.setReg .q .r10 ((s.mem.readSize .q (s.regs.get .rdi + addr 264)))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i16,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i23Step {s : Cpu} (h : s.ms = none) :
    X86.step i23 s =
      ((s.setFlags (Flags.add .q (s.regs.get .r10) (s.regs.get .rdi) s.flags)).setReg .q .r10 (s.regs.get .r10 + s.regs.get .rdi)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i23,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i102Step {s : Cpu} (h : s.ms = none) :
    X86.step i102 s =
      ((s.setFlags (Flags.add .q (s.regs.get .r8) (s.regs.get .r10) s.flags)).setReg .q .r8 (s.regs.get .r8 + s.regs.get .r10)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i102,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i111Step {s : Cpu} (h : s.ms = none) :
    X86.step i111 s =
      (s.setReg .q .rsi ((s.mem.readSize .q (s.regs.get .r8 + addr 80)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i111,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i121Step {s : Cpu} (h : s.ms = none) :
    X86.step i121 s =
      (s.setReg .d .rax (33#64)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i121,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i163Step {s : Cpu} (h : s.ms = none) :
    X86.step zeroStatus s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,zeroStatus,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i105Step {s : Cpu} (h : s.ms = none) :
    X86.step i105 s =
      (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.get .r8 + addr 64)) (s.regs.get .r9) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i105,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,trunc_q]
  <;> rfl

private theorem i115Step {s : Cpu} (h : s.ms = none) :
    X86.step i115 s =
      (s.setFlags (Flags.sub .q (s.regs.get .rsi) (-1#64) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i115,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,trunc_q]
  <;> rfl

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
private theorem i95Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i95 p) s) :
    At e b (i+7) mem ∧ b.regs.get .r8 = s.regs.get .rsi * addr p.bytes ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i95,step_imulr .q .r8 _ (some (addr p.bytes)) (show Live s from h.live) rfl rfl]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ hg _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Cpu.readOperand,getReg_q,Value.writeView,Regs.get_set_same,mulExact,trunc_q]
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i16Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i16 s) :
    At e b (i+7) mem ∧ b.regs.get .r10 = ((s.mem.readSize .q (s.regs.get .rdi + addr 264))) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i16Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hy
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i23Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i23 s) :
    At e b (i+3) mem ∧ b.regs.get .r10 = (s.regs.get .r10 + s.regs.get .rdi) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i23Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hy
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i102Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i102 s) :
    At e b (i+3) mem ∧ b.regs.get .r8 = (s.regs.get .r8 + s.regs.get .r10) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i102Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hy
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i111Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i111 s) :
    At e b (i+4) mem ∧ b.regs.get .rsi = ((s.mem.readSize .q (s.regs.get .r8 + addr 80))) ∧
      ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  rw [hb,i111Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hy
    cases g <;> first | rfl | exact (hrsi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i121Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i121 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (33#64) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i121Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hy
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i163Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = (0) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i163Step h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hy
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i105Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i105 s) :
    At e b (i+4) mem ∧ Cc.eval .be b.flags = decide ((s.mem.readSize .q (s.regs.get .r8 + addr 64)).toNat ≤ (s.regs.get .r9).toNat) ∧ b.regs = s.regs := by
  rw [hb,i105Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  simp only [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,Flags.fromResult,Value.isZero,
    Flags.subResult,trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp
  bv_omega

private theorem i115Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i115 s) :
    At e b (i+4) mem ∧ Cc.eval .ne b.flags = decide (s.regs.get .rsi ≠ -1#64) ∧ b.regs = s.regs := by
  rw [hb,i115Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  simp only [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,Flags.fromResult,Value.isZero,
    Flags.subResult,trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp
  bv_omega

private theorem jump109 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 109 e.cpu.mem) (ht : t = step i109 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .be s.flags = decide P) :
    At e t (if P then 133 else 111) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 111 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (22) = e.base + addr 133 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (22)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨133,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 133 else e.base+addr 111} := by
    rw [ht,i109,step_jcc .be _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump119 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 119 e.cpu.mem) (ht : t = step i119 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 95 else 121) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 121 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (-26) = e.base + addr 95 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-26)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨95,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 95 else e.base+addr 121} := by
    rw [ht,i119,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


private theorem jump14 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 14 e.cpu.mem) (ht : t = step i14 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 127 else 16) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 16 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (111) = e.base + addr 127 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (111)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨127,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 127 else e.base+addr 16} := by
    rw [ht,i14,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


private theorem jump93 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 93 e.cpu.mem) (ht : t = step i93 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 36 else 95) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 95 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (-59) = e.base + addr 36 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-59)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨36,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 36 else e.base+addr 95} := by
    rw [ht,i93,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


private theorem jump39 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 39 e.cpu.mem) (ht : t = step i39 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .e s.flags = decide P) :
    At e t (if P then 121 else 41) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 41 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (80) = e.base + addr 121 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (80)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨121,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 121 else e.base+addr 41} := by
    rw [ht,i39,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

def returnData (e : Env) : List DataAccess := [⟨false,e.cpu.regs.get .rsp,8⟩]
def errLog33 (e : Env) : Log := [(e.base+addr 121,i121),(e.base+addr 126,returnInstr)]

private theorem err33 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) {b : Cpu} (B : At e b 121 e.cpu.mem) (h : ref m a = (33,none)) :
    Runs e m a b (errLog33 e) (returnData e) := by
  obtain ⟨c,hc⟩ : ∃ c, c = step i121 b := ⟨_,rfl⟩
  obtain ⟨C,v,_⟩ := i121Write B hc
  have last := done he ha 126 rfl (by decide) c C (ha.1.loaded ▸ ha.2.loaded) (by
    rw [v,show e.cpu.mem.read = m from funext ha.2.memory]
    exact postError he h)
  exact prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl (items := []) rfl last

private theorem i127Step {s : Cpu} (h : s.ms = none) :
    X86.step i127 s =
      (s.setReg .d .rax (4#64)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i127,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i127Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i127 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (4#64) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i127Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hrsi hx hy
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

def errLog4 (e : Env) : Log := [(e.base+addr 127,i127),(e.base+addr 132,returnInstr)]

private theorem err4 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) {b : Cpu} (B : At e b 127 e.cpu.mem) (h : ref m a = (4,none)) :
    Runs e m a b (errLog4 e) (returnData e) := by
  obtain ⟨c,hc⟩ : ∃ c, c = step i127 b := ⟨_,rfl⟩
  obtain ⟨C,v,_⟩ := i127Write B hc
  have last := done he ha 132 rfl (by decide) c C (ha.1.loaded ▸ ha.2.loaded) (by
    rw [v,show e.cpu.mem.read = m from funext ha.2.memory]
    exact postError he h)
  exact prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl (items := []) rfl last

open lantern_db_size (put next)
def shifted (s : Cpu) (kind : ShiftKind) (reg : GPR) (count : Nat) (value : Val) : Cpu :=
  next { put s reg value with
    flags := Flags.shiftFlags kind .q (s.regs.get reg) value count
      (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
      (s.oracle.bits (s.oracle.cursor + 2)) s.flags
    oracle := { s.oracle with cursor := s.oracle.cursor + 3 } } 4

theorem scaleStep (p : Shape) (s : Cpu) (h : Live s) :
    step (i6 p) s = shifted s .shl .r9 (amount p) (s.regs.get .r9 <<< amount p) := by
  have hc : Flags.shiftCount .q (BitVec.ofNat 8 (amount p)) = amount p := by cases p <;> decide
  have hn : Flags.shiftCount .q (BitVec.ofNat 8 (amount p)) ≠ 0 := by cases p <;> decide
  rw [i6, step_shift_reg_nonzero .shl .q .r9 _ h hn]
  simp only [hc, getReg_q, trunc_q, Value.writeView]
  rfl

theorem limitStep (p : Shape) (s : Cpu) (h : Live s) :
    step (i10 p) s =
    shifted s .shr .rax (64 - amount p) (s.regs.get .rax >>> (64 - amount p)) := by
  have hc : Flags.shiftCount .q (BitVec.ofNat 8 (64 - amount p)) = 64 - amount p := by cases p <;> decide
  have hn : Flags.shiftCount .q (BitVec.ofNat 8 (64 - amount p)) ≠ 0 := by cases p <;> decide
  rw [i10, step_shift_reg_nonzero .shr .q .rax _ h hn]
  simp only [hc, getReg_q, trunc_q, Value.writeView]
  rfl

theorem limitZF (s : Cpu) (p : Shape) (word : Val) :
    (shifted s .shr .rax (64 - amount p) word).flags.zf = (word == 0) := by
  dsimp only [shifted, Flags.shiftFlags, Flags.fromResult, Value.isZero]
  rw [trunc_q]

private theorem i44Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i44 p) s) :
    At e b (i+7) mem ∧ b.regs.get .r8 = s.regs.get .rsi * addr p.bytes ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i44,step_imulr .q .r8 _ (some (addr p.bytes)) (show Live s from h.live) rfl rfl]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ hg _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Cpu.readOperand,getReg_q,Value.writeView,Regs.get_set_same,mulExact,trunc_q]
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i51Step {s : Cpu} (h : s.ms = none) :
    X86.step i51 s =
      ((s.setFlags (Flags.add .q (s.regs.get .r8) (s.regs.get .r10) s.flags)).setReg .q .r8 (s.regs.get .r8 + s.regs.get .r10)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i51,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i51Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i51 s) :
    At e b (i+3) mem ∧ b.regs.get .r8 = (s.regs.get .r8 + s.regs.get .r10) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i51Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hy
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem setResult {e : Env} {s b : Cpu} {i : Nat} {mem : Mem} {dst : GPR}
    (h : At e s i mem) (n : Nat) (v : Val)
    (notSaved : dst = .rax ∨ dst = .r9 ∨ dst = .rdi ∨ dst = .rsi ∨ dst = .rdx ∨ dst = .r11)
    (base : Cpu) (same : base.regs = s.regs) (live : base.ms = s.ms)
    (hm : base.mem = s.mem) (df : base.flags.df = s.flags.df) (fp : floatingState base = floatingState s)
    (hb : b = (base.setReg .q dst v).setRip (s.rip + addr n)) :
    At e b (i+n) mem ∧ b.regs.get dst = v ∧ ∀ g, g ≠ dst → b.regs.get g = s.regs.get g := by
  rw [hb]
  refine ⟨h.same (len := n) (live.trans h.live) rfl hm ?_ df fp,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hy
    rw [← same]
    rcases notSaved with rfl|rfl|rfl|rfl|rfl|rfl <;> cases g <;> first | rfl | contradiction
  · cases dst <;> rfl
  · intro g hg
    rw [← same]
    rcases notSaved with rfl|rfl|rfl|rfl|rfl|rfl <;> cases g <;> first | rfl | contradiction

private theorem i0Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i0 s) :
    At e b (i+3) mem ∧ b.regs.get .r9 = s.mem.readSize .q (s.regs.get .rdx + addr 0) ∧
      (∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g) := by
  exact setResult (b := b) (dst := .r9) h 3 (s.mem.readSize .q (s.regs.get .rdx + addr 0)) (by decide) s
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)

private theorem i3Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i3 s) :
    At e b (i+3) mem ∧ b.regs.get .rax = s.regs.get .r9 ∧
      (∀ g, g ≠ .rax → b.regs.get g = s.regs.get g) := by
  exact setResult (b := b) (dst := .rax) h 3 (s.regs.get .r9) (by decide) s
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i3,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)

private theorem i26Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i26 s) :
    At e b (i+3) mem ∧ b.regs.get .r11 = s.regs.get .rsi ∧
      (∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g) := by
  exact setResult (b := b) (dst := .r11) h 3 (s.regs.get .rsi) (by decide) s
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i26,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)

private theorem i29Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i29 s) :
    At e b (i+7) mem ∧ b.regs.get .rsi = s.mem.readSize .q (s.regs.get .rdi + addr 272) ∧
      (∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g) := by
  exact setResult (b := b) (dst := .rsi) h 7 (s.mem.readSize .q (s.regs.get .rdi + addr 272)) (by decide) s
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i29,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)

private theorem i54Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i54 s) :
    At e b (i+3) mem ∧ b.regs.get .rdx = s.mem.readSize .q (s.regs.get .r8 + addr 0) ∧
      (∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g) := by
  exact setResult (b := b) (dst := .rdx) h 3 (s.mem.readSize .q (s.regs.get .r8 + addr 0)) (by decide) s
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i54,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)

private theorem i57Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i57 s) :
    At e b (i+3) mem ∧ b.regs.get .rdx = s.regs.get .rdx ^^^ s.mem.readSize .q (s.regs.get .r11 + addr 0) ∧
      (∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g) := by
  exact setResult (b := b) (dst := .rdx) h 3 (s.regs.get .rdx ^^^ s.mem.readSize .q (s.regs.get .r11 + addr 0)) (by decide) (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rdx ^^^ s.mem.readSize .q (s.regs.get .r11 + addr 0)) s.undefBit.1 s.flags))
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i57,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)

private theorem i60Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i60 s) :
    At e b (i+4) mem ∧ b.regs.get .rdi = s.mem.readSize .q (s.regs.get .r8 + addr 8) ∧
      (∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g) := by
  exact setResult (b := b) (dst := .rdi) h 4 (s.mem.readSize .q (s.regs.get .r8 + addr 8)) (by decide) s
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i60,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)

private theorem i64Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i64 s) :
    At e b (i+4) mem ∧ b.regs.get .rdi = s.regs.get .rdi ^^^ s.mem.readSize .q (s.regs.get .r11 + addr 8) ∧
      (∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g) := by
  exact setResult (b := b) (dst := .rdi) h 4 (s.regs.get .rdi ^^^ s.mem.readSize .q (s.regs.get .r11 + addr 8)) (by decide) (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rdi ^^^ s.mem.readSize .q (s.regs.get .r11 + addr 8)) s.undefBit.1 s.flags))
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i64,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)

private theorem i68Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i68 s) :
    At e b (i+3) mem ∧ b.regs.get .rdx = s.regs.get .rdx ||| s.regs.get .rdi ∧
      (∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g) ∧ Cc.eval .e b.flags = (s.regs.get .rdx ||| s.regs.get .rdi == 0) := by
  have fact := setResult (b := b) (dst := .rdx) h 3 (s.regs.get .rdx ||| s.regs.get .rdi) (by decide) (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rdx ||| s.regs.get .rdi) s.undefBit.1 s.flags))
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i68,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)
  refine ⟨fact.1,fact.2.1,fact.2.2,?_⟩
  rw [hb]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  simp [X86.step,i68,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.setFlags,Cpu.setReg,Cpu.setRip,Cc.eval,Flags.logic,
    Flags.fromResult,Value.isZero, trunc_q]

private theorem i71Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i71 s) :
    At e b (i+4) mem ∧ b.regs.get .rdi = s.mem.readSize .q (s.regs.get .r8 + addr 16) ∧
      (∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g) := by
  exact setResult (b := b) (dst := .rdi) h 4 (s.mem.readSize .q (s.regs.get .r8 + addr 16)) (by decide) s
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i71,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)

private theorem i75Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i75 s) :
    At e b (i+4) mem ∧ b.regs.get .rdi = s.regs.get .rdi ^^^ s.mem.readSize .q (s.regs.get .r11 + addr 16) ∧
      (∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g) := by
  exact setResult (b := b) (dst := .rdi) h 4 (s.regs.get .rdi ^^^ s.mem.readSize .q (s.regs.get .r11 + addr 16)) (by decide) (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rdi ^^^ s.mem.readSize .q (s.regs.get .r11 + addr 16)) s.undefBit.1 s.flags))
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i75,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)

private theorem i79Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i79 s) :
    At e b (i+3) mem ∧ b.regs.get .rdx = s.regs.get .rdx ||| s.regs.get .rdi ∧
      (∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g) ∧ Cc.eval .e b.flags = (s.regs.get .rdx ||| s.regs.get .rdi == 0) := by
  have fact := setResult (b := b) (dst := .rdx) h 3 (s.regs.get .rdx ||| s.regs.get .rdi) (by decide) (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rdx ||| s.regs.get .rdi) s.undefBit.1 s.flags))
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i79,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)
  refine ⟨fact.1,fact.2.1,fact.2.2,?_⟩
  rw [hb]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  simp [X86.step,i79,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.setFlags,Cpu.setReg,Cpu.setRip,Cc.eval,Flags.logic,
    Flags.fromResult,Value.isZero, trunc_q]

private theorem i82Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i82 s) :
    At e b (i+4) mem ∧ b.regs.get .rdi = s.mem.readSize .q (s.regs.get .r8 + addr 24) ∧
      (∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g) := by
  exact setResult (b := b) (dst := .rdi) h 4 (s.mem.readSize .q (s.regs.get .r8 + addr 24)) (by decide) s
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i82,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)

private theorem i86Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i86 s) :
    At e b (i+4) mem ∧ b.regs.get .rdi = s.regs.get .rdi ^^^ s.mem.readSize .q (s.regs.get .r11 + addr 24) ∧
      (∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g) := by
  exact setResult (b := b) (dst := .rdi) h 4 (s.regs.get .rdi ^^^ s.mem.readSize .q (s.regs.get .r11 + addr 24)) (by decide) (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rdi ^^^ s.mem.readSize .q (s.regs.get .r11 + addr 24)) s.undefBit.1 s.flags))
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i86,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)

private theorem i90Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i90 s) :
    At e b (i+3) mem ∧ b.regs.get .rdx = s.regs.get .rdx ||| s.regs.get .rdi ∧
      (∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g) ∧ Cc.eval .e b.flags = (s.regs.get .rdx ||| s.regs.get .rdi == 0) := by
  have fact := setResult (b := b) (dst := .rdx) h 3 (s.regs.get .rdx ||| s.regs.get .rdi) (by decide) (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rdx ||| s.regs.get .rdi) s.undefBit.1 s.flags))
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i90,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)
  refine ⟨fact.1,fact.2.1,fact.2.2,?_⟩
  rw [hb]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  simp [X86.step,i90,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.setFlags,Cpu.setReg,Cpu.setRip,Cc.eval,Flags.logic,
    Flags.fromResult,Value.isZero, trunc_q]

private theorem i133Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i133 s) :
    At e b (i+3) mem ∧ b.regs.get .rsi = s.mem.readSize .q (s.regs.get .r8 + addr 0) ∧
      (∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g) := by
  exact setResult (b := b) (dst := .rsi) h 3 (s.mem.readSize .q (s.regs.get .r8 + addr 0)) (by decide) s
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i133,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)

private theorem i136Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i136 s) :
    At e b (i+4) mem ∧ b.regs.get .rdi = s.mem.readSize .q (s.regs.get .r8 + addr 8) ∧
      (∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g) := by
  exact setResult (b := b) (dst := .rdi) h 4 (s.mem.readSize .q (s.regs.get .r8 + addr 8)) (by decide) s
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i136,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)

private theorem i140Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i140 s) :
    At e b (i+4) mem ∧ b.regs.get .rdx = s.mem.readSize .q (s.regs.get .r8 + addr 16) ∧
      (∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g) := by
  exact setResult (b := b) (dst := .rdx) h 4 (s.mem.readSize .q (s.regs.get .r8 + addr 16)) (by decide) s
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i140,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)

private theorem i144Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i144 s) :
    At e b (i+4) mem ∧ b.regs.get .r9 = s.mem.readSize .q (s.regs.get .r8 + addr 24) ∧
      (∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g) := by
  exact setResult (b := b) (dst := .r9) h 4 (s.mem.readSize .q (s.regs.get .r8 + addr 24)) (by decide) s
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i144,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)

private theorem i6Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i6 p) s) :
    At e b (i+4) mem ∧ b.regs.get .r9 = s.regs.get .r9 <<< amount p ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,scaleStep p _ h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hy
    cases g <;> first | rfl | contradiction
  · intro g hg; cases g <;> first | rfl | contradiction

private theorem i10Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i10 p) s) :
    At e b (i+4) mem ∧ b.regs.get .rax = s.regs.get .rax >>> (64 - amount p) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,limitStep p _ h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hy
    cases g <;> first | rfl | contradiction
  · intro g hg; cases g <;> first | rfl | contradiction



private theorem i36Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i36 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ Cc.eval .e b.flags = decide (s.regs.get .rsi = 0) := by
  rw [hb,i36,step_test_reg_reg .q .rsi .rsi h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,?_⟩
  simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,getReg_q,trunc_q]
  apply Bool.eq_iff_iff.mpr; simp

private theorem i41Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i41 s) :
    At e b (i+3) mem ∧ b.regs.get .rsi = s.regs.get .rsi - 1 ∧
      ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  rw [hb,i41,step_dec_reg .q .rsi h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hy
    cases g <;> first | rfl | contradiction
  · simp [Flags.subResult,getReg_q,Value.writeView]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

def finishLog (e : Env) : Log :=
  [(e.base+addr 133,i133),
   (e.base+addr 136,i136),
   (e.base+addr 140,i140),
   (e.base+addr 144,i144),
   (e.base+addr 148,i148),
   (e.base+addr 151,i151),
   (e.base+addr 155,i155),
   (e.base+addr 159,i159),
   (e.base+addr 163,zeroStatus),
   (e.base+addr 165,returnInstr)]


def exitData (e : Env) (a : Args) (i : Nat) : List DataAccess :=
  [⟨false,addr (row a i),8⟩,⟨false,addr (row a i+8),8⟩,
   ⟨false,addr (row a i+16),8⟩,⟨false,addr (row a i+24),8⟩,
   ⟨true,addr a.out,8⟩,⟨true,addr (a.out+8),8⟩,
   ⟨true,addr (a.out+16),8⟩,⟨true,addr (a.out+24),8⟩,⟨false,e.cpu.regs.get .rsp,8⟩]

private theorem i148Step {s : Cpu} (h : s.ms = none) :
    X86.step i148 s = (s.writeMem .q (s.regs.get .rcx + addr 0) (s.regs.get .rsi)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i148,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i151Step {s : Cpu} (h : s.ms = none) :
    X86.step i151 s = (s.writeMem .q (s.regs.get .rcx + addr 8) (s.regs.get .rdi)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i151,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i155Step {s : Cpu} (h : s.ms = none) :
    X86.step i155 s = (s.writeMem .q (s.regs.get .rcx + addr 16) (s.regs.get .rdx)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i155,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i159Step {s : Cpu} (h : s.ms = none) :
    X86.step i159 s = (s.writeMem .q (s.regs.get .rcx + addr 24) (s.regs.get .r9)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i159,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl


private theorem finishExit {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {s133 : Cpu} (H133 : At e s133 133 e.cpu.mem) (i : Nat) (live : i < a.size)
    (ptr : s133.regs.get .r8 = addr (row a i)) (_zero : s133.regs.get .rax = 0)
    (hit : ref m a = (0,some i)) : Runs e m a s133 (finishLog e) (exitData e a i) := by
  have fit := bounds he live
  have outFit := he.outFits
  unfold Fits at outFit
  obtain ⟨s136,eq133⟩ : ∃ b, b = step i133 s133 := ⟨_,rfl⟩
  obtain ⟨H136,set133,keep133⟩ := i133Write H133 eq133
  have loc133 : s133.regs.get .r8 + addr 0 = addr (row a i+0) := by
    rw [ptr,← BitVec.ofNat_add]
  have load133 : s133.mem.readSize .q (s133.regs.get .r8 + addr 0) = addr (u64At m (row a i+0)) := by
    rw [loc133,H133.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (row a i+0) 8 by
      have hf := he.storeFit;unfold Fits at hf ⊢;unfold row;omega)
  have obs133 : accessOf i133 s133 = [⟨false,addr (row a i+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i133,Ea.addr,Ea.offset] <;> simpa [addr] using loc133
  obtain ⟨s140,eq136⟩ : ∃ b, b = step i136 s136 := ⟨_,rfl⟩
  obtain ⟨H140,set136,keep136⟩ := i136Write H136 eq136
  have loc136 : s136.regs.get .r8 + addr 8 = addr (row a i+8) := by
    rw [keep133 .r8 (by decide),ptr,← BitVec.ofNat_add]
  have load136 : s136.mem.readSize .q (s136.regs.get .r8 + addr 8) = addr (u64At m (row a i+8)) := by
    rw [loc136,H136.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (row a i+8) 8 by
      have hf := he.storeFit;unfold Fits at hf ⊢;unfold row;omega)
  have obs136 : accessOf i136 s136 = [⟨false,addr (row a i+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i136,Ea.addr,Ea.offset] <;> simpa [addr] using loc136
  obtain ⟨s144,eq140⟩ : ∃ b, b = step i140 s140 := ⟨_,rfl⟩
  obtain ⟨H144,set140,keep140⟩ := i140Write H140 eq140
  have loc140 : s140.regs.get .r8 + addr 16 = addr (row a i+16) := by
    rw [keep136 .r8 (by decide),keep133 .r8 (by decide),ptr,← BitVec.ofNat_add]
  have load140 : s140.mem.readSize .q (s140.regs.get .r8 + addr 16) = addr (u64At m (row a i+16)) := by
    rw [loc140,H140.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (row a i+16) 8 by
      have hf := he.storeFit;unfold Fits at hf ⊢;unfold row;omega)
  have obs140 : accessOf i140 s140 = [⟨false,addr (row a i+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i140,Ea.addr,Ea.offset] <;> simpa [addr] using loc140
  obtain ⟨s148,eq144⟩ : ∃ b, b = step i144 s144 := ⟨_,rfl⟩
  obtain ⟨H148,set144,keep144⟩ := i144Write H144 eq144
  have loc144 : s144.regs.get .r8 + addr 24 = addr (row a i+24) := by
    rw [keep140 .r8 (by decide),keep136 .r8 (by decide),keep133 .r8 (by decide),ptr,← BitVec.ofNat_add]
  have load144 : s144.mem.readSize .q (s144.regs.get .r8 + addr 24) = addr (u64At m (row a i+24)) := by
    rw [loc144,H144.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (row a i+24) 8 by
      have hf := he.storeFit;unfold Fits at hf ⊢;unfold row;omega)
  have obs144 : accessOf i144 s144 = [⟨false,addr (row a i+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i144,Ea.addr,Ea.offset] <;> simpa [addr] using loc144

  have img148 : bytesLoaded (imageBytes a.shape) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  obtain ⟨s151,eq148⟩ : ∃ b, b = step i148 s148 := ⟨_,rfl⟩
  have out148 : s148.regs.get .rcx = addr a.out :=
    (H148.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.argValues 3 (by simp [argsList]))
  have regs148 : s151.regs = s148.regs := by rw [eq148,i148Step H148.live]; rfl
  have value148 : s148.regs.get .rsi = addr (u64At m (row a i+0)) := by
    rw [keep144 .rsi (by decide),keep140 .rsi (by decide),keep136 .rsi (by decide),set133,load133]
  let mem151 := e.cpu.mem.writeSize .q (addr (a.out+0)) (addr (u64At m (row a i+0)))
  have H151 : At e s151 151 mem151 := by
    rw [eq148,i148Step H148.live,out148,value148,← BitVec.ofNat_add]
    exact ⟨H148.live,by rw [Cpu.setRip_rip,H148.pc,BitVec.add_assoc];rfl,
      by change s148.mem.writeSize _ _ _ = _;rw [H148.memory] <;> rfl,H148.regs,H148.direction,H148.fp⟩
  obtain ⟨img151,w0⟩ := write ha (old := e.cpu.mem) img148 (a.out+0) (u64At m (row a i+0))
    (by unfold Fits;omega) (SeenSize.u64At_lt ..) (by unfold Writable Within;intros;omega)
  have obs148 : accessOf i148 s148 = [⟨true,addr (a.out+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i148,Ea.addr,Ea.offset,out148,addr,BitVec.ofNat_add]
  obtain ⟨s155,eq151⟩ : ∃ b, b = step i151 s151 := ⟨_,rfl⟩
  have out151 : s151.regs.get .rcx = addr a.out :=
    (H151.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.argValues 3 (by simp [argsList]))
  have regs151 : s155.regs = s151.regs := by rw [eq151,i151Step H151.live]; rfl
  have value151 : s151.regs.get .rdi = addr (u64At m (row a i+8)) := by
    rw [regs148,keep144 .rdi (by decide),keep140 .rdi (by decide),set136,load136]
  let mem155 := mem151.writeSize .q (addr (a.out+8)) (addr (u64At m (row a i+8)))
  have H155 : At e s155 155 mem155 := by
    rw [eq151,i151Step H151.live,out151,value151,← BitVec.ofNat_add]
    exact ⟨H151.live,by rw [Cpu.setRip_rip,H151.pc,BitVec.add_assoc];rfl,
      by change s151.mem.writeSize _ _ _ = _;rw [H151.memory] <;> rfl,H151.regs,H151.direction,H151.fp⟩
  obtain ⟨img155,w1⟩ := write ha (old := mem151) img151 (a.out+8) (u64At m (row a i+8))
    (by unfold Fits;omega) (SeenSize.u64At_lt ..) (by unfold Writable Within;intros;omega)
  have obs151 : accessOf i151 s151 = [⟨true,addr (a.out+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i151,Ea.addr,Ea.offset,out151,addr,BitVec.ofNat_add]
  obtain ⟨s159,eq155⟩ : ∃ b, b = step i155 s155 := ⟨_,rfl⟩
  have out155 : s155.regs.get .rcx = addr a.out :=
    (H155.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.argValues 3 (by simp [argsList]))
  have regs155 : s159.regs = s155.regs := by rw [eq155,i155Step H155.live]; rfl
  have value155 : s155.regs.get .rdx = addr (u64At m (row a i+16)) := by
    rw [regs151,regs148,keep144 .rdx (by decide),set140,load140]
  let mem159 := mem155.writeSize .q (addr (a.out+16)) (addr (u64At m (row a i+16)))
  have H159 : At e s159 159 mem159 := by
    rw [eq155,i155Step H155.live,out155,value155,← BitVec.ofNat_add]
    exact ⟨H155.live,by rw [Cpu.setRip_rip,H155.pc,BitVec.add_assoc];rfl,
      by change s155.mem.writeSize _ _ _ = _;rw [H155.memory] <;> rfl,H155.regs,H155.direction,H155.fp⟩
  obtain ⟨img159,w2⟩ := write ha (old := mem155) img155 (a.out+16) (u64At m (row a i+16))
    (by unfold Fits;omega) (SeenSize.u64At_lt ..) (by unfold Writable Within;intros;omega)
  have obs155 : accessOf i155 s155 = [⟨true,addr (a.out+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i155,Ea.addr,Ea.offset,out155,addr,BitVec.ofNat_add]
  obtain ⟨s163,eq159⟩ : ∃ b, b = step i159 s159 := ⟨_,rfl⟩
  have out159 : s159.regs.get .rcx = addr a.out :=
    (H159.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.argValues 3 (by simp [argsList]))
  have regs159 : s163.regs = s159.regs := by rw [eq159,i159Step H159.live]; rfl
  have value159 : s159.regs.get .r9 = addr (u64At m (row a i+24)) := by
    rw [regs155,regs151,regs148,set144,load144]
  let mem163 := mem159.writeSize .q (addr (a.out+24)) (addr (u64At m (row a i+24)))
  have H163 : At e s163 163 mem163 := by
    rw [eq159,i159Step H159.live,out159,value159,← BitVec.ofNat_add]
    exact ⟨H159.live,by rw [Cpu.setRip_rip,H159.pc,BitVec.add_assoc];rfl,
      by change s159.mem.writeSize _ _ _ = _;rw [H159.memory] <;> rfl,H159.regs,H159.direction,H159.fp⟩
  obtain ⟨img163,w3⟩ := write ha (old := mem159) img159 (a.out+24) (u64At m (row a i+24))
    (by unfold Fits;omega) (SeenSize.u64At_lt ..) (by unfold Writable Within;intros;omega)
  have obs159 : accessOf i159 s159 = [⟨true,addr (a.out+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i159,Ea.addr,Ea.offset,out159,addr,BitVec.ofNat_add]

  obtain ⟨s165,eq163⟩ : ∃ b, b = step zeroStatus s163 := ⟨_,rfl⟩
  obtain ⟨F,v,_⟩ := i163Write H163 eq163
  have last := done he ha 165 rfl (by decide) s165 F img163 (by
    rw [v]
    rw [show e.cpu.mem.read = m from funext ha.2.memory] at w0
    exact postHit he hit w0 w1 w2 w3)
  have run163 := prepend ha H163 (H163.memory.symm ▸ img163) (op := zeroStatus) rfl (by change 163 + 2 ≤ 166; decide) eq163 rfl rfl rfl (items := []) rfl last
  have run159 := prepend ha H159 (H159.memory.symm ▸ img159) (op := i159) rfl (by change 159 + 4 ≤ 166; decide) eq159 rfl rfl rfl obs159 run163
  have run155 := prepend ha H155 (H155.memory.symm ▸ img155) (op := i155) rfl (by change 155 + 4 ≤ 166; decide) eq155 rfl rfl rfl obs155 run159
  have run151 := prepend ha H151 (H151.memory.symm ▸ img151) (op := i151) rfl (by change 151 + 4 ≤ 166; decide) eq151 rfl rfl rfl obs151 run155
  have run148 := prepend ha H148 (H148.memory.symm ▸ img148) (op := i148) rfl (by change 148 + 3 ≤ 166; decide) eq148 rfl rfl rfl obs148 run151
  have run144 := prepend ha H144 (loaded ha H144) (op := i144) rfl (by change 144 + 4 ≤ 166; decide) eq144 rfl rfl rfl obs144 run148
  have run140 := prepend ha H140 (loaded ha H140) (op := i140) rfl (by change 140 + 4 ≤ 166; decide) eq140 rfl rfl rfl obs140 run144
  have run136 := prepend ha H136 (loaded ha H136) (op := i136) rfl (by change 136 + 4 ≤ 166; decide) eq136 rfl rfl rfl obs136 run140
  have run133 := prepend ha H133 (loaded ha H133) (op := i133) rfl (by change 133 + 3 ≤ 166; decide) eq133 rfl rfl rfl obs133 run136
  exact run133

def pathRest (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : Log) :=
  (e.base+addr 111,i111) :: (e.base+addr 115,i115) :: (e.base+addr 119,i119) ::
      (if parent m a i = missing then errLog33 e else tail)

def path (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → Log
  | 0, _ => []
  | fuel+1, i => (e.base+addr 95,(i95 a.shape)) :: (e.base+addr 102,i102) :: (e.base+addr 105,i105) ::
      (e.base+addr 109,i109) :: (if height m a i ≤ scaled m a then finishLog e
      else pathRest e m a i (path e m a fuel (parent m a i)))


def itemsRest (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List DataAccess) :=
  ⟨false,addr (row a i+80),8⟩ :: (if parent m a i = missing then returnData e else tail)

def items (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List DataAccess
  | 0, _ => []
  | fuel+1, i => ⟨false,addr (row a i+64),8⟩ :: (if height m a i ≤ scaled m a then exitData e a i
      else itemsRest e m a i (items e m a fuel (parent m a i)))


private theorem word (m : Lantern.Reference.Memory) (p : Nat) :
    (addr (u64At m p)).toNat = u64At m p := Nat.mod_eq_of_lt (SeenSize.u64At_lt ..)

private theorem parentEq (m : Lantern.Reference.Memory) (a : Args) (i : Nat) :
    addr (parent m a i) = -1#64 ↔ parent m a i = missing := by
  rw [← BitVec.toNat_inj,parent,word]
  rfl

private theorem rowAddr (a : Args) (i : Nat) :
    addr (a.store + start) + addr i * addr a.shape.bytes = addr (row a i) := by
  rw [shapeBytes,← BitVec.ofNat_mul,← BitVec.ofNat_add,row,offset,Nat.add_assoc]



private def Chain (e : Env) (m : Memory) (a : Args) (fuel i : Nat) :=
  ∀ {s : Cpu}, At e s 95 e.cpu.mem →
    s.regs.get .rsi = addr i → s.regs.get .rax = 0 →
    s.regs.get .r9 = addr (scaled m a) → s.regs.get .r10 = addr (a.store+start) →
    Runs e m a s (path e m a fuel i) (items e m a fuel i)

private theorem descend {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (fuel i : Nat) (live : i < a.size)
    (go : parent m a i ≠ missing → Chain e m a fuel (parent m a i))
    (bad : parent m a i = missing → ref m a = (33,none))
    {s111 : Cpu} (H111 : At e s111 111 e.cpu.mem) (ptr : s111.regs.get .r8 = addr (row a i))
    (slot : s111.regs.get .r9 = addr (scaled m a)) (base : s111.regs.get .r10 = addr (a.store+start))
    (zero : s111.regs.get .rax = 0) :
    Runs e m a s111 (pathRest e m a i (path e m a fuel (parent m a i)))
      (itemsRest e m a i (items e m a fuel (parent m a i))) := by
  have fit := bounds he live
  unfold pathRest itemsRest
  obtain ⟨s115,eq111⟩ : ∃ b, b = step i111 s111 := ⟨_,rfl⟩
  obtain ⟨H115,set111,keep111⟩ := i111Write H111 eq111
  have loc111 : s111.regs.get .r8 + addr 80 = addr (row a i+80) := by
    rw [ptr,← BitVec.ofNat_add]
  have load111 : s111.mem.readSize .q (s111.regs.get .r8 + addr 80) = addr (u64At m (row a i+80)) := by
    rw [loc111,H111.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (row a i+80) 8 by
      have hf := he.storeFit;unfold Fits at hf ⊢;unfold row;omega)
  have obs111 : accessOf i111 s111 = [⟨false,addr (row a i+80),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i111,Ea.addr,Ea.offset]
    simpa [addr] using loc111
  have val111 : s115.regs.get .rsi = addr (parent m a i) := by
    rw [set111,load111] <;> rfl
  obtain ⟨s119,eq115⟩ : ∃ b, b = step i115 s115 := ⟨_,rfl⟩
  obtain ⟨H119,set115,regs115⟩ := i115Write H115 eq115
  obtain ⟨s121,eq119⟩ : ∃ b, b = step i119 s119 := ⟨_,rfl⟩
  obtain ⟨H121,regs119⟩ := jump119 ha H119 eq119 (parent m a i ≠ missing) (by
    rw [set115,val111];simp only [ne_eq,parentEq])
  by_cases lost : parent m a i = missing
  case pos =>
    rw [ite_eq_right (fun h => h lost)] at H121
    simp only [ite_eq_left lost]
    have rest := err33 he ha H121 (bad lost)
    have run119 := prepend ha H119 (loaded ha H119) (op := i119) rfl (by change 119 + 2 ≤ 166; decide) eq119 rfl rfl rfl (items := []) rfl rest
    have run115 := prepend ha H115 (loaded ha H115) (op := i115) rfl (by change 115 + 4 ≤ 166; decide) eq115 rfl rfl rfl (items := []) rfl run119
    have run111 := prepend ha H111 (loaded ha H111) (op := i111) rfl (by change 111 + 4 ≤ 166; decide) eq111 rfl rfl rfl obs111 run115
    exact run111

  rw [ite_eq_left lost] at H121
  simp only [ite_eq_right lost]
  have rest := go lost H121
      (by rw [regs119,regs115,val111] <;> rfl) (by rw [regs119,regs115,keep111 .rax (by decide),zero] <;> rfl)
      (by rw [regs119,regs115,keep111 .r9 (by decide),slot] <;> rfl) (by rw [regs119,regs115,keep111 .r10 (by decide),base] <;> rfl)
  have run119 := prepend ha H119 (loaded ha H119) (op := i119) rfl (by change 119 + 2 ≤ 166; decide) eq119 rfl rfl rfl (items := []) rfl rest
  have run115 := prepend ha H115 (loaded ha H115) (op := i115) rfl (by change 115 + 4 ≤ 166; decide) eq115 rfl rfl rfl (items := []) rfl run119
  have run111 := prepend ha H111 (loaded ha H111) (op := i111) rfl (by change 111 + 4 ≤ 166; decide) eq111 rfl rfl rfl obs111 run115
  exact run111

private theorem inspect {e : Env} {m : Memory} {a : Args} (ok : high m a = 0) (he : Entry m a) (ha : admitted e m a) (fuel i : Nat) (live : i < a.size)
    (correct : answer m a = walk m a (fuel+1) i)
    (go : ¬ height m a i ≤ scaled m a → parent m a i ≠ missing → Chain e m a fuel (parent m a i)) :
    Chain e m a (fuel+1) i := by
  intro s95 H95 idx status slot base
  have fit := bounds he live
  rw [walk] at correct
  rw [path,items]
  obtain ⟨s102,eq95⟩ : ∃ b, b = step (i95 a.shape) s95 := ⟨_,rfl⟩
  obtain ⟨H102,set95,keep95⟩ := i95Write a.shape H95 eq95
  have val95 : s102.regs.get .r8 = addr i * addr a.shape.bytes := by
    rw [set95,idx] <;> rfl
  obtain ⟨s105,eq102⟩ : ∃ b, b = step i102 s102 := ⟨_,rfl⟩
  obtain ⟨H105,set102,keep102⟩ := i102Write H102 eq102
  have val102 : s105.regs.get .r8 = addr (row a i) := by
    rw [set102,val95,keep95 .r10 (by decide),base,BitVec.add_comm,rowAddr] <;> rfl
  obtain ⟨s109,eq105⟩ : ∃ b, b = step i105 s105 := ⟨_,rfl⟩
  obtain ⟨H109,set105,regs105⟩ := i105Write H105 eq105
  have loc105 : s105.regs.get .r8 + addr 64 = addr (row a i+64) := by
    rw [val102,← BitVec.ofNat_add]
  have load105 : s105.mem.readSize .q (s105.regs.get .r8 + addr 64) = addr (u64At m (row a i+64)) := by
    rw [loc105,H105.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (row a i+64) 8 by
      have hf := he.storeFit;unfold Fits at hf ⊢;unfold row;omega)
  have obs105 : accessOf i105 s105 = [⟨false,addr (row a i+64),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i105,Ea.addr,Ea.offset]
    simpa [addr] using loc105
  obtain ⟨s111,eq109⟩ : ∃ b, b = step i109 s109 := ⟨_,rfl⟩
  obtain ⟨H111,regs109⟩ := jump109 ha H109 eq109 (height m a i ≤ scaled m a) (by
    rw [set105,load105,keep102 .r9 (by decide),keep95 .r9 (by decide),slot,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (CheckpointBlock.lowLt ok)];rfl)
  by_cases stop : height m a i ≤ scaled m a
  case pos =>
    rw [ite_eq_left stop] at H111
    simp only [ite_eq_left stop] at correct ⊢
    have rest := finishExit he ha H111 i live (by rw [regs109,regs105,val102])
      (by rw [regs109,regs105,keep102 .rax (by decide),keep95 .rax (by decide),status])
      (by rw [success ok,correct])
    have run109 := prepend ha H109 (loaded ha H109) (op := i109) rfl (by change 109 + 2 ≤ 166; decide) eq109 rfl rfl rfl (items := []) rfl rest
    have run105 := prepend ha H105 (loaded ha H105) (op := i105) rfl (by change 105 + 4 ≤ 166; decide) eq105 rfl rfl rfl obs105 run109
    have run102 := prepend ha H102 (loaded ha H102) (op := i102) rfl (by change 102 + 3 ≤ 166; decide) eq102 rfl rfl rfl (items := []) rfl run105
    have run95 := prepend ha H95 (loaded ha H95) (op := (i95 a.shape)) rfl (by change 95 + 7 ≤ 166; decide) eq95 rfl rfl rfl (items := []) rfl run102
    exact run95

  rw [ite_eq_right stop] at H111
  simp only [ite_eq_right stop] at correct ⊢
  have rest := descend he ha fuel i live (go stop) (fun h => by rw [success ok,correct,ite_eq_left h]) H111
      (by rw [regs109,regs105,val102] <;> rfl) (by rw [regs109,regs105,keep102 .r9 (by decide),keep95 .r9 (by decide),slot] <;> rfl) (by rw [regs109,regs105,keep102 .r10 (by decide),keep95 .r10 (by decide),base] <;> rfl)
      (by rw [regs109,regs105,keep102 .rax (by decide),keep95 .rax (by decide),status])
  have run109 := prepend ha H109 (loaded ha H109) (op := i109) rfl (by change 109 + 2 ≤ 166; decide) eq109 rfl rfl rfl (items := []) rfl rest
  have run105 := prepend ha H105 (loaded ha H105) (op := i105) rfl (by change 105 + 4 ≤ 166; decide) eq105 rfl rfl rfl obs105 run109
  have run102 := prepend ha H102 (loaded ha H102) (op := i102) rfl (by change 102 + 3 ≤ 166; decide) eq102 rfl rfl rfl (items := []) rfl run105
  have run95 := prepend ha H95 (loaded ha H95) (op := (i95 a.shape)) rfl (by change 95 + 7 ≤ 166; decide) eq95 rfl rfl rfl (items := []) rfl run102
  exact run95

private theorem loop {e : Env} {m : Memory} {a : Args} (ok : high m a = 0) (he : Entry m a) (ha : admitted e m a) (fuel i : Nat) (live : i < a.size) (enough : i < fuel)
    (correct : answer m a = walk m a fuel i) :
    Chain e m a fuel i := by
  induction fuel generalizing i with
  | zero => omega
  | succ fuel ih =>
    apply inspect ok he ha fuel i live correct
    intro stop present
    have lt := (he.order i live).resolve_left present
    intro s hs
    exact ih (parent m a i) (by omega) (by omega) (by rw [correct,walk,ite_eq_right stop,ite_eq_right present]) hs


def scanTail (e : Env) (a : Args) (tail : Log) :=
  (e.base+addr 36,i36) ::
    (e.base+addr 39,i39) ::
    (e.base+addr 41,i41) ::
    (e.base+addr 44,(i44 a.shape)) ::
    (e.base+addr 51,i51) ::
    (e.base+addr 54,i54) ::
    (e.base+addr 57,i57) ::
    (e.base+addr 60,i60) ::
    (e.base+addr 64,i64) ::
    (e.base+addr 68,i68) ::
    (e.base+addr 71,i71) ::
    (e.base+addr 75,i75) ::
    (e.base+addr 79,i79) ::
    (e.base+addr 82,i82) ::
    (e.base+addr 86,i86) ::
    (e.base+addr 90,i90) ::
    (e.base+addr 93,i93) :: tail

def scan (e : Env) (m : Memory) (a : Args) : Nat → Log
  | 0 => (e.base+addr 36,i36) :: (e.base+addr 39,i39) :: errLog33 e
  | i+1 => scanTail e a (if mask m a i = 0 then path e m a a.size i else scan e m a i)

def scanReads (a : Args) (i : Nat) (tail : List DataAccess) :=
  ⟨false,addr (row a i+0),8⟩ ::
    ⟨false,addr (a.node+0),8⟩ ::
    ⟨false,addr (row a i+8),8⟩ ::
    ⟨false,addr (a.node+8),8⟩ ::
    ⟨false,addr (row a i+16),8⟩ ::
    ⟨false,addr (a.node+16),8⟩ ::
    ⟨false,addr (row a i+24),8⟩ ::
    ⟨false,addr (a.node+24),8⟩ :: tail

def scans (e : Env) (m : Memory) (a : Args) : Nat → List DataAccess
  | 0 => returnData e
  | i+1 => scanReads a i (if mask m a i = 0 then items e m a a.size i else scans e m a i)

def trace (e : Env) (m : Memory) (a : Args) :=
  (e.base+addr 0,i0) :: (e.base+addr 3,i3) :: (e.base+addr 6,i6 a.shape) ::
    (e.base+addr 10,i10 a.shape) :: (e.base+addr 14,i14) ::
    (if high m a ≠ 0 then errLog4 e else
      (e.base+addr 16,i16) :: (e.base+addr 23,i23) :: (e.base+addr 26,i26) ::
      (e.base+addr 29,i29) :: scan e m a a.size)

def accesses (e : Env) (m : Memory) (a : Args) :=
  ⟨false,addr a.slot,8⟩ :: (if high m a ≠ 0 then returnData e else
    ⟨false,addr (a.store+264),8⟩ :: ⟨false,addr (a.store+272),8⟩ :: scans e m a a.size)


private def Prefix (e : Env) (m : Memory) (a : Args) (n : Nat) :=
  ∀ {s : Cpu}, At e s 36 e.cpu.mem →
    s.regs.get .rsi = addr n → s.regs.get .rax = 0 → s.regs.get .r11 = addr a.node →
    s.regs.get .r9 = addr (scaled m a) → s.regs.get .r10 = addr (a.store+start) →
    Runs e m a s (scan e m a n) (scans e m a n)

private theorem checkRow {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (ok : high m a = 0) (i : Nat) (live : i < a.size)
    (yes : mask m a i = 0 → answer m a = walk m a a.size i)
    (no : mask m a i ≠ 0 → Prefix e m a i) : Prefix e m a (i+1) := by
  intro s36 H36 count zero key slot base
  have fit := bounds he live
  have nz : s36.regs.get .rsi ≠ 0 := by
    rw [count,ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt live (sizeBound he))]
    simp
  obtain ⟨s39,eq36⟩ : ∃ b, b = step i36 s36 := ⟨_,rfl⟩
  obtain ⟨H39,regs36,test⟩ := i36Write H36 eq36
  obtain ⟨s41,eq39⟩ : ∃ b, b = step i39 s39 := ⟨_,rfl⟩
  obtain ⟨H41,regs39⟩ := jump39 ha H39 eq39 _ test
  rw [ite_eq_right nz] at H41
  obtain ⟨s44,eq41⟩ : ∃ b, b = step i41 s41 := ⟨_,rfl⟩
  obtain ⟨H44,set41,keep41⟩ := i41Write H41 eq41

  have idx : s44.regs.get .rsi = addr i := by
    rw [set41,regs39,regs36,count]
    simp [addr,BitVec.ofNat_add]
    bv_omega
  obtain ⟨s51,eq44⟩ : ∃ b, b = step (i44 a.shape) s44 := ⟨_,rfl⟩
  obtain ⟨H51,set44,keep44⟩ := i44Write a.shape H44 eq44
  obtain ⟨s54,eq51⟩ : ∃ b, b = step i51 s51 := ⟨_,rfl⟩
  obtain ⟨H54,set51,keep51⟩ := i51Write H51 eq51

  have ptr : s54.regs.get .r8 = addr (row a i) := by
    rw [set51,set44,idx,keep44 .r10 (by decide),keep41 .r10 (by decide),regs39,regs36,base,BitVec.add_comm,rowAddr]
  have cp : s54.regs.get .r11 = addr a.node := by
    rw [keep51 .r11 (by decide),keep44 .r11 (by decide),keep41 .r11 (by decide),regs39,regs36,key]
  obtain ⟨s57,eq54⟩ : ∃ b, b = step i54 s54 := ⟨_,rfl⟩
  obtain ⟨H57,set54,keep54⟩ := i54Write H54 eq54
  have loc54 : s54.regs.get .r8 + addr 0 = addr (row a i+0) := by
    rw [ptr,← BitVec.ofNat_add]
  have load54 : s54.mem.readSize .q (s54.regs.get .r8 + addr 0) = addr (u64At m (row a i+0)) := by
    rw [loc54,H54.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (row a i+0) 8 by
      have hf := he.storeFit;unfold Fits at hf ⊢;unfold row;omega)
  have obs54 : accessOf i54 s54 = [⟨false,addr (row a i+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i54,Ea.addr,Ea.offset] <;> simpa [addr] using loc54
  obtain ⟨s60,eq57⟩ : ∃ b, b = step i57 s57 := ⟨_,rfl⟩
  obtain ⟨H60,set57,keep57⟩ := i57Write H57 eq57
  have loc57 : s57.regs.get .r11 + addr 0 = addr (a.node+0) := by
    rw [keep54 .r11 (by decide),cp,← BitVec.ofNat_add]
  have load57 : s57.mem.readSize .q (s57.regs.get .r11 + addr 0) = addr (u64At m (a.node+0)) := by
    rw [loc57,H57.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.node+0) 8 by
      have hf := he.nodeFit;unfold Fits at hf ⊢;omega)
  have obs57 : accessOf i57 s57 = [⟨false,addr (a.node+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i57,Ea.addr,Ea.offset] <;> simpa [addr] using loc57
  have v57 : s60.regs.get .rdx = diff m a i 0 := by
    rw [set57,set54,load54,load57]; rfl
  obtain ⟨s64,eq60⟩ : ∃ b, b = step i60 s60 := ⟨_,rfl⟩
  obtain ⟨H64,set60,keep60⟩ := i60Write H60 eq60
  have loc60 : s60.regs.get .r8 + addr 8 = addr (row a i+8) := by
    rw [keep57 .r8 (by decide),keep54 .r8 (by decide),ptr,← BitVec.ofNat_add]
  have load60 : s60.mem.readSize .q (s60.regs.get .r8 + addr 8) = addr (u64At m (row a i+8)) := by
    rw [loc60,H60.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (row a i+8) 8 by
      have hf := he.storeFit;unfold Fits at hf ⊢;unfold row;omega)
  have obs60 : accessOf i60 s60 = [⟨false,addr (row a i+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i60,Ea.addr,Ea.offset] <;> simpa [addr] using loc60
  obtain ⟨s68,eq64⟩ : ∃ b, b = step i64 s64 := ⟨_,rfl⟩
  obtain ⟨H68,set64,keep64⟩ := i64Write H64 eq64
  have loc64 : s64.regs.get .r11 + addr 8 = addr (a.node+8) := by
    rw [keep60 .r11 (by decide),keep57 .r11 (by decide),keep54 .r11 (by decide),cp,← BitVec.ofNat_add]
  have load64 : s64.mem.readSize .q (s64.regs.get .r11 + addr 8) = addr (u64At m (a.node+8)) := by
    rw [loc64,H64.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.node+8) 8 by
      have hf := he.nodeFit;unfold Fits at hf ⊢;omega)
  have obs64 : accessOf i64 s64 = [⟨false,addr (a.node+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i64,Ea.addr,Ea.offset] <;> simpa [addr] using loc64
  have v64 : s68.regs.get .rdi = diff m a i 8 := by
    rw [set64,set60,load60,load64]; rfl
  obtain ⟨s71,eq68⟩ : ∃ b, b = step i68 s68 := ⟨_,rfl⟩
  obtain ⟨H71,set68,keep68,flag68⟩ := i68Write H68 eq68
  have v68 : s71.regs.get .rdx = diff m a i 0 ||| diff m a i 8 := by
    rw [set68,keep64 .rdx (by decide),keep60 .rdx (by decide),v57,v64]
  obtain ⟨s75,eq71⟩ : ∃ b, b = step i71 s71 := ⟨_,rfl⟩
  obtain ⟨H75,set71,keep71⟩ := i71Write H71 eq71
  have loc71 : s71.regs.get .r8 + addr 16 = addr (row a i+16) := by
    rw [keep68 .r8 (by decide),keep64 .r8 (by decide),keep60 .r8 (by decide),keep57 .r8 (by decide),keep54 .r8 (by decide),ptr,← BitVec.ofNat_add]
  have load71 : s71.mem.readSize .q (s71.regs.get .r8 + addr 16) = addr (u64At m (row a i+16)) := by
    rw [loc71,H71.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (row a i+16) 8 by
      have hf := he.storeFit;unfold Fits at hf ⊢;unfold row;omega)
  have obs71 : accessOf i71 s71 = [⟨false,addr (row a i+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i71,Ea.addr,Ea.offset] <;> simpa [addr] using loc71
  obtain ⟨s79,eq75⟩ : ∃ b, b = step i75 s75 := ⟨_,rfl⟩
  obtain ⟨H79,set75,keep75⟩ := i75Write H75 eq75
  have loc75 : s75.regs.get .r11 + addr 16 = addr (a.node+16) := by
    rw [keep71 .r11 (by decide),keep68 .r11 (by decide),keep64 .r11 (by decide),keep60 .r11 (by decide),keep57 .r11 (by decide),keep54 .r11 (by decide),cp,← BitVec.ofNat_add]
  have load75 : s75.mem.readSize .q (s75.regs.get .r11 + addr 16) = addr (u64At m (a.node+16)) := by
    rw [loc75,H75.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.node+16) 8 by
      have hf := he.nodeFit;unfold Fits at hf ⊢;omega)
  have obs75 : accessOf i75 s75 = [⟨false,addr (a.node+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i75,Ea.addr,Ea.offset] <;> simpa [addr] using loc75
  have v75 : s79.regs.get .rdi = diff m a i 16 := by
    rw [set75,set71,load71,load75]; rfl
  obtain ⟨s82,eq79⟩ : ∃ b, b = step i79 s79 := ⟨_,rfl⟩
  obtain ⟨H82,set79,keep79,flag79⟩ := i79Write H79 eq79
  have v79 : s82.regs.get .rdx = diff m a i 0 ||| diff m a i 8 ||| diff m a i 16 := by
    rw [set79,keep75 .rdx (by decide),keep71 .rdx (by decide),v68,v75]
  obtain ⟨s86,eq82⟩ : ∃ b, b = step i82 s82 := ⟨_,rfl⟩
  obtain ⟨H86,set82,keep82⟩ := i82Write H82 eq82
  have loc82 : s82.regs.get .r8 + addr 24 = addr (row a i+24) := by
    rw [keep79 .r8 (by decide),keep75 .r8 (by decide),keep71 .r8 (by decide),keep68 .r8 (by decide),keep64 .r8 (by decide),keep60 .r8 (by decide),keep57 .r8 (by decide),keep54 .r8 (by decide),ptr,← BitVec.ofNat_add]
  have load82 : s82.mem.readSize .q (s82.regs.get .r8 + addr 24) = addr (u64At m (row a i+24)) := by
    rw [loc82,H82.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (row a i+24) 8 by
      have hf := he.storeFit;unfold Fits at hf ⊢;unfold row;omega)
  have obs82 : accessOf i82 s82 = [⟨false,addr (row a i+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i82,Ea.addr,Ea.offset] <;> simpa [addr] using loc82
  obtain ⟨s90,eq86⟩ : ∃ b, b = step i86 s86 := ⟨_,rfl⟩
  obtain ⟨H90,set86,keep86⟩ := i86Write H86 eq86
  have loc86 : s86.regs.get .r11 + addr 24 = addr (a.node+24) := by
    rw [keep82 .r11 (by decide),keep79 .r11 (by decide),keep75 .r11 (by decide),keep71 .r11 (by decide),keep68 .r11 (by decide),keep64 .r11 (by decide),keep60 .r11 (by decide),keep57 .r11 (by decide),keep54 .r11 (by decide),cp,← BitVec.ofNat_add]
  have load86 : s86.mem.readSize .q (s86.regs.get .r11 + addr 24) = addr (u64At m (a.node+24)) := by
    rw [loc86,H86.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.node+24) 8 by
      have hf := he.nodeFit;unfold Fits at hf ⊢;omega)
  have obs86 : accessOf i86 s86 = [⟨false,addr (a.node+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i86,Ea.addr,Ea.offset] <;> simpa [addr] using loc86
  have v86 : s90.regs.get .rdi = diff m a i 24 := by
    rw [set86,set82,load82,load86]; rfl
  obtain ⟨s93,eq90⟩ : ∃ b, b = step i90 s90 := ⟨_,rfl⟩
  obtain ⟨H93,set90,keep90,flag90⟩ := i90Write H90 eq90
  have v90 : s93.regs.get .rdx = diff m a i 0 ||| diff m a i 8 ||| diff m a i 16 ||| diff m a i 24 := by
    rw [set90,keep86 .rdx (by decide),keep82 .rdx (by decide),v79,v86]

  obtain ⟨s95,eq93⟩ : ∃ b, b = step i93 s93 := ⟨_,rfl⟩
  have eq : Cc.eval .e s93.flags = (mask m a i == 0) := by
    rw [flag90,← set90,v90];rfl
  obtain ⟨H95,regs93⟩ := jump93 ha H93 eq93 (mask m a i ≠ 0) (by
    change (!(Cc.eval .e s93.flags)) = _
    rw [eq];apply Bool.eq_iff_iff.mpr; simp)
  have indexVal : s95.regs.get .rsi = addr i := by
    rw [regs93,keep90 .rsi (by decide),keep86 .rsi (by decide),keep82 .rsi (by decide),keep79 .rsi (by decide),keep75 .rsi (by decide),keep71 .rsi (by decide),keep68 .rsi (by decide),keep64 .rsi (by decide),keep60 .rsi (by decide),keep57 .rsi (by decide),keep54 .rsi (by decide),keep51 .rsi (by decide),keep44 .rsi (by decide),idx]
  have keyVal : s95.regs.get .r11 = addr a.node := by
    rw [regs93,keep90 .r11 (by decide),keep86 .r11 (by decide),keep82 .r11 (by decide),keep79 .r11 (by decide),keep75 .r11 (by decide),keep71 .r11 (by decide),keep68 .r11 (by decide),keep64 .r11 (by decide),keep60 .r11 (by decide),keep57 .r11 (by decide),keep54 .r11 (by decide),cp]
  have zeroVal : s95.regs.get .rax = 0 := by
    rw [regs93,keep90 .rax (by decide),keep86 .rax (by decide),keep82 .rax (by decide),keep79 .rax (by decide),keep75 .rax (by decide),keep71 .rax (by decide),keep68 .rax (by decide),keep64 .rax (by decide),keep60 .rax (by decide),keep57 .rax (by decide),keep54 .rax (by decide),keep51 .rax (by decide),keep44 .rax (by decide),keep41 .rax (by decide),regs39,regs36,zero]
  have baseVal : s95.regs.get .r10 = addr (a.store+start) := by
    rw [regs93,keep90 .r10 (by decide),keep86 .r10 (by decide),keep82 .r10 (by decide),keep79 .r10 (by decide),keep75 .r10 (by decide),keep71 .r10 (by decide),keep68 .r10 (by decide),keep64 .r10 (by decide),keep60 .r10 (by decide),keep57 .r10 (by decide),keep54 .r10 (by decide),keep51 .r10 (by decide),keep44 .r10 (by decide),keep41 .r10 (by decide),regs39,regs36,base]
  have slotVal : s95.regs.get .r9 = addr (scaled m a) := by
    rw [regs93,keep90 .r9 (by decide),keep86 .r9 (by decide),keep82 .r9 (by decide),keep79 .r9 (by decide),keep75 .r9 (by decide),keep71 .r9 (by decide),keep68 .r9 (by decide),keep64 .r9 (by decide),keep60 .r9 (by decide),keep57 .r9 (by decide),keep54 .r9 (by decide),keep51 .r9 (by decide),keep44 .r9 (by decide),keep41 .r9 (by decide),regs39,regs36,slot]

  rw [scan,scans]
  have rest : Runs e m a s95 (if mask m a i = 0 then path e m a a.size i else scan e m a i)
      (if mask m a i = 0 then items e m a a.size i else scans e m a i) := by
    by_cases hit : mask m a i = 0
    · rw [ite_eq_right (fun h => h hit)] at H95
      rw [ite_eq_left hit,ite_eq_left hit]
      exact loop ok he ha a.size i live live (yes hit) H95 indexVal zeroVal slotVal baseVal
    rw [ite_eq_left hit] at H95
    rw [ite_eq_right hit,ite_eq_right hit]
    exact no hit H95 indexVal zeroVal keyVal slotVal baseVal
  have run93 := prepend ha H93 (loaded ha H93) (op := i93) rfl (by change 93 + 2 ≤ 166; decide) eq93 rfl rfl rfl (items := []) rfl rest
  have run90 := prepend ha H90 (loaded ha H90) (op := i90) rfl (by change 90 + 3 ≤ 166; decide) eq90 rfl rfl rfl (items := []) rfl run93
  have run86 := prepend ha H86 (loaded ha H86) (op := i86) rfl (by change 86 + 4 ≤ 166; decide) eq86 rfl rfl rfl obs86 run90
  have run82 := prepend ha H82 (loaded ha H82) (op := i82) rfl (by change 82 + 4 ≤ 166; decide) eq82 rfl rfl rfl obs82 run86
  have run79 := prepend ha H79 (loaded ha H79) (op := i79) rfl (by change 79 + 3 ≤ 166; decide) eq79 rfl rfl rfl (items := []) rfl run82
  have run75 := prepend ha H75 (loaded ha H75) (op := i75) rfl (by change 75 + 4 ≤ 166; decide) eq75 rfl rfl rfl obs75 run79
  have run71 := prepend ha H71 (loaded ha H71) (op := i71) rfl (by change 71 + 4 ≤ 166; decide) eq71 rfl rfl rfl obs71 run75
  have run68 := prepend ha H68 (loaded ha H68) (op := i68) rfl (by change 68 + 3 ≤ 166; decide) eq68 rfl rfl rfl (items := []) rfl run71
  have run64 := prepend ha H64 (loaded ha H64) (op := i64) rfl (by change 64 + 4 ≤ 166; decide) eq64 rfl rfl rfl obs64 run68
  have run60 := prepend ha H60 (loaded ha H60) (op := i60) rfl (by change 60 + 4 ≤ 166; decide) eq60 rfl rfl rfl obs60 run64
  have run57 := prepend ha H57 (loaded ha H57) (op := i57) rfl (by change 57 + 3 ≤ 166; decide) eq57 rfl rfl rfl obs57 run60
  have run54 := prepend ha H54 (loaded ha H54) (op := i54) rfl (by change 54 + 3 ≤ 166; decide) eq54 rfl rfl rfl obs54 run57
  have run51 := prepend ha H51 (loaded ha H51) (op := i51) rfl (by change 51 + 3 ≤ 166; decide) eq51 rfl rfl rfl (items := []) rfl run54
  have run44 := prepend ha H44 (loaded ha H44) (op := (i44 a.shape)) rfl (by change 44 + 7 ≤ 166; decide) eq44 rfl rfl rfl (items := []) rfl run51
  have run41 := prepend ha H41 (loaded ha H41) (op := i41) rfl (by change 41 + 3 ≤ 166; decide) eq41 rfl rfl rfl (items := []) rfl run44
  have run39 := prepend ha H39 (loaded ha H39) (op := i39) rfl (by change 39 + 2 ≤ 166; decide) eq39 rfl rfl rfl (items := []) rfl run41
  have run36 := prepend ha H36 (loaded ha H36) (op := i36) rfl (by change 36 + 3 ≤ 166; decide) eq36 rfl rfl rfl (items := []) rfl run39
  exact run36

private theorem search {e : Env} {m : Memory} {a : Args}
    (ok : high m a = 0) (he : Entry m a) (ha : admitted e m a) (n : Nat) (cap : n ≤ a.size)
    (correct : lookup m a a.size = lookup m a n) : Prefix e m a n := by
  induction n with
  | zero =>
    intro s36 H36 count _ _ _ _
    obtain ⟨s39,eq36⟩ : ∃ b, b = step i36 s36 := ⟨_,rfl⟩
    obtain ⟨H39,_,test⟩ := i36Write H36 eq36
    obtain ⟨s41,eq39⟩ : ∃ b, b = step i39 s39 := ⟨_,rfl⟩
    obtain ⟨H41,_⟩ := jump39 ha H39 eq39 _ test
    rw [ite_eq_left (show s36.regs.get .rsi = 0 from count)] at H41
    have rest := err33 he ha H41 (by rw [success ok,answer,correct];rfl)
    have run39 := prepend ha H39 (loaded ha H39) (op := i39) rfl (by change 39 + 2 ≤ 166; decide) eq39 rfl rfl rfl (items := []) rfl rest
    have run36 := prepend ha H36 (loaded ha H36) (op := i36) rfl (by change 36 + 3 ≤ 166; decide) eq36 rfl rfl rfl (items := []) rfl run39
    exact run36

  | succ i ih =>
    apply checkRow he ha ok i cap
    · intro yes
      rw [answer,correct,lookup,ite_eq_left ((maskEq ..).mp yes)]
      rfl
    · intro no
      exact ih (by omega) (by rw [correct,lookup,ite_eq_right (mt (maskEq ..).mpr no)])

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  let s0 := e.cpu
  have fit := he.room
  unfold offset start at fit
  obtain ⟨s3,eq0⟩ : ∃ b, b = step i0 s0 := ⟨_,rfl⟩
  obtain ⟨H3,set0,keep0⟩ := i0Write H0 eq0

  have arg0 : s0.regs.get .rdx = addr a.slot := ha.2.argValues 2 (by simp [argsList])
  have loc0 : s0.regs.get .rdx + addr 0 = addr (a.slot+0) := by
    rw [arg0,← BitVec.ofNat_add]
  have load0 : s0.mem.readSize .q (s0.regs.get .rdx + addr 0) = addr (u64At m (a.slot+0)) := by
    rw [loc0,H0.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.slot+0) 8 by
      have hf := he.slotFit;unfold Fits at hf ⊢;omega)
  have obs0 : accessOf i0 s0 = [⟨false,addr (a.slot+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset] <;> simpa [addr] using loc0
  obtain ⟨s6,eq3⟩ : ∃ b, b = step i3 s3 := ⟨_,rfl⟩
  obtain ⟨H6,set3,keep3⟩ := i3Write H3 eq3
  obtain ⟨s10,eq6⟩ : ∃ b, b = step (i6 a.shape) s6 := ⟨_,rfl⟩
  obtain ⟨H10,set6,keep6⟩ := i6Write a.shape H6 eq6
  obtain ⟨s14,eq10⟩ : ∃ b, b = step (i10 a.shape) s10 := ⟨_,rfl⟩
  obtain ⟨H14,set10,keep10⟩ := i10Write a.shape H10 eq10

  have word0 : s6.regs.get .r9 = addr (target m a) := by rw [keep3 .r9 (by decide),set0,load0];rfl
  have lo : s10.regs.get .r9 = addr (scaled m a) := by
    rw [set6,word0,amountEq]
    apply BitVec.eq_of_toNat_eq
    simp only [CheckpointBlock.scaled,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,target,
      Nat.mod_eq_of_lt (SeenSize.u64At_lt m a.slot)]
  have hi : high m a < 2^64 := Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) (SeenSize.u64At_lt m a.slot)
  have hiVal : s14.regs.get .rax = addr (high m a) := by
    rw [set10,keep6 .rax (by decide),set3,set0,load0,amountEq,
      ← BitVec.toNat_inj,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt (SeenSize.u64At_lt m _)]
    rfl
  obtain ⟨s16,eq14⟩ : ∃ b, b = step i14 s14 := ⟨_,rfl⟩
  obtain ⟨H16,regs14⟩ := jump14 ha H14 eq14 (high m a ≠ 0) (by
    have z : s14.flags.zf = (s14.regs.get .rax == 0) := by
      rw [set10,eq10,limitStep _ _ H10.live,limitZF]
    rw [Cc.eval,z,hiVal]
    apply Bool.eq_iff_iff.mpr
    simp [← BitVec.toNat_inj,addr,Nat.mod_eq_of_lt hi])
  unfold trace accesses
  by_cases ok : high m a = 0
  case neg =>
    rw [ite_eq_left ok] at H16
    simp only [ite_eq_left ok]
    have rest := err4 he ha H16 (overflow ok)
    have run14 := prepend ha H14 (loaded ha H14) (op := i14) rfl (by change 14 + 2 ≤ 166; decide) eq14 rfl rfl rfl (items := []) rfl rest
    have run10 := prepend ha H10 (loaded ha H10) (op := (i10 a.shape)) rfl (by change 10 + 4 ≤ 166; decide) eq10 rfl rfl rfl (items := []) rfl run14
    have run6 := prepend ha H6 (loaded ha H6) (op := (i6 a.shape)) rfl (by change 6 + 4 ≤ 166; decide) eq6 rfl rfl rfl (items := []) rfl run10
    have run3 := prepend ha H3 (loaded ha H3) (op := i3) rfl (by change 3 + 3 ≤ 166; decide) eq3 rfl rfl rfl (items := []) rfl run6
    have run0 := prepend ha H0 (loaded ha H0) (op := i0) rfl (by change 0 + 3 ≤ 166; decide) eq0 rfl rfl rfl obs0 run3
    exact run0

  rw [ite_eq_right (fun h => h ok)] at H16
  simp only [ite_eq_right (show ¬high m a ≠ 0 from fun h => h ok)]
  have zero : s16.regs.get .rax = 0 := by rw [regs14,hiVal,ok];rfl
  have store : s16.regs.get .rdi = addr a.store := by
    rw [regs14,keep10 .rdi (by decide),keep6 .rdi (by decide),keep3 .rdi (by decide),keep0 .rdi (by decide)]
    exact ha.2.argValues 0 (by simp [argsList])
  obtain ⟨s23,eq16⟩ : ∃ b, b = step i16 s16 := ⟨_,rfl⟩
  obtain ⟨H23,set16,keep16⟩ := i16Write H16 eq16
  have loc16 : s16.regs.get .rdi + addr 264 = addr (a.store+264) := by
    rw [store,← BitVec.ofNat_add]
  have load16 : s16.mem.readSize .q (s16.regs.get .rdi + addr 264) = addr (u64At m (a.store+264)) := by
    rw [loc16,H16.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.store+264) 8 by
      have hf := he.storeFit;unfold Fits at hf ⊢;omega)
  have obs16 : accessOf i16 s16 = [⟨false,addr (a.store+264),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i16,Ea.addr,Ea.offset] <;> simpa [addr] using loc16
  obtain ⟨s26,eq23⟩ : ∃ b, b = step i23 s23 := ⟨_,rfl⟩
  obtain ⟨H26,set23,keep23⟩ := i23Write H23 eq23
  obtain ⟨s29,eq26⟩ : ∃ b, b = step i26 s26 := ⟨_,rfl⟩
  obtain ⟨H29,set26,keep26⟩ := i26Write H26 eq26

  have node : s26.regs.get .rsi = addr a.node := by
    rw [keep23 .rsi (by decide),keep16 .rsi (by decide),regs14,keep10 .rsi (by decide),
      keep6 .rsi (by decide),keep3 .rsi (by decide),keep0 .rsi (by decide)]
    exact ha.2.argValues 1 (by simp [argsList])
  obtain ⟨s36,eq29⟩ : ∃ b, b = step i29 s29 := ⟨_,rfl⟩
  obtain ⟨H36,set29,keep29⟩ := i29Write H29 eq29
  have loc29 : s29.regs.get .rdi + addr 272 = addr (a.store+272) := by
    rw [keep26 .rdi (by decide),keep23 .rdi (by decide),keep16 .rdi (by decide),store,← BitVec.ofNat_add]
  have load29 : s29.mem.readSize .q (s29.regs.get .rdi + addr 272) = addr (u64At m (a.store+272)) := by
    rw [loc29,H29.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.store+272) 8 by
      have hf := he.storeFit;unfold Fits at hf ⊢;omega)
  have obs29 : accessOf i29 s29 = [⟨false,addr (a.store+272),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i29,Ea.addr,Ea.offset] <;> simpa [addr] using loc29

  have rest := search ok he ha a.size (Nat.le_refl _) rfl H36
    (by rw [set29,load29,he.count])
    (by rw [keep29 .rax (by decide),keep26 .rax (by decide),keep23 .rax (by decide),keep16 .rax (by decide),zero])
    (by rw [keep29 .r11 (by decide),set26,node])
    (by rw [keep29 .r9 (by decide),keep26 .r9 (by decide),keep23 .r9 (by decide),keep16 .r9 (by decide),regs14,keep10 .r9 (by decide),lo])
    (by rw [keep29 .r10 (by decide),keep26 .r10 (by decide),set23,set16,load16,he.blocks,keep16 .rdi (by decide),store,BitVec.add_comm,← BitVec.ofNat_add])
  have run29 := prepend ha H29 (loaded ha H29) (op := i29) rfl (by change 29 + 7 ≤ 166; decide) eq29 rfl rfl rfl obs29 rest
  have run26 := prepend ha H26 (loaded ha H26) (op := i26) rfl (by change 26 + 3 ≤ 166; decide) eq26 rfl rfl rfl (items := []) rfl run29
  have run23 := prepend ha H23 (loaded ha H23) (op := i23) rfl (by change 23 + 3 ≤ 166; decide) eq23 rfl rfl rfl (items := []) rfl run26
  have run16 := prepend ha H16 (loaded ha H16) (op := i16) rfl (by change 16 + 7 ≤ 166; decide) eq16 rfl rfl rfl obs16 run23
  have run14 := prepend ha H14 (loaded ha H14) (op := i14) rfl (by change 14 + 2 ≤ 166; decide) eq14 rfl rfl rfl (items := []) rfl run16
  have run10 := prepend ha H10 (loaded ha H10) (op := (i10 a.shape)) rfl (by change 10 + 4 ≤ 166; decide) eq10 rfl rfl rfl (items := []) rfl run14
  have run6 := prepend ha H6 (loaded ha H6) (op := (i6 a.shape)) rfl (by change 6 + 4 ≤ 166; decide) eq6 rfl rfl rfl (items := []) rfl run10
  have run3 := prepend ha H3 (loaded ha H3) (op := i3) rfl (by change 3 + 3 ≤ 166; decide) eq3 rfl rfl rfl (items := []) rfl run6
  have run0 := prepend ha H0 (loaded ha H0) (op := i0) rfl (by change 0 + 3 ≤ 166; decide) eq0 rfl rfl rfl obs0 run3
  exact run0

private theorem fieldWithin {p n off i : Nat} (hf : Fits p n) (ho : off + 8 ≤ n) (hi : i < 8) :
    Within p n (addr (p + off) + addr i) := by
  have hin : off + i < n := by omega
  simpa only [← BitVec.ofNat_add, Nat.add_assoc] using within_of_add hf hin

def okAccess (e : Env) (a : Args) (x : DataAccess) : Prop :=
    x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ (∃ d, d+8 ≤ 32 ∧ x = ⟨true,addr (a.out+d),8⟩) ∨
      (∃ d, d+8 ≤ a.extent ∧ x = ⟨false,addr (a.store+d),8⟩) ∨
      (∃ d, d+8 ≤ 32 ∧ x = ⟨false,addr (a.node+d),8⟩) ∨
      (∃ d, d+8 ≤ 8 ∧ x = ⟨false,addr (a.slot+d),8⟩)

theorem allowed (e : Env) (m : Memory) (a : Args) (he : Entry m a) (x : DataAccess)
    (h : x ∈ accesses e m a) : okAccess e a x := by
  have ret (hx : x ∈ returnData e) : okAccess e a x := Or.inl (by simpa [returnData] using hx)

  have st (d : Nat) (hd : d+8 ≤ a.extent) (hx : x = ⟨false,addr (a.store+d),8⟩) :
      okAccess e a x := Or.inr (Or.inr (Or.inl ⟨d,hd,hx⟩))
  have cp (d : Nat) (hd : d+8 ≤ 8) (hx : x = ⟨false,addr (a.slot+d),8⟩) :
      okAccess e a x := Or.inr (Or.inr (Or.inr (Or.inr ⟨d,hd,hx⟩)))
  have exit (i : Nat) (live : i < a.size) (hx : x ∈ exitData e a i) : okAccess e a x := by
    have fit := bounds he live
    simp only [exitData,row,Nat.add_assoc,List.mem_cons,List.not_mem_nil,or_false] at hx

    rcases hx with h|h|h|h|h|h|h|h|h
    · exact st _ (by omega) h
    · exact st _ (by omega) h
    · exact st _ (by omega) h
    · exact st _ (by omega) h
    · exact Or.inr (Or.inl ⟨0,by decide,h⟩)
    · exact Or.inr (Or.inl ⟨8,by decide,h⟩)
    · exact Or.inr (Or.inl ⟨16,by decide,h⟩)
    · exact Or.inr (Or.inl ⟨24,by decide,h⟩)
    · exact Or.inl h
  have pass (fuel i : Nat) (live : i < a.size) (hx : x ∈ items e m a fuel i) : okAccess e a x := by
    induction fuel generalizing i with
    | zero => simp [items] at hx
    | succ fuel ih =>
      have fit := bounds he live
      rw [items] at hx
      obtain eq | hx := List.mem_cons.mp hx
      · rw [row,Nat.add_assoc] at eq
        exact st _ (by omega) eq
      split at hx
      · exact exit i live hx
      unfold itemsRest at hx
      obtain eq | hx := List.mem_cons.mp hx
      · rw [row,Nat.add_assoc] at eq
        exact st _ (by omega) eq
      split at hx
      · exact ret hx
      next h => exact ih _ (Nat.lt_trans ((he.order i live).resolve_left h) live) hx

  have scanPass (n : Nat) (cap : n ≤ a.size) (hx : x ∈ scans e m a n) : okAccess e a x := by
    induction n with
    | zero => exact ret hx
    | succ i ih =>
      have fit := bounds he cap
      simp only [scans,scanReads,row,Nat.add_assoc,List.mem_cons] at hx
      rcases hx with h|h|h|h|h|h|h|h|h
      · exact st _ (by omega) h
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0,by decide,h⟩)))
      · exact st _ (by omega) h
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨8,by decide,h⟩)))
      · exact st _ (by omega) h
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨16,by decide,h⟩)))
      · exact st _ (by omega) h
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨24,by decide,h⟩)))

      split at h
      · exact pass _ _ cap h
      exact ih (by omega) h
  have fit := he.room
  unfold offset start at fit
  rw [accesses] at h
  obtain p|h := List.mem_cons.mp h
  · exact cp 0 (by decide) p
  split at h
  · exact ret h
  simp only [List.mem_cons] at h
  rcases h with p | p | h
  · exact st 264 (by omega) p
  · exact st 272 (by omega) p
  exact scanPass _ (Nat.le_refl _) h

private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e a.shape) (he : Entry m a) (hacc : accessList obs = accesses e m a)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then contract.writable m a q else contract.readable m a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hraw := (List.mem_filter.mp hx).1
  clear hx hq


  rcases allowed e m a he x hraw with rfl | ⟨d,fit,rfl⟩ | ⟨d,fit,rfl⟩ | ⟨d,fit,rfl⟩ | ⟨d,fit,rfl⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact (fieldWithin he.outFits fit (List.mem_range.mp hj))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact Or.inl (fieldWithin he.storeFit fit (List.mem_range.mp hj))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact Or.inr (Or.inl (fieldWithin he.nodeFit fit (List.mem_range.mp hj)))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact Or.inr (Or.inr (fieldWithin he.slotFit fit (List.mem_range.mp hj)))

private theorem pathSize (e : Env) (m : Memory) (a : Args) (fuel i : Nat) :
    (path e m a fuel i).length ≤ 7*fuel+10 := by
  induction fuel generalizing i with
  | zero => simp [path]
  | succ fuel ih =>
    have rest := ih (parent m a i)
    rw [path]
    split
    · simp only [finishLog,List.length_cons,List.length_nil];omega
    unfold pathRest
    split <;> simp only [errLog33,List.length_cons,List.length_nil] <;> omega

private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn


private theorem scanSize (e : Env) (m : Memory) (a : Args) (n : Nat) :
    (scan e m a n).length ≤ 17*n+7*a.size+10 := by
  induction n with
  | zero => simp only [scan,errLog33,List.length_cons,List.length_nil];omega
  | succ i ih =>
    have h := pathSize e m a a.size i
    rw [scan]
    unfold scanTail
    simp only [List.length_cons]
    split <;> omega

theorem short (e : Env) (m : Memory) (a : Args) :
    (trace e m a).length ≤ stepBound m a ∧ observe e.cpu ((trace e m a).map Prod.snd) ≠ [] := by
  constructor
  · have h := scanSize e m a a.size
    simp only [trace,stepBound,List.length_cons]
    split <;> simp only [errLog4,List.length_cons,List.length_nil] <;> omega
  · simp only [trace, List.cons_append, List.map_cons, observe, ne_eq, List.cons_ne_nil, not_false_eq_true]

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
theorem pathByWords {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (he : Entry m₁ a) (hb : e₁.base = e₂.base) (hs : e₁.cpu.regs.get .rsp = e₂.cpu.regs.get .rsp)
    (st : ∀ d, d+8 ≤ a.extent → u64At m₁ (a.store+d) = u64At m₂ (a.store+d))
    (tgt : target m₁ a = target m₂ a) (nd : ∀ d, d+8 ≤ 32 → u64At m₁ (a.node+d) = u64At m₂ (a.node+d)) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a := by
  constructor
  · have aux (fuel i : Nat) (live : i < a.size) :
        path e₁ m₁ a fuel i = path e₂ m₂ a fuel i := by
      induction fuel generalizing i with
      | zero => rfl
      | succ fuel ih =>
        have fit := bounds he live
        have hgt : height m₁ a i = height m₂ a i := by
          unfold height row
          rw [Nat.add_assoc]
          exact st _ (by omega)
        have par : parent m₁ a i = parent m₂ a i := by
          unfold parent row
          rw [Nat.add_assoc]
          exact st _ (by omega)
        by_cases lost : parent m₁ a i = missing
        · simp only [path,pathRest,← par,hgt,CheckpointBlock.scaled,tgt,ite_eq_left lost,errLog33,finishLog,hb]
        have step := ih _ (Nat.lt_trans ((he.order i live).resolve_left lost) live)
        simp only [path,pathRest,← par,hgt,CheckpointBlock.scaled,tgt,ite_eq_right lost,step,errLog33,finishLog,hb]
    have first (i : Nat) (live : i ≤ a.size) :
        scan e₁ m₁ a i = scan e₂ m₂ a i := by
      induction i with
      | zero => simp only [scan,errLog33,errLog4,hb]
      | succ i ih =>
        rw [scan,scan,maskSame he st nd i live,aux a.size i live,ih (by omega)]
        simp only [scanTail,errLog33,errLog4,hb] <;> rfl
    rw [trace,trace,first a.size (Nat.le_refl _)]
    simp only [CheckpointBlock.high,tgt,errLog33,errLog4,hb] <;> rfl
  · have aux (fuel i : Nat) (live : i < a.size) :
        items e₁ m₁ a fuel i = items e₂ m₂ a fuel i := by
      induction fuel generalizing i with
      | zero => rfl
      | succ fuel ih =>
        have fit := bounds he live
        have hgt : height m₁ a i = height m₂ a i := by
          unfold height row
          rw [Nat.add_assoc]
          exact st _ (by omega)
        have par : parent m₁ a i = parent m₂ a i := by
          unfold parent row
          rw [Nat.add_assoc]
          exact st _ (by omega)
        by_cases lost : parent m₁ a i = missing
        · simp only [items,itemsRest,← par,hgt,CheckpointBlock.scaled,tgt,ite_eq_left lost,returnData,exitData,hs]
        have step := ih _ (Nat.lt_trans ((he.order i live).resolve_left lost) live)
        simp only [items,itemsRest,← par,hgt,CheckpointBlock.scaled,tgt,ite_eq_right lost,step,returnData,exitData,hs]
    have first (i : Nat) (live : i ≤ a.size) :
        scans e₁ m₁ a i = scans e₂ m₂ a i := by
      induction i with
      | zero => simp only [scans,returnData,hs]
      | succ i ih =>
        rw [scans,scans,maskSame he st nd i live,aux a.size i live,ih (by omega)]
    rw [accesses,accesses,first a.size (Nat.le_refl _)]
    simp only [CheckpointBlock.high,tgt,returnData,hs] <;> rfl

private theorem samePath {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a := by
  have st (d : Nat) (hd : d+8 ≤ a.extent) :
      u64At m₁ (a.store+d) = u64At m₂ (a.store+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.store+d+j) = addr (a.store+d) + addr j from BitVec.ofNat_add ..]
    exact Or.inl (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.storeFit (by omega : d+j < a.extent))
  have nd (d : Nat) (hd : d+8 ≤ 32) :
      u64At m₁ (a.node+d) = u64At m₂ (a.node+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.node+d+j) = addr (a.node+d) + addr j from BitVec.ofNat_add ..]
    exact Or.inr (Or.inl (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.nodeFit (by omega : d+j < 32)))
  have sl (d : Nat) (hd : d+8 ≤ 8) :
      u64At m₁ (a.slot+d) = u64At m₂ (a.slot+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.slot+d+j) = addr (a.slot+d) + addr j from BitVec.ofNat_add ..]
    exact Or.inr (Or.inr (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.slotFit (by omega : d+j < 8)))
  have tgt : target m₁ a = target m₂ a := sl 0 (by decide)
  exact pathByWords he hp.1 hp.2.2.2.2.2.1 st tgt nd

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

abbrev ControlTrace : Prop := Lantern.Reference.GetCheckpointBlock.ControlTrace machine controlExecution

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
  let args : Args := ⟨.minimal, .gloas, 0x20038, 0x24000, 0x28000, 0x30000, 2552, 1⟩
  let mem : Mem := (((((((((((((((mkCodeMem base (imageBytes .minimalG)).write 0x20038 248).write 0x20039 9).write 0x20140 176).write 0x20141 8).write 0x20148 1).write 0x20150 248).write 0x20151 9).write 0x20938 255).write 0x20939 255).write 0x2093a 255).write 0x2093b 255).write 0x2093c 255).write 0x2093d 255).write 0x2093e 255).write 0x2093f 255
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((((Regs.set default .rdi (addr args.store)).set .rsi (addr args.node)).set .rdx
      (addr args.slot)).set .rcx (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .minimalG).size, fetchAt (imageBytes .minimalG) (instrAt .minimalG) base, bytesLoaded (imageBytes .minimalG) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (intro i hi; change i < 1 at hi; have h : i = 0 := (by omega); subst i; decide +kernel)
      | (decide +kernel)
  have hload : bytesLoaded (imageBytes .minimalG) base mem := by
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
      · change ¬((p - 0x1000#64).toNat < (imageBytes .minimalG).size)
        rw [bodySize]; bv_omega
      · change ¬(Within 0x20038 2552 p ∨ Within 0x24000 32 p ∨ Within 0x28000 8 p)
        unfold Within
        omega
      · change ¬Within 0x30000 32 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 32 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimalG).size)
      rw [bodySize]; bv_omega

end Lantern.Proofs.X86_64.lantern_get_checkpoint_block

namespace Lantern.X86_64.lantern_get_checkpoint_block

abbrev machine := Lantern.Proofs.X86_64.lantern_get_checkpoint_block.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_get_checkpoint_block.stepBound

theorem equal : Lantern.Reference.GetCheckpointBlock.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_get_checkpoint_block.equal

theorem publicTrace : Lantern.Reference.GetCheckpointBlock.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_get_checkpoint_block.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.GetCheckpointBlock.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_get_checkpoint_block.nonVacuity

theorem controlTrace : Lantern.Proofs.X86_64.lantern_get_checkpoint_block.ControlTrace :=
  Lantern.Proofs.X86_64.lantern_get_checkpoint_block.controlTrace

end Lantern.X86_64.lantern_get_checkpoint_block
