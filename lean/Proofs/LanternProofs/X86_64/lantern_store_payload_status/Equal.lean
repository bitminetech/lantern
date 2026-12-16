import LanternProofs.X86_64.lantern_db_size.Execution
import LanternProofs.StorePayloadStatus
import LanternModels.X86_64.lantern_store_payload_statusImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.Proofs.X86_64.lantern_store_payload_status

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.StorePayloadStatus Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000


def imageBytes (p : Shape) := match p with
  | .mainnet => lantern_store_payload_status.bytes0
  | .mainnetG => lantern_store_payload_status.bytes0
  | .minimal => lantern_store_payload_status.bytes1
  | .minimalG => lantern_store_payload_status.bytes1


abbrev stepBound (_m : Memory) (a : Args) : Nat := 20*a.size+32

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev contract := spec

private def i0 : Instr := ⟨.mov .q (.reg .rsi) (.mem { base := some .rsi, disp := 0 }), 3⟩
private def i3 : Instr := ⟨.mov .q (.reg .rdx) (.mem { base := some .rdx, disp := 0 }), 3⟩
private def i6 : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := 272 }), 7⟩
private def i13 : Instr := ⟨.bin .cmp .q (.reg .rsi) (.reg .r8), 3⟩
private def i16 : Instr := ⟨.jcc .ae (185), 6⟩
private def i22 : Instr := ⟨.mov .q (.reg .r9) (.mem { base := some .rdi, disp := 264 }), 7⟩
private def i29 : Instr := ⟨.bin .add .q (.reg .r9) (.reg .rdi), 3⟩
private def i32 (p : Shape) : Instr := ⟨.imulr .q .rax (.reg .rsi) (some (addr p.bytes)), 7⟩
private def i39 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r9), 3⟩
private def i42 : Instr := ⟨.bin .cmp .q (.mem { base := some .rax, disp := 208 }) (.imm 2), 8⟩
private def i50 : Instr := ⟨.jcc .ne (145), 6⟩
private def i56 : Instr := ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩
private def i59 : Instr := ⟨.jcc .e (96), 2⟩
private def i61 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.imm (1)), 4⟩
private def i65 : Instr := ⟨.jcc .ne (130), 6⟩
private def i71 : Instr := ⟨.mov .q (.mem { base := some .rax, disp := 208 }) (.imm 1), 11⟩
private def i82 : Instr := ⟨.un .inc .q (.reg .rsi), 3⟩
private def i85 : Instr := ⟨.bin .cmp .q (.reg .rsi) (.reg .r8), 3⟩
private def i88 : Instr := ⟨.jcc .ae (111), 2⟩
private def i90 (p : Shape) : Instr := ⟨.imulr .q .rax (.reg .rsi) (some (addr p.bytes)), 7⟩
private def i97 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r9), 3⟩
private def i100 : Instr := ⟨.mov .q (.reg .rdx) (.mem { base := some .rax, disp := 264 }), 7⟩
private def i107 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.imm (-1)), 4⟩
private def i111 : Instr := ⟨.jcc .e (39), 2⟩
private def i113 (p : Shape) : Instr := ⟨.imulr .q .rdx (.reg .rdx) (some (addr p.bytes)), 7⟩
private def i120 : Instr := ⟨.bin .cmp .q (.mem { base := some .r9, index := some .rdx, disp := 208 }) (.imm 1), 9⟩
private def i129 : Instr := ⟨.jcc .ne (21), 2⟩
private def i131 : Instr := ⟨.bin .cmp .q (.mem { base := some .rax, disp := 208 }) (.imm 2), 8⟩
private def i139 : Instr := ⟨.jcc .ne (11), 2⟩
private def i141 : Instr := ⟨.mov .q (.mem { base := some .rax, disp := 208 }) (.imm 1), 11⟩
private def i152 : Instr := ⟨.un .inc .q (.reg .rsi), 3⟩
private def i155 : Instr := ⟨.jmp (.rel (-72)), 2⟩
private def i157 : Instr := ⟨.mov .q (.mem { base := some .rax, disp := 208 }) (.imm 0), 11⟩
private def i168 : Instr := ⟨.mov .q (.reg .rsi) (.mem { base := some .rax, disp := 264 }), 7⟩
private def i175 : Instr := ⟨.bin .cmp .q (.reg .rsi) (.imm (-1)), 4⟩
private def i179 : Instr := ⟨.jcc .e (20), 2⟩
private def i181 (p : Shape) : Instr := ⟨.imulr .q .rax (.reg .rsi) (some (addr p.bytes)), 7⟩
private def i188 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r9), 3⟩
private def i191 : Instr := ⟨.bin .cmp .q (.mem { base := some .rax, disp := 208 }) (.imm 2), 8⟩
private def i199 : Instr := ⟨.jcc .e (-44), 2⟩
private def i203 : Instr := ⟨.mov .q (.mem { base := some .rcx, disp := 0 }) (.reg .rax), 3⟩
private def i207 : Instr := ⟨.mov .q (.mem { base := some .rcx, disp := 0 }) (.imm 33), 7⟩

def program (p : Shape) : List (Nat × Instr × List UInt8) :=
  [(0, i0, [0x48, 0x8b, 0x36]),
   (3, i3, [0x48, 0x8b, 0x12]),
   (6, i6, [0x4c, 0x8b, 0x87, 0x10, 0x01, 0x00, 0x00]),
   (13, i13, [0x4c, 0x39, 0xc6]),
   (16, i16, [0x0f, 0x83, 0xb9, 0x00, 0x00, 0x00]),
   (22, i22, [0x4c, 0x8b, 0x8f, 0x08, 0x01, 0x00, 0x00]),
   (29, i29, [0x49, 0x01, 0xf9]),
   (32, (i32 p), if p.bytes = 576 then [0x48, 0x69, 0xc6, 0x40, 0x02, 0x00, 0x00] else [0x48, 0x69, 0xc6, 0x48, 0x01, 0x00, 0x00]),
   (39, i39, [0x4c, 0x01, 0xc8]),
   (42, i42, [0x48, 0x83, 0xb8, 0xd0, 0x00, 0x00, 0x00, 0x02]),
   (50, i50, [0x0f, 0x85, 0x91, 0x00, 0x00, 0x00]),
   (56, i56, [0x48, 0x85, 0xd2]),
   (59, i59, [0x74, 0x60]),
   (61, i61, [0x48, 0x83, 0xfa, 0x01]),
   (65, i65, [0x0f, 0x85, 0x82, 0x00, 0x00, 0x00]),
   (71, i71, [0x48, 0xc7, 0x80, 0xd0, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00]),
   (82, i82, [0x48, 0xff, 0xc6]),
   (85, i85, [0x4c, 0x39, 0xc6]),
   (88, i88, [0x73, 0x6f]),
   (90, (i90 p), if p.bytes = 576 then [0x48, 0x69, 0xc6, 0x40, 0x02, 0x00, 0x00] else [0x48, 0x69, 0xc6, 0x48, 0x01, 0x00, 0x00]),
   (97, i97, [0x4c, 0x01, 0xc8]),
   (100, i100, [0x48, 0x8b, 0x90, 0x08, 0x01, 0x00, 0x00]),
   (107, i107, [0x48, 0x83, 0xfa, 0xff]),
   (111, i111, [0x74, 0x27]),
   (113, (i113 p), if p.bytes = 576 then [0x48, 0x69, 0xd2, 0x40, 0x02, 0x00, 0x00] else [0x48, 0x69, 0xd2, 0x48, 0x01, 0x00, 0x00]),
   (120, i120, [0x49, 0x83, 0xbc, 0x11, 0xd0, 0x00, 0x00, 0x00, 0x01]),
   (129, i129, [0x75, 0x15]),
   (131, i131, [0x48, 0x83, 0xb8, 0xd0, 0x00, 0x00, 0x00, 0x02]),
   (139, i139, [0x75, 0x0b]),
   (141, i141, [0x48, 0xc7, 0x80, 0xd0, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00]),
   (152, i152, [0x48, 0xff, 0xc6]),
   (155, i155, [0xeb, 0xb8]),
   (157, i157, [0x48, 0xc7, 0x80, 0xd0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]),
   (168, i168, [0x48, 0x8b, 0xb0, 0x08, 0x01, 0x00, 0x00]),
   (175, i175, [0x48, 0x83, 0xfe, 0xff]),
   (179, i179, [0x74, 0x14]),
   (181, (i181 p), if p.bytes = 576 then [0x48, 0x69, 0xc6, 0x40, 0x02, 0x00, 0x00] else [0x48, 0x69, 0xc6, 0x48, 0x01, 0x00, 0x00]),
   (188, i188, [0x4c, 0x01, 0xc8]),
   (191, i191, [0x48, 0x83, 0xb8, 0xd0, 0x00, 0x00, 0x00, 0x02]),
   (199, i199, [0x74, 0xd4]),
   (201, zeroStatus, [0x31, 0xc0]),
   (203, i203, [0x48, 0x89, 0x01]),
   (206, returnInstr, [0xc3]),
   (207, i207, [0x48, 0xc7, 0x01, 0x21, 0x00, 0x00, 0x00]),
   (214, zeroStatus, [0x31, 0xc0]),
   (216, returnInstr, [0xc3])]

theorem encodingMatches (p : Shape) : (program p).flatMap (·.2.2) = (imageBytes p).data.toList := by cases p <;> decide

def instrAt (p : Shape) (offset : Nat) : Option Instr :=
  ((program p).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize (p : Shape) : (imageBytes p).size = 217 := by cases p <;> decide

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
    (fits : i + op.len ≤ 217) (ht : t = step op s)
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
    (i : Nat) (op : instrAt a.shape i = some returnInstr) (bound : i+1 ≤ 217)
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

private theorem ccBelow (a b : Val) (f : X86.Flags) :
    Cc.eval .b (Flags.sub .q a b f) = decide (a < b) := by
  simp only [Cc.eval, Flags.sub, Flags.subCF, uval_q, BitVec.lt_def]

private theorem chooseVal (P : Prop) [Decidable P] (x y : Val) :
    (if decide P then x else y) = (if P then x else y) := by by_cases hp : P <;> simp [hp]

private theorem cc_eq (a b : Val) (f : X86.Flags) :
    Cc.eval .e (Flags.sub .q a b f) = decide (a = b) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega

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
private theorem i163Step {s : Cpu} (h : s.ms = none) :
    X86.step zeroStatus s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,zeroStatus,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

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

private theorem rowAddr (a : Args) (i : Nat) :
    addr (a.store + start) + addr i * addr a.shape.bytes = addr (row a i) := by
  rw [shapeBytes,← BitVec.ofNat_mul,← BitVec.ofNat_add,row,offset,Nat.add_assoc]



private theorem i0Step {s : Cpu} (h : s.ms = none) :
    X86.step i0 s = (s.setReg .q .rsi (s.mem.readSize .q (s.regs.get .rsi + addr 0))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i0Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i0 s) :
    At e b (i+3) mem ∧ b.regs.get .rsi = (s.mem.readSize .q (s.regs.get .rsi + addr 0)) ∧
      ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  rw [hb,i0Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hy
    cases g <;> first | rfl | exact (hrsi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i3Step {s : Cpu} (h : s.ms = none) :
    X86.step i3 s = (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rdx + addr 0))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i3,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i3Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i3 s) :
    At e b (i+3) mem ∧ b.regs.get .rdx = (s.mem.readSize .q (s.regs.get .rdx + addr 0)) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i3Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hy
    cases g <;> first | rfl | exact (hx rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i6Step {s : Cpu} (h : s.ms = none) :
    X86.step i6 s = (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rdi + addr 272))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i6,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i6Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i6 s) :
    At e b (i+7) mem ∧ b.regs.get .r8 = (s.mem.readSize .q (s.regs.get .rdi + addr 272)) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i6Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hy
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i22Step {s : Cpu} (h : s.ms = none) :
    X86.step i22 s = (s.setReg .q .r9 (s.mem.readSize .q (s.regs.get .rdi + addr 264))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i22,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i22Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i22 s) :
    At e b (i+7) mem ∧ b.regs.get .r9 = (s.mem.readSize .q (s.regs.get .rdi + addr 264)) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i22Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hy
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i100Step {s : Cpu} (h : s.ms = none) :
    X86.step i100 s = (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rax + addr 264))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i100,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i100Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i100 s) :
    At e b (i+7) mem ∧ b.regs.get .rdx = (s.mem.readSize .q (s.regs.get .rax + addr 264)) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i100Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hy
    cases g <;> first | rfl | exact (hx rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i168Step {s : Cpu} (h : s.ms = none) :
    X86.step i168 s = (s.setReg .q .rsi (s.mem.readSize .q (s.regs.get .rax + addr 264))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i168,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i168Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i168 s) :
    At e b (i+7) mem ∧ b.regs.get .rsi = (s.mem.readSize .q (s.regs.get .rax + addr 264)) ∧
      ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  rw [hb,i168Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hy
    cases g <;> first | rfl | exact (hrsi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i29Step {s : Cpu} (h : s.ms = none) :
    X86.step i29 s = ((s.setFlags (Flags.add .q (s.regs.get .r9) (s.regs.get .rdi) s.flags)).setReg .q .r9 (s.regs.get .r9 + s.regs.get .rdi)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i29,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i29Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i29 s) :
    At e b (i+3) mem ∧ b.regs.get .r9 = (s.regs.get .r9 + s.regs.get .rdi) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i29Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hy
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i39Step {s : Cpu} (h : s.ms = none) :
    X86.step i39 s = ((s.setFlags (Flags.add .q (s.regs.get .rax) (s.regs.get .r9) s.flags)).setReg .q .rax (s.regs.get .rax + s.regs.get .r9)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i39,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i39Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i39 s) :
    At e b (i+3) mem ∧ b.regs.get .rax = (s.regs.get .rax + s.regs.get .r9) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i39Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hy
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i97Step {s : Cpu} (h : s.ms = none) :
    X86.step i97 s = ((s.setFlags (Flags.add .q (s.regs.get .rax) (s.regs.get .r9) s.flags)).setReg .q .rax (s.regs.get .rax + s.regs.get .r9)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i97,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i97Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i97 s) :
    At e b (i+3) mem ∧ b.regs.get .rax = (s.regs.get .rax + s.regs.get .r9) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i97Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hy
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i188Step {s : Cpu} (h : s.ms = none) :
    X86.step i188 s = ((s.setFlags (Flags.add .q (s.regs.get .rax) (s.regs.get .r9) s.flags)).setReg .q .rax (s.regs.get .rax + s.regs.get .r9)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i188,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i188Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i188 s) :
    At e b (i+3) mem ∧ b.regs.get .rax = (s.regs.get .rax + s.regs.get .r9) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i188Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hy
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i82Step {s : Cpu} (h : s.ms = none) :
    X86.step i82 s = ((s.setFlags (Flags.inc .q (s.regs.get .rsi) s.flags)).setReg .q .rsi (s.regs.get .rsi + 1)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i82,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i82Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i82 s) :
    At e b (i+3) mem ∧ b.regs.get .rsi = (s.regs.get .rsi + 1) ∧
      ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  rw [hb,i82Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hy
    cases g <;> first | rfl | exact (hrsi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i152Step {s : Cpu} (h : s.ms = none) :
    X86.step i152 s = ((s.setFlags (Flags.inc .q (s.regs.get .rsi) s.flags)).setReg .q .rsi (s.regs.get .rsi + 1)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i152,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i152Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i152 s) :
    At e b (i+3) mem ∧ b.regs.get .rsi = (s.regs.get .rsi + 1) ∧
      ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  rw [hb,i152Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hx hy
    cases g <;> first | rfl | exact (hrsi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i32Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i32 p) s) :
    At e b (i+7) mem ∧ b.regs.get .rax = s.regs.get .rsi * addr p.bytes ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i32,step_imulr .q .rax _ (some (addr p.bytes)) (show Live s from h.live) rfl rfl]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hg _ _ _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Cpu.readOperand,getReg_q,Value.writeView,Regs.get_set_same,mulExact,trunc_q]
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i90Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i90 p) s) :
    At e b (i+7) mem ∧ b.regs.get .rax = s.regs.get .rsi * addr p.bytes ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i90,step_imulr .q .rax _ (some (addr p.bytes)) (show Live s from h.live) rfl rfl]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hg _ _ _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Cpu.readOperand,getReg_q,Value.writeView,Regs.get_set_same,mulExact,trunc_q]
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i113Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i113 p) s) :
    At e b (i+7) mem ∧ b.regs.get .rdx = s.regs.get .rdx * addr p.bytes ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i113,step_imulr .q .rdx _ (some (addr p.bytes)) (show Live s from h.live) rfl rfl]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ _ _ _ _ _ hg _
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Cpu.readOperand,getReg_q,Value.writeView,Regs.get_set_same,mulExact,trunc_q]
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i181Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i181 p) s) :
    At e b (i+7) mem ∧ b.regs.get .rax = s.regs.get .rsi * addr p.bytes ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i181,step_imulr .q .rax _ (some (addr p.bytes)) (show Live s from h.live) rfl rfl]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hg _ _ _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Cpu.readOperand,getReg_q,Value.writeView,Regs.get_set_same,mulExact,trunc_q]
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i71Step {s : Cpu} (h : s.ms = none) :
    X86.step i71 s = (s.writeMem .q (s.regs.get .rax + addr 208) (1)).setRip (s.rip + 11) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i71,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i141Step {s : Cpu} (h : s.ms = none) :
    X86.step i141 s = (s.writeMem .q (s.regs.get .rax + addr 208) (1)).setRip (s.rip + 11) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i141,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i157Step {s : Cpu} (h : s.ms = none) :
    X86.step i157 s = (s.writeMem .q (s.regs.get .rax + addr 208) (0)).setRip (s.rip + 11) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i157,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i203Step {s : Cpu} (h : s.ms = none) :
    X86.step i203 s = (s.writeMem .q (s.regs.get .rcx + addr 0) (s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i203,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i207Step {s : Cpu} (h : s.ms = none) :
    X86.step i207 s = (s.writeMem .q (s.regs.get .rcx + addr 0) (33)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i207,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i13Step {s : Cpu} (h : s.ms = none) :
    X86.step i13 s = (s.setFlags (Flags.sub .q (s.regs.get .rsi) (s.regs.get .r8) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i13,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i13Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i13 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rsi) (s.regs.get .r8) s.flags)).flags := by
  rw [hb,i13Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem i42Step {s : Cpu} (h : s.ms = none) :
    X86.step i42 s = (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.get .rax + addr 208)) (2) s.flags)).setRip (s.rip + 8) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i42,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i42Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i42 s) :
    At e b (i+8) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.get .rax + addr 208)) (2) s.flags)).flags := by
  rw [hb,i42Step h.live]
  exact ⟨h.same (len := 8) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem i56Step {s : Cpu} (h : s.ms = none) :
    X86.step i56 s = (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rdx &&& s.regs.get .rdx) s.undefBit.1 s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i56,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i56Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i56 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rdx &&& s.regs.get .rdx) s.undefBit.1 s.flags)).flags := by
  rw [hb,i56Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem i61Step {s : Cpu} (h : s.ms = none) :
    X86.step i61 s = (s.setFlags (Flags.sub .q (s.regs.get .rdx) (1) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i61,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i61Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i61 s) :
    At e b (i+4) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rdx) (1) s.flags)).flags := by
  rw [hb,i61Step h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem i85Step {s : Cpu} (h : s.ms = none) :
    X86.step i85 s = (s.setFlags (Flags.sub .q (s.regs.get .rsi) (s.regs.get .r8) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i85,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i85Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i85 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rsi) (s.regs.get .r8) s.flags)).flags := by
  rw [hb,i85Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem i107Step {s : Cpu} (h : s.ms = none) :
    X86.step i107 s = (s.setFlags (Flags.sub .q (s.regs.get .rdx) (-1) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i107,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i107Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i107 s) :
    At e b (i+4) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rdx) (-1) s.flags)).flags := by
  rw [hb,i107Step h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem i120Step {s : Cpu} (h : s.ms = none) :
    X86.step i120 s = (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.get .r9 + s.regs.get .rdx + addr 208)) (1) s.flags)).setRip (s.rip + 9) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i120,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i120Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i120 s) :
    At e b (i+9) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.get .r9 + s.regs.get .rdx + addr 208)) (1) s.flags)).flags := by
  rw [hb,i120Step h.live]
  exact ⟨h.same (len := 9) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem i131Step {s : Cpu} (h : s.ms = none) :
    X86.step i131 s = (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.get .rax + addr 208)) (2) s.flags)).setRip (s.rip + 8) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i131,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i131Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i131 s) :
    At e b (i+8) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.get .rax + addr 208)) (2) s.flags)).flags := by
  rw [hb,i131Step h.live]
  exact ⟨h.same (len := 8) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem i175Step {s : Cpu} (h : s.ms = none) :
    X86.step i175 s = (s.setFlags (Flags.sub .q (s.regs.get .rsi) (-1) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i175,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i175Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i175 s) :
    At e b (i+4) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rsi) (-1) s.flags)).flags := by
  rw [hb,i175Step h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem i191Step {s : Cpu} (h : s.ms = none) :
    X86.step i191 s = (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.get .rax + addr 208)) (2) s.flags)).setRip (s.rip + 8) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i191,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i191Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i191 s) :
    At e b (i+8) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.get .rax + addr 208)) (2) s.flags)).flags := by
  rw [hb,i191Step h.live]
  exact ⟨h.same (len := 8) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩
private theorem jump16 {e : Env} {s t : Cpu} {mem : Mem} {a : Args}
    (img : bytesLoaded (imageBytes a.shape) e.base mem) (h : At e s 16 mem) (ht : t = step i16 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ae s.flags = decide P) :
    At e t (if P then 207 else 22) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 6 = e.base + addr 22 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (185) = e.base + addr 207 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (185)) = true := by
    rw [jump]
    exact (img.2 ⟨207,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 207 else e.base+addr 22} := by
    rw [ht,i16,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump50 {e : Env} {s t : Cpu} {mem : Mem} {a : Args}
    (img : bytesLoaded (imageBytes a.shape) e.base mem) (h : At e s 50 mem) (ht : t = step i50 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 201 else 56) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 6 = e.base + addr 56 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (145) = e.base + addr 201 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (145)) = true := by
    rw [jump]
    exact (img.2 ⟨201,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 201 else e.base+addr 56} := by
    rw [ht,i50,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump59 {e : Env} {s t : Cpu} {mem : Mem} {a : Args}
    (img : bytesLoaded (imageBytes a.shape) e.base mem) (h : At e s 59 mem) (ht : t = step i59 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .e s.flags = decide P) :
    At e t (if P then 157 else 61) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 61 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (96) = e.base + addr 157 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (96)) = true := by
    rw [jump]
    exact (img.2 ⟨157,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 157 else e.base+addr 61} := by
    rw [ht,i59,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump65 {e : Env} {s t : Cpu} {mem : Mem} {a : Args}
    (img : bytesLoaded (imageBytes a.shape) e.base mem) (h : At e s 65 mem) (ht : t = step i65 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 201 else 71) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 6 = e.base + addr 71 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (130) = e.base + addr 201 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (130)) = true := by
    rw [jump]
    exact (img.2 ⟨201,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 201 else e.base+addr 71} := by
    rw [ht,i65,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump88 {e : Env} {s t : Cpu} {mem : Mem} {a : Args}
    (img : bytesLoaded (imageBytes a.shape) e.base mem) (h : At e s 88 mem) (ht : t = step i88 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ae s.flags = decide P) :
    At e t (if P then 201 else 90) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 90 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (111) = e.base + addr 201 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (111)) = true := by
    rw [jump]
    exact (img.2 ⟨201,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 201 else e.base+addr 90} := by
    rw [ht,i88,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump111 {e : Env} {s t : Cpu} {mem : Mem} {a : Args}
    (img : bytesLoaded (imageBytes a.shape) e.base mem) (h : At e s 111 mem) (ht : t = step i111 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .e s.flags = decide P) :
    At e t (if P then 152 else 113) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 113 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (39) = e.base + addr 152 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (39)) = true := by
    rw [jump]
    exact (img.2 ⟨152,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 152 else e.base+addr 113} := by
    rw [ht,i111,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump129 {e : Env} {s t : Cpu} {mem : Mem} {a : Args}
    (img : bytesLoaded (imageBytes a.shape) e.base mem) (h : At e s 129 mem) (ht : t = step i129 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 152 else 131) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 131 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (21) = e.base + addr 152 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (21)) = true := by
    rw [jump]
    exact (img.2 ⟨152,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 152 else e.base+addr 131} := by
    rw [ht,i129,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump139 {e : Env} {s t : Cpu} {mem : Mem} {a : Args}
    (img : bytesLoaded (imageBytes a.shape) e.base mem) (h : At e s 139 mem) (ht : t = step i139 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 152 else 141) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 141 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (11) = e.base + addr 152 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (11)) = true := by
    rw [jump]
    exact (img.2 ⟨152,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 152 else e.base+addr 141} := by
    rw [ht,i139,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump179 {e : Env} {s t : Cpu} {mem : Mem} {a : Args}
    (img : bytesLoaded (imageBytes a.shape) e.base mem) (h : At e s 179 mem) (ht : t = step i179 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .e s.flags = decide P) :
    At e t (if P then 201 else 181) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 181 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (20) = e.base + addr 201 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (20)) = true := by
    rw [jump]
    exact (img.2 ⟨201,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 201 else e.base+addr 181} := by
    rw [ht,i179,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump199 {e : Env} {s t : Cpu} {mem : Mem} {a : Args}
    (img : bytesLoaded (imageBytes a.shape) e.base mem) (h : At e s 199 mem) (ht : t = step i199 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .e s.flags = decide P) :
    At e t (if P then 157 else 201) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 201 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (-44) = e.base + addr 157 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-44)) = true := by
    rw [jump]
    exact (img.2 ⟨157,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 157 else e.base+addr 201} := by
    rw [ht,i199,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem back {e : Env} {s t : Cpu} {mem : Mem} {a : Args}
    (img : bytesLoaded (imageBytes a.shape) e.base mem) (h : At e s 155 mem) (ht : t = step i155 s) :
    At e t 85 mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-72) = e.base + addr 85 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-72)) = true := by
    rw [jump]
    exact (img.2 ⟨85,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,i155,step_jmp_rel (-72) live canon]
  refine ⟨⟨h.live,jump,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp

private theorem cc_ne (a b : Val) (f : X86.Flags) :
    Cc.eval .ne (X86.Flags.sub .q a b f) = decide (a ≠ b) := by
  change (!Cc.eval .e (X86.Flags.sub .q a b f)) = _
  simp [cc_eq]
private theorem cc_ae (a b : Val) (f : X86.Flags) :
    Cc.eval .ae (X86.Flags.sub .q a b f) = decide (¬ a < b) := by
  change (!Cc.eval .b (X86.Flags.sub .q a b f)) = _
  rw [ccBelow];by_cases h : a < b <;> simp only [h,decide_true,decide_false,not_true_eq_false,not_false_eq_true] <;> rfl
private theorem cc_test (s : Cpu) :
    Cc.eval .e (s.undefBit.2.setFlags (X86.Flags.logic .q (s.regs.get .rdx &&& s.regs.get .rdx)
      s.undefBit.1 s.flags)).flags = decide (s.regs.get .rdx = 0) := by
  simp [Cpu.setFlags,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q]
  <;> try rfl
private theorem wordEq (i j : Nat) (hi : i < 2^64) (hj : j < 2^64) :
    addr i = addr j ↔ i = j := by
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj]

private theorem parentEq (m : Memory) (a : Args) (i : Nat) :
    addr (parent m a i) = -1#64 ↔ parent m a i = missing := by
  have lt : parent m a i < 2^64 := by
    unfold parent;split
    · exact SeenSize.u64At_lt ..
    · decide
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt]
  rfl
def plan (e : Env) (a : Args) : Schedule Log where
  done := (e.base+addr 201,zeroStatus) :: (e.base+addr 203,i203) :: (e.base+addr 206,returnInstr) :: []
  unknown := (e.base+addr 207,i207) :: (e.base+addr 214,zeroStatus) :: (e.base+addr 216,returnInstr) :: []
  beginLog tail := (e.base+addr 0,i0) :: (e.base+addr 3,i3) :: (e.base+addr 6,i6) :: (e.base+addr 13,i13) :: (e.base+addr 16,i16) :: tail
  checkRow _i tail := (e.base+addr 22,i22) :: (e.base+addr 29,i29) :: (e.base+addr 32,(i32 a.shape)) :: (e.base+addr 39,i39) :: (e.base+addr 42,i42) :: (e.base+addr 50,i50) :: tail
  question tail := (e.base+addr 56,i56) :: (e.base+addr 59,i59) :: tail
  other tail := (e.base+addr 61,i61) :: (e.base+addr 65,i65) :: tail
  valid tail := tail
  invalid _i tail := (e.base+addr 71,i71) :: (e.base+addr 82,i82) :: tail
  loop tail := (e.base+addr 85,i85) :: (e.base+addr 88,i88) :: tail
  edge _i tail := (e.base+addr 90,(i90 a.shape)) :: (e.base+addr 97,i97) :: (e.base+addr 100,i100) :: (e.base+addr 107,i107) :: (e.base+addr 111,i111) :: tail
  parentStatus _i tail := (e.base+addr 113,(i113 a.shape)) :: (e.base+addr 120,i120) :: (e.base+addr 129,i129) :: tail
  ownStatus _i tail := (e.base+addr 131,i131) :: (e.base+addr 139,i139) :: tail
  mark _i tail := (e.base+addr 141,i141) :: tail
  again tail := (e.base+addr 152,i152) :: (e.base+addr 155,i155) :: tail
  ascend _i tail := (e.base+addr 157,i157) :: (e.base+addr 168,i168) :: (e.base+addr 175,i175) :: (e.base+addr 179,i179) :: tail
  ancestor _i tail := (e.base+addr 181,(i181 a.shape)) :: (e.base+addr 188,i188) :: (e.base+addr 191,i191) :: (e.base+addr 199,i199) :: tail

def dataPlan (e : Env) (a : Args) : Schedule (List DataAccess) where
  done := ⟨true,addr (a.out),8⟩ :: ⟨false,e.cpu.regs.get .rsp,8⟩ :: []
  unknown := ⟨true,addr (a.out),8⟩ :: ⟨false,e.cpu.regs.get .rsp,8⟩ :: []
  beginLog tail := ⟨false,addr (a.node),8⟩ :: ⟨false,addr (a.slot),8⟩ :: ⟨false,addr (a.store+272),8⟩ :: tail
  checkRow i tail := ⟨false,addr (a.store+264),8⟩ :: ⟨false,addr (cell a i),8⟩ :: tail
  question tail := tail
  other tail := tail
  valid tail := tail
  invalid i tail := ⟨true,addr (cell a i),8⟩ :: tail
  loop tail := tail
  edge i tail := ⟨false,addr (row a i+264),8⟩ :: tail
  parentStatus i tail := ⟨false,addr (cell a i),8⟩ :: tail
  ownStatus i tail := ⟨false,addr (cell a i),8⟩ :: tail
  mark i tail := ⟨true,addr (cell a i),8⟩ :: tail
  again tail := tail
  ascend i tail := ⟨true,addr (cell a i),8⟩ :: ⟨false,addr (row a i+264),8⟩ :: tail
  ancestor i tail := ⟨false,addr (cell a i),8⟩ :: tail

def trace (e : Env) (m : Memory) (a : Args) := (plan e a).path m a
def accesses (e : Env) (m : Memory) (a : Args) := (dataPlan e a).path m a
variable {e : Env} {m : Memory} {a : Args} {b : Mem}

private theorem finish (he : Entry m a) (ha : admitted e m a)
    {s201 : Cpu} (H201 : At e s201 201 b) (img : bytesLoaded (imageBytes a.shape) e.base b)
    (mem : Realizes m a (ref m a) b.read) (v : verdict m a = 0) :
    Runs e m a s201 (plan e a).done (dataPlan e a).done := by
  obtain ⟨s203,eq201⟩ : ∃ t, t = step zeroStatus s201 := ⟨_,rfl⟩
  obtain ⟨H203,set201,keep201⟩ := i163Write H201 eq201
  have out203 : s203.regs.get .rcx = addr a.out :=
    (H203.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.argValues 3 (by simp [argsList]))
  obtain ⟨s206,eq203⟩ : ∃ t, t = step i203 s203 := ⟨_,rfl⟩
  have loc203 : s203.regs.get .rcx + addr 0 = addr a.out := by rw [out203];exact BitVec.add_zero _
  have regs203 : s206.regs = s203.regs := by rw [eq203,i203Step H203.live];rfl
  let b206 := b.writeSize .q (addr a.out) (addr (0))
  have H206 : At e s206 206 b206 := by
    rw [eq203,i203Step H203.live,loc203,set201]
    exact ⟨H203.live,by rw [Cpu.setRip_rip,H203.pc,BitVec.add_assoc];rfl,
      by change s203.mem.writeSize _ _ _ = _;rw [H203.memory] <;> rfl,H203.regs,H203.direction,H203.fp⟩
  obtain ⟨img206,w203⟩ := write ha (old := b) img a.out (0) he.outFits (by decide) (fun _ h => Or.inl h)
  have obs203 : accessOf i203 s203 = [⟨true,addr a.out,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i203,Ea.addr,Ea.offset] <;> simpa [addr] using loc203
  have written : Write b.read a.out (verdict m a) b206.read := by rw [v];exact w203
  have last := done he ha 206 rfl (by decide) s206 H206 img206 (by
    rw [regs203,set201]
    exact close he mem written)
  have rest := last
  have run203 := prepend ha H203 (H203.memory.symm ▸ img) (op := i203) rfl (by change 203 + 3 ≤ 217;decide) eq203 rfl rfl rfl obs203 rest
  have run201 := prepend ha H201 (H201.memory.symm ▸ img) (op := zeroStatus) rfl (by change 201 + 2 ≤ 217;decide) eq201 rfl rfl rfl (items := []) rfl run203
  exact run201

private theorem unknown (he : Entry m a) (ha : admitted e m a)
    {s207 : Cpu} (H207 : At e s207 207 b) (img : bytesLoaded (imageBytes a.shape) e.base b)
    (mem : Realizes m a (ref m a) b.read) (v : verdict m a = 33) :
    Runs e m a s207 (plan e a).unknown (dataPlan e a).unknown := by
  have out207 : s207.regs.get .rcx = addr a.out :=
    (H207.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.argValues 3 (by simp [argsList]))
  obtain ⟨s214,eq207⟩ : ∃ t, t = step i207 s207 := ⟨_,rfl⟩
  have loc207 : s207.regs.get .rcx + addr 0 = addr a.out := by rw [out207];exact BitVec.add_zero _
  have regs207 : s214.regs = s207.regs := by rw [eq207,i207Step H207.live];rfl
  let b214 := b.writeSize .q (addr a.out) (addr (33))
  have H214 : At e s214 214 b214 := by
    rw [eq207,i207Step H207.live,loc207]
    exact ⟨H207.live,by rw [Cpu.setRip_rip,H207.pc,BitVec.add_assoc];rfl,
      by change s207.mem.writeSize _ _ _ = _;rw [H207.memory] <;> rfl,H207.regs,H207.direction,H207.fp⟩
  obtain ⟨img214,w207⟩ := write ha (old := b) img a.out (33) he.outFits (by decide) (fun _ h => Or.inl h)
  have obs207 : accessOf i207 s207 = [⟨true,addr a.out,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i207,Ea.addr,Ea.offset] <;> simpa [addr] using loc207
  obtain ⟨s216,eq214⟩ : ∃ t, t = step zeroStatus s214 := ⟨_,rfl⟩
  obtain ⟨H216,set214,keep214⟩ := i163Write H214 eq214
  have written : Write b.read a.out (verdict m a) b214.read := by rw [v];exact w207
  have last := done he ha 216 rfl (by decide) s216 H216 img214 (by
    rw [set214]
    exact close he mem written)
  have rest := last
  have run214 := prepend ha H214 (H214.memory.symm ▸ img214) (op := zeroStatus) rfl (by change 214 + 2 ≤ 217;decide) eq214 rfl rfl rfl (items := []) rfl rest
  have run207 := prepend ha H207 (H207.memory.symm ▸ img) (op := i207) rfl (by change 207 + 7 ≤ 217;decide) eq207 rfl rfl rfl obs207 run214
  exact run207

private def Validate (e : Env) (m : Memory) (a : Args) (n i : Nat) (σ : StorePayloadStatus.Flags) :=
  ∀ ⦃b : Mem⦄ ⦃s : Cpu⦄, At e s 157 b → bytesLoaded (imageBytes a.shape) e.base b →
    Realizes m a σ b.read → s.regs.get .rax = addr (row a i) → s.regs.get .r9 = addr (a.store+start) →
    Runs e m a s ((plan e a).up (parent m a) n i σ) ((dataPlan e a).up (parent m a) n i σ)

private theorem upStep (he : Entry m a) (ha : admitted e m a)
    (v : verdict m a = 0) (n i : Nat) (σ : StorePayloadStatus.Flags) (live : i < a.size)
    (correct : ref m a = validate (parent m a) (n+1) i σ)
    (go : parent m a i ≠ missing → set σ i 0 (parent m a i) = 2 →
      Validate e m a n (parent m a i) (set σ i 0)) :
    Validate e m a (n+1) i σ := by
  intro b s157 H157 img mem ptr base
  rw [Schedule.up,Schedule.up]
  rw [validate] at correct
  obtain ⟨s168,eq157⟩ : ∃ t, t = step i157 s157 := ⟨_,rfl⟩
  have loc157 : s157.regs.get .rax + addr 208 = addr (cell a i) := by rw [ptr,cell,← BitVec.ofNat_add]
  have regs157 : s168.regs = s157.regs := by rw [eq157,i157Step H157.live];rfl
  let b168 := b.writeSize .q (addr (cell a i)) (addr (0))
  have H168 : At e s168 168 b168 := by
    rw [eq157,i157Step H157.live,loc157]
    exact ⟨H157.live,by rw [Cpu.setRip_rip,H157.pc,BitVec.add_assoc];rfl,
      by change s157.mem.writeSize _ _ _ = _;rw [H157.memory] <;> rfl,H157.regs,H157.direction,H157.fp⟩
  obtain ⟨img168,w157⟩ := write ha (old := b) img (cell a i) (0) (cellFit he live) (by decide) (fun _ h => Or.inr ⟨i,live,h⟩)
  have obs157 : accessOf i157 s157 = [⟨true,addr (cell a i),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i157,Ea.addr,Ea.offset] <;> simpa [addr] using loc157
  have mem168 := mem.put he live w157
  obtain ⟨s175,eq168⟩ : ∃ t, t = step i168 s168 := ⟨_,rfl⟩
  obtain ⟨H175,set168,keep168⟩ := i168Write H168 eq168
  have loc168 : s168.regs.get .rax + addr 264 = addr (row a i+264) := by rw [regs157,ptr,← BitVec.ofNat_add]
  have load168 : s168.mem.readSize .q (s168.regs.get .rax + addr 264) = addr (parent m a i) := by
    rw [loc168,H168.memory,readSize_q_eq_ofNat_u64At _ b168.read _ (fun _ => rfl) (show Fits (row a i+264) 8 by have hf := he.storeFit;have := bounds he live;unfold Fits at hf ⊢;unfold row;omega)]
    rw [mem168.link he live]
  have obs168 : accessOf i168 s168 = [⟨false,addr (row a i+264),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i168,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc168
  obtain ⟨s179,eq175⟩ : ∃ t, t = step i175 s175 := ⟨_,rfl⟩
  obtain ⟨H179,regs175,flags175⟩ := i175Write H175 eq175
  obtain ⟨s181,eq179⟩ : ∃ t, t = step i179 s179 := ⟨_,rfl⟩
  obtain ⟨H181,regs179⟩ := jump179 (a := a) img168 H179 eq179 (parent m a i = missing) (by
    rw [flags175];change Cc.eval .e (Flags.sub .q _ _ _) = _
    rw [cc_eq,set168,load168,show (-1 : Val) = -1#64 by rfl];simp only [parentEq])
  by_cases lost : parent m a i = missing
  case pos =>
    simp only [ite_eq_left lost] at H181 correct ⊢
    have rest := finish he ha H181 img168 (correct.symm ▸ mem168) v
    have run179 := prepend ha H179 (H179.memory.symm ▸ img168) (op := i179) rfl (by change 179 + 2 ≤ 217;decide) eq179 rfl rfl rfl (items := []) rfl rest
    have run175 := prepend ha H175 (H175.memory.symm ▸ img168) (op := i175) rfl (by change 175 + 4 ≤ 217;decide) eq175 rfl rfl rfl (items := []) rfl run179
    have run168 := prepend ha H168 (H168.memory.symm ▸ img168) (op := i168) rfl (by change 168 + 7 ≤ 217;decide) eq168 rfl rfl rfl obs168 run175
    have run157 := prepend ha H157 (H157.memory.symm ▸ img) (op := i157) rfl (by change 157 + 11 ≤ 217;decide) eq157 rfl rfl rfl obs157 run168
    exact run157
  simp only [ite_eq_right lost] at H181 correct ⊢
  have next := Nat.lt_trans ((he.order i live).resolve_left lost) live
  obtain ⟨s188,eq181⟩ : ∃ t, t = step (i181 a.shape) s181 := ⟨_,rfl⟩
  obtain ⟨H188,set181,keep181⟩ := i181Write a.shape H181 eq181
  obtain ⟨s191,eq188⟩ : ∃ t, t = step i188 s188 := ⟨_,rfl⟩
  obtain ⟨H191,set188,keep188⟩ := i188Write H188 eq188
  have ptr191 : s191.regs.get .rax = addr (row a (parent m a i)) := by
    rw [set188,set181,regs179,regs175,set168,load168,keep181 .r9 (by decide),regs179,regs175,keep168 .r9 (by decide),regs157,base,BitVec.add_comm,rowAddr]
  obtain ⟨s199,eq191⟩ : ∃ t, t = step i191 s191 := ⟨_,rfl⟩
  obtain ⟨H199,regs191,flags191⟩ := i191Write H191 eq191
  have loc191 : s191.regs.get .rax + addr 208 = addr (row a (parent m a i)+208) := by rw [ptr191,← BitVec.ofNat_add]
  have load191 : s191.mem.readSize .q (s191.regs.get .rax + addr 208) = addr (set σ i 0 (parent m a i)) := by
    rw [loc191,H191.memory,readSize_q_eq_ofNat_u64At _ b168.read _ (fun _ => rfl) (show Fits (row a (parent m a i)+208) 8 from cellFit he next)]
    rw [mem168.read next]
  have obs191 : accessOf i191 s191 = [⟨false,addr (row a (parent m a i)+208),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i191,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc191
  obtain ⟨s201,eq199⟩ : ∃ t, t = step i199 s199 := ⟨_,rfl⟩
  obtain ⟨H201,regs199⟩ := jump199 (a := a) img168 H199 eq199 (set σ i 0 (parent m a i) = 2) (by
    rw [flags191];change Cc.eval .e (Flags.sub .q _ _ _) = _
    rw [cc_eq,load191,show (2 : Val) = addr 2 by rfl];simp only [ne_eq,wordEq (set σ i 0 (parent m a i)) 2 ((mem168.1 _ next).1) (by decide)])
  by_cases yes : set σ i 0 (parent m a i) = 2
  case neg =>
    simp only [ite_eq_right yes] at H201 correct ⊢
    have rest := finish he ha H201 img168 (correct.symm ▸ mem168) v
    have run199 := prepend ha H199 (H199.memory.symm ▸ img168) (op := i199) rfl (by change 199 + 2 ≤ 217;decide) eq199 rfl rfl rfl (items := []) rfl rest
    have run191 := prepend ha H191 (H191.memory.symm ▸ img168) (op := i191) rfl (by change 191 + 8 ≤ 217;decide) eq191 rfl rfl rfl obs191 run199
    have run188 := prepend ha H188 (H188.memory.symm ▸ img168) (op := i188) rfl (by change 188 + 3 ≤ 217;decide) eq188 rfl rfl rfl (items := []) rfl run191
    have run181 := prepend ha H181 (H181.memory.symm ▸ img168) (op := (i181 a.shape)) rfl (by change 181 + 7 ≤ 217;decide) eq181 rfl rfl rfl (items := []) rfl run188
    have run179 := prepend ha H179 (H179.memory.symm ▸ img168) (op := i179) rfl (by change 179 + 2 ≤ 217;decide) eq179 rfl rfl rfl (items := []) rfl run181
    have run175 := prepend ha H175 (H175.memory.symm ▸ img168) (op := i175) rfl (by change 175 + 4 ≤ 217;decide) eq175 rfl rfl rfl (items := []) rfl run179
    have run168 := prepend ha H168 (H168.memory.symm ▸ img168) (op := i168) rfl (by change 168 + 7 ≤ 217;decide) eq168 rfl rfl rfl obs168 run175
    have run157 := prepend ha H157 (H157.memory.symm ▸ img) (op := i157) rfl (by change 157 + 11 ≤ 217;decide) eq157 rfl rfl rfl obs157 run168
    exact run157
  simp only [ite_eq_left yes] at H201 ⊢
  have rest := go lost yes H201 img168 mem168
    (by rw [regs199,regs191,ptr191] <;> rfl)
    (by rw [regs199,regs191,keep188 .r9 (by decide),keep181 .r9 (by decide),regs179,regs175,keep168 .r9 (by decide),regs157,base] <;> rfl)
  have run199 := prepend ha H199 (H199.memory.symm ▸ img168) (op := i199) rfl (by change 199 + 2 ≤ 217;decide) eq199 rfl rfl rfl (items := []) rfl rest
  have run191 := prepend ha H191 (H191.memory.symm ▸ img168) (op := i191) rfl (by change 191 + 8 ≤ 217;decide) eq191 rfl rfl rfl obs191 run199
  have run188 := prepend ha H188 (H188.memory.symm ▸ img168) (op := i188) rfl (by change 188 + 3 ≤ 217;decide) eq188 rfl rfl rfl (items := []) rfl run191
  have run181 := prepend ha H181 (H181.memory.symm ▸ img168) (op := (i181 a.shape)) rfl (by change 181 + 7 ≤ 217;decide) eq181 rfl rfl rfl (items := []) rfl run188
  have run179 := prepend ha H179 (H179.memory.symm ▸ img168) (op := i179) rfl (by change 179 + 2 ≤ 217;decide) eq179 rfl rfl rfl (items := []) rfl run181
  have run175 := prepend ha H175 (H175.memory.symm ▸ img168) (op := i175) rfl (by change 175 + 4 ≤ 217;decide) eq175 rfl rfl rfl (items := []) rfl run179
  have run168 := prepend ha H168 (H168.memory.symm ▸ img168) (op := i168) rfl (by change 168 + 7 ≤ 217;decide) eq168 rfl rfl rfl obs168 run175
  have run157 := prepend ha H157 (H157.memory.symm ▸ img) (op := i157) rfl (by change 157 + 11 ≤ 217;decide) eq157 rfl rfl rfl obs157 run168
  exact run157

private theorem up (he : Entry m a) (ha : admitted e m a)
    (v : verdict m a = 0) (n i : Nat) (σ : StorePayloadStatus.Flags) (live : i < a.size) (cap : i < n)
    (correct : ref m a = validate (parent m a) n i σ) : Validate e m a n i σ := by
  induction n generalizing i σ with
  | zero => omega
  | succ n ih =>
    apply upStep he ha v n i σ live correct
    intro edge yes
    have lt := (he.order i live).resolve_left edge
    exact ih _ _ (Nat.lt_trans lt live) (by omega)
      (by rw [correct,validate,ite_eq_right edge,ite_eq_left yes])

private def Down (e : Env) (m : Memory) (a : Args) (n i : Nat) (σ : StorePayloadStatus.Flags) :=
  ∀ ⦃b : Mem⦄ ⦃s : Cpu⦄, At e s 85 b → bytesLoaded (imageBytes a.shape) e.base b →
    Realizes m a σ b.read → s.regs.get .rsi = addr i → s.regs.get .r8 = addr a.size →
    s.regs.get .r9 = addr (a.store+start) →
    Runs e m a s ((plan e a).down (parent m a) n i σ) ((dataPlan e a).down (parent m a) n i σ)

private theorem nextRow (ha : admitted e m a) (n i : Nat) (σ : StorePayloadStatus.Flags)
    (go : Down e m a n (i+1) σ)
    {s152 : Cpu} (H152 : At e s152 152 b) (img : bytesLoaded (imageBytes a.shape) e.base b)
    (mem : Realizes m a σ b.read) (idx : s152.regs.get .rsi = addr i)
    (count : s152.regs.get .r8 = addr a.size) (base : s152.regs.get .r9 = addr (a.store+start)) :
    Runs e m a s152 ((plan e a).again ((plan e a).down (parent m a) n (i+1) σ))
      ((dataPlan e a).again ((dataPlan e a).down (parent m a) n (i+1) σ)) := by
  obtain ⟨s155,eq152⟩ : ∃ t, t = step i152 s152 := ⟨_,rfl⟩
  obtain ⟨H155,set152,keep152⟩ := i152Write H152 eq152
  obtain ⟨s157,eq155⟩ : ∃ t, t = step i155 s155 := ⟨_,rfl⟩
  obtain ⟨H157,regs155⟩ := back (a := a) img H155 eq155
  have rest := go H157 img mem
      (by rw [regs155,set152,idx,show addr (i+1) = addr i + addr 1 from BitVec.ofNat_add ..] <;> rfl)
      (by rw [regs155,keep152 .r8 (by decide),count] <;> rfl)
      (by rw [regs155,keep152 .r9 (by decide),base] <;> rfl)
  have run155 := prepend ha H155 (H155.memory.symm ▸ img) (op := i155) rfl (by change 155 + 2 ≤ 217;decide) eq155 rfl rfl rfl (items := []) rfl rest
  have run152 := prepend ha H152 (H152.memory.symm ▸ img) (op := i152) rfl (by change 152 + 3 ≤ 217;decide) eq152 rfl rfl rfl (items := []) rfl run155
  exact run152

private theorem downStep (he : Entry m a) (ha : admitted e m a) (n i : Nat)
    (σ : StorePayloadStatus.Flags) (live : i < a.size)
    (go : Down e m a n (i+1) (propagate (parent m a) σ i)) : Down e m a (n+1) i σ := by
  intro b s85 H85 img mem idx count base
  rw [Schedule.down,Schedule.down]
  obtain ⟨s88,eq85⟩ : ∃ t, t = step i85 s85 := ⟨_,rfl⟩
  obtain ⟨H88,regs85,flags85⟩ := i85Write H85 eq85
  obtain ⟨s90,eq88⟩ : ∃ t, t = step i88 s88 := ⟨_,rfl⟩
  obtain ⟨H90,regs88⟩ := jump88 (a := a) img H88 eq88 (¬ i < a.size) (by
    rw [flags85];change Cc.eval .ae (Flags.sub .q _ _ _) = _
    rw [cc_ae,idx,count]
    simp only [BitVec.lt_def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (sizeBound he),
      Nat.mod_eq_of_lt (show i < 2^64 from Nat.lt_trans live (sizeBound he))])
  rw [ite_eq_right (fun h => h live)] at H90
  obtain ⟨s97,eq90⟩ : ∃ t, t = step (i90 a.shape) s90 := ⟨_,rfl⟩
  obtain ⟨H97,set90,keep90⟩ := i90Write a.shape H90 eq90
  obtain ⟨s100,eq97⟩ : ∃ t, t = step i97 s97 := ⟨_,rfl⟩
  obtain ⟨H100,set97,keep97⟩ := i97Write H97 eq97
  have ptr100 : s100.regs.get .rax = addr (row a i) := by
    rw [set97,set90,regs88,regs85,idx,keep90 .r9 (by decide),regs88,regs85,base,BitVec.add_comm,rowAddr]
  obtain ⟨s107,eq100⟩ : ∃ t, t = step i100 s100 := ⟨_,rfl⟩
  obtain ⟨H107,set100,keep100⟩ := i100Write H100 eq100
  have loc100 : s100.regs.get .rax + addr 264 = addr (row a i+264) := by rw [ptr100,← BitVec.ofNat_add]
  have load100 : s100.mem.readSize .q (s100.regs.get .rax + addr 264) = addr (parent m a i) := by
    rw [loc100,H100.memory,readSize_q_eq_ofNat_u64At _ b.read _ (fun _ => rfl) (show Fits (row a i+264) 8 by have hf := he.storeFit;have := bounds he live;unfold Fits at hf ⊢;unfold row;omega)]
    rw [mem.link he live]
  have obs100 : accessOf i100 s100 = [⟨false,addr (row a i+264),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i100,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc100
  obtain ⟨s111,eq107⟩ : ∃ t, t = step i107 s107 := ⟨_,rfl⟩
  obtain ⟨H111,regs107,flags107⟩ := i107Write H107 eq107
  obtain ⟨s113,eq111⟩ : ∃ t, t = step i111 s111 := ⟨_,rfl⟩
  obtain ⟨H113,regs111⟩ := jump111 (a := a) img H111 eq111 (parent m a i = missing) (by
    rw [flags107];change Cc.eval .e (Flags.sub .q _ _ _) = _
    rw [cc_eq,set100,load100,show (-1 : Val) = -1#64 by rfl];simp only [parentEq])
  by_cases lost : parent m a i = missing
  case pos =>
    simp only [ite_eq_left lost] at H113 ⊢
    have same : propagate (parent m a) σ i = σ := by rw [propagate,ite_eq_left lost]
    have out : Realizes m a (propagate (parent m a) σ i) b.read := by rw [same];exact mem
    have rest := nextRow ha n i _ go H113 img out
      (by rw [regs111,regs107,keep100 .rsi (by decide),keep97 .rsi (by decide),keep90 .rsi (by decide),regs88,regs85,idx] <;> rfl)
      (by rw [regs111,regs107,keep100 .r8 (by decide),keep97 .r8 (by decide),keep90 .r8 (by decide),regs88,regs85,count] <;> rfl)
      (by rw [regs111,regs107,keep100 .r9 (by decide),keep97 .r9 (by decide),keep90 .r9 (by decide),regs88,regs85,base] <;> rfl)
    have run111 := prepend ha H111 (H111.memory.symm ▸ img) (op := i111) rfl (by change 111 + 2 ≤ 217;decide) eq111 rfl rfl rfl (items := []) rfl rest
    have run107 := prepend ha H107 (H107.memory.symm ▸ img) (op := i107) rfl (by change 107 + 4 ≤ 217;decide) eq107 rfl rfl rfl (items := []) rfl run111
    have run100 := prepend ha H100 (H100.memory.symm ▸ img) (op := i100) rfl (by change 100 + 7 ≤ 217;decide) eq100 rfl rfl rfl obs100 run107
    have run97 := prepend ha H97 (H97.memory.symm ▸ img) (op := i97) rfl (by change 97 + 3 ≤ 217;decide) eq97 rfl rfl rfl (items := []) rfl run100
    have run90 := prepend ha H90 (H90.memory.symm ▸ img) (op := (i90 a.shape)) rfl (by change 90 + 7 ≤ 217;decide) eq90 rfl rfl rfl (items := []) rfl run97
    have run88 := prepend ha H88 (H88.memory.symm ▸ img) (op := i88) rfl (by change 88 + 2 ≤ 217;decide) eq88 rfl rfl rfl (items := []) rfl run90
    have run85 := prepend ha H85 (H85.memory.symm ▸ img) (op := i85) rfl (by change 85 + 3 ≤ 217;decide) eq85 rfl rfl rfl (items := []) rfl run88
    exact run85
  simp only [ite_eq_right lost] at H113 ⊢
  have lp := Nat.lt_trans ((he.order i live).resolve_left lost) live
  obtain ⟨s120,eq113⟩ : ∃ t, t = step (i113 a.shape) s113 := ⟨_,rfl⟩
  obtain ⟨H120,set113,keep113⟩ := i113Write a.shape H113 eq113
  have ptr120 : s120.regs.get .r9 + s120.regs.get .rdx = addr (row a (parent m a i)) := by
    rw [keep113 .r9 (by decide),regs111,regs107,keep100 .r9 (by decide),keep97 .r9 (by decide),keep90 .r9 (by decide),regs88,regs85,base,set113,regs111,regs107,set100,load100,rowAddr]
  obtain ⟨s129,eq120⟩ : ∃ t, t = step i120 s120 := ⟨_,rfl⟩
  obtain ⟨H129,regs120,flags120⟩ := i120Write H120 eq120
  have loc120 : s120.regs.get .r9 + s120.regs.get .rdx + addr 208 = addr (row a (parent m a i)+208) := by rw [ptr120,← BitVec.ofNat_add]
  have load120 : s120.mem.readSize .q (s120.regs.get .r9 + s120.regs.get .rdx + addr 208) = addr (σ (parent m a i)) := by
    rw [loc120,H120.memory,readSize_q_eq_ofNat_u64At _ b.read _ (fun _ => rfl) (show Fits (row a (parent m a i)+208) 8 from cellFit he lp)]
    rw [mem.read lp]
  have obs120 : accessOf i120 s120 = [⟨false,addr (row a (parent m a i)+208),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i120,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc120
  obtain ⟨s131,eq129⟩ : ∃ t, t = step i129 s129 := ⟨_,rfl⟩
  obtain ⟨H131,regs129⟩ := jump129 (a := a) img H129 eq129 (σ (parent m a i) ≠ 1) (by
    rw [flags120];change Cc.eval .ne (Flags.sub .q _ _ _) = _
    rw [cc_ne,load120,show (1 : Val) = addr 1 by rfl];simp only [ne_eq,wordEq (σ (parent m a i)) 1 ((mem.1 _ lp).1) (by decide)])
  by_cases bad : σ (parent m a i) = 1
  case neg =>
    rw [ite_eq_left bad] at H131
    simp only [ite_eq_right bad]
    have same : propagate (parent m a) σ i = σ := by rw [propagate,ite_eq_right lost,ite_eq_right bad]
    have out : Realizes m a (propagate (parent m a) σ i) b.read := by rw [same];exact mem
    have rest := nextRow ha n i _ go H131 img out
      (by rw [regs129,regs120,keep113 .rsi (by decide),regs111,regs107,keep100 .rsi (by decide),keep97 .rsi (by decide),keep90 .rsi (by decide),regs88,regs85,idx] <;> rfl)
      (by rw [regs129,regs120,keep113 .r8 (by decide),regs111,regs107,keep100 .r8 (by decide),keep97 .r8 (by decide),keep90 .r8 (by decide),regs88,regs85,count] <;> rfl)
      (by rw [regs129,regs120,keep113 .r9 (by decide),regs111,regs107,keep100 .r9 (by decide),keep97 .r9 (by decide),keep90 .r9 (by decide),regs88,regs85,base] <;> rfl)
    have run129 := prepend ha H129 (H129.memory.symm ▸ img) (op := i129) rfl (by change 129 + 2 ≤ 217;decide) eq129 rfl rfl rfl (items := []) rfl rest
    have run120 := prepend ha H120 (H120.memory.symm ▸ img) (op := i120) rfl (by change 120 + 9 ≤ 217;decide) eq120 rfl rfl rfl obs120 run129
    have run113 := prepend ha H113 (H113.memory.symm ▸ img) (op := (i113 a.shape)) rfl (by change 113 + 7 ≤ 217;decide) eq113 rfl rfl rfl (items := []) rfl run120
    have run111 := prepend ha H111 (H111.memory.symm ▸ img) (op := i111) rfl (by change 111 + 2 ≤ 217;decide) eq111 rfl rfl rfl (items := []) rfl run113
    have run107 := prepend ha H107 (H107.memory.symm ▸ img) (op := i107) rfl (by change 107 + 4 ≤ 217;decide) eq107 rfl rfl rfl (items := []) rfl run111
    have run100 := prepend ha H100 (H100.memory.symm ▸ img) (op := i100) rfl (by change 100 + 7 ≤ 217;decide) eq100 rfl rfl rfl obs100 run107
    have run97 := prepend ha H97 (H97.memory.symm ▸ img) (op := i97) rfl (by change 97 + 3 ≤ 217;decide) eq97 rfl rfl rfl (items := []) rfl run100
    have run90 := prepend ha H90 (H90.memory.symm ▸ img) (op := (i90 a.shape)) rfl (by change 90 + 7 ≤ 217;decide) eq90 rfl rfl rfl (items := []) rfl run97
    have run88 := prepend ha H88 (H88.memory.symm ▸ img) (op := i88) rfl (by change 88 + 2 ≤ 217;decide) eq88 rfl rfl rfl (items := []) rfl run90
    have run85 := prepend ha H85 (H85.memory.symm ▸ img) (op := i85) rfl (by change 85 + 3 ≤ 217;decide) eq85 rfl rfl rfl (items := []) rfl run88
    exact run85
  rw [ite_eq_right (fun h => h bad)] at H131
  simp only [ite_eq_left bad]
  have ptr131 : s131.regs.get .rax = addr (row a i) := (by rw [regs129,regs120,keep113 .rax (by decide),regs111,regs107,keep100 .rax (by decide),ptr100] <;> rfl)
  obtain ⟨s139,eq131⟩ : ∃ t, t = step i131 s131 := ⟨_,rfl⟩
  obtain ⟨H139,regs131,flags131⟩ := i131Write H131 eq131
  have loc131 : s131.regs.get .rax + addr 208 = addr (row a i+208) := by rw [ptr131,← BitVec.ofNat_add]
  have load131 : s131.mem.readSize .q (s131.regs.get .rax + addr 208) = addr (σ i) := by
    rw [loc131,H131.memory,readSize_q_eq_ofNat_u64At _ b.read _ (fun _ => rfl) (show Fits (row a i+208) 8 from cellFit he live)]
    rw [mem.read live]
  have obs131 : accessOf i131 s131 = [⟨false,addr (row a i+208),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i131,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc131
  obtain ⟨s141,eq139⟩ : ∃ t, t = step i139 s139 := ⟨_,rfl⟩
  obtain ⟨H141,regs139⟩ := jump139 (a := a) img H139 eq139 (σ i ≠ 2) (by
    rw [flags131];change Cc.eval .ne (Flags.sub .q _ _ _) = _
    rw [cc_ne,load131,show (2 : Val) = addr 2 by rfl];simp only [ne_eq,wordEq (σ i) 2 ((mem.1 _ live).1) (by decide)])
  by_cases pending : σ i = 2
  case neg =>
    rw [ite_eq_left pending] at H141
    simp only [ite_eq_right pending]
    have same : propagate (parent m a) σ i = σ := by rw [propagate,ite_eq_right lost,ite_eq_left bad,ite_eq_right pending]
    have out : Realizes m a (propagate (parent m a) σ i) b.read := by rw [same];exact mem
    have rest := nextRow ha n i _ go H141 img out
      (by rw [regs139,regs131,regs129,regs120,keep113 .rsi (by decide),regs111,regs107,keep100 .rsi (by decide),keep97 .rsi (by decide),keep90 .rsi (by decide),regs88,regs85,idx] <;> rfl)
      (by rw [regs139,regs131,regs129,regs120,keep113 .r8 (by decide),regs111,regs107,keep100 .r8 (by decide),keep97 .r8 (by decide),keep90 .r8 (by decide),regs88,regs85,count] <;> rfl)
      (by rw [regs139,regs131,regs129,regs120,keep113 .r9 (by decide),regs111,regs107,keep100 .r9 (by decide),keep97 .r9 (by decide),keep90 .r9 (by decide),regs88,regs85,base] <;> rfl)
    have run139 := prepend ha H139 (H139.memory.symm ▸ img) (op := i139) rfl (by change 139 + 2 ≤ 217;decide) eq139 rfl rfl rfl (items := []) rfl rest
    have run131 := prepend ha H131 (H131.memory.symm ▸ img) (op := i131) rfl (by change 131 + 8 ≤ 217;decide) eq131 rfl rfl rfl obs131 run139
    have run129 := prepend ha H129 (H129.memory.symm ▸ img) (op := i129) rfl (by change 129 + 2 ≤ 217;decide) eq129 rfl rfl rfl (items := []) rfl run131
    have run120 := prepend ha H120 (H120.memory.symm ▸ img) (op := i120) rfl (by change 120 + 9 ≤ 217;decide) eq120 rfl rfl rfl obs120 run129
    have run113 := prepend ha H113 (H113.memory.symm ▸ img) (op := (i113 a.shape)) rfl (by change 113 + 7 ≤ 217;decide) eq113 rfl rfl rfl (items := []) rfl run120
    have run111 := prepend ha H111 (H111.memory.symm ▸ img) (op := i111) rfl (by change 111 + 2 ≤ 217;decide) eq111 rfl rfl rfl (items := []) rfl run113
    have run107 := prepend ha H107 (H107.memory.symm ▸ img) (op := i107) rfl (by change 107 + 4 ≤ 217;decide) eq107 rfl rfl rfl (items := []) rfl run111
    have run100 := prepend ha H100 (H100.memory.symm ▸ img) (op := i100) rfl (by change 100 + 7 ≤ 217;decide) eq100 rfl rfl rfl obs100 run107
    have run97 := prepend ha H97 (H97.memory.symm ▸ img) (op := i97) rfl (by change 97 + 3 ≤ 217;decide) eq97 rfl rfl rfl (items := []) rfl run100
    have run90 := prepend ha H90 (H90.memory.symm ▸ img) (op := (i90 a.shape)) rfl (by change 90 + 7 ≤ 217;decide) eq90 rfl rfl rfl (items := []) rfl run97
    have run88 := prepend ha H88 (H88.memory.symm ▸ img) (op := i88) rfl (by change 88 + 2 ≤ 217;decide) eq88 rfl rfl rfl (items := []) rfl run90
    have run85 := prepend ha H85 (H85.memory.symm ▸ img) (op := i85) rfl (by change 85 + 3 ≤ 217;decide) eq85 rfl rfl rfl (items := []) rfl run88
    exact run85
  rw [ite_eq_right (fun h => h pending)] at H141
  simp only [ite_eq_left pending]
  have ptr141 : s141.regs.get .rax = addr (row a i) := (by rw [regs139,regs131,ptr131] <;> rfl)
  obtain ⟨s152,eq141⟩ : ∃ t, t = step i141 s141 := ⟨_,rfl⟩
  have loc141 : s141.regs.get .rax + addr 208 = addr (cell a i) := by rw [ptr141,cell,← BitVec.ofNat_add]
  have regs141 : s152.regs = s141.regs := by rw [eq141,i141Step H141.live];rfl
  let b152 := b.writeSize .q (addr (cell a i)) (addr (1))
  have H152 : At e s152 152 b152 := by
    rw [eq141,i141Step H141.live,loc141]
    exact ⟨H141.live,by rw [Cpu.setRip_rip,H141.pc,BitVec.add_assoc];rfl,
      by change s141.mem.writeSize _ _ _ = _;rw [H141.memory] <;> rfl,H141.regs,H141.direction,H141.fp⟩
  obtain ⟨img152,w141⟩ := write ha (old := b) img (cell a i) (1) (cellFit he live) (by decide) (fun _ h => Or.inr ⟨i,live,h⟩)
  have obs141 : accessOf i141 s141 = [⟨true,addr (cell a i),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i141,Ea.addr,Ea.offset] <;> simpa [addr] using loc141
  have mem152 := mem.put he live w141
  have out : Realizes m a (propagate (parent m a) σ i) b152.read := by
    rw [propagate,ite_eq_right lost,ite_eq_left bad,ite_eq_left pending]
    exact mem152
  have rest := nextRow ha n i _ go H152 img152 out
      (by rw [regs141,regs139,regs131,regs129,regs120,keep113 .rsi (by decide),regs111,regs107,keep100 .rsi (by decide),keep97 .rsi (by decide),keep90 .rsi (by decide),regs88,regs85,idx] <;> rfl)
      (by rw [regs141,regs139,regs131,regs129,regs120,keep113 .r8 (by decide),regs111,regs107,keep100 .r8 (by decide),keep97 .r8 (by decide),keep90 .r8 (by decide),regs88,regs85,count] <;> rfl)
      (by rw [regs141,regs139,regs131,regs129,regs120,keep113 .r9 (by decide),regs111,regs107,keep100 .r9 (by decide),keep97 .r9 (by decide),keep90 .r9 (by decide),regs88,regs85,base] <;> rfl)
  have run141 := prepend ha H141 (H141.memory.symm ▸ img) (op := i141) rfl (by change 141 + 11 ≤ 217;decide) eq141 rfl rfl rfl obs141 rest
  have run139 := prepend ha H139 (H139.memory.symm ▸ img) (op := i139) rfl (by change 139 + 2 ≤ 217;decide) eq139 rfl rfl rfl (items := []) rfl run141
  have run131 := prepend ha H131 (H131.memory.symm ▸ img) (op := i131) rfl (by change 131 + 8 ≤ 217;decide) eq131 rfl rfl rfl obs131 run139
  have run129 := prepend ha H129 (H129.memory.symm ▸ img) (op := i129) rfl (by change 129 + 2 ≤ 217;decide) eq129 rfl rfl rfl (items := []) rfl run131
  have run120 := prepend ha H120 (H120.memory.symm ▸ img) (op := i120) rfl (by change 120 + 9 ≤ 217;decide) eq120 rfl rfl rfl obs120 run129
  have run113 := prepend ha H113 (H113.memory.symm ▸ img) (op := (i113 a.shape)) rfl (by change 113 + 7 ≤ 217;decide) eq113 rfl rfl rfl (items := []) rfl run120
  have run111 := prepend ha H111 (H111.memory.symm ▸ img) (op := i111) rfl (by change 111 + 2 ≤ 217;decide) eq111 rfl rfl rfl (items := []) rfl run113
  have run107 := prepend ha H107 (H107.memory.symm ▸ img) (op := i107) rfl (by change 107 + 4 ≤ 217;decide) eq107 rfl rfl rfl (items := []) rfl run111
  have run100 := prepend ha H100 (H100.memory.symm ▸ img) (op := i100) rfl (by change 100 + 7 ≤ 217;decide) eq100 rfl rfl rfl obs100 run107
  have run97 := prepend ha H97 (H97.memory.symm ▸ img) (op := i97) rfl (by change 97 + 3 ≤ 217;decide) eq97 rfl rfl rfl (items := []) rfl run100
  have run90 := prepend ha H90 (H90.memory.symm ▸ img) (op := (i90 a.shape)) rfl (by change 90 + 7 ≤ 217;decide) eq90 rfl rfl rfl (items := []) rfl run97
  have run88 := prepend ha H88 (H88.memory.symm ▸ img) (op := i88) rfl (by change 88 + 2 ≤ 217;decide) eq88 rfl rfl rfl (items := []) rfl run90
  have run85 := prepend ha H85 (H85.memory.symm ▸ img) (op := i85) rfl (by change 85 + 3 ≤ 217;decide) eq85 rfl rfl rfl (items := []) rfl run88
  exact run85

private theorem down (he : Entry m a) (ha : admitted e m a) (v : verdict m a = 0)
    (n i : Nat) (σ : StorePayloadStatus.Flags) (size : i+n = a.size)
    (correct : ref m a = invalidate (parent m a) n i σ) : Down e m a n i σ := by
  induction n generalizing i σ with
  | succ n ih =>
    apply downStep he ha n i σ (by omega)
    exact ih _ _ (by omega) correct
  | zero =>
    intro b s85 H85 img mem idx count base
    rw [Schedule.down,Schedule.down]
    rw [invalidate] at correct
    have ge : ¬ i < a.size := by omega
    obtain ⟨s88,eq85⟩ : ∃ t, t = step i85 s85 := ⟨_,rfl⟩
    obtain ⟨H88,regs85,flags85⟩ := i85Write H85 eq85
    obtain ⟨s90,eq88⟩ : ∃ t, t = step i88 s88 := ⟨_,rfl⟩
    obtain ⟨H90,regs88⟩ := jump88 (a := a) img H88 eq88 (¬ i < a.size) (by
      rw [flags85];change Cc.eval .ae (Flags.sub .q _ _ _) = _
      rw [cc_ae,idx,count]
      simp only [BitVec.lt_def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (sizeBound he),
        Nat.mod_eq_of_lt (show i < 2^64 from by have := sizeBound he;omega)])
    rw [ite_eq_left ge] at H90
    have rest := finish he ha H90 img (correct.symm ▸ mem) v
    have run88 := prepend ha H88 (H88.memory.symm ▸ img) (op := i88) rfl (by change 88 + 2 ≤ 217;decide) eq88 rfl rfl rfl (items := []) rfl rest
    have run85 := prepend ha H85 (H85.memory.symm ▸ img) (op := i85) rfl (by change 85 + 3 ≤ 217;decide) eq85 rfl rfl rfl (items := []) rfl run88
    exact run85

private theorem question (he : Entry m a) (ha : admitted e m a) (v : verdict m a = 0)
    (i answer : Nat) (σ : StorePayloadStatus.Flags) (ans : answer < 2^64)
    (equation : ref m a = update (parent m a) a.size i answer σ)
    (live : i < a.size) (pending : σ (i) = 2)
    {s56 : Cpu} (H56 : At e s56 56 b) (img : bytesLoaded (imageBytes a.shape) e.base b)
    (mem : Realizes m a (σ) b.read)
    (value : s56.regs.get .rdx = addr (answer)) (ptr42 : s56.regs.get .rax = addr (row a (i)))
    (idx : s56.regs.get .rsi = addr (i)) (count : s56.regs.get .r8 = addr a.size)
    (base : s56.regs.get .r9 = addr (a.store+start)) :
    Runs e m a s56 ((plan e a).question
        (if answer = 0 then (plan e a).valid ((plan e a).up (parent m a) a.size (i) (σ))
         else (plan e a).other (if answer = 1 then
           (plan e a).invalid (i) ((plan e a).down (parent m a) (a.size-(i+1))
             (i+1) (set (σ) (i) 1)) else (plan e a).done)))
      ((dataPlan e a).question
        (if answer = 0 then (dataPlan e a).valid ((dataPlan e a).up (parent m a) a.size (i) (σ))
         else (dataPlan e a).other (if answer = 1 then
           (dataPlan e a).invalid (i) ((dataPlan e a).down (parent m a) (a.size-(i+1))
             (i+1) (set (σ) (i) 1)) else (dataPlan e a).done))) := by
  obtain ⟨s59,eq56⟩ : ∃ t, t = step i56 s56 := ⟨_,rfl⟩
  obtain ⟨H59,regs56,flags56⟩ := i56Write H56 eq56
  obtain ⟨s61,eq59⟩ : ∃ t, t = step i59 s59 := ⟨_,rfl⟩
  obtain ⟨H61,regs59⟩ := jump59 (a := a) img H59 eq59 (answer = 0) (by
    rw [flags56,cc_test,value,show (0 : Val) = addr 0 by rfl];simp only [wordEq _ 0 ans (by decide)])
  by_cases good : answer = 0
  case pos =>
    simp only [ite_eq_left good] at H61 ⊢
    have rest := up he ha v a.size _ (σ) live live
      (by rw [equation,update,ite_eq_left live,ite_eq_left pending,ite_eq_left good]) H61 img mem
      (by rw [regs59,regs56,ptr42] <;> rfl)
      (by rw [regs59,regs56,base] <;> rfl)
    have run59 := prepend ha H59 (H59.memory.symm ▸ img) (op := i59) rfl (by change 59 + 2 ≤ 217;decide) eq59 rfl rfl rfl (items := []) rfl rest
    have run56 := prepend ha H56 (H56.memory.symm ▸ img) (op := i56) rfl (by change 56 + 3 ≤ 217;decide) eq56 rfl rfl rfl (items := []) rfl run59
    exact run56
  simp only [ite_eq_right good] at H61 ⊢
  obtain ⟨s65,eq61⟩ : ∃ t, t = step i61 s61 := ⟨_,rfl⟩
  obtain ⟨H65,regs61,flags61⟩ := i61Write H61 eq61
  obtain ⟨s71,eq65⟩ : ∃ t, t = step i65 s65 := ⟨_,rfl⟩
  obtain ⟨H71,regs65⟩ := jump65 (a := a) img H65 eq65 (answer ≠ 1) (by
    rw [flags61];change Cc.eval .ne (Flags.sub .q _ _ _) = _
    rw [cc_ne,regs59,regs56,value,show (1 : Val) = addr 1 by rfl];simp only [ne_eq,wordEq _ 1 ans (by decide)])
  by_cases bad : answer = 1
  case neg =>
    rw [ite_eq_left bad] at H71
    simp only [ite_eq_right bad]
    have unchanged : ref m a = σ := by rw [equation,update,ite_eq_left live,ite_eq_left pending,ite_eq_right good,ite_eq_right bad]
    have rest := finish he ha H71 img (unchanged.symm ▸ mem) v
    have run65 := prepend ha H65 (H65.memory.symm ▸ img) (op := i65) rfl (by change 65 + 6 ≤ 217;decide) eq65 rfl rfl rfl (items := []) rfl rest
    have run61 := prepend ha H61 (H61.memory.symm ▸ img) (op := i61) rfl (by change 61 + 4 ≤ 217;decide) eq61 rfl rfl rfl (items := []) rfl run65
    have run59 := prepend ha H59 (H59.memory.symm ▸ img) (op := i59) rfl (by change 59 + 2 ≤ 217;decide) eq59 rfl rfl rfl (items := []) rfl run61
    have run56 := prepend ha H56 (H56.memory.symm ▸ img) (op := i56) rfl (by change 56 + 3 ≤ 217;decide) eq56 rfl rfl rfl (items := []) rfl run59
    exact run56
  rw [ite_eq_right (fun h => h bad)] at H71
  simp only [ite_eq_left bad]
  have ptr71 : s71.regs.get .rax = addr (row a (i)) := (by rw [regs65,regs61,regs59,regs56,ptr42] <;> rfl)
  obtain ⟨s82,eq71⟩ : ∃ t, t = step i71 s71 := ⟨_,rfl⟩
  have loc71 : s71.regs.get .rax + addr 208 = addr (cell a (i)) := by rw [ptr71,cell,← BitVec.ofNat_add]
  have regs71 : s82.regs = s71.regs := by rw [eq71,i71Step H71.live];rfl
  let b82 := b.writeSize .q (addr (cell a (i))) (addr (1))
  have H82 : At e s82 82 b82 := by
    rw [eq71,i71Step H71.live,loc71]
    exact ⟨H71.live,by rw [Cpu.setRip_rip,H71.pc,BitVec.add_assoc];rfl,
      by change s71.mem.writeSize _ _ _ = _;rw [H71.memory] <;> rfl,H71.regs,H71.direction,H71.fp⟩
  obtain ⟨img82,w71⟩ := write ha (old := b) img (cell a (i)) (1) (cellFit he live) (by decide) (fun _ h => Or.inr ⟨(i),live,h⟩)
  have obs71 : accessOf i71 s71 = [⟨true,addr (cell a (i)),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i71,Ea.addr,Ea.offset] <;> simpa [addr] using loc71
  have mem82 := mem.put he live w71
  obtain ⟨s85,eq82⟩ : ∃ t, t = step i82 s82 := ⟨_,rfl⟩
  obtain ⟨H85,set82,keep82⟩ := i82Write H82 eq82
  have now : s82.regs.get .rsi = addr (i) := (by rw [regs71,regs65,regs61,regs59,regs56,idx] <;> rfl)
  have rest := down he ha v (a.size-(i+1)) (i+1) (set (σ) (i) 1)
      (by omega) (by rw [equation,update,ite_eq_left live,ite_eq_left pending,ite_eq_right good,ite_eq_left bad]) H85 img82 mem82
      (by rw [set82,now,show addr (i+1) = addr (i) + addr 1 from BitVec.ofNat_add ..] <;> rfl)
      (by rw [keep82 .r8 (by decide),regs71,regs65,regs61,regs59,regs56,count] <;> rfl)
      (by rw [keep82 .r9 (by decide),regs71,regs65,regs61,regs59,regs56,base] <;> rfl)
  have run82 := prepend ha H82 (H82.memory.symm ▸ img82) (op := i82) rfl (by change 82 + 3 ≤ 217;decide) eq82 rfl rfl rfl (items := []) rfl rest
  have run71 := prepend ha H71 (H71.memory.symm ▸ img) (op := i71) rfl (by change 71 + 11 ≤ 217;decide) eq71 rfl rfl rfl obs71 run82
  have run65 := prepend ha H65 (H65.memory.symm ▸ img) (op := i65) rfl (by change 65 + 6 ≤ 217;decide) eq65 rfl rfl rfl (items := []) rfl run71
  have run61 := prepend ha H61 (H61.memory.symm ▸ img) (op := i61) rfl (by change 61 + 4 ≤ 217;decide) eq61 rfl rfl rfl (items := []) rfl run65
  have run59 := prepend ha H59 (H59.memory.symm ▸ img) (op := i59) rfl (by change 59 + 2 ≤ 217;decide) eq59 rfl rfl rfl (items := []) rfl run61
  have run56 := prepend ha H56 (H56.memory.symm ▸ img) (op := i56) rfl (by change 56 + 3 ≤ 217;decide) eq56 rfl rfl rfl (items := []) rfl run59
  exact run56
private theorem enter (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a)
    (i answer : Nat) (σ : StorePayloadStatus.Flags)
    (node : u64At m a.node = i) (slot : u64At m a.slot = answer)
    (state : Realizes m a σ m)
    (equation : ref m a = update (parent m a) a.size i answer σ)
    (resultEq : verdict m a = if i < a.size then 0 else Status.INVALID_UNKNOWN_BLOCK) :
    Runs e m a e.cpu ((plan e a).trace (parent m a) a.size i answer σ)
      ((dataPlan e a).trace (parent m a) a.size i answer σ) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  let s0 := e.cpu
  have fit := he.room
  unfold offset start at fit
  have arg0 : s0.regs.get .rdi = addr a.store := ha.2.argValues 0 (by simp [argsList])
  have arg1 : s0.regs.get .rsi = addr a.node := ha.2.argValues 1 (by simp [argsList])
  have arg2 : s0.regs.get .rdx = addr a.slot := ha.2.argValues 2 (by simp [argsList])
  have memory : e.cpu.mem.read = m := funext ha.2.memory
  have mem : Realizes m a (σ) e.cpu.mem.read := by rw [memory];exact state
  have img := loaded ha H0
  let b := e.cpu.mem
  unfold Schedule.trace
  obtain ⟨s3,eq0⟩ : ∃ t, t = step i0 s0 := ⟨_,rfl⟩
  obtain ⟨H3,set0,keep0⟩ := i0Write H0 eq0
  have loc0 : s0.regs.get .rsi + addr 0 = addr (a.node) := by rw [arg1];exact BitVec.add_zero _
  have load0 : s0.mem.readSize .q (s0.regs.get .rsi + addr 0) = addr (i) := by
    rw [loc0,H0.memory,readSize_q_eq_ofNat_u64At _ e.cpu.mem.read _ (fun _ => rfl) (he.nodeFit)]
    rw [memory,node]
  have obs0 : accessOf i0 s0 = [⟨false,addr (a.node),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc0
  obtain ⟨s6,eq3⟩ : ∃ t, t = step i3 s3 := ⟨_,rfl⟩
  obtain ⟨H6,set3,keep3⟩ := i3Write H3 eq3
  have loc3 : s3.regs.get .rdx + addr 0 = addr (a.slot) := by rw [keep0 .rdx (by decide),arg2];exact BitVec.add_zero _
  have load3 : s3.mem.readSize .q (s3.regs.get .rdx + addr 0) = addr (answer) := by
    rw [loc3,H3.memory,readSize_q_eq_ofNat_u64At _ e.cpu.mem.read _ (fun _ => rfl) (he.slotFit)]
    rw [memory,slot]
  have obs3 : accessOf i3 s3 = [⟨false,addr (a.slot),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i3,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc3
  obtain ⟨s13,eq6⟩ : ∃ t, t = step i6 s6 := ⟨_,rfl⟩
  obtain ⟨H13,set6,keep6⟩ := i6Write H6 eq6
  have loc6 : s6.regs.get .rdi + addr 272 = addr (a.store+272) := by rw [keep3 .rdi (by decide),keep0 .rdi (by decide),arg0,← BitVec.ofNat_add]
  have load6 : s6.mem.readSize .q (s6.regs.get .rdi + addr 272) = addr (a.size) := by
    rw [loc6,H6.memory,readSize_q_eq_ofNat_u64At _ e.cpu.mem.read _ (fun _ => rfl) (show Fits (a.store+272) 8 by have := he.storeFit;unfold Fits at this ⊢;omega)]
    rw [memory,he.count]
  have obs6 : accessOf i6 s6 = [⟨false,addr (a.store+272),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i6,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc6
  obtain ⟨s16,eq13⟩ : ∃ t, t = step i13 s13 := ⟨_,rfl⟩
  obtain ⟨H16,regs13,flags13⟩ := i13Write H13 eq13
  obtain ⟨s22,eq16⟩ : ∃ t, t = step i16 s16 := ⟨_,rfl⟩
  obtain ⟨H22,regs16⟩ := jump16 (a := a) img H16 eq16 (¬ i < a.size) (by
    rw [flags13];change Cc.eval .ae (Flags.sub .q _ _ _) = _
    rw [cc_ae,keep6 .rsi (by decide),keep3 .rsi (by decide),set0,load0,set6,load6]
    simp only [BitVec.lt_def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (sizeBound he),
      Nat.mod_eq_of_lt (show i < 2^64 by rw [← node];exact SeenSize.u64At_lt ..)])
  by_cases live : i < a.size
  case neg =>
    rw [ite_eq_left live] at H22
    simp only [ite_eq_right live]
    have unchanged : ref m a = σ := by rw [equation,update,ite_eq_right live]
    have rest := unknown he ha H22 img (unchanged.symm ▸ mem) (by rw [resultEq,ite_eq_right live];rfl)
    have run16 := prepend ha H16 (H16.memory.symm ▸ img) (op := i16) rfl (by change 16 + 6 ≤ 217;decide) eq16 rfl rfl rfl (items := []) rfl rest
    have run13 := prepend ha H13 (H13.memory.symm ▸ img) (op := i13) rfl (by change 13 + 3 ≤ 217;decide) eq13 rfl rfl rfl (items := []) rfl run16
    have run6 := prepend ha H6 (H6.memory.symm ▸ img) (op := i6) rfl (by change 6 + 7 ≤ 217;decide) eq6 rfl rfl rfl obs6 run13
    have run3 := prepend ha H3 (H3.memory.symm ▸ img) (op := i3) rfl (by change 3 + 3 ≤ 217;decide) eq3 rfl rfl rfl obs3 run6
    have run0 := prepend ha H0 (H0.memory.symm ▸ img) (op := i0) rfl (by change 0 + 3 ≤ 217;decide) eq0 rfl rfl rfl obs0 run3
    exact run0
  rw [ite_eq_right (fun h => h live)] at H22
  simp only [ite_eq_left live]
  have v : verdict m a = 0 := by rw [resultEq,ite_eq_left live]
  obtain ⟨s29,eq22⟩ : ∃ t, t = step i22 s22 := ⟨_,rfl⟩
  obtain ⟨H29,set22,keep22⟩ := i22Write H22 eq22
  have loc22 : s22.regs.get .rdi + addr 264 = addr (a.store+264) := by rw [regs16,regs13,keep6 .rdi (by decide),keep3 .rdi (by decide),keep0 .rdi (by decide),arg0,← BitVec.ofNat_add]
  have load22 : s22.mem.readSize .q (s22.regs.get .rdi + addr 264) = addr (start) := by
    rw [loc22,H22.memory,readSize_q_eq_ofNat_u64At _ e.cpu.mem.read _ (fun _ => rfl) (show Fits (a.store+264) 8 by have := he.storeFit;unfold Fits at this ⊢;omega)]
    rw [memory,he.blocks]
  have obs22 : accessOf i22 s22 = [⟨false,addr (a.store+264),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i22,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc22
  obtain ⟨s32,eq29⟩ : ∃ t, t = step i29 s29 := ⟨_,rfl⟩
  obtain ⟨H32,set29,keep29⟩ := i29Write H29 eq29
  have base : s32.regs.get .r9 = addr (a.store+start) := by
    rw [set29,set22,load22,keep22 .rdi (by decide),regs16,regs13,keep6 .rdi (by decide),keep3 .rdi (by decide),keep0 .rdi (by decide),arg0,BitVec.add_comm,← BitVec.ofNat_add]
  have idx : s32.regs.get .rsi = addr (i) := (by rw [keep29 .rsi (by decide),keep22 .rsi (by decide),regs16,regs13,keep6 .rsi (by decide),keep3 .rsi (by decide),set0,load0] <;> rfl)
  have count : s32.regs.get .r8 = addr a.size := (by rw [keep29 .r8 (by decide),keep22 .r8 (by decide),regs16,regs13,set6,load6] <;> rfl)
  obtain ⟨s39,eq32⟩ : ∃ t, t = step (i32 a.shape) s32 := ⟨_,rfl⟩
  obtain ⟨H39,set32,keep32⟩ := i32Write a.shape H32 eq32
  obtain ⟨s42,eq39⟩ : ∃ t, t = step i39 s39 := ⟨_,rfl⟩
  obtain ⟨H42,set39,keep39⟩ := i39Write H39 eq39
  have ptr42 : s42.regs.get .rax = addr (row a (i)) := by
    rw [set39,set32,idx,keep32 .r9 (by decide),base,BitVec.add_comm,rowAddr]
  obtain ⟨s50,eq42⟩ : ∃ t, t = step i42 s42 := ⟨_,rfl⟩
  obtain ⟨H50,regs42,flags42⟩ := i42Write H42 eq42
  have loc42 : s42.regs.get .rax + addr 208 = addr (row a (i)+208) := by rw [ptr42,← BitVec.ofNat_add]
  have load42 : s42.mem.readSize .q (s42.regs.get .rax + addr 208) = addr (σ (i)) := by
    rw [loc42,H42.memory,readSize_q_eq_ofNat_u64At _ e.cpu.mem.read _ (fun _ => rfl) (show Fits (row a (i)+208) 8 from cellFit he live)]
    rw [mem.read live]
  have obs42 : accessOf i42 s42 = [⟨false,addr (row a (i)+208),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i42,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc42
  obtain ⟨s56,eq50⟩ : ∃ t, t = step i50 s50 := ⟨_,rfl⟩
  obtain ⟨H56,regs50⟩ := jump50 (a := a) img H50 eq50 (σ (i) ≠ 2) (by
    rw [flags42];change Cc.eval .ne (Flags.sub .q _ _ _) = _
    rw [cc_ne,load42,show (2 : Val) = addr 2 by rfl];simp only [ne_eq,wordEq (σ (i)) 2 ((mem.1 _ live).1) (by decide)])
  by_cases pending : σ (i) = 2
  case neg =>
    rw [ite_eq_left pending] at H56
    simp only [ite_eq_right pending]
    have unchanged : ref m a = σ := by rw [equation,update,ite_eq_left live,ite_eq_right pending]
    have rest := finish he ha H56 img (unchanged.symm ▸ mem) v
    have run50 := prepend ha H50 (H50.memory.symm ▸ img) (op := i50) rfl (by change 50 + 6 ≤ 217;decide) eq50 rfl rfl rfl (items := []) rfl rest
    have run42 := prepend ha H42 (H42.memory.symm ▸ img) (op := i42) rfl (by change 42 + 8 ≤ 217;decide) eq42 rfl rfl rfl obs42 run50
    have run39 := prepend ha H39 (H39.memory.symm ▸ img) (op := i39) rfl (by change 39 + 3 ≤ 217;decide) eq39 rfl rfl rfl (items := []) rfl run42
    have run32 := prepend ha H32 (H32.memory.symm ▸ img) (op := (i32 a.shape)) rfl (by change 32 + 7 ≤ 217;decide) eq32 rfl rfl rfl (items := []) rfl run39
    have run29 := prepend ha H29 (H29.memory.symm ▸ img) (op := i29) rfl (by change 29 + 3 ≤ 217;decide) eq29 rfl rfl rfl (items := []) rfl run32
    have run22 := prepend ha H22 (H22.memory.symm ▸ img) (op := i22) rfl (by change 22 + 7 ≤ 217;decide) eq22 rfl rfl rfl obs22 run29
    have run16 := prepend ha H16 (H16.memory.symm ▸ img) (op := i16) rfl (by change 16 + 6 ≤ 217;decide) eq16 rfl rfl rfl (items := []) rfl run22
    have run13 := prepend ha H13 (H13.memory.symm ▸ img) (op := i13) rfl (by change 13 + 3 ≤ 217;decide) eq13 rfl rfl rfl (items := []) rfl run16
    have run6 := prepend ha H6 (H6.memory.symm ▸ img) (op := i6) rfl (by change 6 + 7 ≤ 217;decide) eq6 rfl rfl rfl obs6 run13
    have run3 := prepend ha H3 (H3.memory.symm ▸ img) (op := i3) rfl (by change 3 + 3 ≤ 217;decide) eq3 rfl rfl rfl obs3 run6
    have run0 := prepend ha H0 (H0.memory.symm ▸ img) (op := i0) rfl (by change 0 + 3 ≤ 217;decide) eq0 rfl rfl rfl obs0 run3
    exact run0
  rw [ite_eq_right (fun h => h pending)] at H56
  simp only [ite_eq_left pending]
  have value : s56.regs.get .rdx = addr (answer) := (by rw [regs50,regs42,keep39 .rdx (by decide),keep32 .rdx (by decide),keep29 .rdx (by decide),keep22 .rdx (by decide),regs16,regs13,keep6 .rdx (by decide),set3,load3] <;> rfl)
  have rest := question he ha v i answer σ (by rw [← slot];exact SeenSize.u64At_lt ..) equation live pending H56 img mem value
      (by rw [regs50,regs42,ptr42] <;> rfl)
      (by rw [regs50,regs42,keep39 .rsi (by decide),keep32 .rsi (by decide),idx] <;> rfl)
      (by rw [regs50,regs42,keep39 .r8 (by decide),keep32 .r8 (by decide),count] <;> rfl)
      (by rw [regs50,regs42,keep39 .r9 (by decide),keep32 .r9 (by decide),base] <;> rfl)
  have run50 := prepend ha H50 (H50.memory.symm ▸ img) (op := i50) rfl (by change 50 + 6 ≤ 217;decide) eq50 rfl rfl rfl (items := []) rfl rest
  have run42 := prepend ha H42 (H42.memory.symm ▸ img) (op := i42) rfl (by change 42 + 8 ≤ 217;decide) eq42 rfl rfl rfl obs42 run50
  have run39 := prepend ha H39 (H39.memory.symm ▸ img) (op := i39) rfl (by change 39 + 3 ≤ 217;decide) eq39 rfl rfl rfl (items := []) rfl run42
  have run32 := prepend ha H32 (H32.memory.symm ▸ img) (op := (i32 a.shape)) rfl (by change 32 + 7 ≤ 217;decide) eq32 rfl rfl rfl (items := []) rfl run39
  have run29 := prepend ha H29 (H29.memory.symm ▸ img) (op := i29) rfl (by change 29 + 3 ≤ 217;decide) eq29 rfl rfl rfl (items := []) rfl run32
  have run22 := prepend ha H22 (H22.memory.symm ▸ img) (op := i22) rfl (by change 22 + 7 ≤ 217;decide) eq22 rfl rfl rfl obs22 run29
  have run16 := prepend ha H16 (H16.memory.symm ▸ img) (op := i16) rfl (by change 16 + 6 ≤ 217;decide) eq16 rfl rfl rfl (items := []) rfl run22
  have run13 := prepend ha H13 (H13.memory.symm ▸ img) (op := i13) rfl (by change 13 + 3 ≤ 217;decide) eq13 rfl rfl rfl (items := []) rfl run16
  have run6 := prepend ha H6 (H6.memory.symm ▸ img) (op := i6) rfl (by change 6 + 7 ≤ 217;decide) eq6 rfl rfl rfl obs6 run13
  have run3 := prepend ha H3 (H3.memory.symm ▸ img) (op := i3) rfl (by change 3 + 3 ≤ 217;decide) eq3 rfl rfl rfl obs3 run6
  have run0 := prepend ha H0 (H0.memory.symm ▸ img) (op := i0) rfl (by change 0 + 3 ≤ 217;decide) eq0 rfl rfl rfl obs0 run3
  exact run0

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) :=
  enter e m a he ha (index m a) (target m a) (flags m a) rfl rfl (initial ..) rfl rfl
private theorem fieldWithin {p n off i : Nat} (hf : Fits p n) (ho : off + 8 ≤ n) (hi : i < 8) :
    Within p n (addr (p + off) + addr i) := by
  have hin : off + i < n := by omega
  simpa only [← BitVec.ofNat_add, Nat.add_assoc] using within_of_add hf hin

private def okAccess (e : Env) (a : Args) (x : DataAccess) : Prop :=
  x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨
    ∀ j : Nat, j < x.bytes → if x.write then Writable a (x.address + addr j) else Readable a (x.address + addr j)

private def Good (e : Env) (a : Args) (l : List DataAccess) (_ : Nat) := ∀ x ∈ l, okAccess e a x

private theorem Good.push {l : List DataAccess} {n : Nat} (h : Good e a l n) (x : DataAccess)
    (ok : okAccess e a x) : Good e a (x::l) n := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl|hy
  · exact ok
  · exact h y hy

private theorem allowed (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    Good e a (accesses e m a) (stepBound m a) := by
  have room := he.room
  unfold offset start at room
  have last : Good e a [⟨true,addr a.out,8⟩,⟨false,e.cpu.regs.get .rsp,8⟩] 4 := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact Or.inr (fun _ h => Or.inl (fieldWithin he.outFits (by decide : 0+8 ≤ 8) h))
    · exact Or.inl rfl
  refine Schedule.Rules.safe (t := dataPlan e a) (P := Good e a) ?_ he
  constructor
  · exact fun h _ => h
  · exact last
  · exact last
  · intro x n tail
    have h6 := tail.push ⟨false,addr (a.store+272),8⟩ (Or.inr (by
      intro j hj
      change j < 8 at hj
      exact Or.inl (fieldWithin he.storeFit (by omega : 272+8 ≤ a.extent) hj)))
    have h3 := h6.push ⟨false,addr (a.slot),8⟩ (Or.inr (by
      intro j hj
      change j < 8 at hj
      exact Or.inr (Or.inr (fieldWithin he.slotFit (by decide : 0+8 ≤ 8) hj))))
    have h0 := h3.push ⟨false,addr (a.node),8⟩ (Or.inr (by
      intro j hj
      change j < 8 at hj
      exact Or.inr (Or.inl (fieldWithin he.nodeFit (by decide : 0+8 ≤ 8) hj))))
    exact h0
  · intro x n tail i live
    have h42 := tail.push ⟨false,addr (cell a i),8⟩ (Or.inr (by
      intro j hj
      change j < 8 at hj
      apply Or.inl
      change Within a.store a.extent (addr (a.store+offset a i+208) + addr j)
      rw [Nat.add_assoc]
      exact fieldWithin he.storeFit (by have := bounds he live;omega) hj))
    have h22 := h42.push ⟨false,addr (a.store+264),8⟩ (Or.inr (by
      intro j hj
      change j < 8 at hj
      exact Or.inl (fieldWithin he.storeFit (by omega : 264+8 ≤ a.extent) hj)))
    exact h22
  · intro x n tail
    exact tail
  · intro x n tail
    exact tail
  · intro x n tail
    exact tail
  · intro x n tail i live
    have h71 := tail.push ⟨true,addr (cell a i),8⟩ (Or.inr (by
      intro j hj
      change j < 8 at hj
      change Writable a (addr (cell a i) + addr j)
      exact Or.inr ⟨i,live,within_of_add (cellFit he live) hj⟩))
    exact h71
  · intro x n tail
    exact tail
  · intro x n tail i live
    have h100 := tail.push ⟨false,addr (row a i+264),8⟩ (Or.inr (by
      intro j hj
      change j < 8 at hj
      apply Or.inl
      change Within a.store a.extent (addr (a.store+offset a i+264) + addr j)
      rw [Nat.add_assoc]
      exact fieldWithin he.storeFit (by have := bounds he live;omega) hj))
    exact h100
  · intro x n tail i live
    have h120 := tail.push ⟨false,addr (cell a i),8⟩ (Or.inr (by
      intro j hj
      change j < 8 at hj
      apply Or.inl
      change Within a.store a.extent (addr (a.store+offset a i+208) + addr j)
      rw [Nat.add_assoc]
      exact fieldWithin he.storeFit (by have := bounds he live;omega) hj))
    exact h120
  · intro x n tail i live
    have h131 := tail.push ⟨false,addr (cell a i),8⟩ (Or.inr (by
      intro j hj
      change j < 8 at hj
      apply Or.inl
      change Within a.store a.extent (addr (a.store+offset a i+208) + addr j)
      rw [Nat.add_assoc]
      exact fieldWithin he.storeFit (by have := bounds he live;omega) hj))
    exact h131
  · intro x n tail i live
    have h141 := tail.push ⟨true,addr (cell a i),8⟩ (Or.inr (by
      intro j hj
      change j < 8 at hj
      change Writable a (addr (cell a i) + addr j)
      exact Or.inr ⟨i,live,within_of_add (cellFit he live) hj⟩))
    exact h141
  · intro x n tail
    exact tail
  · intro x n tail i live
    have h168 := tail.push ⟨false,addr (row a i+264),8⟩ (Or.inr (by
      intro j hj
      change j < 8 at hj
      apply Or.inl
      change Within a.store a.extent (addr (a.store+offset a i+264) + addr j)
      rw [Nat.add_assoc]
      exact fieldWithin he.storeFit (by have := bounds he live;omega) hj))
    have h157 := h168.push ⟨true,addr (cell a i),8⟩ (Or.inr (by
      intro j hj
      change j < 8 at hj
      change Writable a (addr (cell a i) + addr j)
      exact Or.inr ⟨i,live,within_of_add (cellFit he live) hj⟩))
    exact h157
  · intro x n tail i live
    have h191 := tail.push ⟨false,addr (cell a i),8⟩ (Or.inr (by
      intro j hj
      change j < 8 at hj
      apply Or.inl
      change Within a.store a.extent (addr (a.store+offset a i+208) + addr j)
      rw [Nat.add_assoc]
      exact fieldWithin he.storeFit (by have := bounds he live;omega) hj))
    exact h191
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

  rcases allowed e m a he x hraw with rfl | ok
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact ok j (List.mem_range.mp hj)
private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn
theorem short (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    (trace e m a).length ≤ stepBound m a ∧ observe e.cpu ((trace e m a).map Prod.snd) ≠ [] := by
  constructor
  · refine Schedule.Rules.safe (t := plan e a) (P := fun (l : Log) n => l.length ≤ n) ?_ he
    constructor
    · exact fun h h' => Nat.le_trans h h'
    · change 3 ≤ 4;decide
    · change 3 ≤ 5;decide
    all_goals
      intro x n hx
      try intro i _
      simp only [plan,List.length_cons]
      omega
  · intro h
    have eq := congrArg List.isEmpty h
    exact Bool.false_ne_true eq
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
    fun q hq _ _ => hs.2 q hq, fun h _ _ => (h hs.1.1).elim, fun _ => rfl, ?_, Nat.le_of_eq hh, hlen,rfl⟩,habi.1⟩
  · change result m a (f.regs.get .rax).toNat f.mem.read
    exact hs.1
  · intro c hmem
    change c ∈ calls e (observe e.cpu (tr.map Prod.snd)) at hmem
    rw [hc] at hmem
    exact (List.not_mem_nil hmem).elim

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  obtain ⟨hlen,hn⟩ := short e m a he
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
  constructor
  · apply Schedule.same he hm
    simp only [plan,hp.1]
  · apply Schedule.same he hm
    simp only [dataPlan,hp.2.2.2.2.2.1]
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

abbrev ControlTrace : Prop := Lantern.Reference.StorePayloadStatus.ControlTrace machine controlExecution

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
  let mem : Mem := (((((((((((((((mkCodeMem base (imageBytes .minimalG)).write 0x20038 248).write 0x20039 9).write 0x20140 176).write 0x20141 8).write 0x20148 1).write 0x20150 248).write 0x20151 9).write 0x209f0 255).write 0x209f1 255).write 0x209f2 255).write 0x209f3 255).write 0x209f4 255).write 0x209f5 255).write 0x209f6 255).write 0x209f7 255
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
      · change ¬(Within 0x20038 2552 p ∨ Within 0x24000 8 p ∨ Within 0x28000 8 p)
        unfold Within
        omega
      · intro w
        change Writable args p at w
        rcases w with w | ⟨i,lt,w⟩
        · change Within 0x30000 8 p at w;unfold Within at w;omega
        · change i < 1 at lt
          have eq : i = 0 := by omega
          subst i
          rw [show cell args 0 = 0x209b8 by decide +kernel] at w;unfold Within at w;omega
    · intro p hp
      have lim : 0x20000 ≤ p.toNat := by
        change Writable args p at hp
        rcases hp with hp | ⟨i,lt,hp⟩
        · change Within 0x30000 8 p at hp;unfold Within at hp;omega
        · change i < 1 at lt
          have eq : i = 0 := by omega
          subst i
          rw [show cell args 0 = 0x209b8 by decide +kernel] at hp;unfold Within at hp;omega
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimalG).size)
      rw [bodySize]; bv_omega

end Lantern.Proofs.X86_64.lantern_store_payload_status

namespace Lantern.X86_64.lantern_store_payload_status

abbrev machine := Lantern.Proofs.X86_64.lantern_store_payload_status.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_store_payload_status.stepBound

theorem equal : Lantern.Reference.StorePayloadStatus.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_store_payload_status.equal

theorem publicTrace : Lantern.Reference.StorePayloadStatus.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_store_payload_status.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.StorePayloadStatus.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_store_payload_status.nonVacuity

theorem controlTrace : Lantern.Proofs.X86_64.lantern_store_payload_status.ControlTrace :=
  Lantern.Proofs.X86_64.lantern_store_payload_status.controlTrace

end Lantern.X86_64.lantern_store_payload_status
