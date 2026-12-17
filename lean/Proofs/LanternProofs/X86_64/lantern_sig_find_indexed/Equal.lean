import LanternProofs.X86_64.lantern_validator_room.Steps
import LanternProofs.X86_64.AppLineIp4.Ops
import LanternReference.EpochReset
import LanternProofs.X86_64.lantern_seen_size.Tail
import LanternProofs.X86_64.lantern_db_size.Execution
import LanternProofs.SigFindIndexed
import LanternModels.X86_64.lantern_sig_find_indexedImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.Proofs.X86_64.lantern_sig_find_indexed

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SigFindIndexed Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 30000
set_option maxHeartbeats 4700000

open Lantern.Proofs.SeenSize (addr_exact)
open Lantern.Reference.EpochReset (Write)
open Lantern.Proofs.SigFindIndexed
open Lantern.Reference.SigFind (missing)
open lantern_db_size (put next movMemStep movImmStep successStep)

abbrev Shape := Preset
abbrev shape (a : Args) := a.preset
def imageBytes : Shape → ByteArray
  | .mainnet => lantern_sig_find_indexed.bytes0
  | .minimal => lantern_sig_find_indexed.bytes0
def lengthOf (_ : Shape) := 256
abbrev stepBound (_ : Memory) (a : Args) : Nat := 9*(SigFind.bytes a.rows+3)

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev contract := spec


open lantern_seen_size (load imm32)
private abbrev i0 : Instr := load .r9 0 3
private abbrev i3 : Instr := ⟨.bin .add .q (.reg .rdi) (.imm 16),4⟩
private abbrev i7 : Instr := ⟨.bin .test .q (.reg .r9) (.reg .r9),3⟩
private abbrev i10 : Instr := ⟨.jcc .e 227,6⟩
private abbrev i16 : Instr := load .rax 8 4
private abbrev i20 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsi}),3⟩
private abbrev i23 : Instr := ⟨.jcc .ne 189,6⟩
private abbrev i29 : Instr := load .rax 0 3
private abbrev i32 : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm 1),4⟩
private abbrev i36 : Instr := ⟨.jcc .a 176,6⟩
private abbrev i42 : Instr := ⟨.bin .xor .d (.reg .r10) (.reg .r10),3⟩
private abbrev i45 : Instr := ⟨.mov .q (.reg .r11) (.mem {base := some .rdi,index := some .r10,disp := 40}),5⟩
private abbrev i50 : Instr := ⟨.bin .cmp .q (.reg .r11) (.mem {base := some .rsi,index := some .r10,disp := 8}),5⟩
private abbrev i55 : Instr := ⟨.jcc .ne 157,6⟩
private abbrev i61 : Instr := ⟨.bin .add .q (.reg .r10) (.imm 8),4⟩
private abbrev i65 : Instr := ⟨.bin .cmp .q (.reg .r10) (.imm 128),7⟩
private abbrev i72 : Instr := ⟨.jcc .b (-29),2⟩
private abbrev i74 : Instr := ⟨.bin .xor .d (.reg .r10) (.reg .r10),3⟩
private abbrev i77 : Instr := ⟨.bin .cmp .q (.reg .r10) (.mem {base := some .rsi}),3⟩
private abbrev i80 : Instr := ⟨.jcc .ae 127,2⟩
private abbrev i82 : Instr := ⟨.mov .q (.reg .r11) (.mem {base := some .rdx,index := some .r10,scale := .s8}),4⟩
private abbrev i86 : Instr := ⟨.shift .shl .q (.reg .r11) (.imm8 7),4⟩
private abbrev i90 : Instr := ⟨.bin .add .q (.reg .r11) (.reg .rcx),3⟩
private abbrev i93 : Instr := ⟨.imulr .q .rax (.reg .r10) (some (addr 48)),4⟩
private abbrev i97 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi,index := some .rax,disp := 168}),8⟩
private abbrev i105 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .r11,disp := 0}),3⟩
private abbrev i108 : Instr := ⟨.jcc .ne 108,2⟩
private abbrev i110 : Instr := ⟨.imulr .q .rax (.reg .r10) (some (addr 48)),4⟩
private abbrev i114 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi,index := some .rax,disp := 176}),8⟩
private abbrev i122 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .r11,disp := 8}),4⟩
private abbrev i126 : Instr := ⟨.jcc .ne 90,2⟩
private abbrev i128 : Instr := ⟨.imulr .q .rax (.reg .r10) (some (addr 48)),4⟩
private abbrev i132 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi,index := some .rax,disp := 184}),8⟩
private abbrev i140 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .r11,disp := 16}),4⟩
private abbrev i144 : Instr := ⟨.jcc .ne 72,2⟩
private abbrev i146 : Instr := ⟨.imulr .q .rax (.reg .r10) (some (addr 48)),4⟩
private abbrev i150 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi,index := some .rax,disp := 192}),8⟩
private abbrev i158 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .r11,disp := 24}),4⟩
private abbrev i162 : Instr := ⟨.jcc .ne 54,2⟩
private abbrev i164 : Instr := ⟨.imulr .q .rax (.reg .r10) (some (addr 48)),4⟩
private abbrev i168 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi,index := some .rax,disp := 200}),8⟩
private abbrev i176 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .r11,disp := 32}),4⟩
private abbrev i180 : Instr := ⟨.jcc .ne 36,2⟩
private abbrev i182 : Instr := ⟨.imulr .q .rax (.reg .r10) (some (addr 48)),4⟩
private abbrev i186 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi,index := some .rax,disp := 208}),8⟩
private abbrev i194 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .r11,disp := 40}),4⟩
private abbrev i198 : Instr := ⟨.jcc .ne 18,2⟩
private abbrev i200 : Instr := ⟨.bin .add .q (.reg .r10) (.imm 1),4⟩
private abbrev i204 : Instr := ⟨.jmp (.rel (-132)),5⟩
private abbrev i209 : Instr := load .rax 0 3
private abbrev i212 : Instr := ⟨.mov .q (.mem {base := some .r8}) (.reg .rax),3⟩
private abbrev i215 : Instr := zeroStatus
private abbrev i217 : Instr := returnInstr
private abbrev i218 : Instr := load .rax 8 4
private abbrev i222 : Instr := ⟨.imulr .q .rax (.reg .rax) (some (addr 48)),4⟩
private abbrev i226 : Instr := ⟨.bin .add .q (.reg .rax) (.imm 168),6⟩
private abbrev i232 : Instr := ⟨.bin .add .q (.reg .rdi) (.reg .rax),3⟩
private abbrev i235 : Instr := ⟨.bin .sub .q (.reg .r9) (.reg .rax),3⟩
private abbrev i238 : Instr := ⟨.jmp (.rel (-236)),5⟩
private abbrev i243 : Instr := ⟨.mov .q (.reg .rax) (.imm (-1)),7⟩
private abbrev i250 : Instr := ⟨.mov .q (.mem {base := some .r8}) (.reg .rax),3⟩
private abbrev i253 : Instr := zeroStatus
private abbrev i255 : Instr := returnInstr
def program (_p : Shape) : List (Nat × Instr × List UInt8) :=
  [(0,i0,[0x4c, 0x8b, 0xf]),
   (3,i3,[0x48, 0x83, 0xc7, 0x10]),
   (7,i7,[0x4d, 0x85, 0xc9]),
   (10,i10,[0xf, 0x84, 0xe3, 0x0, 0x0, 0x0]),
   (16,i16,[0x48, 0x8b, 0x47, 0x8]),
   (20,i20,[0x48, 0x3b, 0x6]),
   (23,i23,[0xf, 0x85, 0xbd, 0x0, 0x0, 0x0]),
   (29,i29,[0x48, 0x8b, 0x7]),
   (32,i32,[0x48, 0x83, 0xf8, 0x1]),
   (36,i36,[0xf, 0x87, 0xb0, 0x0, 0x0, 0x0]),
   (42,i42,[0x45, 0x31, 0xd2]),
   (45,i45,[0x4e, 0x8b, 0x5c, 0x17, 0x28]),
   (50,i50,[0x4e, 0x3b, 0x5c, 0x16, 0x8]),
   (55,i55,[0xf, 0x85, 0x9d, 0x0, 0x0, 0x0]),
   (61,i61,[0x49, 0x83, 0xc2, 0x8]),
   (65,i65,[0x49, 0x81, 0xfa, 0x80, 0x0, 0x0, 0x0]),
   (72,i72,[0x72, 0xe3]),
   (74,i74,[0x45, 0x31, 0xd2]),
   (77,i77,[0x4c, 0x3b, 0x16]),
   (80,i80,[0x73, 0x7f]),
   (82,i82,[0x4e, 0x8b, 0x1c, 0xd2]),
   (86,i86,[0x49, 0xc1, 0xe3, 0x7]),
   (90,i90,[0x49, 0x1, 0xcb]),
   (93,i93,[0x49, 0x6b, 0xc2, 0x30]),
   (97,i97,[0x48, 0x8b, 0x84, 0x7, 0xa8, 0x0, 0x0, 0x0]),
   (105,i105,[0x49, 0x3b, 0x3]),
   (108,i108,[0x75, 0x6c]),
   (110,i110,[0x49, 0x6b, 0xc2, 0x30]),
   (114,i114,[0x48, 0x8b, 0x84, 0x7, 0xb0, 0x0, 0x0, 0x0]),
   (122,i122,[0x49, 0x3b, 0x43, 0x8]),
   (126,i126,[0x75, 0x5a]),
   (128,i128,[0x49, 0x6b, 0xc2, 0x30]),
   (132,i132,[0x48, 0x8b, 0x84, 0x7, 0xb8, 0x0, 0x0, 0x0]),
   (140,i140,[0x49, 0x3b, 0x43, 0x10]),
   (144,i144,[0x75, 0x48]),
   (146,i146,[0x49, 0x6b, 0xc2, 0x30]),
   (150,i150,[0x48, 0x8b, 0x84, 0x7, 0xc0, 0x0, 0x0, 0x0]),
   (158,i158,[0x49, 0x3b, 0x43, 0x18]),
   (162,i162,[0x75, 0x36]),
   (164,i164,[0x49, 0x6b, 0xc2, 0x30]),
   (168,i168,[0x48, 0x8b, 0x84, 0x7, 0xc8, 0x0, 0x0, 0x0]),
   (176,i176,[0x49, 0x3b, 0x43, 0x20]),
   (180,i180,[0x75, 0x24]),
   (182,i182,[0x49, 0x6b, 0xc2, 0x30]),
   (186,i186,[0x48, 0x8b, 0x84, 0x7, 0xd0, 0x0, 0x0, 0x0]),
   (194,i194,[0x49, 0x3b, 0x43, 0x28]),
   (198,i198,[0x75, 0x12]),
   (200,i200,[0x49, 0x83, 0xc2, 0x1]),
   (204,i204,[0xe9, 0x7c, 0xff, 0xff, 0xff]),
   (209,i209,[0x48, 0x8b, 0x7]),
   (212,i212,[0x49, 0x89, 0x0]),
   (215,i215,[0x31, 0xc0]),
   (217,i217,[0xc3]),
   (218,i218,[0x48, 0x8b, 0x47, 0x8]),
   (222,i222,[0x48, 0x6b, 0xc0, 0x30]),
   (226,i226,[0x48, 0x5, 0xa8, 0x0, 0x0, 0x0]),
   (232,i232,[0x48, 0x1, 0xc7]),
   (235,i235,[0x49, 0x29, 0xc1]),
   (238,i238,[0xe9, 0x14, 0xff, 0xff, 0xff]),
   (243,i243,[0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff]),
   (250,i250,[0x49, 0x89, 0x0]),
   (253,i253,[0x31, 0xc0]),
   (255,i255,[0xc3])]

theorem encodingMatches (p : Shape) : (program p).flatMap (·.2.2) = (imageBytes p).data.toList := by cases p <;> decide

def instrAt (p : Shape) (offset : Nat) : Option Instr :=
  ((program p).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize (p : Shape) : (imageBytes p).size = lengthOf p := by cases p <;> decide

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (e : Env) (p : Shape) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = (imageBytes p).size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt (imageBytes p) (instrAt p) e.base
  loaded : e.loaded = bytesLoaded (imageBytes p) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image e (shape a) ∧ Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m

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
    {p : Shape} (h : Image e p) (hl : bytesLoaded (imageBytes p) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : (instrAt p) off = some i)
    (fits : off + i.len ≤ (imageBytes p).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded (imageBytes p) (instrAt p) e.base s off i hl pc hi fits (by have := bodySize p;unfold lengthOf at *;omega)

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
    bytesLoaded (imageBytes (shape a)) e.base s.mem := by
  rw [h.memory, ← ha.1.loaded]
  exact ha.2.loaded

private theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem write {a : Args} {e : Env} {m : Memory} (ha : admitted e m a)
    {old : Mem} (codeOK : bytesLoaded (imageBytes (shape a)) e.base old) (p v : Nat) (hf : Fits p 8) (hv : v < 2^64)
    (allow : ∀ q, Within p 8 q → Writable a q) :
    let post := old.writeSize .q (addr p) (addr v)
    bytesLoaded (imageBytes (shape a)) e.base post ∧ Write old.read p v post.read := by
  intro post
  have outside : ∀ q, ¬Within p 8 q → post.read q = old.read q :=
    writeSize_q_unchanged _ _ _ hf
  refine ⟨⟨codeOK.1,fun j => ⟨(codeOK.2 j).1,?_⟩⟩,
    ⟨⟨hv,(readLE_write8 old p (addr v) hf).trans (Nat.mod_eq_of_lt hv)⟩,outside⟩⟩
  have inCode : Lantern.Proofs.X86_64.Contract.code e (e.base + addr j.val) := by
    unfold Lantern.Proofs.X86_64.Contract.code
    rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have : j.val < (imageBytes (shape a)).size := j.isLt; have := bodySize (shape a);unfold lengthOf at *;omega)]
    exact j.isLt
  rw [outside _ (fun hw => ha.2.dataApart _ (allow _ hw) inCode)]
  exact (codeOK.2 j).2

private theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) (bytes : bytesLoaded (imageBytes (shape a)) e.base s.mem)
    {op : Instr} (found : instrAt (shape a) i = some op)
    (fits : i + op.len ≤ lengthOf (shape a)) (ht : t = step op s)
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
    (i : Nat) (op : instrAt (shape a) i = some returnInstr) (bound : i+1 ≤ lengthOf (shape a))
    (s : Cpu) {mem : Mem} (p : At e s i mem) (bytes : bytesLoaded (imageBytes (shape a)) e.base mem)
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


def returnData (e : Env) : List DataAccess := [⟨false,e.cpu.regs.get .rsp,8⟩]

def okAccess (e : Env) (a : Args) (x : DataAccess) : Prop :=
  x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨
  (∃ p n, Fits p n ∧ (∀ q, Within p n q → Readable a q) ∧ x = ⟨false,addr p,n⟩) ∨
  (∃ p n, Fits p n ∧ (∀ q, Within p n q → Writable a q) ∧ x = ⟨true,addr p,n⟩)

private def Allowed (e : Env) (a : Args) (xs : List DataAccess) := ∀ x ∈ xs, okAccess e a x
private theorem Allowed.add {e : Env} {a : Args} {xs : List DataAccess} {z : DataAccess}
    (h : Allowed e a xs) (ok : okAccess e a z) : Allowed e a (z :: xs) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact ok
  · exact h y hy

structure Path where
  log : Log
  data : List DataAccess
def prefixPath (l : Log) (d : List DataAccess) (t : Path) : Path := ⟨l ++ t.log,d ++ t.data⟩
def Tracks (e : Env) (m : Memory) (a : Args) (s : Cpu) (p : Path) := Runs e m a s p.log p.data

private structure Safe (e : Env) (a : Args) (p : Path) (n : Nat) : Prop where
  length : p.log.length ≤ n
  access : Allowed e a p.data

private theorem Safe.extend {e : Env} {a : Args} {p : Path} {n : Nat} (h : Safe e a p n)
    (l : Log) (d : List DataAccess) (ok : Allowed e a d) :
    Safe e a (prefixPath l d p) (n+l.length) := by
  refine ⟨?_,?_⟩
  · simp only [prefixPath,List.length_append]
    have := h.length
    omega
  · intro x hx
    exact (List.mem_append.mp hx).elim (ok x) (h.access x)
private theorem Safe.raise {e : Env} {a : Args} {p : Path} {n k : Nat} (h : Safe e a p n)
    (le : n ≤ k) : Safe e a p k := ⟨Nat.le_trans h.length le,h.access⟩

private def Link (e : Env) (m : Memory) (a : Args) (s t : Cpu) (k : Nat) (op : Instr) (d : List DataAccess) :=
  ∀ {l r}, Runs e m a t l r → Runs e m a s ((e.base+addr k,op)::l) (d++r)

private theorem link {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {k : Nat} {mem : Mem} (h : At e s k mem) (img : bytesLoaded (imageBytes (shape a)) e.base s.mem)
    {op : Instr} (found : instrAt (shape a) k = some op)
    (fits : k + op.len ≤ lengthOf (shape a)) (st : step op s = t)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    {d : List DataAccess} (ac : accessOf op s = d) : Link e m a s t k op d :=
  fun htail => prepend ha h img found fits st.symm nr nc nm ac htail

variable {e : Env} {m : Memory} {a : Args}

private theorem preserve (t s : Cpu)
    (b : t.regs.get .rbx = s.regs.get .rbx) (bp : t.regs.get .rbp = s.regs.get .rbp)
    (sp : t.regs.get .rsp = s.regs.get .rsp) (i : t.regs.get .r12 = s.regs.get .r12)
    (j : t.regs.get .r13 = s.regs.get .r13) (k : t.regs.get .r14 = s.regs.get .r14)
    (l : t.regs.get .r15 = s.regs.get .r15) :
    ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdi → g ≠ .r8 → g ≠ .r10 → g ≠ .rsi → g ≠ .rcx → g ≠ .rdx → g ≠ .r11 → t.regs.get g = s.regs.get g := by
  intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
  cases g <;> first | contradiction | assumption

private theorem branchStep {s : Cpu} {off dst len : Nat} {d : Val} (c : Cc) (e : Env)
    (hpc : s.rip = e.base + addr off) (h : Live s)
    (hc : canonical (e.base + addr dst) = true) (hd : addr off + addr len + d = addr dst) (take : Bool)
    (htake : c.eval s.flags = take) :
    step ⟨.jcc c d, len⟩ s =
      { s with rip := e.base + addr (if take then dst else off + len) } := by
  have hdest : s.rip + addr len + d = e.base + addr dst := by
    rw [hpc, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc (addr off), hd]
  rw [step_jcc c d h (fun _ => by rwa [hdest]), htake]
  cases take
  · simp [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
  · simpa using hdest

private theorem neq (x y : Val) (f : Flags) :
    Cc.eval .ne (Flags.sub .q x y f) = decide (x ≠ y) := by
  simp only [Cc.eval,Flags.sub,Flags.subResult,Flags.fromResult,Value.isZero,trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',beq_eq_false_iff_ne,decide_eq_true_eq,ne_eq]
  bv_omega


private theorem movRead (s : Cpu) (dst base : GPR) (off : Val) (len : Nat) (h : Live s) :
    step ⟨.mov .q (.reg dst) (.mem { base := some base, disp := off }), len⟩ s =
      next (put s dst (s.mem.readSize .q (s.regs.get base + off))) (addr len) := by
  rw [step_mov_reg_mem .q dst _ h rfl]
  simp [Ea.addr, Ea.offset, Value.writeView]


private theorem isLower {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) (f : Flags) :
    Cc.eval .b (Flags.sub .q (addr x) (addr y) f) = decide (x < y) := by
  simp [Cc.eval,Flags.sub,Flags.subCF,Size.bits,uval_q,addr_exact hx,addr_exact hy]


private theorem step_jmp_rel (s : Cpu) (disp : Val) (len : Nat) (hlive : Live s)
    (hcanon : canonical (s.rip + BitVec.ofNat 64 len + disp) = true) :
    X86.step ⟨.jmp (.rel disp), len⟩ s =
      { s with rip := s.rip + BitVec.ofNat 64 len + disp } := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, Live] at hlive ⊢; exact hlive
  simp [X86.step, hstop, Cpu.setRipChecked, hcanon]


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

private theorem step212 (s : Cpu) (h : Live s) :
    step i212 s = next {s with mem := s.mem.writeSize .q (s.regs.get .r8) (s.regs.get .rax)} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step250 (s : Cpu) (h : Live s) :
    step i250 s = next {s with mem := s.mem.writeSize .q (s.regs.get .r8) (s.regs.get .rax)} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step3 (s : Cpu) (h : Live s) :
    step i3 s = next {put s .rdi ((s.regs.get .rdi) + 16) with flags := Flags.add .q (s.regs.get .rdi) 16 s.flags} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step32 (s : Cpu) (h : Live s) :
    step i32 s = next {s with flags := Flags.sub .q (s.regs.get .rax) 1 s.flags} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step61 (s : Cpu) (h : Live s) :
    step i61 s = next {put s .r10 ((s.regs.get .r10) + 8) with flags := Flags.add .q (s.regs.get .r10) 8 s.flags} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step65 (s : Cpu) (h : Live s) :
    step i65 s = next {s with flags := Flags.sub .q (s.regs.get .r10) 128 s.flags} 7 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step90 (s : Cpu) (h : Live s) :
    step i90 s = next {put s .r11 ((s.regs.get .r11) + (s.regs.get .rcx)) with flags := Flags.add .q (s.regs.get .r11) (s.regs.get .rcx) s.flags} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step200 (s : Cpu) (h : Live s) :
    step i200 s = next {put s .r10 ((s.regs.get .r10) + 1) with flags := Flags.add .q (s.regs.get .r10) 1 s.flags} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step226 (s : Cpu) (h : Live s) :
    step i226 s = next {put s .rax ((s.regs.get .rax) + 168) with flags := Flags.add .q (s.regs.get .rax) 168 s.flags} 6 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step232 (s : Cpu) (h : Live s) :
    step i232 s = next {put s .rdi ((s.regs.get .rdi) + (s.regs.get .rax)) with flags := Flags.add .q (s.regs.get .rdi) (s.regs.get .rax) s.flags} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step235 (s : Cpu) (h : Live s) :
    step i235 s = next {put s .r9 ((s.regs.get .r9) - (s.regs.get .rax)) with flags := Flags.sub .q (s.regs.get .r9) (s.regs.get .rax) s.flags} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step45 (s : Cpu) (h : Live s) :
    step i45 s = next (put s .r11 (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r10 + addr 40))) 5 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step82 (s : Cpu) (h : Live s) :
    step i82 s = next (put s .r11 (s.mem.readSize .q (s.regs.get .rdx + s.regs.get .r10 * 8))) 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step97 (s : Cpu) (h : Live s) :
    step i97 s = next (put s .rax (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .rax + addr 168))) 8 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step114 (s : Cpu) (h : Live s) :
    step i114 s = next (put s .rax (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .rax + addr 176))) 8 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step132 (s : Cpu) (h : Live s) :
    step i132 s = next (put s .rax (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .rax + addr 184))) 8 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step150 (s : Cpu) (h : Live s) :
    step i150 s = next (put s .rax (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .rax + addr 192))) 8 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step168 (s : Cpu) (h : Live s) :
    step i168 s = next (put s .rax (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .rax + addr 200))) 8 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step186 (s : Cpu) (h : Live s) :
    step i186 s = next (put s .rax (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .rax + addr 208))) 8 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step20 (s : Cpu) (h : Live s) :
    step i20 s = next {s with flags := Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rsi)) s.flags} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step77 (s : Cpu) (h : Live s) :
    step i77 s = next {s with flags := Flags.sub .q (s.regs.get .r10) (s.mem.readSize .q (s.regs.get .rsi)) s.flags} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step50 (s : Cpu) (h : Live s) :
    step i50 s = next {s with flags := Flags.sub .q (s.regs.get .r11) (s.mem.readSize .q (s.regs.get .rsi + s.regs.get .r10 + addr 8)) s.flags} 5 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step105 (s : Cpu) (h : Live s) :
    step i105 s = next {s with flags := Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .r11 + addr 0)) s.flags} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step122 (s : Cpu) (h : Live s) :
    step i122 s = next {s with flags := Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .r11 + addr 8)) s.flags} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step140 (s : Cpu) (h : Live s) :
    step i140 s = next {s with flags := Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .r11 + addr 16)) s.flags} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step158 (s : Cpu) (h : Live s) :
    step i158 s = next {s with flags := Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .r11 + addr 24)) s.flags} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step176 (s : Cpu) (h : Live s) :
    step i176 s = next {s with flags := Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .r11 + addr 32)) s.flags} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step194 (s : Cpu) (h : Live s) :
    step i194 s = next {s with flags := Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .r11 + addr 40)) s.flags} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step243 (s : Cpu) (h : Live s) :
    step i243 s = next (put s .rax (-1)) 7 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step7 (s : Cpu) (h : Live s) :
    step i7 s = next {s with flags := Flags.logic .q (s.regs.get .r9) (s.oracle.bits s.oracle.cursor) s.flags, oracle := {s.oracle with cursor := s.oracle.cursor + 1}} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem higher (x y : Val) (f : Flags) :
    Cc.eval .a (Flags.sub .q x y f) = decide (y.toNat < x.toNat) := by
  simp only [Cc.eval,Flags.sub,Flags.subCF,uval_q,Flags.fromResult,Value.isZero,Flags.subResult,trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp
  bv_omega

private theorem highZero (s : Cpu) (g : GPR) (h : Live s) :
    step ⟨.bin .xor .d (.reg g) (.reg g),3⟩ s =
    next {put s g 0 with flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags, oracle := {s.oracle with cursor := s.oracle.cursor + 1}} 3 := by
  have alive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [step, alive, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Oracle.draw, Value.writeView, Value.trunc] <;> rfl


private def itineraryAux (e : Env) (a : Args) : List Block → Path
  | [] => ⟨[],returnData e⟩
  | .start :: l =>
    prefixPath [(e.base+addr 0,i0),(e.base+addr 3,i3)] [⟨false,addr (a.table),8⟩] (itineraryAux e a l)
  | .test :: l =>
    prefixPath [(e.base+addr 7,i7),(e.base+addr 10,i10)] [] (itineraryAux e a l)
  | .count p :: l =>
    prefixPath [(e.base+addr 16,i16),(e.base+addr 20,i20),(e.base+addr 23,i23)] [⟨false,addr (p+8),8⟩,⟨false,addr (a.query),8⟩] (itineraryAux e a l)
  | .valid p :: l =>
    prefixPath [(e.base+addr 29,i29),(e.base+addr 32,i32),(e.base+addr 36,i36)] [⟨false,addr (p),8⟩] (itineraryAux e a l)
  | .reset :: l =>
    prefixPath [(e.base+addr 42,i42)] [] (itineraryAux e a l)
  | .pair p i :: l =>
    prefixPath [(e.base+addr 45,i45),(e.base+addr 50,i50),(e.base+addr 55,i55)] [⟨false,addr (p + i + 40),8⟩,⟨false,addr (a.query + i + 8),8⟩] (itineraryAux e a l)
  | .bump :: l =>
    prefixPath [(e.base+addr 61,i61),(e.base+addr 65,i65),(e.base+addr 72,i72)] [] (itineraryAux e a l)
  | .beginKeys :: l =>
    prefixPath [(e.base+addr 74,i74)] [] (itineraryAux e a l)
  | .testKey :: l =>
    prefixPath [(e.base+addr 77,i77),(e.base+addr 80,i80)] [⟨false,addr (a.query),8⟩] (itineraryAux e a l)
  | .loadKey j :: l =>
    prefixPath [(e.base+addr 82,i82),(e.base+addr 86,i86),(e.base+addr 90,i90)] [⟨false,addr (a.indices+8*j),8⟩] (itineraryAux e a l)
  | .keyWord p j u d :: l => match d with
    | 0 => prefixPath [(e.base+addr 93,i93),(e.base+addr 97,i97),(e.base+addr 105,i105),(e.base+addr 108,i108)] [⟨false,addr (p+48*j+(168+8*0)),8⟩,⟨false,addr (a.validators+128*u+8*0),8⟩] (itineraryAux e a l)
    | 1 => prefixPath [(e.base+addr 110,i110),(e.base+addr 114,i114),(e.base+addr 122,i122),(e.base+addr 126,i126)] [⟨false,addr (p+48*j+(168+8*1)),8⟩,⟨false,addr (a.validators+128*u+8*1),8⟩] (itineraryAux e a l)
    | 2 => prefixPath [(e.base+addr 128,i128),(e.base+addr 132,i132),(e.base+addr 140,i140),(e.base+addr 144,i144)] [⟨false,addr (p+48*j+(168+8*2)),8⟩,⟨false,addr (a.validators+128*u+8*2),8⟩] (itineraryAux e a l)
    | 3 => prefixPath [(e.base+addr 146,i146),(e.base+addr 150,i150),(e.base+addr 158,i158),(e.base+addr 162,i162)] [⟨false,addr (p+48*j+(168+8*3)),8⟩,⟨false,addr (a.validators+128*u+8*3),8⟩] (itineraryAux e a l)
    | 4 => prefixPath [(e.base+addr 164,i164),(e.base+addr 168,i168),(e.base+addr 176,i176),(e.base+addr 180,i180)] [⟨false,addr (p+48*j+(168+8*4)),8⟩,⟨false,addr (a.validators+128*u+8*4),8⟩] (itineraryAux e a l)
    | (_+5) => prefixPath [(e.base+addr 182,i182),(e.base+addr 186,i186),(e.base+addr 194,i194),(e.base+addr 198,i198)] [⟨false,addr (p+48*j+(168+8*5)),8⟩,⟨false,addr (a.validators+128*u+8*5),8⟩] (itineraryAux e a l)
  | .nextKey :: l =>
    prefixPath [(e.base+addr 200,i200),(e.base+addr 204,i204)] [] (itineraryAux e a l)
  | .hit p :: l =>
    prefixPath [(e.base+addr 209,i209),(e.base+addr 212,i212),(e.base+addr 215,i215),(e.base+addr 217,i217)] [⟨false,addr (p),8⟩,⟨true,addr (a.out),8⟩] (itineraryAux e a l)
  | .skip p :: l =>
    prefixPath [(e.base+addr 218,i218),(e.base+addr 222,i222),(e.base+addr 226,i226),(e.base+addr 232,i232),(e.base+addr 235,i235),(e.base+addr 238,i238)] [⟨false,addr (p+8),8⟩] (itineraryAux e a l)
  | .miss :: l =>
    prefixPath [(e.base+addr 243,i243),(e.base+addr 250,i250),(e.base+addr 253,i253),(e.base+addr 255,i255)] [⟨true,addr (a.out),8⟩] (itineraryAux e a l)
def itinerary (e : Env) (a : Args) := itineraryAux e a (plan a)

def trace (e : Env) (_m : Memory) (a : Args) := (itinerary e a).log
def accesses (e : Env) (_m : Memory) (a : Args) := (itinerary e a).data
private theorem boundAux (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    {st : Stage} {l : List Block} (h : Legal m a st l) : Safe e a (itineraryAux e a l) (9*l.length) := by
  have nil : Allowed e a [] := by intro _ h;contradiction
  have stop : Safe e a ⟨[],returnData e⟩ 0 := ⟨Nat.le_refl _,nil.add (Or.inl rfl)⟩
  induction h with
  | @start l _ ih =>
    exact (ih.extend [(e.base+addr 0,i0),(e.base+addr 3,i3)] [⟨false,addr (a.table),8⟩]
        ((nil.add (Or.inr (Or.inl ⟨a.table,8,(usedCell he).fit,(usedCell he).allow,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil]; omega)
  | @test p n l bound _ ih =>
    exact (ih.extend [(e.base+addr 7,i7),(e.base+addr 10,i10)] []
        (nil)).raise (by simp only [List.length_cons,List.length_nil]; omega)
  | @count p n k l cell readK _ ih =>
    exact (ih.extend [(e.base+addr 16,i16),(e.base+addr 20,i20),(e.base+addr 23,i23)] [⟨false,addr (p+8),8⟩,⟨false,addr (a.query),8⟩]
        (((nil.add (Or.inr (Or.inl ⟨a.query,8,(countCell he).fit,(countCell he).allow,rfl⟩))).add (Or.inr (Or.inl ⟨p+8,8,(cell).fit,(cell).allow,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil]; omega)
  | @valid p n v l cell readV _ ih =>
    exact (ih.extend [(e.base+addr 29,i29),(e.base+addr 32,i32),(e.base+addr 36,i36)] [⟨false,addr (p),8⟩]
        ((nil.add (Or.inr (Or.inl ⟨p,8,(cell).fit,(cell).allow,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil]; omega)
  | @reset p n l _ ih =>
    exact (ih.extend [(e.base+addr 42,i42)] []
        (nil)).raise (by simp only [List.length_cons,List.length_nil]; omega)
  | @pair p n i x y l left right rx ry _ ih =>
    exact (ih.extend [(e.base+addr 45,i45),(e.base+addr 50,i50),(e.base+addr 55,i55)] [⟨false,addr (p + i + 40),8⟩,⟨false,addr (a.query + i + 8),8⟩]
        (((nil.add (Or.inr (Or.inl ⟨a.query + i + 8,8,(right).fit,(right).allow,rfl⟩))).add (Or.inr (Or.inl ⟨p + i + 40,8,(left).fit,(left).allow,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil]; omega)
  | @bump p n i l le _ ih =>
    exact (ih.extend [(e.base+addr 61,i61),(e.base+addr 65,i65),(e.base+addr 72,i72)] []
        (nil)).raise (by simp only [List.length_cons,List.length_nil]; omega)
  | @beginKeys p n l _ ih =>
    exact (ih.extend [(e.base+addr 74,i74)] []
        (nil)).raise (by simp only [List.length_cons,List.length_nil]; omega)
  | @testKey p n j l le _ ih =>
    exact (ih.extend [(e.base+addr 77,i77),(e.base+addr 80,i80)] [⟨false,addr (a.query),8⟩]
        ((nil.add (Or.inr (Or.inl ⟨a.query,8,(countCell he).fit,(countCell he).allow,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil]; omega)
  | @loadKey p n j u l cell readU _ ih =>
    exact (ih.extend [(e.base+addr 82,i82),(e.base+addr 86,i86),(e.base+addr 90,i90)] [⟨false,addr (a.indices+8*j),8⟩]
        ((nil.add (Or.inr (Or.inl ⟨a.indices+8*j,8,(cell).fit,(cell).allow,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil]; omega)
  | @keyWord p n j u d x y l small left right rx ry _ ih =>
    have six : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
    rcases six with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (ih.extend [(e.base+addr 93,i93),(e.base+addr 97,i97),(e.base+addr 105,i105),(e.base+addr 108,i108)] [⟨false,addr (p+48*j+(168+8*0)),8⟩,⟨false,addr (a.validators+128*u+8*0),8⟩]
        (((nil.add (Or.inr (Or.inl ⟨a.validators+128*u+8*0,8,(right).fit,(right).allow,rfl⟩))).add (Or.inr (Or.inl ⟨p+48*j+(168+8*0),8,(left).fit,(left).allow,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil]; omega)
    · exact (ih.extend [(e.base+addr 110,i110),(e.base+addr 114,i114),(e.base+addr 122,i122),(e.base+addr 126,i126)] [⟨false,addr (p+48*j+(168+8*1)),8⟩,⟨false,addr (a.validators+128*u+8*1),8⟩]
        (((nil.add (Or.inr (Or.inl ⟨a.validators+128*u+8*1,8,(right).fit,(right).allow,rfl⟩))).add (Or.inr (Or.inl ⟨p+48*j+(168+8*1),8,(left).fit,(left).allow,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil]; omega)
    · exact (ih.extend [(e.base+addr 128,i128),(e.base+addr 132,i132),(e.base+addr 140,i140),(e.base+addr 144,i144)] [⟨false,addr (p+48*j+(168+8*2)),8⟩,⟨false,addr (a.validators+128*u+8*2),8⟩]
        (((nil.add (Or.inr (Or.inl ⟨a.validators+128*u+8*2,8,(right).fit,(right).allow,rfl⟩))).add (Or.inr (Or.inl ⟨p+48*j+(168+8*2),8,(left).fit,(left).allow,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil]; omega)
    · exact (ih.extend [(e.base+addr 146,i146),(e.base+addr 150,i150),(e.base+addr 158,i158),(e.base+addr 162,i162)] [⟨false,addr (p+48*j+(168+8*3)),8⟩,⟨false,addr (a.validators+128*u+8*3),8⟩]
        (((nil.add (Or.inr (Or.inl ⟨a.validators+128*u+8*3,8,(right).fit,(right).allow,rfl⟩))).add (Or.inr (Or.inl ⟨p+48*j+(168+8*3),8,(left).fit,(left).allow,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil]; omega)
    · exact (ih.extend [(e.base+addr 164,i164),(e.base+addr 168,i168),(e.base+addr 176,i176),(e.base+addr 180,i180)] [⟨false,addr (p+48*j+(168+8*4)),8⟩,⟨false,addr (a.validators+128*u+8*4),8⟩]
        (((nil.add (Or.inr (Or.inl ⟨a.validators+128*u+8*4,8,(right).fit,(right).allow,rfl⟩))).add (Or.inr (Or.inl ⟨p+48*j+(168+8*4),8,(left).fit,(left).allow,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil]; omega)
    · exact (ih.extend [(e.base+addr 182,i182),(e.base+addr 186,i186),(e.base+addr 194,i194),(e.base+addr 198,i198)] [⟨false,addr (p+48*j+(168+8*5)),8⟩,⟨false,addr (a.validators+128*u+8*5),8⟩]
        (((nil.add (Or.inr (Or.inl ⟨a.validators+128*u+8*5,8,(right).fit,(right).allow,rfl⟩))).add (Or.inr (Or.inl ⟨p+48*j+(168+8*5),8,(left).fit,(left).allow,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil]; omega)
  | @nextKey p n j l _ ih =>
    exact (ih.extend [(e.base+addr 200,i200),(e.base+addr 204,i204)] []
        (nil)).raise (by simp only [List.length_cons,List.length_nil]; omega)
  | @hit p v cell readV ans =>
    exact (stop.extend [(e.base+addr 209,i209),(e.base+addr 212,i212),(e.base+addr 215,i215),(e.base+addr 217,i217)] [⟨false,addr (p),8⟩,⟨true,addr (a.out),8⟩]
        (((nil.add (Or.inr (Or.inr ⟨a.out,8,(outputCell he).fit,(outputCell he).allow,rfl⟩))).add (Or.inr (Or.inl ⟨p,8,(cell).fit,(cell).allow,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil]; omega)
  | @skip p n k l cell readK le _ ih =>
    exact (ih.extend [(e.base+addr 218,i218),(e.base+addr 222,i222),(e.base+addr 226,i226),(e.base+addr 232,i232),(e.base+addr 235,i235),(e.base+addr 238,i238)] [⟨false,addr (p+8),8⟩]
        ((nil.add (Or.inr (Or.inl ⟨p+8,8,(cell).fit,(cell).allow,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil]; omega)
  | @miss ans =>
    exact (stop.extend [(e.base+addr 243,i243),(e.base+addr 250,i250),(e.base+addr 253,i253),(e.base+addr 255,i255)] [⟨true,addr (a.out),8⟩]
        ((nil.add (Or.inr (Or.inr ⟨a.out,8,(outputCell he).fit,(outputCell he).allow,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil]; omega)

theorem bounded (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (itinerary e a) (stepBound m a) :=
  (boundAux e m a he (legal he).1).raise (Nat.mul_le_mul_left _ (legal he).2)

section
attribute [local irreducible] u64At SigFind.bytes SigFindIndexed.ref
private def Follow (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : List Block) : Stage → Prop
  | .start =>
    ∀ s0 : Cpu, At e s0 0 s0.mem → bytesLoaded (imageBytes (shape a)) e.base s0.mem →
    s0.mem.read = m →
    s0.regs.get .rdi = addr a.table →
    s0.regs.get .rsi = addr a.query →
    s0.regs.get .rdx = addr a.indices →
    s0.regs.get .rcx = addr a.validators →
    s0.regs.get .r8 = addr a.out →
    Tracks e m a s0 (itineraryAux e a l)
  | .test p n =>
    ∀ s7 : Cpu, At e s7 7 s7.mem → bytesLoaded (imageBytes (shape a)) e.base s7.mem →
    s7.mem.read = m →
    s7.regs.get .rdi = addr p →
    s7.regs.get .r9 = addr n →
    s7.regs.get .rsi = addr a.query →
    s7.regs.get .rdx = addr a.indices →
    s7.regs.get .rcx = addr a.validators →
    s7.regs.get .r8 = addr a.out →
    Tracks e m a s7 (itineraryAux e a l)
  | .count p n =>
    ∀ s16 : Cpu, At e s16 16 s16.mem → bytesLoaded (imageBytes (shape a)) e.base s16.mem →
    s16.mem.read = m →
    s16.regs.get .rdi = addr p →
    s16.regs.get .r9 = addr n →
    s16.regs.get .rsi = addr a.query →
    s16.regs.get .rdx = addr a.indices →
    s16.regs.get .rcx = addr a.validators →
    s16.regs.get .r8 = addr a.out →
    Tracks e m a s16 (itineraryAux e a l)
  | .valid p n =>
    ∀ s29 : Cpu, At e s29 29 s29.mem → bytesLoaded (imageBytes (shape a)) e.base s29.mem →
    s29.mem.read = m →
    s29.regs.get .rdi = addr p →
    s29.regs.get .r9 = addr n →
    s29.regs.get .rsi = addr a.query →
    s29.regs.get .rdx = addr a.indices →
    s29.regs.get .rcx = addr a.validators →
    s29.regs.get .r8 = addr a.out →
    Tracks e m a s29 (itineraryAux e a l)
  | .reset p n =>
    ∀ s42 : Cpu, At e s42 42 s42.mem → bytesLoaded (imageBytes (shape a)) e.base s42.mem →
    s42.mem.read = m →
    s42.regs.get .rdi = addr p →
    s42.regs.get .r9 = addr n →
    s42.regs.get .rsi = addr a.query →
    s42.regs.get .rdx = addr a.indices →
    s42.regs.get .rcx = addr a.validators →
    s42.regs.get .r8 = addr a.out →
    Tracks e m a s42 (itineraryAux e a l)
  | .pair p n i =>
    ∀ s45 : Cpu, At e s45 45 s45.mem → bytesLoaded (imageBytes (shape a)) e.base s45.mem →
    s45.mem.read = m →
    s45.regs.get .rdi = addr p →
    s45.regs.get .r9 = addr n →
    s45.regs.get .r10 = addr i →
    s45.regs.get .rsi = addr a.query →
    s45.regs.get .rdx = addr a.indices →
    s45.regs.get .rcx = addr a.validators →
    s45.regs.get .r8 = addr a.out →
    Tracks e m a s45 (itineraryAux e a l)
  | .bump p n i =>
    ∀ s61 : Cpu, At e s61 61 s61.mem → bytesLoaded (imageBytes (shape a)) e.base s61.mem →
    s61.mem.read = m →
    s61.regs.get .rdi = addr p →
    s61.regs.get .r9 = addr n →
    s61.regs.get .r10 = addr i →
    s61.regs.get .rsi = addr a.query →
    s61.regs.get .rdx = addr a.indices →
    s61.regs.get .rcx = addr a.validators →
    s61.regs.get .r8 = addr a.out →
    Tracks e m a s61 (itineraryAux e a l)
  | .beginKeys p n =>
    ∀ s74 : Cpu, At e s74 74 s74.mem → bytesLoaded (imageBytes (shape a)) e.base s74.mem →
    s74.mem.read = m →
    s74.regs.get .rdi = addr p →
    s74.regs.get .r9 = addr n →
    s74.regs.get .rsi = addr a.query →
    s74.regs.get .rdx = addr a.indices →
    s74.regs.get .rcx = addr a.validators →
    s74.regs.get .r8 = addr a.out →
    Tracks e m a s74 (itineraryAux e a l)
  | .testKey p n j =>
    ∀ s77 : Cpu, At e s77 77 s77.mem → bytesLoaded (imageBytes (shape a)) e.base s77.mem →
    s77.mem.read = m →
    s77.regs.get .rdi = addr p →
    s77.regs.get .r9 = addr n →
    s77.regs.get .r10 = addr j →
    s77.regs.get .rsi = addr a.query →
    s77.regs.get .rdx = addr a.indices →
    s77.regs.get .rcx = addr a.validators →
    s77.regs.get .r8 = addr a.out →
    Tracks e m a s77 (itineraryAux e a l)
  | .loadKey p n j =>
    ∀ s82 : Cpu, At e s82 82 s82.mem → bytesLoaded (imageBytes (shape a)) e.base s82.mem →
    s82.mem.read = m →
    s82.regs.get .rdi = addr p →
    s82.regs.get .r9 = addr n →
    s82.regs.get .r10 = addr j →
    s82.regs.get .rsi = addr a.query →
    s82.regs.get .rdx = addr a.indices →
    s82.regs.get .rcx = addr a.validators →
    s82.regs.get .r8 = addr a.out →
    Tracks e m a s82 (itineraryAux e a l)
  | .keyWord p n j u 0 =>
    ∀ s93 : Cpu, At e s93 93 s93.mem → bytesLoaded (imageBytes (shape a)) e.base s93.mem →
    s93.mem.read = m →
    s93.regs.get .rdi = addr p →
    s93.regs.get .r9 = addr n →
    s93.regs.get .r10 = addr j →
    s93.regs.get .r11 = addr (a.validators+128*u) →
    s93.regs.get .rsi = addr a.query →
    s93.regs.get .rdx = addr a.indices →
    s93.regs.get .rcx = addr a.validators →
    s93.regs.get .r8 = addr a.out →
    Tracks e m a s93 (itineraryAux e a l)
  | .keyWord p n j u 1 =>
    ∀ s110 : Cpu, At e s110 110 s110.mem → bytesLoaded (imageBytes (shape a)) e.base s110.mem →
    s110.mem.read = m →
    s110.regs.get .rdi = addr p →
    s110.regs.get .r9 = addr n →
    s110.regs.get .r10 = addr j →
    s110.regs.get .r11 = addr (a.validators+128*u) →
    s110.regs.get .rsi = addr a.query →
    s110.regs.get .rdx = addr a.indices →
    s110.regs.get .rcx = addr a.validators →
    s110.regs.get .r8 = addr a.out →
    Tracks e m a s110 (itineraryAux e a l)
  | .keyWord p n j u 2 =>
    ∀ s128 : Cpu, At e s128 128 s128.mem → bytesLoaded (imageBytes (shape a)) e.base s128.mem →
    s128.mem.read = m →
    s128.regs.get .rdi = addr p →
    s128.regs.get .r9 = addr n →
    s128.regs.get .r10 = addr j →
    s128.regs.get .r11 = addr (a.validators+128*u) →
    s128.regs.get .rsi = addr a.query →
    s128.regs.get .rdx = addr a.indices →
    s128.regs.get .rcx = addr a.validators →
    s128.regs.get .r8 = addr a.out →
    Tracks e m a s128 (itineraryAux e a l)
  | .keyWord p n j u 3 =>
    ∀ s146 : Cpu, At e s146 146 s146.mem → bytesLoaded (imageBytes (shape a)) e.base s146.mem →
    s146.mem.read = m →
    s146.regs.get .rdi = addr p →
    s146.regs.get .r9 = addr n →
    s146.regs.get .r10 = addr j →
    s146.regs.get .r11 = addr (a.validators+128*u) →
    s146.regs.get .rsi = addr a.query →
    s146.regs.get .rdx = addr a.indices →
    s146.regs.get .rcx = addr a.validators →
    s146.regs.get .r8 = addr a.out →
    Tracks e m a s146 (itineraryAux e a l)
  | .keyWord p n j u 4 =>
    ∀ s164 : Cpu, At e s164 164 s164.mem → bytesLoaded (imageBytes (shape a)) e.base s164.mem →
    s164.mem.read = m →
    s164.regs.get .rdi = addr p →
    s164.regs.get .r9 = addr n →
    s164.regs.get .r10 = addr j →
    s164.regs.get .r11 = addr (a.validators+128*u) →
    s164.regs.get .rsi = addr a.query →
    s164.regs.get .rdx = addr a.indices →
    s164.regs.get .rcx = addr a.validators →
    s164.regs.get .r8 = addr a.out →
    Tracks e m a s164 (itineraryAux e a l)
  | .keyWord p n j u (_+5) =>
    ∀ s182 : Cpu, At e s182 182 s182.mem → bytesLoaded (imageBytes (shape a)) e.base s182.mem →
    s182.mem.read = m →
    s182.regs.get .rdi = addr p →
    s182.regs.get .r9 = addr n →
    s182.regs.get .r10 = addr j →
    s182.regs.get .r11 = addr (a.validators+128*u) →
    s182.regs.get .rsi = addr a.query →
    s182.regs.get .rdx = addr a.indices →
    s182.regs.get .rcx = addr a.validators →
    s182.regs.get .r8 = addr a.out →
    Tracks e m a s182 (itineraryAux e a l)
  | .nextKey p n j =>
    ∀ s200 : Cpu, At e s200 200 s200.mem → bytesLoaded (imageBytes (shape a)) e.base s200.mem →
    s200.mem.read = m →
    s200.regs.get .rdi = addr p →
    s200.regs.get .r9 = addr n →
    s200.regs.get .r10 = addr j →
    s200.regs.get .rsi = addr a.query →
    s200.regs.get .rdx = addr a.indices →
    s200.regs.get .rcx = addr a.validators →
    s200.regs.get .r8 = addr a.out →
    Tracks e m a s200 (itineraryAux e a l)
  | .hit p =>
    ∀ s209 : Cpu, At e s209 209 s209.mem → bytesLoaded (imageBytes (shape a)) e.base s209.mem →
    s209.mem.read = m →
    s209.regs.get .rdi = addr p →
    s209.regs.get .r8 = addr a.out →
    Tracks e m a s209 (itineraryAux e a l)
  | .skip p n =>
    ∀ s218 : Cpu, At e s218 218 s218.mem → bytesLoaded (imageBytes (shape a)) e.base s218.mem →
    s218.mem.read = m →
    s218.regs.get .rdi = addr p →
    s218.regs.get .r9 = addr n →
    s218.regs.get .rsi = addr a.query →
    s218.regs.get .rdx = addr a.indices →
    s218.regs.get .rcx = addr a.validators →
    s218.regs.get .r8 = addr a.out →
    Tracks e m a s218 (itineraryAux e a l)
  | .miss =>
    ∀ s243 : Cpu, At e s243 243 s243.mem → bytesLoaded (imageBytes (shape a)) e.base s243.mem →
    s243.mem.read = m →
    s243.regs.get .r8 = addr a.out →
    Tracks e m a s243 (itineraryAux e a l)

private theorem removeSize {n z : Nat} (le : 168+48*z ≤ n) :
    addr n - addr (168+48*z) = addr (n-(168+48*z)) := by
  have eq : addr (n-(168+48*z)) + addr (168+48*z) = addr n := by
    rw [← BitVec.ofNat_add,Nat.sub_add_cancel le]
  bv_omega

private theorem diffWords {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) :
    (addr x ≠ addr y) ↔ x ≠ y := by
  simp only [ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]

private theorem scale (x k : Nat) : addr x <<< k = addr (2^k*x) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ofNat,
    BitVec.toNat_ofNat,Nat.mod_mul_mod,Nat.mul_comm]

private theorem play_start (ha : admitted e m a) (he : Entry m a) {l : List Block}
    (ih : Follow e m a l (.test (a.table+16) (SigFind.bytes a.rows)))
    : Follow e m a (.start::l) (.start) := by
  intro s0 H0 img0 mem rp rq rb rw ro
  have ptr0 : s0.regs.get .rdi + addr 0 = addr (a.table) := by rw [rp,← BitVec.ofNat_add,Nat.add_zero]
  have val0 : s0.mem.readSize .q (addr (a.table)) = addr (SigFind.bytes a.rows) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (usedCell he).fit]
    exact congrArg addr (by rw [mem];exact he.used)
  let s3 := lantern_db_size.next (put s0 .r9 (addr (SigFind.bytes a.rows))) 3
  have st0 : step i0 s0 = s3 := by
    unfold s3
    refine Eq.trans (movRead s0 .r9 .rdi (addr 0) 3 H0.live) ?_
    rw [ptr0,val0] <;> rfl
  have f0 : Link e m a s0 s3 0 i0 [⟨false,addr (a.table),8⟩] :=
    link ha (s := s0) H0 img0 rfl (by unfold lengthOf;decide) st0 rfl rfl rfl (by
      change [DataAccess.mk false (s0.regs.get .rdi + 0#64 + addr 0) 8] = _
      rw [BitVec.add_zero,ptr0])
  have H3 : At e s3 3 s3.mem := by
    refine ⟨H0.live,?_,rfl,?_,H0.direction,H0.fp⟩
    · change s0.rip + addr 3 = _;rw [H0.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H0.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s3 s0 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img3 : bytesLoaded (imageBytes (shape a)) e.base s3.mem := img0
  let s7 := lantern_db_size.next {put s3 .rdi (s3.regs.get .rdi + 16) with flags := Flags.add .q (s3.regs.get .rdi) 16 s3.flags} 4
  have st3 : step i3 s3 = s7 := by
    unfold s7
    exact step3 s3 H3.live
  have f3 : Link e m a s3 s7 3 i3 [] :=
    link ha (s := s3) H3 img3 rfl (by unfold lengthOf;decide) st3 rfl rfl rfl (rfl)
  have H7 : At e s7 7 s7.mem := by
    refine ⟨H3.live,?_,rfl,?_,H3.direction,H3.fp⟩
    · change s3.rip + addr 4 = _;rw [H3.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H3.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s7 s3 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img7 : bytesLoaded (imageBytes (shape a)) e.base s7.mem := img3
  exact f0 (f3 (ih s7 H7 img7 mem (by change s0.regs.get .rdi + addr 16 = _;rw [rp,← BitVec.ofNat_add]) rfl rq rb rw ro))
private theorem play_test (ha : admitted e m a) (_he : Entry m a) {p n : Nat} {l : List Block}
    (bound : n < 2^64)
    (ih : Follow e m a l (if n = 0 then .miss else .count p n))
    : Follow e m a (.test::l) (.test p n) := by
  intro s7 H7 img7 mem rp rn rq rb rw ro
  let s10 := lantern_db_size.next {s7 with flags := Flags.logic .q (s7.regs.get .r9) (s7.oracle.bits s7.oracle.cursor) s7.flags, oracle := {s7.oracle with cursor := s7.oracle.cursor + 1}} 3
  have st7 : step i7 s7 = s10 := by
    unfold s10
    exact step7 _ H7.live
  have f7 : Link e m a s7 s10 7 i7 [] :=
    link ha (s := s7) H7 img7 rfl (by unfold lengthOf;decide) st7 rfl rfl rfl (rfl)
  have H10 : At e s10 10 s10.mem := by
    refine ⟨H7.live,?_,rfl,?_,H7.direction,H7.fp⟩
    · change s7.rip + addr 3 = _;rw [H7.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H7.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s10 s7 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img10 : bytesLoaded (imageBytes (shape a)) e.base s10.mem := img7
  have flag10 : Cc.eval .e s10.flags = decide (n = 0) := by
    change Cc.eval .e (Flags.logic .q (s7.regs.get .r9) _ _) = _
    simp only [rn,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,← BitVec.toNat_inj,addr_exact bound,decide_eq_true_eq]
    rfl
  let s16 := {s10 with rip := e.base + addr (if decide (n = 0) then 243 else 16)}
  have st10 : step i10 s10 = s16 :=
    branchStep (len := 6) (off := 10) (d := 227) (dst := 243) .e e H10.pc H10.live
      (bytesLoaded_canonical_at img10 243 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag10
  have f10 : Link e m a s10 s16 10 i10 [] :=
    link ha (s := s10) H10 img10 rfl (by unfold lengthOf;decide) st10 rfl rfl rfl (rfl)
  have img16 : bytesLoaded (imageBytes (shape a)) e.base s16.mem := img10
  refine f7 (f10 (?_))
  by_cases choice : n = 0
  · rw [ite_eq_left choice] at ih
    have H16 : At e s16 243 s16.mem :=
      ⟨H10.live,by unfold s16;rw [decide_eq_true choice];rfl,rfl,H10.regs,H10.direction,H10.fp⟩
    exact ih s16 H16 img16 mem ro
  rw [ite_eq_right choice] at ih
  have H16 : At e s16 16 s16.mem :=
      ⟨H10.live,by unfold s16;rw [decide_eq_false choice];rfl,rfl,H10.regs,H10.direction,H10.fp⟩
  exact ih s16 H16 img16 mem rp rn rq rb rw ro

private theorem play_count (ha : admitted e m a) (he : Entry m a) {p n k : Nat} {l : List Block}
    (cell : Input a (p+8)) (readK : u64At m (p+8) = k)
    (ih : Follow e m a l (if k ≠ a.keys.length then .skip p n else .valid p n))
    : Follow e m a (.count p::l) (.count p n) := by
  intro s16 H16 img16 mem rp rn rq rb rw ro
  have hk : k < 2^64 := readK ▸ SeenSize.u64At_lt m (p+8)
  have hq : a.keys.length < 2^64 := he.count ▸ SeenSize.u64At_lt m a.query
  have ptr16 : s16.regs.get .rdi + addr 8 = addr (p+8) := by rw [rp,← BitVec.ofNat_add]
  have val16 : s16.mem.readSize .q (addr (p+8)) = addr (k) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (cell).fit]
    exact congrArg addr (by rw [mem];exact readK)
  let s20 := lantern_db_size.next (put s16 .rax (addr (k))) 4
  have st16 : step i16 s16 = s20 := by
    unfold s20
    refine Eq.trans (movRead s16 .rax .rdi (addr 8) 4 H16.live) ?_
    rw [ptr16,val16] <;> rfl
  have f16 : Link e m a s16 s20 16 i16 [⟨false,addr (p+8),8⟩] :=
    link ha (s := s16) H16 img16 rfl (by unfold lengthOf;decide) st16 rfl rfl rfl (by
      change [DataAccess.mk false (s16.regs.get .rdi + 0#64 + addr 8) 8] = _
      rw [BitVec.add_zero,ptr16])
  have H20 : At e s20 20 s20.mem := by
    refine ⟨H16.live,?_,rfl,?_,H16.direction,H16.fp⟩
    · change s16.rip + addr 4 = _;rw [H16.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H16.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s20 s16 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img20 : bytesLoaded (imageBytes (shape a)) e.base s20.mem := img16
  have ptr20 : s20.regs.get .rsi + addr 0 = addr (a.query) := by rw [show s20.regs.get .rsi = _ from rq,← BitVec.ofNat_add,Nat.add_zero]
  have val20 : s20.mem.readSize .q (addr (a.query)) = addr (a.keys.length) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (countCell he).fit]
    exact congrArg addr (by change u64At s16.mem.read _ = _;rw [mem];exact he.count)
  let s23 := lantern_db_size.next {s20 with flags := Flags.sub .q (addr k) (addr a.keys.length) s20.flags} 3
  have st20 : step i20 s20 = s23 := by
    unfold s23
    rw [step20 _ H20.live,show s20.regs.get .rsi = _ from rq,val20];rfl
  have f20 : Link e m a s20 s23 20 i20 [⟨false,addr (a.query),8⟩] :=
    link ha (s := s20) H20 img20 rfl (by unfold lengthOf;decide) st20 rfl rfl rfl (by
      change [DataAccess.mk false (s20.regs.get .rsi + 0#64 + addr 0) 8] = _
      rw [BitVec.add_zero,ptr20])
  have H23 : At e s23 23 s23.mem := by
    refine ⟨H20.live,?_,rfl,?_,H20.direction,H20.fp⟩
    · change s20.rip + addr 3 = _;rw [H20.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H20.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s23 s20 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img23 : bytesLoaded (imageBytes (shape a)) e.base s23.mem := img20
  have flag23 : Cc.eval .ne s23.flags = decide (k ≠ a.keys.length) := by
    change Cc.eval .ne (Flags.sub .q (addr k) (addr a.keys.length) _) = _;simp only [neq,diffWords hk hq]
  let s29 := {s23 with rip := e.base + addr (if decide (k ≠ a.keys.length) then 218 else 29)}
  have st23 : step i23 s23 = s29 :=
    branchStep (len := 6) (off := 23) (d := 189) (dst := 218) .ne e H23.pc H23.live
      (bytesLoaded_canonical_at img23 218 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag23
  have f23 : Link e m a s23 s29 23 i23 [] :=
    link ha (s := s23) H23 img23 rfl (by unfold lengthOf;decide) st23 rfl rfl rfl (rfl)
  have img29 : bytesLoaded (imageBytes (shape a)) e.base s29.mem := img23
  refine f16 (f20 (f23 (?_)))
  by_cases choice : k ≠ a.keys.length
  · rw [ite_eq_left choice] at ih
    have H29 : At e s29 218 s29.mem :=
      ⟨H23.live,by unfold s29;rw [decide_eq_true choice];rfl,rfl,H23.regs,H23.direction,H23.fp⟩
    exact ih s29 H29 img29 mem rp rn rq rb rw ro
  rw [ite_eq_right choice] at ih
  have H29 : At e s29 29 s29.mem :=
      ⟨H23.live,by unfold s29;rw [decide_eq_false choice];rfl,rfl,H23.regs,H23.direction,H23.fp⟩
  exact ih s29 H29 img29 mem rp rn rq rb rw ro

private theorem play_valid (ha : admitted e m a) (_he : Entry m a) {p n v : Nat} {l : List Block}
    (cell : Input a p) (readV : u64At m p = v)
    (ih : Follow e m a l (if 1 < v then .skip p n else .reset p n))
    : Follow e m a (.valid p::l) (.valid p n) := by
  intro s29 H29 img29 mem rp rn rq rb rw ro
  have hv : v < 2^64 := readV ▸ SeenSize.u64At_lt m p
  have ptr29 : s29.regs.get .rdi + addr 0 = addr (p) := by rw [rp,← BitVec.ofNat_add,Nat.add_zero]
  have val29 : s29.mem.readSize .q (addr (p)) = addr (v) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (cell).fit]
    exact congrArg addr (by rw [mem];exact readV)
  let s32 := lantern_db_size.next (put s29 .rax (addr (v))) 3
  have st29 : step i29 s29 = s32 := by
    unfold s32
    refine Eq.trans (movRead s29 .rax .rdi (addr 0) 3 H29.live) ?_
    rw [ptr29,val29] <;> rfl
  have f29 : Link e m a s29 s32 29 i29 [⟨false,addr (p),8⟩] :=
    link ha (s := s29) H29 img29 rfl (by unfold lengthOf;decide) st29 rfl rfl rfl (by
      change [DataAccess.mk false (s29.regs.get .rdi + 0#64 + addr 0) 8] = _
      rw [BitVec.add_zero,ptr29])
  have H32 : At e s32 32 s32.mem := by
    refine ⟨H29.live,?_,rfl,?_,H29.direction,H29.fp⟩
    · change s29.rip + addr 3 = _;rw [H29.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H29.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s32 s29 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img32 : bytesLoaded (imageBytes (shape a)) e.base s32.mem := img29
  let s36 := lantern_db_size.next {s32 with flags := Flags.sub .q (s32.regs.get .rax) 1 s32.flags} 4
  have st32 : step i32 s32 = s36 := by
    unfold s36
    exact step32 s32 H32.live
  have f32 : Link e m a s32 s36 32 i32 [] :=
    link ha (s := s32) H32 img32 rfl (by unfold lengthOf;decide) st32 rfl rfl rfl (rfl)
  have H36 : At e s36 36 s36.mem := by
    refine ⟨H32.live,?_,rfl,?_,H32.direction,H32.fp⟩
    · change s32.rip + addr 4 = _;rw [H32.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H32.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s36 s32 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img36 : bytesLoaded (imageBytes (shape a)) e.base s36.mem := img32
  have flag36 : Cc.eval .a s36.flags = decide (1 < v) := by
    change Cc.eval .a (Flags.sub .q (addr v) 1 _) = _;rw [higher,addr_exact hv];rfl
  let s42 := {s36 with rip := e.base + addr (if decide (1 < v) then 218 else 42)}
  have st36 : step i36 s36 = s42 :=
    branchStep (len := 6) (off := 36) (d := 176) (dst := 218) .a e H36.pc H36.live
      (bytesLoaded_canonical_at img36 218 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag36
  have f36 : Link e m a s36 s42 36 i36 [] :=
    link ha (s := s36) H36 img36 rfl (by unfold lengthOf;decide) st36 rfl rfl rfl (rfl)
  have img42 : bytesLoaded (imageBytes (shape a)) e.base s42.mem := img36
  refine f29 (f32 (f36 (?_)))
  by_cases choice : 1 < v
  · rw [ite_eq_left choice] at ih
    have H42 : At e s42 218 s42.mem :=
      ⟨H36.live,by unfold s42;rw [decide_eq_true choice];rfl,rfl,H36.regs,H36.direction,H36.fp⟩
    exact ih s42 H42 img42 mem rp rn rq rb rw ro
  rw [ite_eq_right choice] at ih
  have H42 : At e s42 42 s42.mem :=
      ⟨H36.live,by unfold s42;rw [decide_eq_false choice];rfl,rfl,H36.regs,H36.direction,H36.fp⟩
  exact ih s42 H42 img42 mem rp rn rq rb rw ro

private theorem play_reset (ha : admitted e m a) (_he : Entry m a) {p n : Nat} {l : List Block}
    (ih : Follow e m a l (.pair p n 0))
    : Follow e m a (.reset::l) (.reset p n) := by
  intro s42 H42 img42 mem rp rn rq rb rw ro
  let s45 := lantern_db_size.next {put s42 .r10 0 with flags := Flags.logic .d 0 (s42.oracle.bits s42.oracle.cursor) s42.flags, oracle := {s42.oracle with cursor := s42.oracle.cursor + 1}} 3
  have st42 : step i42 s42 = s45 := by
    unfold s45
    exact highZero _ _ H42.live
  have f42 : Link e m a s42 s45 42 i42 [] :=
    link ha (s := s42) H42 img42 rfl (by unfold lengthOf;decide) st42 rfl rfl rfl (rfl)
  have H45 : At e s45 45 s45.mem := by
    refine ⟨H42.live,?_,rfl,?_,H42.direction,H42.fp⟩
    · change s42.rip + addr 3 = _;rw [H42.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H42.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s45 s42 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img45 : bytesLoaded (imageBytes (shape a)) e.base s45.mem := img42
  exact f42 (ih s45 H45 img45 mem rp rn rfl rq rb rw ro)
private theorem play_pair (ha : admitted e m a) (_he : Entry m a) {p n i x y : Nat} {l : List Block}
    (left : Input a (p + i + 40)) (right : Input a (a.query + i + 8))
    (rx : u64At m (p + i + 40) = x) (ry : u64At m (a.query + i + 8) = y)
    (ih : Follow e m a l (if x ≠ y then .skip p n else .bump p n i))
    : Follow e m a (.pair p i::l) (.pair p n i) := by
  intro s45 H45 img45 mem rp rn ri rq rb rw ro
  have hx : x < 2^64 := rx ▸ SeenSize.u64At_lt m (p + i + 40)
  have hy : y < 2^64 := ry ▸ SeenSize.u64At_lt m (a.query + i + 8)
  have ptr45 : s45.regs.get .rdi + s45.regs.get .r10 + addr 40 = addr (p + i + 40) := by
    rw [show s45.regs.get .rdi = _ from rp,show s45.regs.get .r10 = _ from ri,← BitVec.ofNat_add,← BitVec.ofNat_add]
  have val45 : s45.mem.readSize .q (addr (p + i + 40)) = addr x := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) left.fit]
    exact congrArg addr (by change u64At s45.mem.read _ = _;rw [mem];exact rx)
  let s50 := lantern_db_size.next (put s45 .r11 (addr x)) 5
  have st45 : step i45 s45 = s50 := by
    unfold s50
    rw [step45 _ H45.live,ptr45,val45] <;> rfl
  have f45 : Link e m a s45 s50 45 i45 [⟨false,addr (p + i + 40),8⟩] :=
    link ha (s := s45) H45 img45 rfl (by unfold lengthOf;decide) st45 rfl rfl rfl (by change [DataAccess.mk false (s45.regs.get .rdi + s45.regs.get .r10 * 1#64 + addr 40) 8] = _;rw [BitVec.mul_one,ptr45])
  have H50 : At e s50 50 s50.mem := by
    refine ⟨H45.live,?_,rfl,?_,H45.direction,H45.fp⟩
    · change s45.rip + addr 5 = _;rw [H45.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H45.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s50 s45 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img50 : bytesLoaded (imageBytes (shape a)) e.base s50.mem := img45
  have ptr50 : s50.regs.get .rsi + s50.regs.get .r10 + addr 8 = addr (a.query + i + 8) := by
    rw [show s50.regs.get .rsi = _ from rq,show s50.regs.get .r10 = _ from ri,← BitVec.ofNat_add,← BitVec.ofNat_add]
  have val50 : s50.mem.readSize .q (addr (a.query + i + 8)) = addr y := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) right.fit]
    exact congrArg addr (by change u64At s45.mem.read _ = _;rw [mem];exact ry)
  let s55 := lantern_db_size.next {s50 with flags := Flags.sub .q (addr x) (addr y) s50.flags} 5
  have st50 : step i50 s50 = s55 := by
    unfold s55
    rw [step50 _ H50.live,ptr50,val50] <;> rfl
  have f50 : Link e m a s50 s55 50 i50 [⟨false,addr (a.query + i + 8),8⟩] :=
    link ha (s := s50) H50 img50 rfl (by unfold lengthOf;decide) st50 rfl rfl rfl (by change [DataAccess.mk false (s50.regs.get .rsi + s50.regs.get .r10 * 1#64 + addr 8) 8] = _;rw [BitVec.mul_one,ptr50])
  have H55 : At e s55 55 s55.mem := by
    refine ⟨H50.live,?_,rfl,?_,H50.direction,H50.fp⟩
    · change s50.rip + addr 5 = _;rw [H50.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H50.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s55 s50 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img55 : bytesLoaded (imageBytes (shape a)) e.base s55.mem := img50
  have flag55 : Cc.eval .ne s55.flags = decide (x ≠ y) := by
    change Cc.eval .ne (Flags.sub .q (addr x) (addr y) _) = _;simp only [neq,diffWords hx hy]
  let s61 := {s55 with rip := e.base + addr (if decide (x ≠ y) then 218 else 61)}
  have st55 : step i55 s55 = s61 :=
    branchStep (len := 6) (off := 55) (d := 157) (dst := 218) .ne e H55.pc H55.live
      (bytesLoaded_canonical_at img55 218 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag55
  have f55 : Link e m a s55 s61 55 i55 [] :=
    link ha (s := s55) H55 img55 rfl (by unfold lengthOf;decide) st55 rfl rfl rfl (rfl)
  have img61 : bytesLoaded (imageBytes (shape a)) e.base s61.mem := img55
  refine f45 (f50 (f55 (?_)))
  by_cases choice : x ≠ y
  · rw [ite_eq_left choice] at ih
    have H61 : At e s61 218 s61.mem :=
      ⟨H55.live,by unfold s61;rw [decide_eq_true choice];rfl,rfl,H55.regs,H55.direction,H55.fp⟩
    exact ih s61 H61 img61 mem rp rn rq rb rw ro
  rw [ite_eq_right choice] at ih
  have H61 : At e s61 61 s61.mem :=
      ⟨H55.live,by unfold s61;rw [decide_eq_false choice];rfl,rfl,H55.regs,H55.direction,H55.fp⟩
  exact ih s61 H61 img61 mem rp rn ri rq rb rw ro

private theorem play_bump (ha : admitted e m a) (_he : Entry m a) {p n i : Nat} {l : List Block}
    (le : i+8 ≤ 128)
    (ih : Follow e m a l (if i+8 < 128 then .pair p n (i+8) else .beginKeys p n))
    : Follow e m a (.bump::l) (.bump p n i) := by
  intro s61 H61 img61 mem rp rn ri rq rb rw ro
  let s65 := lantern_db_size.next {put s61 .r10 (s61.regs.get .r10 + 8) with flags := Flags.add .q (s61.regs.get .r10) 8 s61.flags} 4
  have st61 : step i61 s61 = s65 := by
    unfold s65
    exact step61 s61 H61.live
  have f61 : Link e m a s61 s65 61 i61 [] :=
    link ha (s := s61) H61 img61 rfl (by unfold lengthOf;decide) st61 rfl rfl rfl (rfl)
  have H65 : At e s65 65 s65.mem := by
    refine ⟨H61.live,?_,rfl,?_,H61.direction,H61.fp⟩
    · change s61.rip + addr 4 = _;rw [H61.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H61.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s65 s61 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img65 : bytesLoaded (imageBytes (shape a)) e.base s65.mem := img61
  let s72 := lantern_db_size.next {s65 with flags := Flags.sub .q (s65.regs.get .r10) 128 s65.flags} 7
  have st65 : step i65 s65 = s72 := by
    unfold s72
    exact step65 s65 H65.live
  have f65 : Link e m a s65 s72 65 i65 [] :=
    link ha (s := s65) H65 img65 rfl (by unfold lengthOf;decide) st65 rfl rfl rfl (rfl)
  have H72 : At e s72 72 s72.mem := by
    refine ⟨H65.live,?_,rfl,?_,H65.direction,H65.fp⟩
    · change s65.rip + addr 7 = _;rw [H65.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H65.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s72 s65 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img72 : bytesLoaded (imageBytes (shape a)) e.base s72.mem := img65
  have inc : s65.regs.get .r10 = addr (i+8) := by change s61.regs.get .r10 + addr 8 = _;rw [ri,← BitVec.ofNat_add]
  have flag72 : Cc.eval .b s72.flags = decide (i+8 < 128) := by
    change Cc.eval .b (Flags.sub .q (s65.regs.get .r10) 128 _) = _;rw [inc];exact isLower (by omega) (by decide : 128 < 2^64) _
  let s74 := {s72 with rip := e.base + addr (if decide (i+8 < 128) then 45 else 74)}
  have st72 : step i72 s72 = s74 :=
    branchStep (len := 2) (off := 72) (d := (-29)) (dst := 45) .b e H72.pc H72.live
      (bytesLoaded_canonical_at img72 45 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag72
  have f72 : Link e m a s72 s74 72 i72 [] :=
    link ha (s := s72) H72 img72 rfl (by unfold lengthOf;decide) st72 rfl rfl rfl (rfl)
  have img74 : bytesLoaded (imageBytes (shape a)) e.base s74.mem := img72
  refine f61 (f65 (f72 (?_)))
  by_cases choice : i+8 < 128
  · rw [ite_eq_left choice] at ih
    have H74 : At e s74 45 s74.mem :=
      ⟨H72.live,by unfold s74;rw [decide_eq_true choice];rfl,rfl,H72.regs,H72.direction,H72.fp⟩
    exact ih s74 H74 img74 mem rp rn inc rq rb rw ro
  rw [ite_eq_right choice] at ih
  have H74 : At e s74 74 s74.mem :=
      ⟨H72.live,by unfold s74;rw [decide_eq_false choice];rfl,rfl,H72.regs,H72.direction,H72.fp⟩
  exact ih s74 H74 img74 mem rp rn rq rb rw ro

private theorem play_beginKeys (ha : admitted e m a) (_he : Entry m a) {p n : Nat} {l : List Block}
    (ih : Follow e m a l (.testKey p n 0))
    : Follow e m a (.beginKeys::l) (.beginKeys p n) := by
  intro s74 H74 img74 mem rp rn rq rb rw ro
  let s77 := lantern_db_size.next {put s74 .r10 0 with flags := Flags.logic .d 0 (s74.oracle.bits s74.oracle.cursor) s74.flags, oracle := {s74.oracle with cursor := s74.oracle.cursor + 1}} 3
  have st74 : step i74 s74 = s77 := by
    unfold s77
    exact highZero _ _ H74.live
  have f74 : Link e m a s74 s77 74 i74 [] :=
    link ha (s := s74) H74 img74 rfl (by unfold lengthOf;decide) st74 rfl rfl rfl (rfl)
  have H77 : At e s77 77 s77.mem := by
    refine ⟨H74.live,?_,rfl,?_,H74.direction,H74.fp⟩
    · change s74.rip + addr 3 = _;rw [H74.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H74.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s77 s74 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img77 : bytesLoaded (imageBytes (shape a)) e.base s77.mem := img74
  exact f74 (ih s77 H77 img77 mem rp rn rfl rq rb rw ro)
private theorem play_testKey (ha : admitted e m a) (he : Entry m a) {p n j : Nat} {l : List Block}
    (le : j ≤ a.keys.length)
    (ih : Follow e m a l (if a.keys.length ≤ j then .hit p else .loadKey p n j))
    : Follow e m a (.testKey::l) (.testKey p n j) := by
  intro s77 H77 img77 mem rp rn rj rq rb rw ro
  have hq : a.keys.length < 2^64 := he.count ▸ SeenSize.u64At_lt m a.query
  have ptr77 : s77.regs.get .rsi + addr 0 = addr (a.query) := by rw [rq,← BitVec.ofNat_add,Nat.add_zero]
  have val77 : s77.mem.readSize .q (addr (a.query)) = addr (a.keys.length) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (countCell he).fit]
    exact congrArg addr (by rw [mem];exact he.count)
  let s80 := lantern_db_size.next {s77 with flags := Flags.sub .q (addr j) (addr a.keys.length) s77.flags} 3
  have st77 : step i77 s77 = s80 := by
    unfold s80
    rw [step77 _ H77.live,rj,rq,val77]
  have f77 : Link e m a s77 s80 77 i77 [⟨false,addr (a.query),8⟩] :=
    link ha (s := s77) H77 img77 rfl (by unfold lengthOf;decide) st77 rfl rfl rfl (by
      change [DataAccess.mk false (s77.regs.get .rsi + 0#64 + addr 0) 8] = _
      rw [BitVec.add_zero,ptr77])
  have H80 : At e s80 80 s80.mem := by
    refine ⟨H77.live,?_,rfl,?_,H77.direction,H77.fp⟩
    · change s77.rip + addr 3 = _;rw [H77.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H77.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s80 s77 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img80 : bytesLoaded (imageBytes (shape a)) e.base s80.mem := img77
  have flag80 : Cc.eval .ae s80.flags = decide (a.keys.length ≤ j) := by
    change Cc.eval .ae (Flags.sub .q (addr j) (addr a.keys.length) _) = _
    simp [Cc.eval,Flags.sub,Flags.subCF,Size.bits,uval_q,addr_exact (by omega : j < 2^64),addr_exact hq]
    by_cases h : j < a.keys.length <;> simp [h, show (a.keys.length ≤ j) = (¬ j < a.keys.length) from propext (by omega)]
  let s82 := {s80 with rip := e.base + addr (if decide (a.keys.length ≤ j) then 209 else 82)}
  have st80 : step i80 s80 = s82 :=
    branchStep (len := 2) (off := 80) (d := 127) (dst := 209) .ae e H80.pc H80.live
      (bytesLoaded_canonical_at img80 209 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag80
  have f80 : Link e m a s80 s82 80 i80 [] :=
    link ha (s := s80) H80 img80 rfl (by unfold lengthOf;decide) st80 rfl rfl rfl (rfl)
  have img82 : bytesLoaded (imageBytes (shape a)) e.base s82.mem := img80
  refine f77 (f80 (?_))
  by_cases choice : a.keys.length ≤ j
  · rw [ite_eq_left choice] at ih
    have H82 : At e s82 209 s82.mem :=
      ⟨H80.live,by unfold s82;rw [decide_eq_true choice];rfl,rfl,H80.regs,H80.direction,H80.fp⟩
    exact ih s82 H82 img82 mem rp ro
  rw [ite_eq_right choice] at ih
  have H82 : At e s82 82 s82.mem :=
      ⟨H80.live,by unfold s82;rw [decide_eq_false choice];rfl,rfl,H80.regs,H80.direction,H80.fp⟩
  exact ih s82 H82 img82 mem rp rn rj rq rb rw ro

private theorem play_loadKey (ha : admitted e m a) (_he : Entry m a) {p n j u : Nat} {l : List Block}
    (cell : Input a (a.indices+8*j)) (readU : u64At m (a.indices+8*j) = u)
    (ih : Follow e m a l (.keyWord p n j u 0))
    : Follow e m a (.loadKey j::l) (.loadKey p n j) := by
  intro s82 H82 img82 mem rp rn rj rq rb rw ro
  have ptr82 : s82.regs.get .rdx + s82.regs.get .r10 * 8 = addr (a.indices+8*j) := by
    rw [rb,rj,show (8 : Val) = addr 8 from rfl,← BitVec.ofNat_mul,Nat.mul_comm j,← BitVec.ofNat_add]
  have val82 : s82.mem.readSize .q (addr (a.indices+8*j)) = addr u := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) cell.fit,mem,readU]
  let s86 := lantern_db_size.next (put s82 .r11 (addr u)) 4
  have st82 : step i82 s82 = s86 := by
    unfold s86
    rw [step82 _ H82.live,ptr82,val82]
  have f82 : Link e m a s82 s86 82 i82 [⟨false,addr (a.indices+8*j),8⟩] :=
    link ha (s := s82) H82 img82 rfl (by unfold lengthOf;decide) st82 rfl rfl rfl (by change [DataAccess.mk false (s82.regs.get .rdx + s82.regs.get .r10 * 8 + 0#64) 8] = _;rw [BitVec.add_zero,ptr82])
  have H86 : At e s86 86 s86.mem := by
    refine ⟨H82.live,?_,rfl,?_,H82.direction,H82.fp⟩
    · change s82.rip + addr 4 = _;rw [H82.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H82.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s86 s82 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img86 : bytesLoaded (imageBytes (shape a)) e.base s86.mem := img82
  let s90 := lantern_validator_room.shifted s86 .shl .r11 7 (addr (128*u)) 4
  have st86 : step i86 s86 = s90 := by
    unfold s90
    refine Eq.trans (lantern_validator_room.shlStep s86 .r11 7 7 4 H86.live (by decide) (by decide)) ?_
    rw [show addr (128*u) = addr u <<< 7 from (scale u 7).symm];rfl
  have f86 : Link e m a s86 s90 86 i86 [] :=
    link ha (s := s86) H86 img86 rfl (by unfold lengthOf;decide) st86 rfl rfl rfl (rfl)
  have H90 : At e s90 90 s90.mem := by
    refine ⟨H86.live,?_,rfl,?_,H86.direction,H86.fp⟩
    · change s86.rip + addr 4 = _;rw [H86.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H86.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s90 s86 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img90 : bytesLoaded (imageBytes (shape a)) e.base s90.mem := img86
  let s93 := lantern_db_size.next {put s90 .r11 (s90.regs.get .r11 + (s90.regs.get .rcx)) with flags := Flags.add .q (s90.regs.get .r11) (s90.regs.get .rcx) s90.flags} 3
  have st90 : step i90 s90 = s93 := by
    unfold s93
    exact step90 s90 H90.live
  have f90 : Link e m a s90 s93 90 i90 [] :=
    link ha (s := s90) H90 img90 rfl (by unfold lengthOf;decide) st90 rfl rfl rfl (rfl)
  have H93 : At e s93 93 s93.mem := by
    refine ⟨H90.live,?_,rfl,?_,H90.direction,H90.fp⟩
    · change s90.rip + addr 3 = _;rw [H90.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H90.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s93 s90 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img93 : bytesLoaded (imageBytes (shape a)) e.base s93.mem := img90
  have bank : s93.regs.get .r11 = addr (a.validators+128*u) := by
    change addr (128*u) + s82.regs.get .rcx = _
    rw [rw,← BitVec.ofNat_add,Nat.add_comm (128*u)]
  exact f82 (f86 (f90 (ih s93 H93 img93 mem rp rn rj bank rq rb rw ro)))
private theorem play_key0 (ha : admitted e m a) (_he : Entry m a) {p n j u x y : Nat} {l : List Block}
    (left : Input a (p+48*j+(168+8*0))) (right : Input a (a.validators+128*u+8*0))
    (rx : u64At m (p+48*j+(168+8*0)) = x) (ry : u64At m (a.validators+128*u+8*0) = y)
    (ih : Follow e m a l (if x ≠ y then .skip p n else .keyWord p n j u 1))
    : Follow e m a (.keyWord p j u 0::l) (.keyWord p n j u 0) := by
  intro s93 H93 img93 mem rp rn rj ru rq rb rw ro
  have hx : x < 2^64 := rx ▸ SeenSize.u64At_lt m (p+48*j+(168+8*0))
  have hy : y < 2^64 := ry ▸ SeenSize.u64At_lt m (a.validators+128*u+8*0)
  let s97 := lantern_db_size.next {put s93 .rax (addr (48*j)) with
    flags := Flags.mulFlags (Value.imulOverflow .q (addr j) (addr 48)) (s93.oracle.bits s93.oracle.cursor)
      (s93.oracle.bits (s93.oracle.cursor+1)) (s93.oracle.bits (s93.oracle.cursor+2))
      (s93.oracle.bits (s93.oracle.cursor+3)) s93.flags
    oracle := {s93.oracle with cursor := s93.oracle.cursor+4}} 4
  have st93 : step i93 s93 = s97 := by
    unfold s97
    rw [i93,step_imulr .q .rax _ (some (addr 48)) H93.live rfl rfl]
    simp only [Cpu.readOperand,getReg_q,Value.writeView_q,mulExact,trunc_q,show s93.regs.get .r10 = addr j from rj,← BitVec.ofNat_mul,Nat.mul_comm j 48]
    rfl
  have f93 : Link e m a s93 s97 93 i93 [] :=
    link ha (s := s93) H93 img93 rfl (by unfold lengthOf;decide) st93 rfl rfl rfl (rfl)
  have H97 : At e s97 97 s97.mem := by
    refine ⟨H93.live,?_,rfl,?_,H93.direction,H93.fp⟩
    · change s93.rip + addr 4 = _;rw [H93.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H93.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s97 s93 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img97 : bytesLoaded (imageBytes (shape a)) e.base s97.mem := img93
  have ptr97 : s97.regs.get .rdi + s97.regs.get .rax + addr 168 = addr (p+48*j+(168+8*0)) := by
    rw [show s97.regs.get .rdi = _ from rp,show s97.regs.get .rax = addr (48*j) from rfl,← BitVec.ofNat_add,← BitVec.ofNat_add]
  have val97 : s97.mem.readSize .q (addr (p+48*j+(168+8*0))) = addr x := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) left.fit]
    exact congrArg addr (by change u64At s93.mem.read _ = _;rw [mem];exact rx)
  let s105 := lantern_db_size.next (put s97 .rax (addr x)) 8
  have st97 : step i97 s97 = s105 := by
    unfold s105
    rw [step97 _ H97.live,ptr97,val97]
  have f97 : Link e m a s97 s105 97 i97 [⟨false,addr (p+48*j+(168+8*0)),8⟩] :=
    link ha (s := s97) H97 img97 rfl (by unfold lengthOf;decide) st97 rfl rfl rfl (by change [DataAccess.mk false (s97.regs.get .rdi + s97.regs.get .rax * 1#64 + addr 168) 8] = _;rw [BitVec.mul_one,ptr97])
  have H105 : At e s105 105 s105.mem := by
    refine ⟨H97.live,?_,rfl,?_,H97.direction,H97.fp⟩
    · change s97.rip + addr 8 = _;rw [H97.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H97.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s105 s97 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img105 : bytesLoaded (imageBytes (shape a)) e.base s105.mem := img97
  have ptr105 : s105.regs.get .r11 + addr 0 = addr (a.validators+128*u+8*0) := by rw [show s105.regs.get .r11 = _ from ru,← BitVec.ofNat_add]
  have val105 : s105.mem.readSize .q (addr (a.validators+128*u+8*0)) = addr (y) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (right).fit]
    exact congrArg addr (by change u64At s93.mem.read _ = _;rw [mem];exact ry)
  let s108 := lantern_db_size.next {s105 with flags := Flags.sub .q (addr x) (addr y) s105.flags} 3
  have st105 : step i105 s105 = s108 := by
    unfold s108
    rw [step105 _ H105.live,ptr105,val105];rfl
  have f105 : Link e m a s105 s108 105 i105 [⟨false,addr (a.validators+128*u+8*0),8⟩] :=
    link ha (s := s105) H105 img105 rfl (by unfold lengthOf;decide) st105 rfl rfl rfl (by
      change [DataAccess.mk false (s105.regs.get .r11 + 0#64 + addr 0) 8] = _
      rw [BitVec.add_zero,ptr105])
  have H108 : At e s108 108 s108.mem := by
    refine ⟨H105.live,?_,rfl,?_,H105.direction,H105.fp⟩
    · change s105.rip + addr 3 = _;rw [H105.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H105.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s108 s105 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img108 : bytesLoaded (imageBytes (shape a)) e.base s108.mem := img105
  have flag108 : Cc.eval .ne s108.flags = decide (x ≠ y) := by
    change Cc.eval .ne (Flags.sub .q (addr x) (addr y) _) = _;simp only [neq,diffWords hx hy]
  let s110 := {s108 with rip := e.base + addr (if decide (x ≠ y) then 218 else 110)}
  have st108 : step i108 s108 = s110 :=
    branchStep (len := 2) (off := 108) (d := 108) (dst := 218) .ne e H108.pc H108.live
      (bytesLoaded_canonical_at img108 218 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag108
  have f108 : Link e m a s108 s110 108 i108 [] :=
    link ha (s := s108) H108 img108 rfl (by unfold lengthOf;decide) st108 rfl rfl rfl (rfl)
  have img110 : bytesLoaded (imageBytes (shape a)) e.base s110.mem := img108
  refine f93 (f97 (f105 (f108 (?_))))
  by_cases choice : x ≠ y
  · rw [ite_eq_left choice] at ih
    have H110 : At e s110 218 s110.mem :=
      ⟨H108.live,by unfold s110;rw [decide_eq_true choice];rfl,rfl,H108.regs,H108.direction,H108.fp⟩
    exact ih s110 H110 img110 mem rp rn rq rb rw ro
  rw [ite_eq_right choice] at ih
  have H110 : At e s110 110 s110.mem :=
      ⟨H108.live,by unfold s110;rw [decide_eq_false choice];rfl,rfl,H108.regs,H108.direction,H108.fp⟩
  exact ih s110 H110 img110 mem rp rn rj ru rq rb rw ro

private theorem play_key1 (ha : admitted e m a) (_he : Entry m a) {p n j u x y : Nat} {l : List Block}
    (left : Input a (p+48*j+(168+8*1))) (right : Input a (a.validators+128*u+8*1))
    (rx : u64At m (p+48*j+(168+8*1)) = x) (ry : u64At m (a.validators+128*u+8*1) = y)
    (ih : Follow e m a l (if x ≠ y then .skip p n else .keyWord p n j u 2))
    : Follow e m a (.keyWord p j u 1::l) (.keyWord p n j u 1) := by
  intro s110 H110 img110 mem rp rn rj ru rq rb rw ro
  have hx : x < 2^64 := rx ▸ SeenSize.u64At_lt m (p+48*j+(168+8*1))
  have hy : y < 2^64 := ry ▸ SeenSize.u64At_lt m (a.validators+128*u+8*1)
  let s114 := lantern_db_size.next {put s110 .rax (addr (48*j)) with
    flags := Flags.mulFlags (Value.imulOverflow .q (addr j) (addr 48)) (s110.oracle.bits s110.oracle.cursor)
      (s110.oracle.bits (s110.oracle.cursor+1)) (s110.oracle.bits (s110.oracle.cursor+2))
      (s110.oracle.bits (s110.oracle.cursor+3)) s110.flags
    oracle := {s110.oracle with cursor := s110.oracle.cursor+4}} 4
  have st110 : step i110 s110 = s114 := by
    unfold s114
    rw [i110,step_imulr .q .rax _ (some (addr 48)) H110.live rfl rfl]
    simp only [Cpu.readOperand,getReg_q,Value.writeView_q,mulExact,trunc_q,show s110.regs.get .r10 = addr j from rj,← BitVec.ofNat_mul,Nat.mul_comm j 48]
    rfl
  have f110 : Link e m a s110 s114 110 i110 [] :=
    link ha (s := s110) H110 img110 rfl (by unfold lengthOf;decide) st110 rfl rfl rfl (rfl)
  have H114 : At e s114 114 s114.mem := by
    refine ⟨H110.live,?_,rfl,?_,H110.direction,H110.fp⟩
    · change s110.rip + addr 4 = _;rw [H110.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H110.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s114 s110 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img114 : bytesLoaded (imageBytes (shape a)) e.base s114.mem := img110
  have ptr114 : s114.regs.get .rdi + s114.regs.get .rax + addr 176 = addr (p+48*j+(168+8*1)) := by
    rw [show s114.regs.get .rdi = _ from rp,show s114.regs.get .rax = addr (48*j) from rfl,← BitVec.ofNat_add,← BitVec.ofNat_add]
  have val114 : s114.mem.readSize .q (addr (p+48*j+(168+8*1))) = addr x := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) left.fit]
    exact congrArg addr (by change u64At s110.mem.read _ = _;rw [mem];exact rx)
  let s122 := lantern_db_size.next (put s114 .rax (addr x)) 8
  have st114 : step i114 s114 = s122 := by
    unfold s122
    rw [step114 _ H114.live,ptr114,val114]
  have f114 : Link e m a s114 s122 114 i114 [⟨false,addr (p+48*j+(168+8*1)),8⟩] :=
    link ha (s := s114) H114 img114 rfl (by unfold lengthOf;decide) st114 rfl rfl rfl (by change [DataAccess.mk false (s114.regs.get .rdi + s114.regs.get .rax * 1#64 + addr 176) 8] = _;rw [BitVec.mul_one,ptr114])
  have H122 : At e s122 122 s122.mem := by
    refine ⟨H114.live,?_,rfl,?_,H114.direction,H114.fp⟩
    · change s114.rip + addr 8 = _;rw [H114.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H114.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s122 s114 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img122 : bytesLoaded (imageBytes (shape a)) e.base s122.mem := img114
  have ptr122 : s122.regs.get .r11 + addr 8 = addr (a.validators+128*u+8*1) := by rw [show s122.regs.get .r11 = _ from ru,← BitVec.ofNat_add]
  have val122 : s122.mem.readSize .q (addr (a.validators+128*u+8*1)) = addr (y) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (right).fit]
    exact congrArg addr (by change u64At s110.mem.read _ = _;rw [mem];exact ry)
  let s126 := lantern_db_size.next {s122 with flags := Flags.sub .q (addr x) (addr y) s122.flags} 4
  have st122 : step i122 s122 = s126 := by
    unfold s126
    rw [step122 _ H122.live,ptr122,val122];rfl
  have f122 : Link e m a s122 s126 122 i122 [⟨false,addr (a.validators+128*u+8*1),8⟩] :=
    link ha (s := s122) H122 img122 rfl (by unfold lengthOf;decide) st122 rfl rfl rfl (by
      change [DataAccess.mk false (s122.regs.get .r11 + 0#64 + addr 8) 8] = _
      rw [BitVec.add_zero,ptr122])
  have H126 : At e s126 126 s126.mem := by
    refine ⟨H122.live,?_,rfl,?_,H122.direction,H122.fp⟩
    · change s122.rip + addr 4 = _;rw [H122.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H122.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s126 s122 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img126 : bytesLoaded (imageBytes (shape a)) e.base s126.mem := img122
  have flag126 : Cc.eval .ne s126.flags = decide (x ≠ y) := by
    change Cc.eval .ne (Flags.sub .q (addr x) (addr y) _) = _;simp only [neq,diffWords hx hy]
  let s128 := {s126 with rip := e.base + addr (if decide (x ≠ y) then 218 else 128)}
  have st126 : step i126 s126 = s128 :=
    branchStep (len := 2) (off := 126) (d := 90) (dst := 218) .ne e H126.pc H126.live
      (bytesLoaded_canonical_at img126 218 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag126
  have f126 : Link e m a s126 s128 126 i126 [] :=
    link ha (s := s126) H126 img126 rfl (by unfold lengthOf;decide) st126 rfl rfl rfl (rfl)
  have img128 : bytesLoaded (imageBytes (shape a)) e.base s128.mem := img126
  refine f110 (f114 (f122 (f126 (?_))))
  by_cases choice : x ≠ y
  · rw [ite_eq_left choice] at ih
    have H128 : At e s128 218 s128.mem :=
      ⟨H126.live,by unfold s128;rw [decide_eq_true choice];rfl,rfl,H126.regs,H126.direction,H126.fp⟩
    exact ih s128 H128 img128 mem rp rn rq rb rw ro
  rw [ite_eq_right choice] at ih
  have H128 : At e s128 128 s128.mem :=
      ⟨H126.live,by unfold s128;rw [decide_eq_false choice];rfl,rfl,H126.regs,H126.direction,H126.fp⟩
  exact ih s128 H128 img128 mem rp rn rj ru rq rb rw ro

private theorem play_key2 (ha : admitted e m a) (_he : Entry m a) {p n j u x y : Nat} {l : List Block}
    (left : Input a (p+48*j+(168+8*2))) (right : Input a (a.validators+128*u+8*2))
    (rx : u64At m (p+48*j+(168+8*2)) = x) (ry : u64At m (a.validators+128*u+8*2) = y)
    (ih : Follow e m a l (if x ≠ y then .skip p n else .keyWord p n j u 3))
    : Follow e m a (.keyWord p j u 2::l) (.keyWord p n j u 2) := by
  intro s128 H128 img128 mem rp rn rj ru rq rb rw ro
  have hx : x < 2^64 := rx ▸ SeenSize.u64At_lt m (p+48*j+(168+8*2))
  have hy : y < 2^64 := ry ▸ SeenSize.u64At_lt m (a.validators+128*u+8*2)
  let s132 := lantern_db_size.next {put s128 .rax (addr (48*j)) with
    flags := Flags.mulFlags (Value.imulOverflow .q (addr j) (addr 48)) (s128.oracle.bits s128.oracle.cursor)
      (s128.oracle.bits (s128.oracle.cursor+1)) (s128.oracle.bits (s128.oracle.cursor+2))
      (s128.oracle.bits (s128.oracle.cursor+3)) s128.flags
    oracle := {s128.oracle with cursor := s128.oracle.cursor+4}} 4
  have st128 : step i128 s128 = s132 := by
    unfold s132
    rw [i128,step_imulr .q .rax _ (some (addr 48)) H128.live rfl rfl]
    simp only [Cpu.readOperand,getReg_q,Value.writeView_q,mulExact,trunc_q,show s128.regs.get .r10 = addr j from rj,← BitVec.ofNat_mul,Nat.mul_comm j 48]
    rfl
  have f128 : Link e m a s128 s132 128 i128 [] :=
    link ha (s := s128) H128 img128 rfl (by unfold lengthOf;decide) st128 rfl rfl rfl (rfl)
  have H132 : At e s132 132 s132.mem := by
    refine ⟨H128.live,?_,rfl,?_,H128.direction,H128.fp⟩
    · change s128.rip + addr 4 = _;rw [H128.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H128.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s132 s128 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img132 : bytesLoaded (imageBytes (shape a)) e.base s132.mem := img128
  have ptr132 : s132.regs.get .rdi + s132.regs.get .rax + addr 184 = addr (p+48*j+(168+8*2)) := by
    rw [show s132.regs.get .rdi = _ from rp,show s132.regs.get .rax = addr (48*j) from rfl,← BitVec.ofNat_add,← BitVec.ofNat_add]
  have val132 : s132.mem.readSize .q (addr (p+48*j+(168+8*2))) = addr x := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) left.fit]
    exact congrArg addr (by change u64At s128.mem.read _ = _;rw [mem];exact rx)
  let s140 := lantern_db_size.next (put s132 .rax (addr x)) 8
  have st132 : step i132 s132 = s140 := by
    unfold s140
    rw [step132 _ H132.live,ptr132,val132]
  have f132 : Link e m a s132 s140 132 i132 [⟨false,addr (p+48*j+(168+8*2)),8⟩] :=
    link ha (s := s132) H132 img132 rfl (by unfold lengthOf;decide) st132 rfl rfl rfl (by change [DataAccess.mk false (s132.regs.get .rdi + s132.regs.get .rax * 1#64 + addr 184) 8] = _;rw [BitVec.mul_one,ptr132])
  have H140 : At e s140 140 s140.mem := by
    refine ⟨H132.live,?_,rfl,?_,H132.direction,H132.fp⟩
    · change s132.rip + addr 8 = _;rw [H132.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H132.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s140 s132 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img140 : bytesLoaded (imageBytes (shape a)) e.base s140.mem := img132
  have ptr140 : s140.regs.get .r11 + addr 16 = addr (a.validators+128*u+8*2) := by rw [show s140.regs.get .r11 = _ from ru,← BitVec.ofNat_add]
  have val140 : s140.mem.readSize .q (addr (a.validators+128*u+8*2)) = addr (y) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (right).fit]
    exact congrArg addr (by change u64At s128.mem.read _ = _;rw [mem];exact ry)
  let s144 := lantern_db_size.next {s140 with flags := Flags.sub .q (addr x) (addr y) s140.flags} 4
  have st140 : step i140 s140 = s144 := by
    unfold s144
    rw [step140 _ H140.live,ptr140,val140];rfl
  have f140 : Link e m a s140 s144 140 i140 [⟨false,addr (a.validators+128*u+8*2),8⟩] :=
    link ha (s := s140) H140 img140 rfl (by unfold lengthOf;decide) st140 rfl rfl rfl (by
      change [DataAccess.mk false (s140.regs.get .r11 + 0#64 + addr 16) 8] = _
      rw [BitVec.add_zero,ptr140])
  have H144 : At e s144 144 s144.mem := by
    refine ⟨H140.live,?_,rfl,?_,H140.direction,H140.fp⟩
    · change s140.rip + addr 4 = _;rw [H140.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H140.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s144 s140 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img144 : bytesLoaded (imageBytes (shape a)) e.base s144.mem := img140
  have flag144 : Cc.eval .ne s144.flags = decide (x ≠ y) := by
    change Cc.eval .ne (Flags.sub .q (addr x) (addr y) _) = _;simp only [neq,diffWords hx hy]
  let s146 := {s144 with rip := e.base + addr (if decide (x ≠ y) then 218 else 146)}
  have st144 : step i144 s144 = s146 :=
    branchStep (len := 2) (off := 144) (d := 72) (dst := 218) .ne e H144.pc H144.live
      (bytesLoaded_canonical_at img144 218 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag144
  have f144 : Link e m a s144 s146 144 i144 [] :=
    link ha (s := s144) H144 img144 rfl (by unfold lengthOf;decide) st144 rfl rfl rfl (rfl)
  have img146 : bytesLoaded (imageBytes (shape a)) e.base s146.mem := img144
  refine f128 (f132 (f140 (f144 (?_))))
  by_cases choice : x ≠ y
  · rw [ite_eq_left choice] at ih
    have H146 : At e s146 218 s146.mem :=
      ⟨H144.live,by unfold s146;rw [decide_eq_true choice];rfl,rfl,H144.regs,H144.direction,H144.fp⟩
    exact ih s146 H146 img146 mem rp rn rq rb rw ro
  rw [ite_eq_right choice] at ih
  have H146 : At e s146 146 s146.mem :=
      ⟨H144.live,by unfold s146;rw [decide_eq_false choice];rfl,rfl,H144.regs,H144.direction,H144.fp⟩
  exact ih s146 H146 img146 mem rp rn rj ru rq rb rw ro

private theorem play_key3 (ha : admitted e m a) (_he : Entry m a) {p n j u x y : Nat} {l : List Block}
    (left : Input a (p+48*j+(168+8*3))) (right : Input a (a.validators+128*u+8*3))
    (rx : u64At m (p+48*j+(168+8*3)) = x) (ry : u64At m (a.validators+128*u+8*3) = y)
    (ih : Follow e m a l (if x ≠ y then .skip p n else .keyWord p n j u 4))
    : Follow e m a (.keyWord p j u 3::l) (.keyWord p n j u 3) := by
  intro s146 H146 img146 mem rp rn rj ru rq rb rw ro
  have hx : x < 2^64 := rx ▸ SeenSize.u64At_lt m (p+48*j+(168+8*3))
  have hy : y < 2^64 := ry ▸ SeenSize.u64At_lt m (a.validators+128*u+8*3)
  let s150 := lantern_db_size.next {put s146 .rax (addr (48*j)) with
    flags := Flags.mulFlags (Value.imulOverflow .q (addr j) (addr 48)) (s146.oracle.bits s146.oracle.cursor)
      (s146.oracle.bits (s146.oracle.cursor+1)) (s146.oracle.bits (s146.oracle.cursor+2))
      (s146.oracle.bits (s146.oracle.cursor+3)) s146.flags
    oracle := {s146.oracle with cursor := s146.oracle.cursor+4}} 4
  have st146 : step i146 s146 = s150 := by
    unfold s150
    rw [i146,step_imulr .q .rax _ (some (addr 48)) H146.live rfl rfl]
    simp only [Cpu.readOperand,getReg_q,Value.writeView_q,mulExact,trunc_q,show s146.regs.get .r10 = addr j from rj,← BitVec.ofNat_mul,Nat.mul_comm j 48]
    rfl
  have f146 : Link e m a s146 s150 146 i146 [] :=
    link ha (s := s146) H146 img146 rfl (by unfold lengthOf;decide) st146 rfl rfl rfl (rfl)
  have H150 : At e s150 150 s150.mem := by
    refine ⟨H146.live,?_,rfl,?_,H146.direction,H146.fp⟩
    · change s146.rip + addr 4 = _;rw [H146.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H146.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s150 s146 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img150 : bytesLoaded (imageBytes (shape a)) e.base s150.mem := img146
  have ptr150 : s150.regs.get .rdi + s150.regs.get .rax + addr 192 = addr (p+48*j+(168+8*3)) := by
    rw [show s150.regs.get .rdi = _ from rp,show s150.regs.get .rax = addr (48*j) from rfl,← BitVec.ofNat_add,← BitVec.ofNat_add]
  have val150 : s150.mem.readSize .q (addr (p+48*j+(168+8*3))) = addr x := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) left.fit]
    exact congrArg addr (by change u64At s146.mem.read _ = _;rw [mem];exact rx)
  let s158 := lantern_db_size.next (put s150 .rax (addr x)) 8
  have st150 : step i150 s150 = s158 := by
    unfold s158
    rw [step150 _ H150.live,ptr150,val150]
  have f150 : Link e m a s150 s158 150 i150 [⟨false,addr (p+48*j+(168+8*3)),8⟩] :=
    link ha (s := s150) H150 img150 rfl (by unfold lengthOf;decide) st150 rfl rfl rfl (by change [DataAccess.mk false (s150.regs.get .rdi + s150.regs.get .rax * 1#64 + addr 192) 8] = _;rw [BitVec.mul_one,ptr150])
  have H158 : At e s158 158 s158.mem := by
    refine ⟨H150.live,?_,rfl,?_,H150.direction,H150.fp⟩
    · change s150.rip + addr 8 = _;rw [H150.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H150.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s158 s150 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img158 : bytesLoaded (imageBytes (shape a)) e.base s158.mem := img150
  have ptr158 : s158.regs.get .r11 + addr 24 = addr (a.validators+128*u+8*3) := by rw [show s158.regs.get .r11 = _ from ru,← BitVec.ofNat_add]
  have val158 : s158.mem.readSize .q (addr (a.validators+128*u+8*3)) = addr (y) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (right).fit]
    exact congrArg addr (by change u64At s146.mem.read _ = _;rw [mem];exact ry)
  let s162 := lantern_db_size.next {s158 with flags := Flags.sub .q (addr x) (addr y) s158.flags} 4
  have st158 : step i158 s158 = s162 := by
    unfold s162
    rw [step158 _ H158.live,ptr158,val158];rfl
  have f158 : Link e m a s158 s162 158 i158 [⟨false,addr (a.validators+128*u+8*3),8⟩] :=
    link ha (s := s158) H158 img158 rfl (by unfold lengthOf;decide) st158 rfl rfl rfl (by
      change [DataAccess.mk false (s158.regs.get .r11 + 0#64 + addr 24) 8] = _
      rw [BitVec.add_zero,ptr158])
  have H162 : At e s162 162 s162.mem := by
    refine ⟨H158.live,?_,rfl,?_,H158.direction,H158.fp⟩
    · change s158.rip + addr 4 = _;rw [H158.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H158.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s162 s158 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img162 : bytesLoaded (imageBytes (shape a)) e.base s162.mem := img158
  have flag162 : Cc.eval .ne s162.flags = decide (x ≠ y) := by
    change Cc.eval .ne (Flags.sub .q (addr x) (addr y) _) = _;simp only [neq,diffWords hx hy]
  let s164 := {s162 with rip := e.base + addr (if decide (x ≠ y) then 218 else 164)}
  have st162 : step i162 s162 = s164 :=
    branchStep (len := 2) (off := 162) (d := 54) (dst := 218) .ne e H162.pc H162.live
      (bytesLoaded_canonical_at img162 218 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag162
  have f162 : Link e m a s162 s164 162 i162 [] :=
    link ha (s := s162) H162 img162 rfl (by unfold lengthOf;decide) st162 rfl rfl rfl (rfl)
  have img164 : bytesLoaded (imageBytes (shape a)) e.base s164.mem := img162
  refine f146 (f150 (f158 (f162 (?_))))
  by_cases choice : x ≠ y
  · rw [ite_eq_left choice] at ih
    have H164 : At e s164 218 s164.mem :=
      ⟨H162.live,by unfold s164;rw [decide_eq_true choice];rfl,rfl,H162.regs,H162.direction,H162.fp⟩
    exact ih s164 H164 img164 mem rp rn rq rb rw ro
  rw [ite_eq_right choice] at ih
  have H164 : At e s164 164 s164.mem :=
      ⟨H162.live,by unfold s164;rw [decide_eq_false choice];rfl,rfl,H162.regs,H162.direction,H162.fp⟩
  exact ih s164 H164 img164 mem rp rn rj ru rq rb rw ro

private theorem play_key4 (ha : admitted e m a) (_he : Entry m a) {p n j u x y : Nat} {l : List Block}
    (left : Input a (p+48*j+(168+8*4))) (right : Input a (a.validators+128*u+8*4))
    (rx : u64At m (p+48*j+(168+8*4)) = x) (ry : u64At m (a.validators+128*u+8*4) = y)
    (ih : Follow e m a l (if x ≠ y then .skip p n else .keyWord p n j u 5))
    : Follow e m a (.keyWord p j u 4::l) (.keyWord p n j u 4) := by
  intro s164 H164 img164 mem rp rn rj ru rq rb rw ro
  have hx : x < 2^64 := rx ▸ SeenSize.u64At_lt m (p+48*j+(168+8*4))
  have hy : y < 2^64 := ry ▸ SeenSize.u64At_lt m (a.validators+128*u+8*4)
  let s168 := lantern_db_size.next {put s164 .rax (addr (48*j)) with
    flags := Flags.mulFlags (Value.imulOverflow .q (addr j) (addr 48)) (s164.oracle.bits s164.oracle.cursor)
      (s164.oracle.bits (s164.oracle.cursor+1)) (s164.oracle.bits (s164.oracle.cursor+2))
      (s164.oracle.bits (s164.oracle.cursor+3)) s164.flags
    oracle := {s164.oracle with cursor := s164.oracle.cursor+4}} 4
  have st164 : step i164 s164 = s168 := by
    unfold s168
    rw [i164,step_imulr .q .rax _ (some (addr 48)) H164.live rfl rfl]
    simp only [Cpu.readOperand,getReg_q,Value.writeView_q,mulExact,trunc_q,show s164.regs.get .r10 = addr j from rj,← BitVec.ofNat_mul,Nat.mul_comm j 48]
    rfl
  have f164 : Link e m a s164 s168 164 i164 [] :=
    link ha (s := s164) H164 img164 rfl (by unfold lengthOf;decide) st164 rfl rfl rfl (rfl)
  have H168 : At e s168 168 s168.mem := by
    refine ⟨H164.live,?_,rfl,?_,H164.direction,H164.fp⟩
    · change s164.rip + addr 4 = _;rw [H164.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H164.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s168 s164 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img168 : bytesLoaded (imageBytes (shape a)) e.base s168.mem := img164
  have ptr168 : s168.regs.get .rdi + s168.regs.get .rax + addr 200 = addr (p+48*j+(168+8*4)) := by
    rw [show s168.regs.get .rdi = _ from rp,show s168.regs.get .rax = addr (48*j) from rfl,← BitVec.ofNat_add,← BitVec.ofNat_add]
  have val168 : s168.mem.readSize .q (addr (p+48*j+(168+8*4))) = addr x := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) left.fit]
    exact congrArg addr (by change u64At s164.mem.read _ = _;rw [mem];exact rx)
  let s176 := lantern_db_size.next (put s168 .rax (addr x)) 8
  have st168 : step i168 s168 = s176 := by
    unfold s176
    rw [step168 _ H168.live,ptr168,val168]
  have f168 : Link e m a s168 s176 168 i168 [⟨false,addr (p+48*j+(168+8*4)),8⟩] :=
    link ha (s := s168) H168 img168 rfl (by unfold lengthOf;decide) st168 rfl rfl rfl (by change [DataAccess.mk false (s168.regs.get .rdi + s168.regs.get .rax * 1#64 + addr 200) 8] = _;rw [BitVec.mul_one,ptr168])
  have H176 : At e s176 176 s176.mem := by
    refine ⟨H168.live,?_,rfl,?_,H168.direction,H168.fp⟩
    · change s168.rip + addr 8 = _;rw [H168.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H168.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s176 s168 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img176 : bytesLoaded (imageBytes (shape a)) e.base s176.mem := img168
  have ptr176 : s176.regs.get .r11 + addr 32 = addr (a.validators+128*u+8*4) := by rw [show s176.regs.get .r11 = _ from ru,← BitVec.ofNat_add]
  have val176 : s176.mem.readSize .q (addr (a.validators+128*u+8*4)) = addr (y) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (right).fit]
    exact congrArg addr (by change u64At s164.mem.read _ = _;rw [mem];exact ry)
  let s180 := lantern_db_size.next {s176 with flags := Flags.sub .q (addr x) (addr y) s176.flags} 4
  have st176 : step i176 s176 = s180 := by
    unfold s180
    rw [step176 _ H176.live,ptr176,val176];rfl
  have f176 : Link e m a s176 s180 176 i176 [⟨false,addr (a.validators+128*u+8*4),8⟩] :=
    link ha (s := s176) H176 img176 rfl (by unfold lengthOf;decide) st176 rfl rfl rfl (by
      change [DataAccess.mk false (s176.regs.get .r11 + 0#64 + addr 32) 8] = _
      rw [BitVec.add_zero,ptr176])
  have H180 : At e s180 180 s180.mem := by
    refine ⟨H176.live,?_,rfl,?_,H176.direction,H176.fp⟩
    · change s176.rip + addr 4 = _;rw [H176.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H176.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s180 s176 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img180 : bytesLoaded (imageBytes (shape a)) e.base s180.mem := img176
  have flag180 : Cc.eval .ne s180.flags = decide (x ≠ y) := by
    change Cc.eval .ne (Flags.sub .q (addr x) (addr y) _) = _;simp only [neq,diffWords hx hy]
  let s182 := {s180 with rip := e.base + addr (if decide (x ≠ y) then 218 else 182)}
  have st180 : step i180 s180 = s182 :=
    branchStep (len := 2) (off := 180) (d := 36) (dst := 218) .ne e H180.pc H180.live
      (bytesLoaded_canonical_at img180 218 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag180
  have f180 : Link e m a s180 s182 180 i180 [] :=
    link ha (s := s180) H180 img180 rfl (by unfold lengthOf;decide) st180 rfl rfl rfl (rfl)
  have img182 : bytesLoaded (imageBytes (shape a)) e.base s182.mem := img180
  refine f164 (f168 (f176 (f180 (?_))))
  by_cases choice : x ≠ y
  · rw [ite_eq_left choice] at ih
    have H182 : At e s182 218 s182.mem :=
      ⟨H180.live,by unfold s182;rw [decide_eq_true choice];rfl,rfl,H180.regs,H180.direction,H180.fp⟩
    exact ih s182 H182 img182 mem rp rn rq rb rw ro
  rw [ite_eq_right choice] at ih
  have H182 : At e s182 182 s182.mem :=
      ⟨H180.live,by unfold s182;rw [decide_eq_false choice];rfl,rfl,H180.regs,H180.direction,H180.fp⟩
  exact ih s182 H182 img182 mem rp rn rj ru rq rb rw ro

private theorem play_key5 (ha : admitted e m a) (_he : Entry m a) {p n j u x y : Nat} {l : List Block}
    (left : Input a (p+48*j+(168+8*5))) (right : Input a (a.validators+128*u+8*5))
    (rx : u64At m (p+48*j+(168+8*5)) = x) (ry : u64At m (a.validators+128*u+8*5) = y)
    (ih : Follow e m a l (if x ≠ y then .skip p n else .nextKey p n j))
    : Follow e m a (.keyWord p j u 5::l) (.keyWord p n j u 5) := by
  intro s182 H182 img182 mem rp rn rj ru rq rb rw ro
  have hx : x < 2^64 := rx ▸ SeenSize.u64At_lt m (p+48*j+(168+8*5))
  have hy : y < 2^64 := ry ▸ SeenSize.u64At_lt m (a.validators+128*u+8*5)
  let s186 := lantern_db_size.next {put s182 .rax (addr (48*j)) with
    flags := Flags.mulFlags (Value.imulOverflow .q (addr j) (addr 48)) (s182.oracle.bits s182.oracle.cursor)
      (s182.oracle.bits (s182.oracle.cursor+1)) (s182.oracle.bits (s182.oracle.cursor+2))
      (s182.oracle.bits (s182.oracle.cursor+3)) s182.flags
    oracle := {s182.oracle with cursor := s182.oracle.cursor+4}} 4
  have st182 : step i182 s182 = s186 := by
    unfold s186
    rw [i182,step_imulr .q .rax _ (some (addr 48)) H182.live rfl rfl]
    simp only [Cpu.readOperand,getReg_q,Value.writeView_q,mulExact,trunc_q,show s182.regs.get .r10 = addr j from rj,← BitVec.ofNat_mul,Nat.mul_comm j 48]
    rfl
  have f182 : Link e m a s182 s186 182 i182 [] :=
    link ha (s := s182) H182 img182 rfl (by unfold lengthOf;decide) st182 rfl rfl rfl (rfl)
  have H186 : At e s186 186 s186.mem := by
    refine ⟨H182.live,?_,rfl,?_,H182.direction,H182.fp⟩
    · change s182.rip + addr 4 = _;rw [H182.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H182.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s186 s182 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img186 : bytesLoaded (imageBytes (shape a)) e.base s186.mem := img182
  have ptr186 : s186.regs.get .rdi + s186.regs.get .rax + addr 208 = addr (p+48*j+(168+8*5)) := by
    rw [show s186.regs.get .rdi = _ from rp,show s186.regs.get .rax = addr (48*j) from rfl,← BitVec.ofNat_add,← BitVec.ofNat_add]
  have val186 : s186.mem.readSize .q (addr (p+48*j+(168+8*5))) = addr x := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) left.fit]
    exact congrArg addr (by change u64At s182.mem.read _ = _;rw [mem];exact rx)
  let s194 := lantern_db_size.next (put s186 .rax (addr x)) 8
  have st186 : step i186 s186 = s194 := by
    unfold s194
    rw [step186 _ H186.live,ptr186,val186]
  have f186 : Link e m a s186 s194 186 i186 [⟨false,addr (p+48*j+(168+8*5)),8⟩] :=
    link ha (s := s186) H186 img186 rfl (by unfold lengthOf;decide) st186 rfl rfl rfl (by change [DataAccess.mk false (s186.regs.get .rdi + s186.regs.get .rax * 1#64 + addr 208) 8] = _;rw [BitVec.mul_one,ptr186])
  have H194 : At e s194 194 s194.mem := by
    refine ⟨H186.live,?_,rfl,?_,H186.direction,H186.fp⟩
    · change s186.rip + addr 8 = _;rw [H186.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H186.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s194 s186 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img194 : bytesLoaded (imageBytes (shape a)) e.base s194.mem := img186
  have ptr194 : s194.regs.get .r11 + addr 40 = addr (a.validators+128*u+8*5) := by rw [show s194.regs.get .r11 = _ from ru,← BitVec.ofNat_add]
  have val194 : s194.mem.readSize .q (addr (a.validators+128*u+8*5)) = addr (y) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (right).fit]
    exact congrArg addr (by change u64At s182.mem.read _ = _;rw [mem];exact ry)
  let s198 := lantern_db_size.next {s194 with flags := Flags.sub .q (addr x) (addr y) s194.flags} 4
  have st194 : step i194 s194 = s198 := by
    unfold s198
    rw [step194 _ H194.live,ptr194,val194];rfl
  have f194 : Link e m a s194 s198 194 i194 [⟨false,addr (a.validators+128*u+8*5),8⟩] :=
    link ha (s := s194) H194 img194 rfl (by unfold lengthOf;decide) st194 rfl rfl rfl (by
      change [DataAccess.mk false (s194.regs.get .r11 + 0#64 + addr 40) 8] = _
      rw [BitVec.add_zero,ptr194])
  have H198 : At e s198 198 s198.mem := by
    refine ⟨H194.live,?_,rfl,?_,H194.direction,H194.fp⟩
    · change s194.rip + addr 4 = _;rw [H194.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H194.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s198 s194 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img198 : bytesLoaded (imageBytes (shape a)) e.base s198.mem := img194
  have flag198 : Cc.eval .ne s198.flags = decide (x ≠ y) := by
    change Cc.eval .ne (Flags.sub .q (addr x) (addr y) _) = _;simp only [neq,diffWords hx hy]
  let s200 := {s198 with rip := e.base + addr (if decide (x ≠ y) then 218 else 200)}
  have st198 : step i198 s198 = s200 :=
    branchStep (len := 2) (off := 198) (d := 18) (dst := 218) .ne e H198.pc H198.live
      (bytesLoaded_canonical_at img198 218 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag198
  have f198 : Link e m a s198 s200 198 i198 [] :=
    link ha (s := s198) H198 img198 rfl (by unfold lengthOf;decide) st198 rfl rfl rfl (rfl)
  have img200 : bytesLoaded (imageBytes (shape a)) e.base s200.mem := img198
  refine f182 (f186 (f194 (f198 (?_))))
  by_cases choice : x ≠ y
  · rw [ite_eq_left choice] at ih
    have H200 : At e s200 218 s200.mem :=
      ⟨H198.live,by unfold s200;rw [decide_eq_true choice];rfl,rfl,H198.regs,H198.direction,H198.fp⟩
    exact ih s200 H200 img200 mem rp rn rq rb rw ro
  rw [ite_eq_right choice] at ih
  have H200 : At e s200 200 s200.mem :=
      ⟨H198.live,by unfold s200;rw [decide_eq_false choice];rfl,rfl,H198.regs,H198.direction,H198.fp⟩
  exact ih s200 H200 img200 mem rp rn rj rq rb rw ro

private theorem play_nextKey (ha : admitted e m a) (_he : Entry m a) {p n j : Nat} {l : List Block}
    (ih : Follow e m a l (.testKey p n (j+1)))
    : Follow e m a (.nextKey::l) (.nextKey p n j) := by
  intro s200 H200 img200 mem rp rn rj rq rb rw ro
  let s204 := lantern_db_size.next {put s200 .r10 (s200.regs.get .r10 + 1) with flags := Flags.add .q (s200.regs.get .r10) 1 s200.flags} 4
  have st200 : step i200 s200 = s204 := by
    unfold s204
    exact step200 s200 H200.live
  have f200 : Link e m a s200 s204 200 i200 [] :=
    link ha (s := s200) H200 img200 rfl (by unfold lengthOf;decide) st200 rfl rfl rfl (rfl)
  have H204 : At e s204 204 s204.mem := by
    refine ⟨H200.live,?_,rfl,?_,H200.direction,H200.fp⟩
    · change s200.rip + addr 4 = _;rw [H200.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H200.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s204 s200 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img204 : bytesLoaded (imageBytes (shape a)) e.base s204.mem := img200
  let s209 := {s204 with rip := e.base + addr 77}
  have st204 : step i204 s204 = s209 := by
    unfold s209
    have pc : s204.rip + addr 5 + (18446744073709551484#64) = e.base + addr 77 := by
      rw [H204.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
    rw [i204,step_jmp_rel s204 _ _ H204.live (by
      change canonical (s204.rip + addr 5 + (18446744073709551484#64)) = true
      rw [pc];exact bytesLoaded_canonical_at img204 77 (by rw [bodySize];unfold lengthOf;decide))]
    change {s204 with rip := s204.rip + addr 5 + (18446744073709551484#64)} = _
    rw [pc]
  have f204 : Link e m a s204 s209 204 i204 [] :=
    link ha (s := s204) H204 img204 rfl (by unfold lengthOf;decide) st204 rfl rfl rfl (rfl)
  have H209 : At e s209 77 s209.mem :=
    ⟨H204.live,rfl,rfl,H204.regs,H204.direction,H204.fp⟩
  have img209 : bytesLoaded (imageBytes (shape a)) e.base s209.mem := img204
  exact f200 (f204 (ih s209 H209 img209 mem rp rn (by change s200.regs.get .r10 + addr 1 = _;rw [rj,← BitVec.ofNat_add]) rq rb rw ro))
private theorem play_skip (ha : admitted e m a) (_he : Entry m a) {p n k : Nat} {l : List Block}
    (cell : Input a (p+8)) (readK : u64At m (p+8) = k) (le : 168+48*k ≤ n)
    (ih : Follow e m a l (.test (p+(168+48*k)) (n-(168+48*k))))
    : Follow e m a (.skip p::l) (.skip p n) := by
  intro s218 H218 img218 mem rp rn rq rb rw ro
  have ptr218 : s218.regs.get .rdi + addr 8 = addr (p+8) := by rw [rp,← BitVec.ofNat_add]
  have val218 : s218.mem.readSize .q (addr (p+8)) = addr (k) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (cell).fit]
    exact congrArg addr (by rw [mem];exact readK)
  let s222 := lantern_db_size.next (put s218 .rax (addr (k))) 4
  have st218 : step i218 s218 = s222 := by
    unfold s222
    refine Eq.trans (movRead s218 .rax .rdi (addr 8) 4 H218.live) ?_
    rw [ptr218,val218] <;> rfl
  have f218 : Link e m a s218 s222 218 i218 [⟨false,addr (p+8),8⟩] :=
    link ha (s := s218) H218 img218 rfl (by unfold lengthOf;decide) st218 rfl rfl rfl (by
      change [DataAccess.mk false (s218.regs.get .rdi + 0#64 + addr 8) 8] = _
      rw [BitVec.add_zero,ptr218])
  have H222 : At e s222 222 s222.mem := by
    refine ⟨H218.live,?_,rfl,?_,H218.direction,H218.fp⟩
    · change s218.rip + addr 4 = _;rw [H218.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H218.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s222 s218 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img222 : bytesLoaded (imageBytes (shape a)) e.base s222.mem := img218
  let s226 := lantern_db_size.next {put s222 .rax (addr (48*k)) with
    flags := Flags.mulFlags (Value.imulOverflow .q (addr k) (addr 48)) (s222.oracle.bits s222.oracle.cursor)
      (s222.oracle.bits (s222.oracle.cursor+1)) (s222.oracle.bits (s222.oracle.cursor+2))
      (s222.oracle.bits (s222.oracle.cursor+3)) s222.flags
    oracle := {s222.oracle with cursor := s222.oracle.cursor+4}} 4
  have st222 : step i222 s222 = s226 := by
    unfold s226
    rw [i222,step_imulr .q .rax _ (some (addr 48)) H222.live rfl rfl]
    simp only [Cpu.readOperand,getReg_q,Value.writeView_q,mulExact,trunc_q,show s222.regs.get .rax = addr k from rfl,← BitVec.ofNat_mul,Nat.mul_comm k 48]
    rfl
  have f222 : Link e m a s222 s226 222 i222 [] :=
    link ha (s := s222) H222 img222 rfl (by unfold lengthOf;decide) st222 rfl rfl rfl (rfl)
  have H226 : At e s226 226 s226.mem := by
    refine ⟨H222.live,?_,rfl,?_,H222.direction,H222.fp⟩
    · change s222.rip + addr 4 = _;rw [H222.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H222.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s226 s222 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img226 : bytesLoaded (imageBytes (shape a)) e.base s226.mem := img222
  let s232 := lantern_db_size.next {put s226 .rax (s226.regs.get .rax + 168) with flags := Flags.add .q (s226.regs.get .rax) 168 s226.flags} 6
  have st226 : step i226 s226 = s232 := by
    unfold s232
    exact step226 s226 H226.live
  have f226 : Link e m a s226 s232 226 i226 [] :=
    link ha (s := s226) H226 img226 rfl (by unfold lengthOf;decide) st226 rfl rfl rfl (rfl)
  have H232 : At e s232 232 s232.mem := by
    refine ⟨H226.live,?_,rfl,?_,H226.direction,H226.fp⟩
    · change s226.rip + addr 6 = _;rw [H226.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H226.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s232 s226 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img232 : bytesLoaded (imageBytes (shape a)) e.base s232.mem := img226
  let s235 := lantern_db_size.next {put s232 .rdi (s232.regs.get .rdi + (s232.regs.get .rax)) with flags := Flags.add .q (s232.regs.get .rdi) (s232.regs.get .rax) s232.flags} 3
  have st232 : step i232 s232 = s235 := by
    unfold s235
    exact step232 s232 H232.live
  have f232 : Link e m a s232 s235 232 i232 [] :=
    link ha (s := s232) H232 img232 rfl (by unfold lengthOf;decide) st232 rfl rfl rfl (rfl)
  have H235 : At e s235 235 s235.mem := by
    refine ⟨H232.live,?_,rfl,?_,H232.direction,H232.fp⟩
    · change s232.rip + addr 3 = _;rw [H232.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H232.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s235 s232 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img235 : bytesLoaded (imageBytes (shape a)) e.base s235.mem := img232
  let s238 := lantern_db_size.next {put s235 .r9 (s235.regs.get .r9 - (s235.regs.get .rax)) with flags := Flags.sub .q (s235.regs.get .r9) (s235.regs.get .rax) s235.flags} 3
  have st235 : step i235 s235 = s238 := by
    unfold s238
    exact step235 s235 H235.live
  have f235 : Link e m a s235 s238 235 i235 [] :=
    link ha (s := s235) H235 img235 rfl (by unfold lengthOf;decide) st235 rfl rfl rfl (rfl)
  have H238 : At e s238 238 s238.mem := by
    refine ⟨H235.live,?_,rfl,?_,H235.direction,H235.fp⟩
    · change s235.rip + addr 3 = _;rw [H235.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H235.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s238 s235 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img238 : bytesLoaded (imageBytes (shape a)) e.base s238.mem := img235
  let s243 := {s238 with rip := e.base + addr 7}
  have st238 : step i238 s238 = s243 := by
    unfold s243
    have pc : s238.rip + addr 5 + (18446744073709551380#64) = e.base + addr 7 := by
      rw [H238.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
    rw [i238,step_jmp_rel s238 _ _ H238.live (by
      change canonical (s238.rip + addr 5 + (18446744073709551380#64)) = true
      rw [pc];exact bytesLoaded_canonical_at img238 7 (by rw [bodySize];unfold lengthOf;decide))]
    change {s238 with rip := s238.rip + addr 5 + (18446744073709551380#64)} = _
    rw [pc]
  have f238 : Link e m a s238 s243 238 i238 [] :=
    link ha (s := s238) H238 img238 rfl (by unfold lengthOf;decide) st238 rfl rfl rfl (rfl)
  have H243 : At e s243 7 s243.mem :=
    ⟨H238.live,rfl,rfl,H238.regs,H238.direction,H238.fp⟩
  have img243 : bytesLoaded (imageBytes (shape a)) e.base s243.mem := img238
  have size : s232.regs.get .rax = addr (168+48*k) := by
    change addr (48*k) + addr 168 = _
    rw [← BitVec.ofNat_add,Nat.add_comm (48*k)]
  have pos : s243.regs.get .rdi = addr (p+(168+48*k)) := by
    change s218.regs.get .rdi + s232.regs.get .rax = _
    rw [rp,size,← BitVec.ofNat_add]
  have rem : s243.regs.get .r9 = addr (n-(168+48*k)) := by
    change s218.regs.get .r9 - s232.regs.get .rax = _
    rw [rn,size,removeSize le]
  exact f218 (f222 (f226 (f232 (f235 (f238 (ih s243 H243 img243 mem pos rem rq rb rw ro))))))
private theorem play_hit (ha : admitted e m a) (he : Entry m a) {p v : Nat}
    (cell : Input a p) (readV : u64At m p = v) (ans : v = SigFindIndexed.ref m a)
    : Follow e m a ([.hit p]) (.hit p) := by
  intro s209 H209 img209 mem rp ro
  have hv : v < 2^64 := readV ▸ SeenSize.u64At_lt m p
  have ptr209 : s209.regs.get .rdi + addr 0 = addr (p) := by rw [rp,← BitVec.ofNat_add,Nat.add_zero]
  have val209 : s209.mem.readSize .q (addr (p)) = addr (v) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (cell).fit]
    exact congrArg addr (by rw [mem];exact readV)
  let s212 := lantern_db_size.next (put s209 .rax (addr (v))) 3
  have st209 : step i209 s209 = s212 := by
    unfold s212
    refine Eq.trans (movRead s209 .rax .rdi (addr 0) 3 H209.live) ?_
    rw [ptr209,val209] <;> rfl
  have f209 : Link e m a s209 s212 209 i209 [⟨false,addr (p),8⟩] :=
    link ha (s := s209) H209 img209 rfl (by unfold lengthOf;decide) st209 rfl rfl rfl (by
      change [DataAccess.mk false (s209.regs.get .rdi + 0#64 + addr 0) 8] = _
      rw [BitVec.add_zero,ptr209])
  have H212 : At e s212 212 s212.mem := by
    refine ⟨H209.live,?_,rfl,?_,H209.direction,H209.fp⟩
    · change s209.rip + addr 3 = _;rw [H209.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H209.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s212 s209 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img212 : bytesLoaded (imageBytes (shape a)) e.base s212.mem := img209
  have W212 := outputCell he
  have ptr212 : s212.regs.get .r8 = addr a.out := ro
  have val212 : s212.regs.get .rax = addr v := rfl
  obtain ⟨img215,w212⟩ := write ha img212 a.out v W212.fit (hv) W212.allow
  let s215 := lantern_db_size.next {s212 with mem := s212.mem.writeSize .q (addr a.out) (addr v)} 3
  have st212 : step i212 s212 = s215 := by
    unfold s215
    rw [step212 _ H212.live,ptr212,val212]
  have f212 : Link e m a s212 s215 212 i212 [⟨true,addr (a.out),8⟩] :=
    link ha (s := s212) H212 img212 rfl (by unfold lengthOf;decide) st212 rfl rfl rfl (by change [DataAccess.mk true (s212.regs.get .r8 + 0#64 + 0#64) 8] = _;rw [BitVec.add_zero,BitVec.add_zero,ptr212])
  have H215 : At e s215 215 s215.mem := by
    refine ⟨H212.live,?_,rfl,H212.regs,H212.direction,H212.fp⟩
    change s212.rip + addr 3 = _;rw [H212.pc,BitVec.add_assoc];rfl
  let s217 := lantern_db_size.next {put s215 .rax 0 with flags := Flags.logic .d 0 (s215.oracle.bits s215.oracle.cursor) s215.flags, oracle := { s215.oracle with cursor := s215.oracle.cursor + 1 }} 2
  have st215 : step i215 s215 = s217 := by
    unfold s217
    exact successStep s215 H215.live
  have f215 : Link e m a s215 s217 215 i215 [] :=
    link ha (s := s215) H215 img215 rfl (by unfold lengthOf;decide) st215 rfl rfl rfl (rfl)
  have H217 : At e s217 217 s217.mem := by
    refine ⟨H215.live,?_,rfl,?_,H215.direction,H215.fp⟩
    · change s215.rip + addr 2 = _;rw [H215.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H215.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s217 s215 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img217 : bytesLoaded (imageBytes (shape a)) e.base s217.mem := img215
  exact f209 (f212 (f215 (done he ha 217 rfl (by unfold lengthOf;decide) s217 H217 img217 (complete mem ans w212))))
private theorem play_miss (ha : admitted e m a) (he : Entry m a)
    (ans : missing = SigFindIndexed.ref m a)
    : Follow e m a ([.miss]) (.miss) := by
  intro s243 H243 img243 mem ro
  let s250 := lantern_db_size.next (put s243 .rax (-1)) 7
  have st243 : step i243 s243 = s250 := by
    unfold s250
    exact step243 _ H243.live
  have f243 : Link e m a s243 s250 243 i243 [] :=
    link ha (s := s243) H243 img243 rfl (by unfold lengthOf;decide) st243 rfl rfl rfl (rfl)
  have H250 : At e s250 250 s250.mem := by
    refine ⟨H243.live,?_,rfl,?_,H243.direction,H243.fp⟩
    · change s243.rip + addr 7 = _;rw [H243.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H243.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s250 s243 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img250 : bytesLoaded (imageBytes (shape a)) e.base s250.mem := img243
  have W250 := outputCell he
  have ptr250 : s250.regs.get .r8 = addr a.out := ro
  have val250 : s250.regs.get .rax = addr missing := rfl
  obtain ⟨img253,w250⟩ := write ha img250 a.out missing W250.fit (by decide) W250.allow
  let s253 := lantern_db_size.next {s250 with mem := s250.mem.writeSize .q (addr a.out) (addr missing)} 3
  have st250 : step i250 s250 = s253 := by
    unfold s253
    rw [step250 _ H250.live,ptr250,val250]
  have f250 : Link e m a s250 s253 250 i250 [⟨true,addr (a.out),8⟩] :=
    link ha (s := s250) H250 img250 rfl (by unfold lengthOf;decide) st250 rfl rfl rfl (by change [DataAccess.mk true (s250.regs.get .r8 + 0#64 + 0#64) 8] = _;rw [BitVec.add_zero,BitVec.add_zero,ptr250])
  have H253 : At e s253 253 s253.mem := by
    refine ⟨H250.live,?_,rfl,H250.regs,H250.direction,H250.fp⟩
    change s250.rip + addr 3 = _;rw [H250.pc,BitVec.add_assoc];rfl
  let s255 := lantern_db_size.next {put s253 .rax 0 with flags := Flags.logic .d 0 (s253.oracle.bits s253.oracle.cursor) s253.flags, oracle := { s253.oracle with cursor := s253.oracle.cursor + 1 }} 2
  have st253 : step i253 s253 = s255 := by
    unfold s255
    exact successStep s253 H253.live
  have f253 : Link e m a s253 s255 253 i253 [] :=
    link ha (s := s253) H253 img253 rfl (by unfold lengthOf;decide) st253 rfl rfl rfl (rfl)
  have H255 : At e s255 255 s255.mem := by
    refine ⟨H253.live,?_,rfl,?_,H253.direction,H253.fp⟩
    · change s253.rip + addr 2 = _;rw [H253.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H253.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s255 s253 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img255 : bytesLoaded (imageBytes (shape a)) e.base s255.mem := img253
  exact f243 (f250 (f253 (done he ha 255 rfl (by unfold lengthOf;decide) s255 H255 img255 (complete mem ans w250))))
private theorem replay (ha : admitted e m a) (he : Entry m a) {st : Stage} {l : List Block}
    (h : Legal m a st l) : Follow e m a l st := by
  induction h with
  | start _ ih => exact play_start ha he ih
  | test bound _ ih => exact play_test ha he bound ih
  | count cell readK _ ih => exact play_count ha he cell readK ih
  | valid cell readV _ ih => exact play_valid ha he cell readV ih
  | reset _ ih => exact play_reset ha he ih
  | pair left right rx ry _ ih => exact play_pair ha he left right rx ry ih
  | bump le _ ih => exact play_bump ha he le ih
  | beginKeys _ ih => exact play_beginKeys ha he ih
  | testKey le _ ih => exact play_testKey ha he le ih
  | loadKey cell readU _ ih => exact play_loadKey ha he cell readU ih
  | @keyWord p n j u d x y l small left right rx ry _ ih =>
    have six : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
    rcases six with rfl|rfl|rfl|rfl|rfl|rfl
    · exact play_key0 ha he left right rx ry ih
    · exact play_key1 ha he left right rx ry ih
    · exact play_key2 ha he left right rx ry ih
    · exact play_key3 ha he left right rx ry ih
    · exact play_key4 ha he left right rx ry ih
    · exact play_key5 ha he left right rx ry ih
  | nextKey _ ih => exact play_nextKey ha he ih
  | hit cell readV ans => exact play_hit ha he cell readV ans
  | skip cell readK le _ ih => exact play_skip ha he cell readK le ih
  | miss ans => exact play_miss ha he ans
end

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  change Tracks e m a e.cpu (itinerary e a)
  let s0 := e.cpu
  have H0 : At e s0 0 s0.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  have img0 := loaded ha H0
  have mem : s0.mem.read = m := funext ha.2.memory
  have view : s0.regs.get .rdi = addr a.table := ha.2.argValues 0 (by simp [argsList])
  have epoch : s0.regs.get .rsi = addr a.query := ha.2.argValues 1 (by simp [argsList])

  have indices : s0.regs.get .rdx = addr a.indices := ha.2.argValues 2 (by simp [argsList])
  have validators : s0.regs.get .rcx = addr a.validators := ha.2.argValues 3 (by simp [argsList])
  have out : s0.regs.get .r8 = addr a.out := ha.2.argValues 4 (by simp [argsList])
  exact replay ha he (legal he).1 s0 H0 img0 mem view epoch indices validators out
theorem allowed (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    Allowed e a (accesses e m a) := (bounded e m a he).access
private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e (shape a)) (he : Entry m a) (hacc : accessList obs = accesses e m a)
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


theorem short (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    (trace e m a).length ≤ stepBound m a ∧ observe e.cpu ((trace e m a).map Prod.snd) ≠ [] := by
  refine ⟨(bounded e m a he).length,?_⟩
  unfold trace itinerary;exact List.cons_ne_nil _ _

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
    fun q hq _ _ => hs.2 q hq, fun _ _ h => h.elim, fun _ => rfl, ?_, Nat.le_of_eq hh, hlen,rfl⟩,habi.1⟩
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
    (_he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (_hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a := by

  have eq : itinerary e₁ a = itinerary e₂ a := by

    unfold itinerary
    induction plan a with
    | nil => simp only [itineraryAux,returnData,hp.2.2.2.2.2.1]
    | cons b l ih => cases b <;> simp only [itineraryAux,ih,hp.1]

  exact ⟨congrArg Path.log eq,congrArg Path.data eq⟩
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

abbrev ControlTrace : Prop := Lantern.Reference.SigFindIndexed.ControlTrace machine controlExecution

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

  let args : Args := ⟨.minimal,0x20000,0x22000,0x30f00,0x30f80,0x31000,[],0,[],List.replicate 16 0⟩
  let mem : Mem := mkCodeMem base (imageBytes .minimal)
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((((Regs.set default .rdi (addr args.table)).set .rsi (addr args.query)).set .rdx (addr args.indices)).set .rcx (addr args.validators)).set .r8 (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .minimal).size, fetchAt (imageBytes .minimal) (instrAt .minimal) base, bytesLoaded (imageBytes .minimal) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (intro k hk; contradiction)
      | (decide +kernel)
  have written {p : Val} (hw : Writable args p) : Within 0x31000 8 p := hw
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
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by change i < 5 at hi; omega
      rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
        rw [bodySize,show lengthOf .minimal = 256 by decide]; bv_omega
      · change ¬(Within 0x20000 16 p ∨ Within 0x22000 136 p ∨ Within 0x30f00 0 p ∨ Within 0x30f80 0 p)
        unfold Within
        omega
      · intro w;have hw := written w; change Within 0x31000 8 p at hw;unfold Within at hw;omega
    · intro p hp
      have hw := written hp
      change Within 0x31000 8 p at hw
      unfold Within at hw
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
      rw [bodySize,show lengthOf .minimal = 256 by decide]; bv_omega

end Lantern.Proofs.X86_64.lantern_sig_find_indexed

namespace Lantern.X86_64.lantern_sig_find_indexed

abbrev machine := Lantern.Proofs.X86_64.lantern_sig_find_indexed.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_sig_find_indexed.stepBound

theorem equal : Lantern.Reference.SigFindIndexed.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_sig_find_indexed.equal

theorem publicTrace : Lantern.Reference.SigFindIndexed.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_sig_find_indexed.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SigFindIndexed.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_sig_find_indexed.nonVacuity

theorem controlTrace : Lantern.Proofs.X86_64.lantern_sig_find_indexed.ControlTrace :=
  Lantern.Proofs.X86_64.lantern_sig_find_indexed.controlTrace

end Lantern.X86_64.lantern_sig_find_indexed
