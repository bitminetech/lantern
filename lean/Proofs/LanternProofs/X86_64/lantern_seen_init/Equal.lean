import LanternProofs.X86_64.lantern_seen_size.Tail
import LanternProofs.X86_64.lantern_db_size.Execution
import LanternProofs.SeenInit
import LanternModels.X86_64.lantern_seen_initImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.Proofs.X86_64.lantern_seen_init

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenInit Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

open Lantern.Proofs.SeenSize (addr_exact loopCount loopCount_spec)
open lantern_db_size (put next movMemStep movImmStep successStep)

abbrev Shape := Preset
abbrev shape (a : Args) := a.preset
def imageBytes (_ : Shape) := lantern_seen_init.bytes0
def lengthOf (_ : Shape) := 263
abbrev stepBound (_ : Memory) (a : Args) : Nat := 64+4*loopCount a.keys+bytes a

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev contract := spec


private abbrev iRep : Instr := ⟨.repstrop .rep .stos .b, 2⟩

open lantern_seen_size (gmov load imm32 add cmp shl shRoots mulStride keyLimit)
private abbrev i0 : Instr := load .rcx 0 3
private abbrev i3 : Instr := keyLimit
private abbrev i13 : Instr := cmp .rcx .rax
private abbrev i16 : Instr := ⟨.jcc .ae 235,6⟩
private abbrev i22 : Instr := add .rcx .rcx
private abbrev i25 : Instr := imm32 .rax 1
private abbrev i30 : Instr := cmp .rax .rcx
private abbrev i33 : Instr := ⟨.jcc .ae 5,2⟩
private abbrev i35 : Instr := shl .rax 1 3
private abbrev i38 : Instr := ⟨.jmp (.rel (-10)),2⟩
private abbrev i40 : Instr := gmov .r9 .rax
private abbrev i43 : Instr := ⟨.lea .q .r10 {index := some .rax, scale := .s4, disp := 119},8⟩
private abbrev i51 : Instr := ⟨.bin .and .q (.reg .r10) (.imm (-8)),4⟩
private abbrev i55 : Instr := load .r11 0 3
private abbrev i58 : Instr := shl .r11 5 4
private abbrev i62 : Instr := add .r11 .r10
private abbrev i65 : Instr := load .rax 8 4
private abbrev i69 : Instr := imm32 .rcx 320
private abbrev i74 : Instr := mulStride
private abbrev i77 : Instr := ⟨.jcc .b 174,6⟩
private abbrev i83 : Instr := add .rax .r11
private abbrev i86 : Instr := ⟨.jcc .b 165,6⟩
private abbrev i92 : Instr := gmov .r8 .rax
private abbrev i95 : Instr := load .rax 16 4
private abbrev i99 : Instr := imm32 .rcx 48
private abbrev i104 : Instr := mulStride
private abbrev i107 : Instr := ⟨.jcc .b 144,6⟩
private abbrev i113 : Instr := add .rax .r8
private abbrev i116 : Instr := ⟨.jcc .b 135,6⟩
private abbrev i122 : Instr := gmov .rdx .rax
private abbrev i125 : Instr := load .rax 32 4
private abbrev i129 : Instr := gmov .rcx .rax
private abbrev i132 : Instr := shRoots
private abbrev i136 : Instr := ⟨.jcc .ne 119,2⟩
private abbrev i138 : Instr := shl .rax 7 4
private abbrev i142 : Instr := add .rax .rdx
private abbrev i145 : Instr := ⟨.jcc .b 110,2⟩
private abbrev i147 : Instr := gmov .rcx .rax
private abbrev i150 : Instr := ⟨.bin .add .q (.reg .rcx) (.mem {base := some .rdi, disp := 24}),4⟩
private abbrev i154 : Instr := ⟨.jcc .b 101,2⟩
private abbrev i156 : Instr := ⟨.bin .cmp .q (.mem {base := some .rsi}) (.reg .rcx),3⟩
private abbrev i159 : Instr := ⟨.jcc .b 96,2⟩
private abbrev i161 : Instr := ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.reg .r10),4⟩
private abbrev i165 : Instr := ⟨.mov .q (.mem {base := some .rsi, disp := 16}) (.imm 0),8⟩
private abbrev i173 : Instr := ⟨.mov .q (.mem {base := some .rsi, disp := 24}) (.reg .r11),4⟩
private abbrev i177 : Instr := ⟨.mov .q (.mem {base := some .rsi, disp := 32}) (.imm 0),8⟩
private abbrev i185 : Instr := ⟨.mov .q (.mem {base := some .rsi, disp := 40}) (.reg .r8),4⟩
private abbrev i189 : Instr := ⟨.mov .q (.mem {base := some .rsi, disp := 48}) (.imm 0),8⟩
private abbrev i197 : Instr := ⟨.mov .q (.mem {base := some .rsi, disp := 56}) (.reg .rax),4⟩
private abbrev i201 : Instr := ⟨.mov .q (.mem {base := some .rsi, disp := 64}) (.imm 0),8⟩
private abbrev i209 : Instr := ⟨.mov .q (.mem {base := some .rsi, disp := 72}) (.imm 0),8⟩
private abbrev i217 : Instr := ⟨.mov .q (.mem {base := some .rsi, disp := 80}) (.imm 112),8⟩
private abbrev i225 : Instr := ⟨.mov .q (.mem {base := some .rsi, disp := 88}) (.reg .r9),4⟩
private abbrev i229 : Instr := ⟨.mov .q (.mem {base := some .rsi, disp := 96}) (.reg .rdx),4⟩
private abbrev i233 : Instr := ⟨.mov .q (.mem {base := some .rsi, disp := 104}) (.imm 0),8⟩
private abbrev i241 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi}),3⟩
private abbrev i244 : Instr := ⟨.bin .sub .q (.reg .rcx) (.imm 112),4⟩
private abbrev i248 : Instr := ⟨.lea .q .rdi {base := some .rsi, disp := 112},4⟩
private abbrev i252 : Instr := zeroStatus
private abbrev i254 : Instr := iRep
private abbrev i256 : Instr := returnInstr
private abbrev i257 : Instr := imm32 .rax 1
private abbrev i262 : Instr := returnInstr
def program (_ : Shape) : List (Nat × Instr × List UInt8) :=
  [(0,i0,[0x48, 0x8b, 0x0f]),
   (3,i3,[0x48, 0xb8, 0x00, 0x00, 0x00, 0x80, 0x00, 0x00, 0x00, 0x00]),
   (13,i13,[0x48, 0x39, 0xc1]),
   (16,i16,[0x0f, 0x83, 0xeb, 0x00, 0x00, 0x00]),
   (22,i22,[0x48, 0x01, 0xc9]),
   (25,i25,[0xb8, 0x01, 0x00, 0x00, 0x00]),
   (30,i30,[0x48, 0x39, 0xc8]),
   (33,i33,[0x73, 0x05]),
   (35,i35,[0x48, 0xd1, 0xe0]),
   (38,i38,[0xeb, 0xf6]),
   (40,i40,[0x49, 0x89, 0xc1]),
   (43,i43,[0x4c, 0x8d, 0x14, 0x85, 0x77, 0x00, 0x00, 0x00]),
   (51,i51,[0x49, 0x83, 0xe2, 0xf8]),
   (55,i55,[0x4c, 0x8b, 0x1f]),
   (58,i58,[0x49, 0xc1, 0xe3, 0x05]),
   (62,i62,[0x4d, 0x01, 0xd3]),
   (65,i65,[0x48, 0x8b, 0x47, 0x08]),
   (69,i69,[0xb9, 0x40, 0x01, 0x00, 0x00]),
   (74,i74,[0x48, 0xf7, 0xe1]),
   (77,i77,[0x0f, 0x82, 0xae, 0x00, 0x00, 0x00]),
   (83,i83,[0x4c, 0x01, 0xd8]),
   (86,i86,[0x0f, 0x82, 0xa5, 0x00, 0x00, 0x00]),
   (92,i92,[0x49, 0x89, 0xc0]),
   (95,i95,[0x48, 0x8b, 0x47, 0x10]),
   (99,i99,[0xb9, 0x30, 0x00, 0x00, 0x00]),
   (104,i104,[0x48, 0xf7, 0xe1]),
   (107,i107,[0x0f, 0x82, 0x90, 0x00, 0x00, 0x00]),
   (113,i113,[0x4c, 0x01, 0xc0]),
   (116,i116,[0x0f, 0x82, 0x87, 0x00, 0x00, 0x00]),
   (122,i122,[0x48, 0x89, 0xc2]),
   (125,i125,[0x48, 0x8b, 0x47, 0x20]),
   (129,i129,[0x48, 0x89, 0xc1]),
   (132,i132,[0x48, 0xc1, 0xe9, 0x39]),
   (136,i136,[0x75, 0x77]),
   (138,i138,[0x48, 0xc1, 0xe0, 0x07]),
   (142,i142,[0x48, 0x01, 0xd0]),
   (145,i145,[0x72, 0x6e]),
   (147,i147,[0x48, 0x89, 0xc1]),
   (150,i150,[0x48, 0x03, 0x4f, 0x18]),
   (154,i154,[0x72, 0x65]),
   (156,i156,[0x48, 0x39, 0x0e]),
   (159,i159,[0x72, 0x60]),
   (161,i161,[0x4c, 0x89, 0x56, 0x08]),
   (165,i165,[0x48, 0xc7, 0x46, 0x10, 0x00, 0x00, 0x00, 0x00]),
   (173,i173,[0x4c, 0x89, 0x5e, 0x18]),
   (177,i177,[0x48, 0xc7, 0x46, 0x20, 0x00, 0x00, 0x00, 0x00]),
   (185,i185,[0x4c, 0x89, 0x46, 0x28]),
   (189,i189,[0x48, 0xc7, 0x46, 0x30, 0x00, 0x00, 0x00, 0x00]),
   (197,i197,[0x48, 0x89, 0x46, 0x38]),
   (201,i201,[0x48, 0xc7, 0x46, 0x40, 0x00, 0x00, 0x00, 0x00]),
   (209,i209,[0x48, 0xc7, 0x46, 0x48, 0x00, 0x00, 0x00, 0x00]),
   (217,i217,[0x48, 0xc7, 0x46, 0x50, 0x70, 0x00, 0x00, 0x00]),
   (225,i225,[0x4c, 0x89, 0x4e, 0x58]),
   (229,i229,[0x48, 0x89, 0x56, 0x60]),
   (233,i233,[0x48, 0xc7, 0x46, 0x68, 0x00, 0x00, 0x00, 0x00]),
   (241,i241,[0x48, 0x8b, 0x0e]),
   (244,i244,[0x48, 0x83, 0xe9, 0x70]),
   (248,i248,[0x48, 0x8d, 0x7e, 0x70]),
   (252,i252,[0x31, 0xc0]),
   (254,i254,[0xf3, 0xaa]),
   (256,i256,[0xc3]),
   (257,i257,[0xb8, 0x01, 0x00, 0x00, 0x00]),
   (262,i262,[0xc3])]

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


private theorem below (x y : Val) (f : Flags) :
    Cc.eval .b (Flags.sub .q x y f) = decide (x.toNat < y.toNat) := by
  simp only [Cc.eval,Flags.sub,Flags.subCF,uval_q]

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


private theorem addCarryFlag {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (f : Flags) :
    (Flags.add .q (addr x) (addr y) f).cf = decide (2 ^ 64 ≤ x + y) := by
  simp [Flags.add, Flags.addCF, Size.bits, uval_q, addr_exact hx, addr_exact hy]


private theorem step_iRep_nonzero (s : Cpu) (hlive : s.ms = none)
    (hcx : s.regs.get .rcx ≠ 0#64) (hdf : s.flags.df = false) (hrax : s.regs.get .rax = 0#64) :
    X86.step iRep s =
      { s with
        mem := s.mem.write (s.regs.get .rdi) 0#8
        regs := ((s.regs.set .rdi (s.regs.get .rdi + 1#64)).set .rcx (s.regs.get .rcx - 1#64)) } := by
  have hrep : repApplies .rep .stos = true := rfl
  simp [X86.step, Cpu.stopped, hlive, hrep, hcx, stringIter, hdf, Size.bytes,
    Cpu.getReg, hrax, Cpu.writeMem, Mem.writeSize, Mem.writeN,
    Value.trunc, Size.mask, Cpu.setReg, Cpu.setRip, RepPrefix.terminates]

private theorem step_iRep_zero (s : Cpu) (hlive : s.ms = none) (hcx : s.regs.get .rcx = 0#64) :
    X86.step iRep s = { s with rip := s.rip + 2#64 } :=
  step_repstrop_rcx_zero hlive rfl hcx


private theorem bytesLoaded_write_outside {base : Val} {mem : Mem}
    (hload : bytesLoaded lantern_seen_init.bytes0 base mem) {p : Val} (v : BitVec 8)
    (hnot : ¬((p - base).toNat < lantern_seen_init.bytes0.size)) :
    bytesLoaded lantern_seen_init.bytes0 base (mem.write p v) := by
  refine ⟨hload.1, fun k => ?_⟩
  have hkb := hload.2 k
  refine ⟨hkb.1, ?_⟩
  have hne : base + BitVec.ofNat 64 k.val ≠ p := by
    intro heq
    apply hnot
    have hklt : k.val < lantern_seen_init.bytes0.size := k.isLt
    have hklt64 : k.val < 2 ^ 64 := by have hsz : lantern_seen_init.bytes0.size = 263 := rfl; omega
    rw [← heq, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hklt64]
    exact hklt
  rw [Mem.read_write_ne _ _ _ _ hne]
  exact hkb.2



private theorem compare (s : Cpu) (h : Live s) :
    step i156 s = next {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.get .rsi)) (s.regs.get .rcx) s.flags} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,getReg_q,Ea.addr,Ea.offset,trunc_q] <;> rfl

private theorem getWord (s : Cpu) (h : Live s) (g : GPR) (x n : Nat) :
    step ⟨.mov .q (.reg .rcx) (.mem {base := some g,disp := addr x}),n⟩ s =
      next (put s .rcx (s.mem.readSize .q (s.regs.get g + addr x))) (addr n) := by
  rw [step_mov_reg_mem .q .rcx _ h rfl]
  simp [Ea.addr,Ea.offset,Value.writeView]


private theorem lea (s : Cpu) (h : Live s) (r g : GPR) (v : Val) :
    step ⟨.lea .q r {base := some g,disp := v},4⟩ s = next (put s r (s.regs.get g + v)) 4 := by
  rw [step_lea .q r _ h rfl]
  simp [Ea.offset,Value.writeView]


private theorem store161 (s : Cpu) (h : Live s) :
    step i161 s = next {s with mem := s.mem.writeSize .q (s.regs.get .rsi + addr 8) (s.regs.get .r10)} 4 := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [step,i161,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.writeMem,Cpu.setRip,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl

private theorem store165 (s : Cpu) (h : Live s) :
    step i165 s = next {s with mem := s.mem.writeSize .q (s.regs.get .rsi + addr 16) (0)} 8 := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [step,i165,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.writeMem,Cpu.setRip,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl

private theorem store173 (s : Cpu) (h : Live s) :
    step i173 s = next {s with mem := s.mem.writeSize .q (s.regs.get .rsi + addr 24) (s.regs.get .r11)} 4 := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [step,i173,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.writeMem,Cpu.setRip,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl

private theorem store177 (s : Cpu) (h : Live s) :
    step i177 s = next {s with mem := s.mem.writeSize .q (s.regs.get .rsi + addr 32) (0)} 8 := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [step,i177,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.writeMem,Cpu.setRip,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl

private theorem store185 (s : Cpu) (h : Live s) :
    step i185 s = next {s with mem := s.mem.writeSize .q (s.regs.get .rsi + addr 40) (s.regs.get .r8)} 4 := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [step,i185,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.writeMem,Cpu.setRip,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl

private theorem store189 (s : Cpu) (h : Live s) :
    step i189 s = next {s with mem := s.mem.writeSize .q (s.regs.get .rsi + addr 48) (0)} 8 := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [step,i189,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.writeMem,Cpu.setRip,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl

private theorem store197 (s : Cpu) (h : Live s) :
    step i197 s = next {s with mem := s.mem.writeSize .q (s.regs.get .rsi + addr 56) (s.regs.get .rax)} 4 := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [step,i197,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.writeMem,Cpu.setRip,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl

private theorem store201 (s : Cpu) (h : Live s) :
    step i201 s = next {s with mem := s.mem.writeSize .q (s.regs.get .rsi + addr 64) (0)} 8 := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [step,i201,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.writeMem,Cpu.setRip,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl

private theorem store209 (s : Cpu) (h : Live s) :
    step i209 s = next {s with mem := s.mem.writeSize .q (s.regs.get .rsi + addr 72) (0)} 8 := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [step,i209,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.writeMem,Cpu.setRip,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl

private theorem store217 (s : Cpu) (h : Live s) :
    step i217 s = next {s with mem := s.mem.writeSize .q (s.regs.get .rsi + addr 80) (112)} 8 := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [step,i217,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.writeMem,Cpu.setRip,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl

private theorem store225 (s : Cpu) (h : Live s) :
    step i225 s = next {s with mem := s.mem.writeSize .q (s.regs.get .rsi + addr 88) (s.regs.get .r9)} 4 := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [step,i225,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.writeMem,Cpu.setRip,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl

private theorem store229 (s : Cpu) (h : Live s) :
    step i229 s = next {s with mem := s.mem.writeSize .q (s.regs.get .rsi + addr 96) (s.regs.get .rdx)} 4 := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [step,i229,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.writeMem,Cpu.setRip,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl

private theorem store233 (s : Cpu) (h : Live s) :
    step i233 s = next {s with mem := s.mem.writeSize .q (s.regs.get .rsi + addr 104) (0)} 8 := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [step,i233,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.writeMem,Cpu.setRip,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl

private theorem subtract (s : Cpu) (h : Live s) :
    step i244 s = next {put s .rcx (s.regs.get .rcx-112) with
      flags := Flags.sub .q (s.regs.get .rcx) 112 s.flags} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.writeOperand,
    Cpu.setReg,Cpu.setFlags,Cpu.setRip,getReg_q,Value.writeView,Flags.subResult]

private theorem addr_zero_iff {n : Nat} (hn : n < 2^64) : addr n = 0#64 ↔ n = 0 := by
  rw [BitVec.toNat_eq,addr_exact hn];rfl


def wipe (e : Env) (a : Args) (i : Nat) : Nat → Path
  | 0 => ⟨[(e.base+addr 254,i254),(e.base+addr 256,i256)],returnData e⟩
  | n+1 => prefixPath [(e.base+addr 254,i254)] [⟨true,addr (base a+i),1⟩] (wipe e a (i+1) n)

def fail (e : Env) : Path := ⟨[(e.base+addr 257,i257),(e.base+addr 262,i262)],returnData e⟩
def success (e : Env) (a : Args) := prefixPath [(e.base+addr 161,i161),(e.base+addr 165,i165),(e.base+addr 173,i173),(e.base+addr 177,i177),(e.base+addr 185,i185),(e.base+addr 189,i189),(e.base+addr 197,i197),(e.base+addr 201,i201),(e.base+addr 209,i209),(e.base+addr 217,i217),(e.base+addr 225,i225),(e.base+addr 229,i229),(e.base+addr 233,i233),(e.base+addr 241,i241),(e.base+addr 244,i244),(e.base+addr 248,i248),(e.base+addr 252,i252)] [⟨true,addr (a.seen+8),8⟩,⟨true,addr (a.seen+16),8⟩,⟨true,addr (a.seen+24),8⟩,⟨true,addr (a.seen+32),8⟩,⟨true,addr (a.seen+40),8⟩,⟨true,addr (a.seen+48),8⟩,⟨true,addr (a.seen+56),8⟩,⟨true,addr (a.seen+64),8⟩,⟨true,addr (a.seen+72),8⟩,⟨true,addr (a.seen+80),8⟩,⟨true,addr (a.seen+88),8⟩,⟨true,addr (a.seen+96),8⟩,⟨true,addr (a.seen+104),8⟩,⟨false,addr (a.seen),8⟩] (wipe e a 0 (bytes a))
def scan (e : Env) (rest : Path) : Nat → Path
  | 0 => prefixPath [(e.base+addr 30,i30),(e.base+addr 33,i33)] [] (rest)
  | n+1 => prefixPath [(e.base+addr 30,i30),(e.base+addr 33,i33),(e.base+addr 35,i35),(e.base+addr 38,i38)] [] (scan e rest n)

def path156 (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 156,i156),(e.base+addr 159,i159)] [⟨false,addr (a.seen),8⟩] (if a.extent < need a then fail e else success e a)
def path147 (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 147,i147),(e.base+addr 150,i150),(e.base+addr 154,i154)] [⟨false,addr (a.room+24),8⟩] (if 2^64 ≤ need a then fail e else path156 e a)
def path138 (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 138,i138),(e.base+addr 142,i142),(e.base+addr 145,i145)] [] (if 2^64 ≤ headersAt a then fail e else path147 e a)
def path122 (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 122,i122),(e.base+addr 125,i125),(e.base+addr 129,i129),(e.base+addr 132,i132),(e.base+addr 136,i136)] [⟨false,addr (a.room+32),8⟩] (if 2^64 ≤ a.roots*128 then fail e else path138 e a)
def path113 (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 113,i113),(e.base+addr 116,i116)] [] (if 2^64 ≤ rootsAt a then fail e else path122 e a)
def path92 (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 92,i92),(e.base+addr 95,i95),(e.base+addr 99,i99),(e.base+addr 104,i104),(e.base+addr 107,i107)] [⟨false,addr (a.room+16),8⟩] (if 2^64 ≤ a.blocks*48 then fail e else path113 e a)
def path83 (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 83,i83),(e.base+addr 86,i86)] [] (if 2^64 ≤ blocksAt a then fail e else path92 e a)
def path65 (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 65,i65),(e.base+addr 69,i69),(e.base+addr 74,i74),(e.base+addr 77,i77)] [⟨false,addr (a.room+8),8⟩] (if 2^64 ≤ a.bits*320 then fail e else path83 e a)
def path55 (e : Env) (a : Args) := prefixPath [(e.base+addr 55,i55),(e.base+addr 58,i58),(e.base+addr 62,i62)] [⟨false,addr (a.room),8⟩] (path65 e a)
def path40 (e : Env) (a : Args) := prefixPath [(e.base+addr 40,i40),(e.base+addr 43,i43),(e.base+addr 51,i51)] [] (path55 e a)
def path0 (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 0,i0),(e.base+addr 3,i3),(e.base+addr 13,i13),(e.base+addr 16,i16)] [⟨false,addr (a.room),8⟩] (if 2^31 ≤ a.keys then fail e else prefixPath [(e.base+addr 22,i22),(e.base+addr 25,i25)] [] (scan e (path40 e a) (loopCount a.keys)))
def itinerary (e : Env) (a : Args) := path0 e a
def trace (e : Env) (_m : Memory) (a : Args) := (itinerary e a).log
def accesses (e : Env) (_m : Memory) (a : Args) := (itinerary e a).data

private theorem erase {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (ok : valid a) (fit : need a ≤ a.extent) (n i : Nat) (len : i+n = bytes a)
    (s : Cpu) (h : At e s 254 s.mem) (img : bytesLoaded (imageBytes (shape a)) e.base s.mem)
    (clear : Cleared m a i s.mem.read) (dst : s.regs.get .rdi = addr (base a+i))
    (count : s.regs.get .rcx = addr n) (zero : s.regs.get .rax = 0) :
    Tracks e m a s (wipe e a i n) := by
  have hb := he.bounds
  have hz := sizes fit
  induction n generalizing s i with
  | zero =>
    let t := {s with rip := s.rip+2#64}
    have z : s.regs.get .rcx = 0#64 := count
    have st : step i254 s = t := step_iRep_zero s h.live z
    have ac : accessOf i254 s = [] := by simp [accessOf,dataAccesses,z]
    have ht : At e t 256 t.mem :=
      ⟨h.live,by change s.rip + 2#64 = _;rw [h.pc,BitVec.add_assoc];rfl,rfl,h.regs,h.direction,h.fp⟩
    have post : Post m a (t.regs.get .rax).toNat t.mem.read := by
      rw [show t.regs.get .rax = 0 from zero]
      rw [show i = bytes a by omega] at clear
      exact clear.done he ok fit
    exact prepend ha h img (op := i254) rfl (by unfold lengthOf;decide) st.symm rfl rfl rfl ac
      (done he ha 256 rfl (by unfold lengthOf;decide) t ht img post)
  | succ n ih =>
    have nz : s.regs.get .rcx ≠ 0#64 := by rw [count,ne_eq,addr_zero_iff (by omega)];omega
    let t := {s with mem := s.mem.write (s.regs.get .rdi) 0#8
                     regs := ((s.regs.set .rdi (s.regs.get .rdi+1#64)).set .rcx (s.regs.get .rcx-1#64))}
    have st : step i254 s = t := step_iRep_nonzero s h.live nz h.direction zero
    have ac : accessOf i254 s = [⟨true,addr (base a+i),1⟩] := by simp [accessOf,dataAccesses,nz,dst]
    have ht : At e t 254 t.mem := by
      refine ⟨h.live,h.pc,rfl,?_,h.direction,h.fp⟩
      intro r h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := h.regs r h1 h2 h3 h4 h5 h6 h7 h8 h9
      cases r <;> first | contradiction | exact eq
    have pos : (s.regs.get .rdi).toNat = base a+i := by
      rw [dst,addr_exact (by unfold base;omega)]
    have inside : Within (base a+i) 1 (s.regs.get .rdi) := by unfold Within;omega
    have w : Writable a (s.regs.get .rdi) := by unfold Writable Within;unfold base at pos;omega
    have loadedNext : bytesLoaded (imageBytes (shape a)) e.base t.mem := by
      apply bytesLoaded_write_outside img
      rw [← show e.textSize = lantern_seen_init.bytes0.size from ha.1.size]
      exact ha.2.dataApart _ w
    have more : Cleared m a (i+1) t.mem.read := by
      refine clear.step he fit ?_ ?_
      · intro q hq
        have eq : q = s.regs.get .rdi := BitVec.eq_of_toNat_eq (by unfold Within at hq;omega)
        change (s.mem.write _ _).read q = _
        rw [eq,Mem.read_write_same];rfl
      · intro q hq
        exact Mem.read_write_ne _ _ _ _ (by intro eq;rw [eq] at hq;exact hq inside)
    have ptr : t.regs.get .rdi = addr (base a+(i+1)) := by
      change s.regs.get .rdi + 1#64 = _
      rw [dst,← show addr 1 = 1#64 by rfl,← BitVec.ofNat_add,Nat.add_assoc]
    have ct : t.regs.get .rcx = addr n := by
      change s.regs.get .rcx - 1#64 = _
      rw [count];change addr (n+1) - addr 1 = addr n;unfold addr;rw [BitVec.ofNat_add,BitVec.add_sub_cancel]
    exact prepend ha h img (op := i254) rfl (by unfold lengthOf;decide) st.symm rfl rfl rfl ac
      (ih (i+1) (by omega) t ht loadedNext more ptr ct zero)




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

private theorem badEnd (he : Entry m a) (ha : admitted e m a)
    (s257 : Cpu) (H257 : At e s257 257 s257.mem) (img257 : bytesLoaded (imageBytes (shape a)) e.base s257.mem)
    (ok : Post m a 1 s257.mem.read) : Tracks e m a s257 (fail e) := by
  let s262 := next (put s257 .rax 1) 5
  have st257 : step i257 s257 = s262 := by
    exact movImmStep s257 .rax 1 H257.live
  have f257 : Link e m a s257 s262 257 i257 [] :=
    link ha (s := s257) H257 img257 rfl (by unfold lengthOf;decide) st257 rfl rfl rfl (rfl)
  have H262 : At e s262 262 s262.mem := by
    refine ⟨H257.live,?_,rfl,?_,H257.direction,H257.fp⟩
    · change s257.rip + addr 5 = _;rw [H257.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H257.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s262 s257 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img262 : bytesLoaded (imageBytes (shape a)) e.base s262.mem := img257
  exact f257 (done he ha 262 rfl (by unfold lengthOf;decide) s262 H262 img262 ok)

private theorem branchStep {s : Cpu} {off d dst len : Nat} (c : Cc) (e : Env)
    (hpc : s.rip = e.base + addr off) (h : Live s)
    (hc : canonical (e.base + addr dst) = true) (hd : off + len + d = dst) (take : Bool)
    (htake : c.eval s.flags = take) :
    step ⟨.jcc c (addr d), len⟩ s =
      { s with rip := e.base + addr (if take then dst else off + len) } := by
  have hdest : s.rip + addr len + addr d = e.base + addr dst := by
    rw [hpc, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← Nat.add_assoc, hd]
  rw [step_jcc c (addr d) h (fun _ => by rwa [hdest]), htake]
  cases take
  · simp [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
  · simpa using hdest


private theorem headerStep (he : Entry m a) (ha : admitted e m a)
    (fit : need a ≤ a.extent) {q : Cpu} {k : Nat}
    (h : At e q k q.mem) (img : bytesLoaded (imageBytes (shape a)) e.base q.mem)
    (off : Nat) (al : off%8 = 0) (lo : 8 ≤ off) (hi : off+8 ≤ 112)
    (filled : Filled m a off q.mem.read) (op : Instr) (found : instrAt (shape a) k = some op)
    (fits : k + op.len ≤ lengthOf (shape a)) (nr : isReturn op = false) (nc : isCall op = false)
    (nm : callName e q op = none) (ac : accessOf op q = [⟨true,addr (a.seen+off),8⟩])
    (st : step op q = next {q with mem := q.mem.writeSize .q (addr (a.seen+off)) (addr (headerWord a off))} (addr op.len)) :
    ∃ t, Link e m a q t k op [⟨true,addr (a.seen+off),8⟩] ∧
      At e t (k+op.len) t.mem ∧ bytesLoaded (imageBytes (shape a)) e.base t.mem ∧
      Filled m a (off+8) t.mem.read ∧ ∀ g, t.regs.get g = q.regs.get g := by
  have hb := he.bounds
  have hz := sizes fit
  have hp := parts a
  have bound : headerWord a off < 2^64 := by unfold headerWord;split <;> omega
  obtain ⟨img',wr⟩ := write ha img (a.seen+off) (headerWord a off) (by unfold Fits;omega) bound
    (by intro p h;unfold Within at h;unfold Writable Within;omega)
  refine ⟨_,link ha h img found fits st nr nc nm ac,⟨h.live,?_,rfl,h.regs,h.direction,h.fp⟩,
    img',filled.write he fit al lo hi wr,fun _ => rfl⟩
  change q.rip + addr op.len = _
  rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]

private theorem stage161 (he : Entry m a) (ha : admitted e m a) (ok : valid a) (fit : need a ≤ a.extent)
    (s161 : Cpu) (H161 : At e s161 161 s161.mem) (img161 : bytesLoaded (imageBytes (shape a)) e.base s161.mem)
    (mem : s161.mem.read = m)
    (vrsi : s161.regs.get .rsi = addr (a.seen))
    (vr9 : s161.regs.get .r9 = addr (SeenSize.indexSlots a.keys))
    (vr10 : s161.regs.get .r10 = addr (keysAt a))
    (vr11 : s161.regs.get .r11 = addr (bitsAt a))
    (vr8 : s161.regs.get .r8 = addr (blocksAt a))
    (vrdx : s161.regs.get .rdx = addr (rootsAt a))
    (vrax : s161.regs.get .rax = addr (headersAt a))
    : Tracks e m a s161 (success e a) := by
  have hb := he.bounds
  have hp := parts a
  have hz := sizes fit
  have h8 : Filled m a 8 s161.mem.read := by rw [mem];exact SeenInit.initial m a
  have val161 : s161.regs.get .r10 = addr (keysAt a) := vr10
  have ptr161 : s161.regs.get .rsi = addr a.seen := vrsi
  obtain ⟨s165,f161,H165,img165,h16,x161⟩ := headerStep he ha fit (q := s161) H161 img161
    8 (by decide) (by decide) (by decide) h8 i161 rfl (by unfold lengthOf;decide) rfl rfl rfl
    (by change [DataAccess.mk true (s161.regs.get .rsi + 0#64 + addr 8) 8] = _
        rw [ptr161,BitVec.add_zero,← BitVec.ofNat_add])
    (by rw [store161 _ H161.live,ptr161,val161,← BitVec.ofNat_add] <;> rfl)
  have ptr165 : s165.regs.get .rsi = addr a.seen := (x161 .rsi).trans (vrsi)
  obtain ⟨s173,f165,H173,img173,h24,x165⟩ := headerStep he ha fit (q := s165) H165 img165
    16 (by decide) (by decide) (by decide) h16 i165 rfl (by unfold lengthOf;decide) rfl rfl rfl
    (by change [DataAccess.mk true (s165.regs.get .rsi + 0#64 + addr 16) 8] = _
        rw [ptr165,BitVec.add_zero,← BitVec.ofNat_add])
    (by rw [store165 _ H165.live,ptr165,← BitVec.ofNat_add] <;> rfl)
  have val173 : s173.regs.get .r11 = addr (bitsAt a) := (x165 .r11).trans ((x161 .r11).trans (vr11))
  have ptr173 : s173.regs.get .rsi = addr a.seen := (x165 .rsi).trans ((x161 .rsi).trans (vrsi))
  obtain ⟨s177,f173,H177,img177,h32,x173⟩ := headerStep he ha fit (q := s173) H173 img173
    24 (by decide) (by decide) (by decide) h24 i173 rfl (by unfold lengthOf;decide) rfl rfl rfl
    (by change [DataAccess.mk true (s173.regs.get .rsi + 0#64 + addr 24) 8] = _
        rw [ptr173,BitVec.add_zero,← BitVec.ofNat_add])
    (by rw [store173 _ H173.live,ptr173,val173,← BitVec.ofNat_add] <;> rfl)
  have ptr177 : s177.regs.get .rsi = addr a.seen := (x173 .rsi).trans ((x165 .rsi).trans ((x161 .rsi).trans (vrsi)))
  obtain ⟨s185,f177,H185,img185,h40,x177⟩ := headerStep he ha fit (q := s177) H177 img177
    32 (by decide) (by decide) (by decide) h32 i177 rfl (by unfold lengthOf;decide) rfl rfl rfl
    (by change [DataAccess.mk true (s177.regs.get .rsi + 0#64 + addr 32) 8] = _
        rw [ptr177,BitVec.add_zero,← BitVec.ofNat_add])
    (by rw [store177 _ H177.live,ptr177,← BitVec.ofNat_add] <;> rfl)
  have val185 : s185.regs.get .r8 = addr (blocksAt a) := (x177 .r8).trans ((x173 .r8).trans ((x165 .r8).trans ((x161 .r8).trans (vr8))))
  have ptr185 : s185.regs.get .rsi = addr a.seen := (x177 .rsi).trans ((x173 .rsi).trans ((x165 .rsi).trans ((x161 .rsi).trans (vrsi))))
  obtain ⟨s189,f185,H189,img189,h48,x185⟩ := headerStep he ha fit (q := s185) H185 img185
    40 (by decide) (by decide) (by decide) h40 i185 rfl (by unfold lengthOf;decide) rfl rfl rfl
    (by change [DataAccess.mk true (s185.regs.get .rsi + 0#64 + addr 40) 8] = _
        rw [ptr185,BitVec.add_zero,← BitVec.ofNat_add])
    (by rw [store185 _ H185.live,ptr185,val185,← BitVec.ofNat_add] <;> rfl)
  have ptr189 : s189.regs.get .rsi = addr a.seen := (x185 .rsi).trans ((x177 .rsi).trans ((x173 .rsi).trans ((x165 .rsi).trans ((x161 .rsi).trans (vrsi)))))
  obtain ⟨s197,f189,H197,img197,h56,x189⟩ := headerStep he ha fit (q := s189) H189 img189
    48 (by decide) (by decide) (by decide) h48 i189 rfl (by unfold lengthOf;decide) rfl rfl rfl
    (by change [DataAccess.mk true (s189.regs.get .rsi + 0#64 + addr 48) 8] = _
        rw [ptr189,BitVec.add_zero,← BitVec.ofNat_add])
    (by rw [store189 _ H189.live,ptr189,← BitVec.ofNat_add] <;> rfl)
  have val197 : s197.regs.get .rax = addr (headersAt a) := (x189 .rax).trans ((x185 .rax).trans ((x177 .rax).trans ((x173 .rax).trans ((x165 .rax).trans ((x161 .rax).trans (vrax))))))
  have ptr197 : s197.regs.get .rsi = addr a.seen := (x189 .rsi).trans ((x185 .rsi).trans ((x177 .rsi).trans ((x173 .rsi).trans ((x165 .rsi).trans ((x161 .rsi).trans (vrsi))))))
  obtain ⟨s201,f197,H201,img201,h64,x197⟩ := headerStep he ha fit (q := s197) H197 img197
    56 (by decide) (by decide) (by decide) h56 i197 rfl (by unfold lengthOf;decide) rfl rfl rfl
    (by change [DataAccess.mk true (s197.regs.get .rsi + 0#64 + addr 56) 8] = _
        rw [ptr197,BitVec.add_zero,← BitVec.ofNat_add])
    (by rw [store197 _ H197.live,ptr197,val197,← BitVec.ofNat_add] <;> rfl)
  have ptr201 : s201.regs.get .rsi = addr a.seen := (x197 .rsi).trans ((x189 .rsi).trans ((x185 .rsi).trans ((x177 .rsi).trans ((x173 .rsi).trans ((x165 .rsi).trans ((x161 .rsi).trans (vrsi)))))))
  obtain ⟨s209,f201,H209,img209,h72,x201⟩ := headerStep he ha fit (q := s201) H201 img201
    64 (by decide) (by decide) (by decide) h64 i201 rfl (by unfold lengthOf;decide) rfl rfl rfl
    (by change [DataAccess.mk true (s201.regs.get .rsi + 0#64 + addr 64) 8] = _
        rw [ptr201,BitVec.add_zero,← BitVec.ofNat_add])
    (by rw [store201 _ H201.live,ptr201,← BitVec.ofNat_add] <;> rfl)
  have ptr209 : s209.regs.get .rsi = addr a.seen := (x201 .rsi).trans ((x197 .rsi).trans ((x189 .rsi).trans ((x185 .rsi).trans ((x177 .rsi).trans ((x173 .rsi).trans ((x165 .rsi).trans ((x161 .rsi).trans (vrsi))))))))
  obtain ⟨s217,f209,H217,img217,h80,x209⟩ := headerStep he ha fit (q := s209) H209 img209
    72 (by decide) (by decide) (by decide) h72 i209 rfl (by unfold lengthOf;decide) rfl rfl rfl
    (by change [DataAccess.mk true (s209.regs.get .rsi + 0#64 + addr 72) 8] = _
        rw [ptr209,BitVec.add_zero,← BitVec.ofNat_add])
    (by rw [store209 _ H209.live,ptr209,← BitVec.ofNat_add] <;> rfl)
  have ptr217 : s217.regs.get .rsi = addr a.seen := (x209 .rsi).trans ((x201 .rsi).trans ((x197 .rsi).trans ((x189 .rsi).trans ((x185 .rsi).trans ((x177 .rsi).trans ((x173 .rsi).trans ((x165 .rsi).trans ((x161 .rsi).trans (vrsi)))))))))
  obtain ⟨s225,f217,H225,img225,h88,x217⟩ := headerStep he ha fit (q := s217) H217 img217
    80 (by decide) (by decide) (by decide) h80 i217 rfl (by unfold lengthOf;decide) rfl rfl rfl
    (by change [DataAccess.mk true (s217.regs.get .rsi + 0#64 + addr 80) 8] = _
        rw [ptr217,BitVec.add_zero,← BitVec.ofNat_add])
    (by rw [store217 _ H217.live,ptr217,← BitVec.ofNat_add] <;> rfl)
  have val225 : s225.regs.get .r9 = addr (SeenSize.indexSlots a.keys) := (x217 .r9).trans ((x209 .r9).trans ((x201 .r9).trans ((x197 .r9).trans ((x189 .r9).trans ((x185 .r9).trans ((x177 .r9).trans ((x173 .r9).trans ((x165 .r9).trans ((x161 .r9).trans (vr9))))))))))
  have ptr225 : s225.regs.get .rsi = addr a.seen := (x217 .rsi).trans ((x209 .rsi).trans ((x201 .rsi).trans ((x197 .rsi).trans ((x189 .rsi).trans ((x185 .rsi).trans ((x177 .rsi).trans ((x173 .rsi).trans ((x165 .rsi).trans ((x161 .rsi).trans (vrsi))))))))))
  obtain ⟨s229,f225,H229,img229,h96,x225⟩ := headerStep he ha fit (q := s225) H225 img225
    88 (by decide) (by decide) (by decide) h88 i225 rfl (by unfold lengthOf;decide) rfl rfl rfl
    (by change [DataAccess.mk true (s225.regs.get .rsi + 0#64 + addr 88) 8] = _
        rw [ptr225,BitVec.add_zero,← BitVec.ofNat_add])
    (by rw [store225 _ H225.live,ptr225,val225,← BitVec.ofNat_add] <;> rfl)
  have val229 : s229.regs.get .rdx = addr (rootsAt a) := (x225 .rdx).trans ((x217 .rdx).trans ((x209 .rdx).trans ((x201 .rdx).trans ((x197 .rdx).trans ((x189 .rdx).trans ((x185 .rdx).trans ((x177 .rdx).trans ((x173 .rdx).trans ((x165 .rdx).trans ((x161 .rdx).trans (vrdx)))))))))))
  have ptr229 : s229.regs.get .rsi = addr a.seen := (x225 .rsi).trans ((x217 .rsi).trans ((x209 .rsi).trans ((x201 .rsi).trans ((x197 .rsi).trans ((x189 .rsi).trans ((x185 .rsi).trans ((x177 .rsi).trans ((x173 .rsi).trans ((x165 .rsi).trans ((x161 .rsi).trans (vrsi)))))))))))
  obtain ⟨s233,f229,H233,img233,h104,x229⟩ := headerStep he ha fit (q := s229) H229 img229
    96 (by decide) (by decide) (by decide) h96 i229 rfl (by unfold lengthOf;decide) rfl rfl rfl
    (by change [DataAccess.mk true (s229.regs.get .rsi + 0#64 + addr 96) 8] = _
        rw [ptr229,BitVec.add_zero,← BitVec.ofNat_add])
    (by rw [store229 _ H229.live,ptr229,val229,← BitVec.ofNat_add] <;> rfl)
  have ptr233 : s233.regs.get .rsi = addr a.seen := (x229 .rsi).trans ((x225 .rsi).trans ((x217 .rsi).trans ((x209 .rsi).trans ((x201 .rsi).trans ((x197 .rsi).trans ((x189 .rsi).trans ((x185 .rsi).trans ((x177 .rsi).trans ((x173 .rsi).trans ((x165 .rsi).trans ((x161 .rsi).trans (vrsi))))))))))))
  obtain ⟨s241,f233,H241,img241,h112,x233⟩ := headerStep he ha fit (q := s233) H233 img233
    104 (by decide) (by decide) (by decide) h104 i233 rfl (by unfold lengthOf;decide) rfl rfl rfl
    (by change [DataAccess.mk true (s233.regs.get .rsi + 0#64 + addr 104) 8] = _
        rw [ptr233,BitVec.add_zero,← BitVec.ofNat_add])
    (by rw [store233 _ H233.live,ptr233,← BitVec.ofNat_add] <;> rfl)
  have vr : s241.regs.get .rsi = addr a.seen := (x233 .rsi).trans ((x229 .rsi).trans ((x225 .rsi).trans ((x217 .rsi).trans ((x209 .rsi).trans ((x201 .rsi).trans ((x197 .rsi).trans ((x189 .rsi).trans ((x185 .rsi).trans ((x177 .rsi).trans ((x173 .rsi).trans ((x165 .rsi).trans ((x161 .rsi).trans (vrsi)))))))))))))
  have ready := h112.ready he fit
  have ptr241 : s241.regs.get .rsi = addr a.seen := vr
  have val241 : s241.mem.readSize .q (addr (a.seen+0)) = addr (a.extent) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    exact congrArg addr ((ready.header 0 (by decide) (by decide)).2)
  let s244 := next (put s241 .rcx (addr (a.extent))) 3
  have st241 : step i241 s241 = s244 := by
    refine Eq.trans (getWord s241 H241.live .rsi 0 3) ?_
    change next (put s241 .rcx (s241.mem.readSize .q (s241.regs.get .rsi + addr 0))) _ = _
    rw [ptr241,← BitVec.ofNat_add,val241] <;> rfl
  have f241 : Link e m a s241 s244 241 i241 [⟨false,addr (a.seen),8⟩] :=
    link ha (s := s241) H241 img241 rfl (by unfold lengthOf;decide) st241 rfl rfl rfl (by
      change [DataAccess.mk false (s241.regs.get .rsi + 0#64 + addr 0) 8] = _
      rw [ptr241,BitVec.add_zero,← BitVec.ofNat_add] <;> rfl)
  have H244 : At e s244 244 s244.mem := by
    refine ⟨H241.live,?_,rfl,?_,H241.direction,H241.fp⟩
    · change s241.rip + addr 3 = _;rw [H241.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H241.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s244 s241 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img244 : bytesLoaded (imageBytes (shape a)) e.base s244.mem := img241
  let s248 := next {put s244 .rcx (addr (bytes a)) with flags := Flags.sub .q (addr a.extent) 112 s244.flags} 4
  have st244 : step i244 s244 = s248 := by
    rw [subtract _ H244.live,show s244.regs.get .rcx = addr a.extent from rfl]
    have h : addr a.extent - 112 = addr (bytes a) := by
      rw [show a.extent = bytes a+112 by omega]
      unfold addr;rw [BitVec.ofNat_add];simp [BitVec.add_sub_cancel]
    rw [h]
  have f244 : Link e m a s244 s248 244 i244 [] :=
    link ha (s := s244) H244 img244 rfl (by unfold lengthOf;decide) st244 rfl rfl rfl (rfl)
  have H248 : At e s248 248 s248.mem := by
    refine ⟨H244.live,?_,rfl,?_,H244.direction,H244.fp⟩
    · change s244.rip + addr 4 = _;rw [H244.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H244.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s248 s244 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img248 : bytesLoaded (imageBytes (shape a)) e.base s248.mem := img244
  let s252 := next (put s248 .rdi (addr (base a))) 4
  have st248 : step i248 s248 = s252 := by
    refine Eq.trans (lea s248 H248.live .rdi .rsi (addr 112)) ?_
    rw [show s248.regs.get .rsi = addr a.seen from vr,← BitVec.ofNat_add];rfl
  have f248 : Link e m a s248 s252 248 i248 [] :=
    link ha (s := s248) H248 img248 rfl (by unfold lengthOf;decide) st248 rfl rfl rfl (rfl)
  have H252 : At e s252 252 s252.mem := by
    refine ⟨H248.live,?_,rfl,?_,H248.direction,H248.fp⟩
    · change s248.rip + addr 4 = _;rw [H248.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H248.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s252 s248 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img252 : bytesLoaded (imageBytes (shape a)) e.base s252.mem := img248
  let s254 := next {put s252 .rax 0 with flags := Flags.logic .d 0 (s252.oracle.bits s252.oracle.cursor) s252.flags, oracle := { s252.oracle with cursor := s252.oracle.cursor + 1 }} 2
  have st252 : step i252 s252 = s254 := by
    exact successStep s252 H252.live
  have f252 : Link e m a s252 s254 252 i252 [] :=
    link ha (s := s252) H252 img252 rfl (by unfold lengthOf;decide) st252 rfl rfl rfl (rfl)
  have H254 : At e s254 254 s254.mem := by
    refine ⟨H252.live,?_,rfl,?_,H252.direction,H252.fp⟩
    · change s252.rip + addr 2 = _;rw [H252.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H252.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s254 s252 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img254 : bytesLoaded (imageBytes (shape a)) e.base s254.mem := img252
  have run := erase he ha ok fit (bytes a) 0 (by omega) s254 H254 img254 ready rfl rfl rfl
  exact f161 (f165 (f173 (f177 (f185 (f189 (f197 (f201 (f209 (f217 (f225 (f229 (f233 (f241 (f244 (f248 (f252 (run)))))))))))))))))

private theorem badPart {a : Args} (ok : valid a) :
    a.bits*320 < 2^64 ∧ blocksAt a < 2^64 ∧ a.blocks*48 < 2^64 ∧ rootsAt a < 2^64 ∧
      a.roots*128 < 2^64 ∧ headersAt a < 2^64 ∧ need a < 2^64 := by
  have b : need a < 2^64 := ok.2
  have hp := parts a
  unfold headersAt rootsAt blocksAt at *
  omega
private theorem addLast (s : Cpu) (h : Live s) :
    let header := s.mem.readSize .q (s.regs.get .rdi + 24)
    step i150 s =
      next { put s .rcx (s.regs.get .rcx + header) with
        flags := Flags.add .q (s.regs.get .rcx) header s.flags } 4 := by
  simp [step, Cpu.stopped, h, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.readMem, getReg_q,
    Ea.addr, Ea.offset, Value.writeView, Flags.addResult]
private theorem stage156 (he : Entry m a) (ha : admitted e m a) (ok : valid a)
    (s156 : Cpu) (H156 : At e s156 156 s156.mem) (img156 : bytesLoaded (imageBytes (shape a)) e.base s156.mem)
    (mem : s156.mem.read = m)
    (vrsi : s156.regs.get .rsi = addr (a.seen))
    (vr9 : s156.regs.get .r9 = addr (SeenSize.indexSlots a.keys))
    (vr10 : s156.regs.get .r10 = addr (keysAt a))
    (vr11 : s156.regs.get .r11 = addr (bitsAt a))
    (vr8 : s156.regs.get .r8 = addr (blocksAt a))
    (vrdx : s156.regs.get .rdx = addr (rootsAt a))
    (vrax : s156.regs.get .rax = addr (headersAt a))
    (vrcx : s156.regs.get .rcx = addr (need a))
    : Tracks e m a s156 (path156 e a) := by
  have hb := he.bounds
  have hp := parts a
  have hn : need a < 2^64 := ok.2
  have v : s156.mem.readSize .q (addr a.seen) = addr a.extent := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    rw [mem,he.sizeEq]
  let s159 := next {s156 with flags := Flags.sub .q (addr a.extent) (addr (need a)) s156.flags} 3
  have st156 : step i156 s156 = s159 := by
    rw [compare s156 H156.live,vrsi,vrcx,v]
  have f156 : Link e m a s156 s159 156 i156 [⟨false,addr (a.seen),8⟩] :=
    link ha (s := s156) H156 img156 rfl (by unfold lengthOf;decide) st156 rfl rfl rfl (by
      change [DataAccess.mk false (s156.regs.get .rsi + 0#64 + 0#64) 8] = _
      rw [vrsi,BitVec.add_zero,BitVec.add_zero])
  have H159 : At e s159 159 s159.mem := by
    refine ⟨H156.live,?_,rfl,?_,H156.direction,H156.fp⟩
    · change s156.rip + addr 3 = _;rw [H156.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H156.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s159 s156 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img159 : bytesLoaded (imageBytes (shape a)) e.base s159.mem := img156
  have flag159 : Cc.eval .b s159.flags = decide (a.extent < need a) := by
    change Cc.eval .b (Flags.sub .q (addr a.extent) (addr (need a)) _) = _
    rw [below,addr_exact hn,addr_exact (by omega : a.extent < 2^64)]
  let s161 := {s159 with rip := e.base + addr (if decide (a.extent < need a) then 257 else 161)}
  have st159 : step i159 s159 = s161 :=
    branchStep (len := 2) (off := 159) (d := 96) (dst := 257) .b e H159.pc H159.live
      (bytesLoaded_canonical_at img159 257 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag159
  have f159 : Link e m a s159 s161 159 i159 [] :=
    link ha (s := s159) H159 img159 rfl (by unfold lengthOf;decide) st159 rfl rfl rfl (rfl)
  have img161 : bytesLoaded (imageBytes (shape a)) e.base s161.mem := img159
  by_cases bad159 : a.extent < need a
  · have h : At e s161 257 s161.mem :=
      ⟨H159.live,by unfold s161;simp [bad159],rfl,H159.regs,H159.direction,H159.fp⟩
    have post : Post m a 1 s161.mem.read := by
      change Post m a 1 s156.mem.read;rw [mem];exact reject he (Or.inr bad159)
    have last := badEnd he ha s161 h img161 post
    unfold path156;rw [ite_eq_left bad159]
    exact f156 (f159 (last))
  have H161 : At e s161 161 s161.mem :=
    ⟨H159.live,by unfold s161;simp [bad159],rfl,H159.regs,H159.direction,H159.fp⟩
  have last := stage161 he ha ok (by omega) s161 H161 img161 mem vrsi vr9 vr10 vr11 vr8 vrdx vrax
  unfold path156;rw [ite_eq_right bad159]
  exact f156 (f159 (last))

private theorem stage147 (he : Entry m a) (ha : admitted e m a) (hk : a.keys < 2^31) (hh : headersAt a < 2^64)
    (s147 : Cpu) (H147 : At e s147 147 s147.mem) (img147 : bytesLoaded (imageBytes (shape a)) e.base s147.mem)
    (mem : s147.mem.read = m)
    (vrdi : s147.regs.get .rdi = addr (a.room))
    (vrsi : s147.regs.get .rsi = addr (a.seen))
    (vr9 : s147.regs.get .r9 = addr (SeenSize.indexSlots a.keys))
    (vr10 : s147.regs.get .r10 = addr (keysAt a))
    (vr11 : s147.regs.get .r11 = addr (bitsAt a))
    (vr8 : s147.regs.get .r8 = addr (blocksAt a))
    (vrdx : s147.regs.get .rdx = addr (rootsAt a))
    (vrax : s147.regs.get .rax = addr (headersAt a))
    : Tracks e m a s147 (path147 e a) := by
  have hb := he.bounds
  have hp := parts a
  let s150 := next (put s147 .rcx (addr (headersAt a))) 3
  have st147 : step i147 s147 = s150 := by
    rw [lantern_seen_size.movRegStep _ .rcx .rax H147.live,show s147.regs.get .rax = addr (headersAt a) from vrax]
  have f147 : Link e m a s147 s150 147 i147 [] :=
    link ha (s := s147) H147 img147 rfl (by unfold lengthOf;decide) st147 rfl rfl rfl (rfl)
  have H150 : At e s150 150 s150.mem := by
    refine ⟨H147.live,?_,rfl,?_,H147.direction,H147.fp⟩
    · change s147.rip + addr 3 = _;rw [H147.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H147.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s150 s147 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img150 : bytesLoaded (imageBytes (shape a)) e.base s150.mem := img147
  have v : s150.mem.readSize .q (addr (a.room+24)) = addr a.headers := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    change addr (u64At s147.mem.read _) = _
    rw [mem,he.headersEq]
  let s154 := next {put s150 .rcx (addr (need a)) with flags := Flags.add .q (addr (headersAt a)) (addr a.headers) s150.flags} 4
  have st150 : step i150 s150 = s154 := by
    rw [addLast _ H150.live]
    have rd : s150.mem.readSize .q (s150.regs.get .rdi + 24) = addr a.headers := by
      rw [show s150.regs.get .rdi = addr a.room from vrdi,show (24:Val) = addr 24 from rfl,← BitVec.ofNat_add,v]
    dsimp only
    rw [rd,show s150.regs.get .rcx = addr (headersAt a) from rfl,← BitVec.ofNat_add,show headersAt a + a.headers = need a by omega]
  have f150 : Link e m a s150 s154 150 i150 [⟨false,addr (a.room+24),8⟩] :=
    link ha (s := s150) H150 img150 rfl (by unfold lengthOf;decide) st150 rfl rfl rfl (by
      change [DataAccess.mk false (s150.regs.get .rdi + 0#64 + addr 24) 8] = _
      rw [show s150.regs.get .rdi = addr a.room from vrdi,BitVec.add_zero,← BitVec.ofNat_add])
  have H154 : At e s154 154 s154.mem := by
    refine ⟨H150.live,?_,rfl,?_,H150.direction,H150.fp⟩
    · change s150.rip + addr 4 = _;rw [H150.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H150.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s154 s150 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img154 : bytesLoaded (imageBytes (shape a)) e.base s154.mem := img150
  have flag154 : Cc.eval .b s154.flags = decide (2^64 ≤ need a) := by
    change (Flags.add .q (addr (headersAt a)) (addr a.headers) s150.flags).cf = _
    rw [addCarryFlag hh (by omega),show headersAt a + a.headers = need a by omega]
  let s156 := {s154 with rip := e.base + addr (if decide (2^64 ≤ need a) then 257 else 156)}
  have st154 : step i154 s154 = s156 :=
    branchStep (len := 2) (off := 154) (d := 101) (dst := 257) .b e H154.pc H154.live
      (bytesLoaded_canonical_at img154 257 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag154
  have f154 : Link e m a s154 s156 154 i154 [] :=
    link ha (s := s154) H154 img154 rfl (by unfold lengthOf;decide) st154 rfl rfl rfl (rfl)
  have img156 : bytesLoaded (imageBytes (shape a)) e.base s156.mem := img154
  by_cases bad154 : 2^64 ≤ need a
  · have h : At e s156 257 s156.mem :=
      ⟨H154.live,by unfold s156;simp [bad154],rfl,H154.regs,H154.direction,H154.fp⟩
    have post : Post m a 1 s156.mem.read := by
      change Post m a 1 s147.mem.read;rw [mem];exact reject he (Or.inl (fun ok => by have hv := badPart ok;have hk : a.keys < 2^31 := ok.1;omega))
    have last := badEnd he ha s156 h img156 post
    unfold path147;rw [ite_eq_left bad154]
    exact f147 (f150 (f154 (last)))
  have H156 : At e s156 156 s156.mem :=
    ⟨H154.live,by unfold s156;simp [bad154],rfl,H154.regs,H154.direction,H154.fp⟩
  have last := stage156 he ha ⟨hk,show need a < 2^64 by omega⟩ s156 H156 img156 mem vrsi vr9 vr10 vr11 vr8 vrdx vrax rfl
  unfold path147;rw [ite_eq_right bad154]
  exact f147 (f150 (f154 (last)))

private theorem stage138 (he : Entry m a) (ha : admitted e m a) (hk : a.keys < 2^31) (hr : rootsAt a < 2^64) (hx : a.roots*128 < 2^64)
    (s138 : Cpu) (H138 : At e s138 138 s138.mem) (img138 : bytesLoaded (imageBytes (shape a)) e.base s138.mem)
    (mem : s138.mem.read = m)
    (vrdi : s138.regs.get .rdi = addr (a.room))
    (vrsi : s138.regs.get .rsi = addr (a.seen))
    (vr9 : s138.regs.get .r9 = addr (SeenSize.indexSlots a.keys))
    (vr10 : s138.regs.get .r10 = addr (keysAt a))
    (vr11 : s138.regs.get .r11 = addr (bitsAt a))
    (vr8 : s138.regs.get .r8 = addr (blocksAt a))
    (vrdx : s138.regs.get .rdx = addr (rootsAt a))
    (vrax : s138.regs.get .rax = addr (a.roots))
    : Tracks e m a s138 (path138 e a) := by
  have hb := he.bounds
  have hp := parts a
  let s142 := next {put s138 .rax (addr ((a.roots)*2^7)) with
    flags := Flags.shiftFlags .shl .q (addr (a.roots)) (addr ((a.roots)*2^7)) 7 (s138.oracle.bits s138.oracle.cursor)
      (s138.oracle.bits (s138.oracle.cursor+1)) (s138.oracle.bits (s138.oracle.cursor+2)) s138.flags
    oracle := {s138.oracle with cursor := s138.oracle.cursor+3}} 4
  have st138 : step i138 s138 = s142 := by
    rw [lantern_seen_size.shiftLeftStep _ .rax 7 7 4 H138.live rfl (by decide),
      show s138.regs.get .rax = addr (a.roots) from vrax,SeenSize.shiftLow] <;> rfl
  have f138 : Link e m a s138 s142 138 i138 [] :=
    link ha (s := s138) H138 img138 rfl (by unfold lengthOf;decide) st138 rfl rfl rfl (rfl)
  have H142 : At e s142 142 s142.mem := by
    refine ⟨H138.live,?_,rfl,?_,H138.direction,H138.fp⟩
    · change s138.rip + addr 4 = _;rw [H138.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H138.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s142 s138 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img142 : bytesLoaded (imageBytes (shape a)) e.base s142.mem := img138
  let s145 := next {put s142 .rax (addr (headersAt a)) with flags := Flags.add .q (addr (a.roots*128)) (addr (rootsAt a)) s142.flags} 3
  have st142 : step i142 s142 = s145 := by
    rw [lantern_seen_size.addRegStep _ .rax .rdx H142.live,show s142.regs.get .rax = addr (a.roots*128) from rfl,
      show s142.regs.get .rdx = addr (rootsAt a) from vrdx,← BitVec.ofNat_add,Nat.add_comm (a.roots*128) (rootsAt a)] <;> rfl
  have f142 : Link e m a s142 s145 142 i142 [] :=
    link ha (s := s142) H142 img142 rfl (by unfold lengthOf;decide) st142 rfl rfl rfl (rfl)
  have H145 : At e s145 145 s145.mem := by
    refine ⟨H142.live,?_,rfl,?_,H142.direction,H142.fp⟩
    · change s142.rip + addr 3 = _;rw [H142.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H142.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s145 s142 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img145 : bytesLoaded (imageBytes (shape a)) e.base s145.mem := img142
  have flag145 : Cc.eval .b s145.flags = decide (2^64 ≤ headersAt a) := by
    change (Flags.add .q (addr (a.roots*128)) (addr (rootsAt a)) s142.flags).cf = _
    rw [addCarryFlag (by omega) (by omega),Nat.add_comm (a.roots*128) (rootsAt a)] <;> rfl
  let s147 := {s145 with rip := e.base + addr (if decide (2^64 ≤ headersAt a) then 257 else 147)}
  have st145 : step i145 s145 = s147 :=
    branchStep (len := 2) (off := 145) (d := 110) (dst := 257) .b e H145.pc H145.live
      (bytesLoaded_canonical_at img145 257 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag145
  have f145 : Link e m a s145 s147 145 i145 [] :=
    link ha (s := s145) H145 img145 rfl (by unfold lengthOf;decide) st145 rfl rfl rfl (rfl)
  have img147 : bytesLoaded (imageBytes (shape a)) e.base s147.mem := img145
  by_cases bad145 : 2^64 ≤ headersAt a
  · have h : At e s147 257 s147.mem :=
      ⟨H145.live,by unfold s147;simp [bad145],rfl,H145.regs,H145.direction,H145.fp⟩
    have post : Post m a 1 s147.mem.read := by
      change Post m a 1 s138.mem.read;rw [mem];exact reject he (Or.inl (fun ok => by have hv := badPart ok;have hk : a.keys < 2^31 := ok.1;omega))
    have last := badEnd he ha s147 h img147 post
    unfold path138;rw [ite_eq_left bad145]
    exact f138 (f142 (f145 (last)))
  have H147 : At e s147 147 s147.mem :=
    ⟨H145.live,by unfold s147;simp [bad145],rfl,H145.regs,H145.direction,H145.fp⟩
  have last := stage147 he ha hk (by omega) s147 H147 img147 mem vrdi vrsi vr9 vr10 vr11 vr8 vrdx rfl
  unfold path138;rw [ite_eq_right bad145]
  exact f138 (f142 (f145 (last)))

private theorem stage122 (he : Entry m a) (ha : admitted e m a) (hk : a.keys < 2^31) (hr : rootsAt a < 2^64)
    (s122 : Cpu) (H122 : At e s122 122 s122.mem) (img122 : bytesLoaded (imageBytes (shape a)) e.base s122.mem)
    (mem : s122.mem.read = m)
    (vrdi : s122.regs.get .rdi = addr (a.room))
    (vrsi : s122.regs.get .rsi = addr (a.seen))
    (vr9 : s122.regs.get .r9 = addr (SeenSize.indexSlots a.keys))
    (vr10 : s122.regs.get .r10 = addr (keysAt a))
    (vr11 : s122.regs.get .r11 = addr (bitsAt a))
    (vr8 : s122.regs.get .r8 = addr (blocksAt a))
    (vrax : s122.regs.get .rax = addr (rootsAt a))
    : Tracks e m a s122 (path122 e a) := by
  have hb := he.bounds
  have hp := parts a
  let s125 := next (put s122 .rdx (addr (rootsAt a))) 3
  have st122 : step i122 s122 = s125 := by
    rw [lantern_seen_size.movRegStep _ .rdx .rax H122.live,show s122.regs.get .rax = addr (rootsAt a) from vrax]
  have f122 : Link e m a s122 s125 122 i122 [] :=
    link ha (s := s122) H122 img122 rfl (by unfold lengthOf;decide) st122 rfl rfl rfl (rfl)
  have H125 : At e s125 125 s125.mem := by
    refine ⟨H122.live,?_,rfl,?_,H122.direction,H122.fp⟩
    · change s122.rip + addr 3 = _;rw [H122.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H122.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s125 s122 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img125 : bytesLoaded (imageBytes (shape a)) e.base s125.mem := img122
  have ptr125 : s125.regs.get .rdi = addr a.room := vrdi
  have val125 : s125.mem.readSize .q (addr (a.room+32)) = addr (a.roots) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    exact congrArg addr (by rw [show s125.mem.read = m from mem]; exact he.rootsEq)
  let s129 := next (put s125 .rax (addr (a.roots))) 4
  have st125 : step i125 s125 = s129 := by
    refine Eq.trans (movMemStep s125 32 4 H125.live) ?_
    change next (put s125 .rax (s125.mem.readSize .q (s125.regs.get .rdi + addr 32))) _ = _
    rw [ptr125,← BitVec.ofNat_add,val125] <;> rfl
  have f125 : Link e m a s125 s129 125 i125 [⟨false,addr (a.room+32),8⟩] :=
    link ha (s := s125) H125 img125 rfl (by unfold lengthOf;decide) st125 rfl rfl rfl (by
      change [DataAccess.mk false (s125.regs.get .rdi + 0#64 + addr 32) 8] = _
      rw [ptr125,BitVec.add_zero,← BitVec.ofNat_add] <;> rfl)
  have H129 : At e s129 129 s129.mem := by
    refine ⟨H125.live,?_,rfl,?_,H125.direction,H125.fp⟩
    · change s125.rip + addr 4 = _;rw [H125.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H125.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s129 s125 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img129 : bytesLoaded (imageBytes (shape a)) e.base s129.mem := img125
  let s132 := next (put s129 .rcx (addr (a.roots))) 3
  have st129 : step i129 s129 = s132 := by
    rw [lantern_seen_size.movRegStep _ .rcx .rax H129.live,show s129.regs.get .rax = addr (a.roots) from rfl]
  have f129 : Link e m a s129 s132 129 i129 [] :=
    link ha (s := s129) H129 img129 rfl (by unfold lengthOf;decide) st129 rfl rfl rfl (rfl)
  have H132 : At e s132 132 s132.mem := by
    refine ⟨H129.live,?_,rfl,?_,H129.direction,H129.fp⟩
    · change s129.rip + addr 3 = _;rw [H129.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H129.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s132 s129 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img132 : bytesLoaded (imageBytes (shape a)) e.base s132.mem := img129
  let s136 := next { put s132 .rcx (addr a.roots >>> 57) with
    flags := Flags.shiftFlags .shr .q (addr a.roots) (addr a.roots >>> 57) 57 (s132.oracle.bits s132.oracle.cursor)
      (s132.oracle.bits (s132.oracle.cursor+1)) (s132.oracle.bits (s132.oracle.cursor+2)) s132.flags
    oracle := {s132.oracle with cursor := s132.oracle.cursor+3}} 4
  have st132 : step i132 s132 = s136 := by
    rw [lantern_seen_size.shiftRootsStep _ H132.live,show s132.regs.get .rcx = addr a.roots from rfl]
  have f132 : Link e m a s132 s136 132 i132 [] :=
    link ha (s := s132) H132 img132 rfl (by unfold lengthOf;decide) st132 rfl rfl rfl (rfl)
  have H136 : At e s136 136 s136.mem := by
    refine ⟨H132.live,?_,rfl,?_,H132.direction,H132.fp⟩
    · change s132.rip + addr 4 = _;rw [H132.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H132.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s136 s132 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img136 : bytesLoaded (imageBytes (shape a)) e.base s136.mem := img132
  have flag136 : Cc.eval .ne s136.flags = decide (2^64 ≤ a.roots*128) := by
    refine (lantern_seen_size.rootFlag (addr a.roots) _ _ _ s132.flags).trans ?_
    simp only [ne_eq,SeenSize.highRootTest (by omega : a.roots < 2^64),Nat.not_lt]
  let s138 := {s136 with rip := e.base + addr (if decide (2^64 ≤ a.roots*128) then 257 else 138)}
  have st136 : step i136 s136 = s138 :=
    branchStep (len := 2) (off := 136) (d := 119) (dst := 257) .ne e H136.pc H136.live
      (bytesLoaded_canonical_at img136 257 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag136
  have f136 : Link e m a s136 s138 136 i136 [] :=
    link ha (s := s136) H136 img136 rfl (by unfold lengthOf;decide) st136 rfl rfl rfl (rfl)
  have img138 : bytesLoaded (imageBytes (shape a)) e.base s138.mem := img136
  by_cases bad136 : 2^64 ≤ a.roots*128
  · have h : At e s138 257 s138.mem :=
      ⟨H136.live,by unfold s138;simp [bad136],rfl,H136.regs,H136.direction,H136.fp⟩
    have post : Post m a 1 s138.mem.read := by
      change Post m a 1 s122.mem.read;rw [mem];exact reject he (Or.inl (fun ok => by have hv := badPart ok;have hk : a.keys < 2^31 := ok.1;omega))
    have last := badEnd he ha s138 h img138 post
    unfold path122;rw [ite_eq_left bad136]
    exact f122 (f125 (f129 (f132 (f136 (last)))))
  have H138 : At e s138 138 s138.mem :=
    ⟨H136.live,by unfold s138;simp [bad136],rfl,H136.regs,H136.direction,H136.fp⟩
  have last := stage138 he ha hk hr (by omega) s138 H138 img138 mem vrdi vrsi vr9 vr10 vr11 vr8 rfl rfl
  unfold path122;rw [ite_eq_right bad136]
  exact f122 (f125 (f129 (f132 (f136 (last)))))

private theorem stage113 (he : Entry m a) (ha : admitted e m a) (hk : a.keys < 2^31) (hc : blocksAt a < 2^64) (hx : a.blocks*48 < 2^64)
    (s113 : Cpu) (H113 : At e s113 113 s113.mem) (img113 : bytesLoaded (imageBytes (shape a)) e.base s113.mem)
    (mem : s113.mem.read = m)
    (vrdi : s113.regs.get .rdi = addr (a.room))
    (vrsi : s113.regs.get .rsi = addr (a.seen))
    (vr9 : s113.regs.get .r9 = addr (SeenSize.indexSlots a.keys))
    (vr10 : s113.regs.get .r10 = addr (keysAt a))
    (vr11 : s113.regs.get .r11 = addr (bitsAt a))
    (vr8 : s113.regs.get .r8 = addr (blocksAt a))
    (vrax : s113.regs.get .rax = addr (a.blocks*48))
    : Tracks e m a s113 (path113 e a) := by
  have hb := he.bounds
  have hp := parts a
  let s116 := next {put s113 .rax (addr (rootsAt a)) with flags := Flags.add .q (addr (a.blocks*48)) (addr (blocksAt a)) s113.flags} 3
  have st113 : step i113 s113 = s116 := by
    rw [lantern_seen_size.addRegStep _ .rax .r8 H113.live,show s113.regs.get .rax = addr (a.blocks*48) from vrax,
      show s113.regs.get .r8 = addr (blocksAt a) from vr8,← BitVec.ofNat_add,Nat.add_comm (a.blocks*48) (blocksAt a)] <;> rfl
  have f113 : Link e m a s113 s116 113 i113 [] :=
    link ha (s := s113) H113 img113 rfl (by unfold lengthOf;decide) st113 rfl rfl rfl (rfl)
  have H116 : At e s116 116 s116.mem := by
    refine ⟨H113.live,?_,rfl,?_,H113.direction,H113.fp⟩
    · change s113.rip + addr 3 = _;rw [H113.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H113.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s116 s113 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img116 : bytesLoaded (imageBytes (shape a)) e.base s116.mem := img113
  have flag116 : Cc.eval .b s116.flags = decide (2^64 ≤ rootsAt a) := by
    change (Flags.add .q (addr (a.blocks*48)) (addr (blocksAt a)) s113.flags).cf = _
    rw [addCarryFlag (by omega) (by omega),Nat.add_comm (a.blocks*48) (blocksAt a)] <;> rfl
  let s122 := {s116 with rip := e.base + addr (if decide (2^64 ≤ rootsAt a) then 257 else 122)}
  have st116 : step i116 s116 = s122 :=
    branchStep (len := 6) (off := 116) (d := 135) (dst := 257) .b e H116.pc H116.live
      (bytesLoaded_canonical_at img116 257 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag116
  have f116 : Link e m a s116 s122 116 i116 [] :=
    link ha (s := s116) H116 img116 rfl (by unfold lengthOf;decide) st116 rfl rfl rfl (rfl)
  have img122 : bytesLoaded (imageBytes (shape a)) e.base s122.mem := img116
  by_cases bad116 : 2^64 ≤ rootsAt a
  · have h : At e s122 257 s122.mem :=
      ⟨H116.live,by unfold s122;simp [bad116],rfl,H116.regs,H116.direction,H116.fp⟩
    have post : Post m a 1 s122.mem.read := by
      change Post m a 1 s113.mem.read;rw [mem];exact reject he (Or.inl (fun ok => by have hv := badPart ok;have hk : a.keys < 2^31 := ok.1;omega))
    have last := badEnd he ha s122 h img122 post
    unfold path113;rw [ite_eq_left bad116]
    exact f113 (f116 (last))
  have H122 : At e s122 122 s122.mem :=
    ⟨H116.live,by unfold s122;simp [bad116],rfl,H116.regs,H116.direction,H116.fp⟩
  have last := stage122 he ha hk (by omega) s122 H122 img122 mem vrdi vrsi vr9 vr10 vr11 vr8 rfl
  unfold path113;rw [ite_eq_right bad116]
  exact f113 (f116 (last))

private theorem stage92 (he : Entry m a) (ha : admitted e m a) (hk : a.keys < 2^31) (hc : blocksAt a < 2^64)
    (s92 : Cpu) (H92 : At e s92 92 s92.mem) (img92 : bytesLoaded (imageBytes (shape a)) e.base s92.mem)
    (mem : s92.mem.read = m)
    (vrdi : s92.regs.get .rdi = addr (a.room))
    (vrsi : s92.regs.get .rsi = addr (a.seen))
    (vr9 : s92.regs.get .r9 = addr (SeenSize.indexSlots a.keys))
    (vr10 : s92.regs.get .r10 = addr (keysAt a))
    (vr11 : s92.regs.get .r11 = addr (bitsAt a))
    (vrax : s92.regs.get .rax = addr (blocksAt a))
    : Tracks e m a s92 (path92 e a) := by
  have hb := he.bounds
  have hp := parts a
  let s95 := next (put s92 .r8 (addr (blocksAt a))) 3
  have st92 : step i92 s92 = s95 := by
    rw [lantern_seen_size.movRegStep _ .r8 .rax H92.live,show s92.regs.get .rax = addr (blocksAt a) from vrax]
  have f92 : Link e m a s92 s95 92 i92 [] :=
    link ha (s := s92) H92 img92 rfl (by unfold lengthOf;decide) st92 rfl rfl rfl (rfl)
  have H95 : At e s95 95 s95.mem := by
    refine ⟨H92.live,?_,rfl,?_,H92.direction,H92.fp⟩
    · change s92.rip + addr 3 = _;rw [H92.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H92.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s95 s92 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img95 : bytesLoaded (imageBytes (shape a)) e.base s95.mem := img92
  have ptr95 : s95.regs.get .rdi = addr a.room := vrdi
  have val95 : s95.mem.readSize .q (addr (a.room+16)) = addr (a.blocks) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    exact congrArg addr (by rw [show s95.mem.read = m from mem]; exact he.blocksEq)
  let s99 := next (put s95 .rax (addr (a.blocks))) 4
  have st95 : step i95 s95 = s99 := by
    refine Eq.trans (movMemStep s95 16 4 H95.live) ?_
    change next (put s95 .rax (s95.mem.readSize .q (s95.regs.get .rdi + addr 16))) _ = _
    rw [ptr95,← BitVec.ofNat_add,val95] <;> rfl
  have f95 : Link e m a s95 s99 95 i95 [⟨false,addr (a.room+16),8⟩] :=
    link ha (s := s95) H95 img95 rfl (by unfold lengthOf;decide) st95 rfl rfl rfl (by
      change [DataAccess.mk false (s95.regs.get .rdi + 0#64 + addr 16) 8] = _
      rw [ptr95,BitVec.add_zero,← BitVec.ofNat_add] <;> rfl)
  have H99 : At e s99 99 s99.mem := by
    refine ⟨H95.live,?_,rfl,?_,H95.direction,H95.fp⟩
    · change s95.rip + addr 4 = _;rw [H95.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H95.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s99 s95 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img99 : bytesLoaded (imageBytes (shape a)) e.base s99.mem := img95
  let s104 := next (put s99 .rcx 48) 5
  have st99 : step i99 s99 = s104 := by
    exact lantern_seen_size.movImmStep _ .rcx 48 H99.live
  have f99 : Link e m a s99 s104 99 i99 [] :=
    link ha (s := s99) H99 img99 rfl (by unfold lengthOf;decide) st99 rfl rfl rfl (rfl)
  have H104 : At e s104 104 s104.mem := by
    refine ⟨H99.live,?_,rfl,?_,H99.direction,H99.fp⟩
    · change s99.rip + addr 5 = _;rw [H99.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H99.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s104 s99 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img104 : bytesLoaded (imageBytes (shape a)) e.base s104.mem := img99
  have hx : a.blocks < 2^64 := by omega
  let s107 := next {put (put s104 .rax (addr (a.blocks*48))) .rdx (Value.mulPair .q (addr a.blocks) (addr 48)).2 with
    flags := Flags.mulFlags (Value.mulOverflow .q (addr a.blocks) (addr 48)) (s104.oracle.bits s104.oracle.cursor)
      (s104.oracle.bits (s104.oracle.cursor+1)) (s104.oracle.bits (s104.oracle.cursor+2))
      (s104.oracle.bits (s104.oracle.cursor+3)) s104.flags
    oracle := {s104.oracle with cursor := s104.oracle.cursor+4}} 3
  have st104 : step i104 s104 = s107 := by
    rw [lantern_seen_size.mulSlotsStep _ H104.live,
      show s104.regs.get .rax = addr a.blocks from rfl,show s104.regs.get .rcx = addr 48 from rfl,
      lantern_seen_size.mulLow hx (by decide : 48 ≤ 320)]
  have f104 : Link e m a s104 s107 104 i104 [] :=
    link ha (s := s104) H104 img104 rfl (by unfold lengthOf;decide) st104 rfl rfl rfl (rfl)
  have H107 : At e s107 107 s107.mem := by
    refine ⟨H104.live,?_,rfl,?_,H104.direction,H104.fp⟩
    · change s104.rip + addr 3 = _;rw [H104.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H104.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s107 s104 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img107 : bytesLoaded (imageBytes (shape a)) e.base s107.mem := img104
  have flag107 : Cc.eval .b s107.flags = decide (2^64 ≤ a.blocks*48) := by
    change Value.mulOverflow .q (addr a.blocks) (addr 48) = _
    exact lantern_seen_size.mulCarry hx (by decide)
  let s113 := {s107 with rip := e.base + addr (if decide (2^64 ≤ a.blocks*48) then 257 else 113)}
  have st107 : step i107 s107 = s113 :=
    branchStep (len := 6) (off := 107) (d := 144) (dst := 257) .b e H107.pc H107.live
      (bytesLoaded_canonical_at img107 257 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag107
  have f107 : Link e m a s107 s113 107 i107 [] :=
    link ha (s := s107) H107 img107 rfl (by unfold lengthOf;decide) st107 rfl rfl rfl (rfl)
  have img113 : bytesLoaded (imageBytes (shape a)) e.base s113.mem := img107
  by_cases bad107 : 2^64 ≤ a.blocks*48
  · have h : At e s113 257 s113.mem :=
      ⟨H107.live,by unfold s113;simp [bad107],rfl,H107.regs,H107.direction,H107.fp⟩
    have post : Post m a 1 s113.mem.read := by
      change Post m a 1 s92.mem.read;rw [mem];exact reject he (Or.inl (fun ok => by have hv := badPart ok;have hk : a.keys < 2^31 := ok.1;omega))
    have last := badEnd he ha s113 h img113 post
    unfold path92;rw [ite_eq_left bad107]
    exact f92 (f95 (f99 (f104 (f107 (last)))))
  have H113 : At e s113 113 s113.mem :=
    ⟨H107.live,by unfold s113;simp [bad107],rfl,H107.regs,H107.direction,H107.fp⟩
  have last := stage113 he ha hk hc (by omega) s113 H113 img113 mem vrdi vrsi vr9 vr10 vr11 rfl rfl
  unfold path92;rw [ite_eq_right bad107]
  exact f92 (f95 (f99 (f104 (f107 (last)))))

private theorem stage83 (he : Entry m a) (ha : admitted e m a) (hk : a.keys < 2^31) (hx : a.bits*320 < 2^64)
    (s83 : Cpu) (H83 : At e s83 83 s83.mem) (img83 : bytesLoaded (imageBytes (shape a)) e.base s83.mem)
    (mem : s83.mem.read = m)
    (vrdi : s83.regs.get .rdi = addr (a.room))
    (vrsi : s83.regs.get .rsi = addr (a.seen))
    (vr9 : s83.regs.get .r9 = addr (SeenSize.indexSlots a.keys))
    (vr10 : s83.regs.get .r10 = addr (keysAt a))
    (vr11 : s83.regs.get .r11 = addr (bitsAt a))
    (vrax : s83.regs.get .rax = addr (a.bits*320))
    : Tracks e m a s83 (path83 e a) := by
  have hb := he.bounds
  have hp := parts a
  have hc : bitsAt a < 2^64 := SeenSize.baseBound a.keys hk
  let s86 := next {put s83 .rax (addr (blocksAt a)) with flags := Flags.add .q (addr (a.bits*320)) (addr (bitsAt a)) s83.flags} 3
  have st83 : step i83 s83 = s86 := by
    rw [lantern_seen_size.addRegStep _ .rax .r11 H83.live,show s83.regs.get .rax = addr (a.bits*320) from vrax,
      show s83.regs.get .r11 = addr (bitsAt a) from vr11,← BitVec.ofNat_add,Nat.add_comm (a.bits*320) (bitsAt a)] <;> rfl
  have f83 : Link e m a s83 s86 83 i83 [] :=
    link ha (s := s83) H83 img83 rfl (by unfold lengthOf;decide) st83 rfl rfl rfl (rfl)
  have H86 : At e s86 86 s86.mem := by
    refine ⟨H83.live,?_,rfl,?_,H83.direction,H83.fp⟩
    · change s83.rip + addr 3 = _;rw [H83.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H83.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s86 s83 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img86 : bytesLoaded (imageBytes (shape a)) e.base s86.mem := img83
  have flag86 : Cc.eval .b s86.flags = decide (2^64 ≤ blocksAt a) := by
    change (Flags.add .q (addr (a.bits*320)) (addr (bitsAt a)) s83.flags).cf = _
    rw [addCarryFlag (by omega) (by omega),Nat.add_comm (a.bits*320) (bitsAt a)] <;> rfl
  let s92 := {s86 with rip := e.base + addr (if decide (2^64 ≤ blocksAt a) then 257 else 92)}
  have st86 : step i86 s86 = s92 :=
    branchStep (len := 6) (off := 86) (d := 165) (dst := 257) .b e H86.pc H86.live
      (bytesLoaded_canonical_at img86 257 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag86
  have f86 : Link e m a s86 s92 86 i86 [] :=
    link ha (s := s86) H86 img86 rfl (by unfold lengthOf;decide) st86 rfl rfl rfl (rfl)
  have img92 : bytesLoaded (imageBytes (shape a)) e.base s92.mem := img86
  by_cases bad86 : 2^64 ≤ blocksAt a
  · have h : At e s92 257 s92.mem :=
      ⟨H86.live,by unfold s92;simp [bad86],rfl,H86.regs,H86.direction,H86.fp⟩
    have post : Post m a 1 s92.mem.read := by
      change Post m a 1 s83.mem.read;rw [mem];exact reject he (Or.inl (fun ok => by have hv := badPart ok;have hk : a.keys < 2^31 := ok.1;omega))
    have last := badEnd he ha s92 h img92 post
    unfold path83;rw [ite_eq_left bad86]
    exact f83 (f86 (last))
  have H92 : At e s92 92 s92.mem :=
    ⟨H86.live,by unfold s92;simp [bad86],rfl,H86.regs,H86.direction,H86.fp⟩
  have last := stage92 he ha hk (by omega) s92 H92 img92 mem vrdi vrsi vr9 vr10 vr11 rfl
  unfold path83;rw [ite_eq_right bad86]
  exact f83 (f86 (last))

private theorem roundStep (s : Cpu) (h : Live s) :
    step i43 s = next (put s .r10 (s.regs.get .rax * 4 + 119)) 8 := by
  rw [step_lea .q .r10 _ h rfl]
  simp [Ea.offset, Value.writeView, Scale.toVal]

private theorem maskStep (s : Cpu) (h : Live s) :
    step i51 s =
      next { put s .r10 (s.regs.get .r10 &&& -8#64) with
        flags := Flags.logic .q (s.regs.get .r10 &&& -8#64)
          (s.oracle.bits s.oracle.cursor) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 } } 4 := by
  simp [step, Cpu.stopped, h, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Oracle.draw,
    Value.writeView, getReg_q]


private theorem roundedIndex {k : Nat} (hk : k < 2 ^ 31) :
    addr (SeenSize.indexSlots k * 4 + 119) &&& (-8#64) = addr (112+SeenSize.indexBytes k) := by
  have hb := SeenSize.indexSlots_bound hk
  have hr : SeenSize.indexSlots k * 4 + 119 < 2 ^ 64 := by omega
  have hh : (SeenSize.indexSlots k * 4 + 119) / 8 * 8 < 2 ^ 64 := by omega
  have hmask (x : BitVec 64) : x &&& (-8#64) = (x >>> 3) <<< 3 :=
    (BitVec.shiftLeft_ushiftRight (n := 3) (x := x)).symm
  rw [hmask, BitVec.toNat_eq, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    addr_exact hr, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  change ((SeenSize.indexSlots k * 4 + 119) / 8 * 8) % 2 ^ 64 = _
  rw [Nat.mod_eq_of_lt hh]
  rw [addr_exact (by change 112+(SeenSize.indexSlots k*4+7)/8*8 < 2^64;omega)]
  change _ = 112+(SeenSize.indexSlots k*4+7)/8*8
  omega


private theorem stage65 (he : Entry m a) (ha : admitted e m a) (hk : a.keys < 2^31)
    (s65 : Cpu) (H65 : At e s65 65 s65.mem) (img65 : bytesLoaded (imageBytes (shape a)) e.base s65.mem)
    (mem : s65.mem.read = m)
    (vrdi : s65.regs.get .rdi = addr (a.room))
    (vrsi : s65.regs.get .rsi = addr (a.seen))
    (vr9 : s65.regs.get .r9 = addr (SeenSize.indexSlots a.keys))
    (vr10 : s65.regs.get .r10 = addr (keysAt a))
    (vr11 : s65.regs.get .r11 = addr (bitsAt a))
    : Tracks e m a s65 (path65 e a) := by
  have hb := he.bounds
  have hp := parts a
  have ptr65 : s65.regs.get .rdi = addr a.room := vrdi
  have val65 : s65.mem.readSize .q (addr (a.room+8)) = addr (a.bits) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    exact congrArg addr (by rw [show s65.mem.read = m from mem]; exact he.bitsEq)
  let s69 := next (put s65 .rax (addr (a.bits))) 4
  have st65 : step i65 s65 = s69 := by
    refine Eq.trans (movMemStep s65 8 4 H65.live) ?_
    change next (put s65 .rax (s65.mem.readSize .q (s65.regs.get .rdi + addr 8))) _ = _
    rw [ptr65,← BitVec.ofNat_add,val65] <;> rfl
  have f65 : Link e m a s65 s69 65 i65 [⟨false,addr (a.room+8),8⟩] :=
    link ha (s := s65) H65 img65 rfl (by unfold lengthOf;decide) st65 rfl rfl rfl (by
      change [DataAccess.mk false (s65.regs.get .rdi + 0#64 + addr 8) 8] = _
      rw [ptr65,BitVec.add_zero,← BitVec.ofNat_add] <;> rfl)
  have H69 : At e s69 69 s69.mem := by
    refine ⟨H65.live,?_,rfl,?_,H65.direction,H65.fp⟩
    · change s65.rip + addr 4 = _;rw [H65.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H65.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s69 s65 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img69 : bytesLoaded (imageBytes (shape a)) e.base s69.mem := img65
  let s74 := next (put s69 .rcx 320) 5
  have st69 : step i69 s69 = s74 := by
    exact lantern_seen_size.movImmStep _ .rcx 320 H69.live
  have f69 : Link e m a s69 s74 69 i69 [] :=
    link ha (s := s69) H69 img69 rfl (by unfold lengthOf;decide) st69 rfl rfl rfl (rfl)
  have H74 : At e s74 74 s74.mem := by
    refine ⟨H69.live,?_,rfl,?_,H69.direction,H69.fp⟩
    · change s69.rip + addr 5 = _;rw [H69.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H69.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s74 s69 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img74 : bytesLoaded (imageBytes (shape a)) e.base s74.mem := img69
  have hx : a.bits < 2^64 := by omega
  let s77 := next {put (put s74 .rax (addr (a.bits*320))) .rdx (Value.mulPair .q (addr a.bits) (addr 320)).2 with
    flags := Flags.mulFlags (Value.mulOverflow .q (addr a.bits) (addr 320)) (s74.oracle.bits s74.oracle.cursor)
      (s74.oracle.bits (s74.oracle.cursor+1)) (s74.oracle.bits (s74.oracle.cursor+2))
      (s74.oracle.bits (s74.oracle.cursor+3)) s74.flags
    oracle := {s74.oracle with cursor := s74.oracle.cursor+4}} 3
  have st74 : step i74 s74 = s77 := by
    rw [lantern_seen_size.mulSlotsStep _ H74.live,
      show s74.regs.get .rax = addr a.bits from rfl,show s74.regs.get .rcx = addr 320 from rfl,
      lantern_seen_size.mulLow hx (by decide : 320 ≤ 320)]
  have f74 : Link e m a s74 s77 74 i74 [] :=
    link ha (s := s74) H74 img74 rfl (by unfold lengthOf;decide) st74 rfl rfl rfl (rfl)
  have H77 : At e s77 77 s77.mem := by
    refine ⟨H74.live,?_,rfl,?_,H74.direction,H74.fp⟩
    · change s74.rip + addr 3 = _;rw [H74.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H74.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s77 s74 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img77 : bytesLoaded (imageBytes (shape a)) e.base s77.mem := img74
  have flag77 : Cc.eval .b s77.flags = decide (2^64 ≤ a.bits*320) := by
    change Value.mulOverflow .q (addr a.bits) (addr 320) = _
    exact lantern_seen_size.mulCarry hx (by decide)
  let s83 := {s77 with rip := e.base + addr (if decide (2^64 ≤ a.bits*320) then 257 else 83)}
  have st77 : step i77 s77 = s83 :=
    branchStep (len := 6) (off := 77) (d := 174) (dst := 257) .b e H77.pc H77.live
      (bytesLoaded_canonical_at img77 257 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag77
  have f77 : Link e m a s77 s83 77 i77 [] :=
    link ha (s := s77) H77 img77 rfl (by unfold lengthOf;decide) st77 rfl rfl rfl (rfl)
  have img83 : bytesLoaded (imageBytes (shape a)) e.base s83.mem := img77
  by_cases bad77 : 2^64 ≤ a.bits*320
  · have h : At e s83 257 s83.mem :=
      ⟨H77.live,by unfold s83;simp [bad77],rfl,H77.regs,H77.direction,H77.fp⟩
    have post : Post m a 1 s83.mem.read := by
      change Post m a 1 s65.mem.read;rw [mem];exact reject he (Or.inl (fun ok => by have hv := badPart ok;have hk : a.keys < 2^31 := ok.1;omega))
    have last := badEnd he ha s83 h img83 post
    unfold path65;rw [ite_eq_left bad77]
    exact f65 (f69 (f74 (f77 (last))))
  have H83 : At e s83 83 s83.mem :=
    ⟨H77.live,by unfold s83;simp [bad77],rfl,H77.regs,H77.direction,H77.fp⟩
  have last := stage83 he ha hk (by omega) s83 H83 img83 mem vrdi vrsi vr9 vr10 vr11 rfl
  unfold path65;rw [ite_eq_right bad77]
  exact f65 (f69 (f74 (f77 (last))))

private theorem stage55 (he : Entry m a) (ha : admitted e m a) (hk : a.keys < 2^31)
    (s55 : Cpu) (H55 : At e s55 55 s55.mem) (img55 : bytesLoaded (imageBytes (shape a)) e.base s55.mem)
    (mem : s55.mem.read = m)
    (vrdi : s55.regs.get .rdi = addr (a.room))
    (vrsi : s55.regs.get .rsi = addr (a.seen))
    (vr9 : s55.regs.get .r9 = addr (SeenSize.indexSlots a.keys))
    (vr10 : s55.regs.get .r10 = addr (keysAt a))
    : Tracks e m a s55 (path55 e a) := by
  have hb := he.bounds
  have hp := parts a
  have ptr55 : s55.regs.get .rdi = addr a.room := vrdi
  have val55 : s55.mem.readSize .q (addr (a.room+0)) = addr (a.keys) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    exact congrArg addr (by rw [show s55.mem.read = m from mem]; exact he.keysEq)
  let s58 := next (put s55 .r11 (addr (a.keys))) 3
  have st55 : step i55 s55 = s58 := by
    refine Eq.trans (lantern_seen_size.movMemStep s55 .r11 0 3 H55.live) ?_
    change next (put s55 .r11 (s55.mem.readSize .q (s55.regs.get .rdi + addr 0))) _ = _
    rw [ptr55,← BitVec.ofNat_add,val55] <;> rfl
  have f55 : Link e m a s55 s58 55 i55 [⟨false,addr (a.room),8⟩] :=
    link ha (s := s55) H55 img55 rfl (by unfold lengthOf;decide) st55 rfl rfl rfl (by
      change [DataAccess.mk false (s55.regs.get .rdi + 0#64 + addr 0) 8] = _
      rw [ptr55,BitVec.add_zero,← BitVec.ofNat_add] <;> rfl)
  have H58 : At e s58 58 s58.mem := by
    refine ⟨H55.live,?_,rfl,?_,H55.direction,H55.fp⟩
    · change s55.rip + addr 3 = _;rw [H55.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H55.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s58 s55 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img58 : bytesLoaded (imageBytes (shape a)) e.base s58.mem := img55
  let s62 := next {put s58 .r11 (addr ((a.keys)*2^5)) with
    flags := Flags.shiftFlags .shl .q (addr (a.keys)) (addr ((a.keys)*2^5)) 5 (s58.oracle.bits s58.oracle.cursor)
      (s58.oracle.bits (s58.oracle.cursor+1)) (s58.oracle.bits (s58.oracle.cursor+2)) s58.flags
    oracle := {s58.oracle with cursor := s58.oracle.cursor+3}} 4
  have st58 : step i58 s58 = s62 := by
    rw [lantern_seen_size.shiftLeftStep _ .r11 5 5 4 H58.live rfl (by decide),
      show s58.regs.get .r11 = addr (a.keys) from rfl,SeenSize.shiftLow] <;> rfl
  have f58 : Link e m a s58 s62 58 i58 [] :=
    link ha (s := s58) H58 img58 rfl (by unfold lengthOf;decide) st58 rfl rfl rfl (rfl)
  have H62 : At e s62 62 s62.mem := by
    refine ⟨H58.live,?_,rfl,?_,H58.direction,H58.fp⟩
    · change s58.rip + addr 4 = _;rw [H58.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H58.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s62 s58 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img62 : bytesLoaded (imageBytes (shape a)) e.base s62.mem := img58
  let s65 := next {put s62 .r11 (addr (bitsAt a)) with flags := Flags.add .q (addr (a.keys*32)) (addr (keysAt a)) s62.flags} 3
  have st62 : step i62 s62 = s65 := by
    rw [lantern_seen_size.addRegStep _ .r11 .r10 H62.live,show s62.regs.get .r11 = addr (a.keys*32) from rfl,
      show s62.regs.get .r10 = addr (keysAt a) from vr10,← BitVec.ofNat_add,Nat.add_comm (a.keys*32) (keysAt a)] <;> rfl
  have f62 : Link e m a s62 s65 62 i62 [] :=
    link ha (s := s62) H62 img62 rfl (by unfold lengthOf;decide) st62 rfl rfl rfl (rfl)
  have H65 : At e s65 65 s65.mem := by
    refine ⟨H62.live,?_,rfl,?_,H62.direction,H62.fp⟩
    · change s62.rip + addr 3 = _;rw [H62.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H62.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s65 s62 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img65 : bytesLoaded (imageBytes (shape a)) e.base s65.mem := img62
  have last := stage65 he ha hk s65 H65 img65 mem vrdi vrsi vr9 vr10 rfl
  exact f55 (f58 (f62 (last)))

private theorem stage40 (he : Entry m a) (ha : admitted e m a) (hk : a.keys < 2^31)
    (s40 : Cpu) (H40 : At e s40 40 s40.mem) (img40 : bytesLoaded (imageBytes (shape a)) e.base s40.mem)
    (mem : s40.mem.read = m)
    (vrdi : s40.regs.get .rdi = addr (a.room))
    (vrsi : s40.regs.get .rsi = addr (a.seen))
    (vrax : s40.regs.get .rax = addr (SeenSize.indexSlots a.keys))
    : Tracks e m a s40 (path40 e a) := by
  have hb := he.bounds
  have hp := parts a
  let s43 := next (put s40 .r9 (addr (SeenSize.indexSlots a.keys))) 3
  have st40 : step i40 s40 = s43 := by
    rw [lantern_seen_size.movRegStep _ .r9 .rax H40.live,show s40.regs.get .rax = addr (SeenSize.indexSlots a.keys) from vrax]
  have f40 : Link e m a s40 s43 40 i40 [] :=
    link ha (s := s40) H40 img40 rfl (by unfold lengthOf;decide) st40 rfl rfl rfl (rfl)
  have H43 : At e s43 43 s43.mem := by
    refine ⟨H40.live,?_,rfl,?_,H40.direction,H40.fp⟩
    · change s40.rip + addr 3 = _;rw [H40.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H40.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s43 s40 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img43 : bytesLoaded (imageBytes (shape a)) e.base s43.mem := img40
  let s51 := next (put s43 .r10 (addr (SeenSize.indexSlots a.keys*4+119))) 8
  have st43 : step i43 s43 = s51 := by
    rw [roundStep _ H43.live,show s43.regs.get .rax = addr (SeenSize.indexSlots a.keys) from vrax]
    rw [show (4:Val) = addr 4 from rfl,show (119:Val) = addr 119 from rfl,← BitVec.ofNat_mul,← BitVec.ofNat_add]
  have f43 : Link e m a s43 s51 43 i43 [] :=
    link ha (s := s43) H43 img43 rfl (by unfold lengthOf;decide) st43 rfl rfl rfl (rfl)
  have H51 : At e s51 51 s51.mem := by
    refine ⟨H43.live,?_,rfl,?_,H43.direction,H43.fp⟩
    · change s43.rip + addr 8 = _;rw [H43.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H43.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s51 s43 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img51 : bytesLoaded (imageBytes (shape a)) e.base s51.mem := img43
  let s55 := next {put s51 .r10 (addr (keysAt a)) with
    flags := Flags.logic .q (addr (keysAt a)) (s51.oracle.bits s51.oracle.cursor) s51.flags
    oracle := {s51.oracle with cursor := s51.oracle.cursor+1}} 4
  have st51 : step i51 s51 = s55 := by
    rw [maskStep _ H51.live,
      show s51.regs.get .r10 = addr (SeenSize.indexSlots a.keys*4+119) from rfl,roundedIndex hk] <;> rfl
  have f51 : Link e m a s51 s55 51 i51 [] :=
    link ha (s := s51) H51 img51 rfl (by unfold lengthOf;decide) st51 rfl rfl rfl (rfl)
  have H55 : At e s55 55 s55.mem := by
    refine ⟨H51.live,?_,rfl,?_,H51.direction,H51.fp⟩
    · change s51.rip + addr 4 = _;rw [H51.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H51.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s55 s51 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img55 : bytesLoaded (imageBytes (shape a)) e.base s55.mem := img51
  have last := stage55 he ha hk s55 H55 img55 mem vrdi vrsi rfl rfl
  exact f40 (f43 (f51 (last)))

private theorem backStep (e : Env) (s : Cpu) (h : Live s)
    (hp : s.rip = e.base + addr 38) (hc : canonical (e.base + addr 30) = true) :
    step i38 s = { s with rip := e.base + addr 30 } := by
  have hd : s.rip + addr 2 + (-10#64) = e.base + addr 30 := by
    rw [hp]
    bv_omega
  have hc' : canonical (s.rip + addr 2 + (-10#64)) = true := by rwa [hd]
  change step ⟨.jmp (.rel (-10#64)), 2⟩ s = _
  rw [step_jmp_rel (len := 2) _ h hc', hd]
private theorem compareIsLess (x y : Val) (f : Flags) :
    Cc.eval .ae (Flags.sub .q x y f) = decide (y.toNat ≤ x.toNat) := by
  simp only [Cc.eval, Flags.sub, Flags.subCF, uval_q]
  by_cases h : y.toNat ≤ x.toNat
  · rw [decide_eq_false (Nat.not_lt_of_ge h), decide_eq_true h]
    rfl
  · rw [decide_eq_true (Nat.lt_of_not_ge h), decide_eq_false h]
    rfl

private theorem search (he : Entry m a) (ha : admitted e m a) (hk : a.keys < 2^31)
    (n i : Nat) (count : i+n = loopCount a.keys)
    (s30 : Cpu) (H30 : At e s30 30 s30.mem) (img30 : bytesLoaded (imageBytes (shape a)) e.base s30.mem)
    (mem : s30.mem.read = m) (vrdi : s30.regs.get .rdi = addr a.room)
    (vrsi : s30.regs.get .rsi = addr a.seen) (vr : s30.regs.get .rax = addr (2^i))
    (vc : s30.regs.get .rcx = addr (2*a.keys)) :
    Tracks e m a s30 (scan e (path40 e a) n) := by
  obtain ⟨hn,hs⟩ := loopCount_spec hk
  induction n generalizing i s30
  all_goals
    let s33 := next {s30 with flags := Flags.sub .q (addr (2^i)) (addr (2*a.keys)) s30.flags} 3
    have st30 : step i30 s30 = s33 := by
      rw [lantern_seen_size.cmpRegStep _ .rax .rcx H30.live,show s30.regs.get .rax = addr (2^i) from vr,
        show s30.regs.get .rcx = addr (2*a.keys) from vc] <;> rfl
    have f30 : Link e m a s30 s33 30 i30 [] :=
      link ha (s := s30) H30 img30 rfl (by unfold lengthOf;decide) st30 rfl rfl rfl (rfl)
    have H33 : At e s33 33 s33.mem := by
      refine ⟨H30.live,?_,rfl,?_,H30.direction,H30.fp⟩
      · change s30.rip + addr 3 = _;rw [H30.pc,BitVec.add_assoc];rfl
      · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
        have eq := H30.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
        exact preserve s33 s30 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
    have img33 : bytesLoaded (imageBytes (shape a)) e.base s33.mem := img30
    have ctr : Cc.eval .ae s33.flags = decide (2*a.keys ≤ 2^i) := by
      change Cc.eval .ae (Flags.sub .q (addr (2^i)) (addr (2*a.keys)) s30.flags) = _
      rw [compareIsLess,addr_exact (by omega),addr_exact (SeenSize.slots_approx_lt (by omega))]
  case zero =>
    have take : Cc.eval .ae s33.flags = true := by
      rw [ctr]
      rw [show i = loopCount a.keys by omega];exact decide_eq_true (SeenSize.slots_done hs)
    let s40 := {s33 with rip := e.base + addr 40}
    have st33 : step i33 s33 = s40 :=
      branchStep (off := 33) (len := 2) (d := 5) (dst := 40) .ae e H33.pc H33.live
        (bytesLoaded_canonical_at img33 40 (by rw [bodySize];unfold lengthOf;decide)) rfl _ take
    have f33 : Link e m a s33 s40 33 i33 [] :=
      link ha (s := s33) H33 img33 rfl (by unfold lengthOf;decide) st33 rfl rfl rfl (rfl)
    have H40 : At e s40 40 s40.mem := ⟨H33.live,rfl,rfl,H33.regs,H33.direction,H33.fp⟩
    have img40 : bytesLoaded (imageBytes (shape a)) e.base s40.mem := img33
    have last := stage40 he ha hk s40 H40 img40 mem vrdi vrsi (by rw [hs,← show i = loopCount a.keys by omega];exact vr)
    exact f30 (f33 last)
  case succ n ih =>
    have take : Cc.eval .ae s33.flags = false := by
      rw [ctr]
      exact decide_eq_false (Nat.not_le_of_gt (SeenSize.slots_continue hs (by omega)))
    let s35 := {s33 with rip := e.base + addr 35}
    have st33 : step i33 s33 = s35 :=
      branchStep (off := 33) (len := 2) (d := 5) (dst := 40) .ae e H33.pc H33.live
        (bytesLoaded_canonical_at img33 40 (by rw [bodySize];unfold lengthOf;decide)) rfl _ take
    have f33 : Link e m a s33 s35 33 i33 [] :=
      link ha (s := s33) H33 img33 rfl (by unfold lengthOf;decide) st33 rfl rfl rfl (rfl)
    have H35 : At e s35 35 s35.mem := ⟨H33.live,rfl,rfl,H33.regs,H33.direction,H33.fp⟩
    have img35 : bytesLoaded (imageBytes (shape a)) e.base s35.mem := img33
    let s38 := next {put s35 .rax (addr ((2^i)*2^1)) with
      flags := Flags.shiftFlags .shl .q (addr (2^i)) (addr ((2^i)*2^1)) 1 (s35.oracle.bits s35.oracle.cursor)
        (s35.oracle.bits (s35.oracle.cursor+1)) (s35.oracle.bits (s35.oracle.cursor+2)) s35.flags
      oracle := {s35.oracle with cursor := s35.oracle.cursor+3}} 3
    have st35 : step i35 s35 = s38 := by
      rw [lantern_seen_size.shiftLeftStep _ .rax 1 1 3 H35.live rfl (by decide),
        show s35.regs.get .rax = addr (2^i) from vr,SeenSize.shiftLow] <;> rfl
    have f35 : Link e m a s35 s38 35 i35 [] :=
      link ha (s := s35) H35 img35 rfl (by unfold lengthOf;decide) st35 rfl rfl rfl (rfl)
    have H38 : At e s38 38 s38.mem := by
      refine ⟨H35.live,?_,rfl,?_,H35.direction,H35.fp⟩
      · change s35.rip + addr 3 = _;rw [H35.pc,BitVec.add_assoc];rfl
      · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
        have eq := H35.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
        exact preserve s38 s35 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
    have img38 : bytesLoaded (imageBytes (shape a)) e.base s38.mem := img35
    let t := {s38 with rip := e.base + addr 30}
    have st38 : step i38 s38 = t := backStep e s38 H38.live H38.pc
      (bytesLoaded_canonical_at img38 30 (by rw [bodySize];unfold lengthOf;decide))
    have f38 : Link e m a s38 t 38 i38 [] :=
      link ha (s := s38) H38 img38 rfl (by unfold lengthOf;decide) st38 rfl rfl rfl (rfl)
    have ht : At e t 30 t.mem := ⟨H38.live,rfl,rfl,H38.regs,H38.direction,H38.fp⟩
    have last := ih (i+1) (by omega) t ht img38 mem vrdi vrsi (by rw [Nat.pow_succ];rfl) vc
    exact f30 (f33 (f35 (f38 last)))
theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  change Tracks e m a e.cpu (itinerary e a)
  let s0 := e.cpu
  have H0 : At e s0 0 s0.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  have img0 := loaded ha H0
  have mem : s0.mem.read = m := funext ha.2.memory
  have vrdi : s0.regs.get .rdi = addr a.room := ha.2.argValues 0 (by simp [argsList])
  have vrsi : s0.regs.get .rsi = addr a.seen := ha.2.argValues 1 (by simp [argsList])
  have hb := he.bounds
  have ptr0 : s0.regs.get .rdi = addr a.room := vrdi
  have val0 : s0.mem.readSize .q (addr (a.room+0)) = addr (a.keys) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    exact congrArg addr (by rw [show s0.mem.read = m from mem]; exact he.keysEq)
  let s3 := next (put s0 .rcx (addr (a.keys))) 3
  have st0 : step i0 s0 = s3 := by
    refine Eq.trans (getWord s0 H0.live .rdi 0 3) ?_
    change next (put s0 .rcx (s0.mem.readSize .q (s0.regs.get .rdi + addr 0))) _ = _
    rw [ptr0,← BitVec.ofNat_add,val0] <;> rfl
  have f0 : Link e m a s0 s3 0 i0 [⟨false,addr (a.room),8⟩] :=
    link ha (s := s0) H0 img0 rfl (by unfold lengthOf;decide) st0 rfl rfl rfl (by
      change [DataAccess.mk false (s0.regs.get .rdi + 0#64 + addr 0) 8] = _
      rw [ptr0,BitVec.add_zero,← BitVec.ofNat_add] <;> rfl)
  have H3 : At e s3 3 s3.mem := by
    refine ⟨H0.live,?_,rfl,?_,H0.direction,H0.fp⟩
    · change s0.rip + addr 3 = _;rw [H0.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H0.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s3 s0 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img3 : bytesLoaded (imageBytes (shape a)) e.base s3.mem := img0
  let s13 := next (put s3 .rax 2147483648) 10
  have st3 : step i3 s3 = s13 := by
    exact lantern_seen_size.movQImmStep _ .rax 2147483648 10 H3.live
  have f3 : Link e m a s3 s13 3 i3 [] :=
    link ha (s := s3) H3 img3 rfl (by unfold lengthOf;decide) st3 rfl rfl rfl (rfl)
  have H13 : At e s13 13 s13.mem := by
    refine ⟨H3.live,?_,rfl,?_,H3.direction,H3.fp⟩
    · change s3.rip + addr 10 = _;rw [H3.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H3.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s13 s3 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img13 : bytesLoaded (imageBytes (shape a)) e.base s13.mem := img3
  let s16 := next {s13 with flags := Flags.sub .q (addr (a.keys)) (addr (2^31)) s13.flags} 3
  have st13 : step i13 s13 = s16 := by
    rw [lantern_seen_size.cmpRegStep _ .rcx .rax H13.live,show s13.regs.get .rcx = addr (a.keys) from rfl,
      show s13.regs.get .rax = addr (2^31) from (show (2147483648 : Val) = addr (2^31) by decide)] <;> rfl
  have f13 : Link e m a s13 s16 13 i13 [] :=
    link ha (s := s13) H13 img13 rfl (by unfold lengthOf;decide) st13 rfl rfl rfl (rfl)
  have H16 : At e s16 16 s16.mem := by
    refine ⟨H13.live,?_,rfl,?_,H13.direction,H13.fp⟩
    · change s13.rip + addr 3 = _;rw [H13.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H13.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s16 s13 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img16 : bytesLoaded (imageBytes (shape a)) e.base s16.mem := img13
  have flag16 : Cc.eval .ae s16.flags = decide (2^31 ≤ a.keys) := by
    change Cc.eval .ae (Flags.sub .q (addr a.keys) (addr (2^31)) s13.flags) = _
    rw [compareIsLess,addr_exact (by omega),addr_exact (by omega)]
  let s22 := {s16 with rip := e.base + addr (if decide (2^31 ≤ a.keys) then 257 else 22)}
  have st16 : step i16 s16 = s22 :=
    branchStep (len := 6) (off := 16) (d := 235) (dst := 257) .ae e H16.pc H16.live
      (bytesLoaded_canonical_at img16 257 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag16
  have f16 : Link e m a s16 s22 16 i16 [] :=
    link ha (s := s16) H16 img16 rfl (by unfold lengthOf;decide) st16 rfl rfl rfl (rfl)
  have img22 : bytesLoaded (imageBytes (shape a)) e.base s22.mem := img16
  by_cases bad16 : 2^31 ≤ a.keys
  · have h : At e s22 257 s22.mem :=
      ⟨H16.live,by unfold s22;simp [bad16],rfl,H16.regs,H16.direction,H16.fp⟩
    have post : Post m a 1 s22.mem.read := by
      change Post m a 1 s0.mem.read;rw [mem];exact reject he (Or.inl (fun ok => by exact Nat.not_le_of_gt (show a.keys < 2^31 from ok.1) bad16))
    have last := badEnd he ha s22 h img22 post
    unfold itinerary path0;rw [ite_eq_left bad16]
    exact f0 (f3 (f13 (f16 (last))))
  have H22 : At e s22 22 s22.mem :=
    ⟨H16.live,by unfold s22;simp [bad16],rfl,H16.regs,H16.direction,H16.fp⟩
  let s25 := next {put s22 .rcx (addr (2*a.keys)) with flags := Flags.add .q (addr (a.keys)) (addr (a.keys)) s22.flags} 3
  have st22 : step i22 s22 = s25 := by
    rw [lantern_seen_size.addRegStep _ .rcx .rcx H22.live,show s22.regs.get .rcx = addr (a.keys) from rfl,
      ← BitVec.ofNat_add,← Nat.two_mul] <;> rfl
  have f22 : Link e m a s22 s25 22 i22 [] :=
    link ha (s := s22) H22 img22 rfl (by unfold lengthOf;decide) st22 rfl rfl rfl (rfl)
  have H25 : At e s25 25 s25.mem := by
    refine ⟨H22.live,?_,rfl,?_,H22.direction,H22.fp⟩
    · change s22.rip + addr 3 = _;rw [H22.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H22.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s25 s22 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img25 : bytesLoaded (imageBytes (shape a)) e.base s25.mem := img22
  let s30 := next (put s25 .rax 1) 5
  have st25 : step i25 s25 = s30 := by
    exact lantern_seen_size.movImmStep _ .rax 1 H25.live
  have f25 : Link e m a s25 s30 25 i25 [] :=
    link ha (s := s25) H25 img25 rfl (by unfold lengthOf;decide) st25 rfl rfl rfl (rfl)
  have H30 : At e s30 30 s30.mem := by
    refine ⟨H25.live,?_,rfl,?_,H25.direction,H25.fp⟩
    · change s25.rip + addr 5 = _;rw [H25.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H25.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s30 s25 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img30 : bytesLoaded (imageBytes (shape a)) e.base s30.mem := img25
  have last := search he ha (by omega) (loopCount a.keys) 0 (by omega) s30 H30 img30 mem vrdi vrsi rfl rfl
  unfold itinerary path0;rw [ite_eq_right bad16]
  exact f0 (f3 (f13 (f16 (f22 (f25 (last))))))


private theorem bounded (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    Safe e a (itinerary e a) (stepBound m a) := by
  have hb := he.bounds

  have nil : Allowed e a [] := by intro _ h;contradiction
  have ret : Allowed e a (returnData e) := nil.add (Or.inl rfl)
  have bad : Safe e a (fail e) 2 := ⟨Nat.le_refl _,ret⟩
  have loop (i n : Nat) (len : i+n = bytes a) (fit : need a ≤ a.extent) :
      Safe e a (wipe e a i n) (2+n) := by
    have hz := sizes fit
    induction n generalizing i with
    | zero => exact ⟨Nat.le_refl _,ret⟩
    | succ n ih =>
      have tail := ih (i+1) (by omega)
      exact (tail.extend [(e.base+addr 254,i254)] [⟨true,addr (base a+i),1⟩]
        ((nil.add (Or.inr (Or.inr ⟨base a+i,1,by unfold Fits;unfold base;omega,
      by intro q h;unfold Within at h;unfold base at h;unfold Writable Within;omega,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)
  have cap : Safe e a (path156 e a) (21+bytes a) := by
    unfold path156
    split
    · exact (bad.extend [(e.base+addr 156,i156),(e.base+addr 159,i159)] [⟨false,addr (a.seen),8⟩]
        ((nil.add (Or.inr (Or.inl ⟨a.seen,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)
    · have tail := loop 0 (bytes a) (by omega) (by omega)
      have ok : Safe e a (success e a) (19+bytes a) := by
        have hz := sizes (a := a) (by omega)
        exact (tail.extend [(e.base+addr 161,i161),(e.base+addr 165,i165),(e.base+addr 173,i173),(e.base+addr 177,i177),(e.base+addr 185,i185),(e.base+addr 189,i189),(e.base+addr 197,i197),(e.base+addr 201,i201),(e.base+addr 209,i209),(e.base+addr 217,i217),(e.base+addr 225,i225),(e.base+addr 229,i229),(e.base+addr 233,i233),(e.base+addr 241,i241),(e.base+addr 244,i244),(e.base+addr 248,i248),(e.base+addr 252,i252)] [⟨true,addr (a.seen+8),8⟩,⟨true,addr (a.seen+16),8⟩,⟨true,addr (a.seen+24),8⟩,⟨true,addr (a.seen+32),8⟩,⟨true,addr (a.seen+40),8⟩,⟨true,addr (a.seen+48),8⟩,⟨true,addr (a.seen+56),8⟩,⟨true,addr (a.seen+64),8⟩,⟨true,addr (a.seen+72),8⟩,⟨true,addr (a.seen+80),8⟩,⟨true,addr (a.seen+88),8⟩,⟨true,addr (a.seen+96),8⟩,⟨true,addr (a.seen+104),8⟩,⟨false,addr (a.seen),8⟩]
        (((((((((((((((nil.add (Or.inr (Or.inl ⟨a.seen,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))).add (Or.inr (Or.inr ⟨a.seen+104,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Writable Within;omega,rfl⟩))).add (Or.inr (Or.inr ⟨a.seen+96,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Writable Within;omega,rfl⟩))).add (Or.inr (Or.inr ⟨a.seen+88,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Writable Within;omega,rfl⟩))).add (Or.inr (Or.inr ⟨a.seen+80,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Writable Within;omega,rfl⟩))).add (Or.inr (Or.inr ⟨a.seen+72,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Writable Within;omega,rfl⟩))).add (Or.inr (Or.inr ⟨a.seen+64,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Writable Within;omega,rfl⟩))).add (Or.inr (Or.inr ⟨a.seen+56,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Writable Within;omega,rfl⟩))).add (Or.inr (Or.inr ⟨a.seen+48,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Writable Within;omega,rfl⟩))).add (Or.inr (Or.inr ⟨a.seen+40,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Writable Within;omega,rfl⟩))).add (Or.inr (Or.inr ⟨a.seen+32,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Writable Within;omega,rfl⟩))).add (Or.inr (Or.inr ⟨a.seen+24,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Writable Within;omega,rfl⟩))).add (Or.inr (Or.inr ⟨a.seen+16,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Writable Within;omega,rfl⟩))).add (Or.inr (Or.inr ⟨a.seen+8,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Writable Within;omega,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)
      exact (ok.extend [(e.base+addr 156,i156),(e.base+addr 159,i159)] [⟨false,addr (a.seen),8⟩]
        ((nil.add (Or.inr (Or.inl ⟨a.seen,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)
  have bound147 : Safe e a (path147 e a) (24+bytes a) := by
    unfold path147
    split
    · exact (bad.extend [(e.base+addr 147,i147),(e.base+addr 150,i150),(e.base+addr 154,i154)] [⟨false,addr (a.room+24),8⟩]
        ((nil.add (Or.inr (Or.inl ⟨a.room+24,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)
    · exact (cap.extend [(e.base+addr 147,i147),(e.base+addr 150,i150),(e.base+addr 154,i154)] [⟨false,addr (a.room+24),8⟩]
        ((nil.add (Or.inr (Or.inl ⟨a.room+24,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)
  have bound138 : Safe e a (path138 e a) (27+bytes a) := by
    unfold path138
    split
    · exact (bad.extend [(e.base+addr 138,i138),(e.base+addr 142,i142),(e.base+addr 145,i145)] []
        (nil)).raise (by simp only [List.length_cons,List.length_nil];omega)
    · exact (bound147.extend [(e.base+addr 138,i138),(e.base+addr 142,i142),(e.base+addr 145,i145)] []
        (nil)).raise (by simp only [List.length_cons,List.length_nil];omega)
  have bound122 : Safe e a (path122 e a) (32+bytes a) := by
    unfold path122
    split
    · exact (bad.extend [(e.base+addr 122,i122),(e.base+addr 125,i125),(e.base+addr 129,i129),(e.base+addr 132,i132),(e.base+addr 136,i136)] [⟨false,addr (a.room+32),8⟩]
        ((nil.add (Or.inr (Or.inl ⟨a.room+32,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)
    · exact (bound138.extend [(e.base+addr 122,i122),(e.base+addr 125,i125),(e.base+addr 129,i129),(e.base+addr 132,i132),(e.base+addr 136,i136)] [⟨false,addr (a.room+32),8⟩]
        ((nil.add (Or.inr (Or.inl ⟨a.room+32,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)
  have bound113 : Safe e a (path113 e a) (34+bytes a) := by
    unfold path113
    split
    · exact (bad.extend [(e.base+addr 113,i113),(e.base+addr 116,i116)] []
        (nil)).raise (by simp only [List.length_cons,List.length_nil];omega)
    · exact (bound122.extend [(e.base+addr 113,i113),(e.base+addr 116,i116)] []
        (nil)).raise (by simp only [List.length_cons,List.length_nil];omega)
  have bound92 : Safe e a (path92 e a) (39+bytes a) := by
    unfold path92
    split
    · exact (bad.extend [(e.base+addr 92,i92),(e.base+addr 95,i95),(e.base+addr 99,i99),(e.base+addr 104,i104),(e.base+addr 107,i107)] [⟨false,addr (a.room+16),8⟩]
        ((nil.add (Or.inr (Or.inl ⟨a.room+16,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)
    · exact (bound113.extend [(e.base+addr 92,i92),(e.base+addr 95,i95),(e.base+addr 99,i99),(e.base+addr 104,i104),(e.base+addr 107,i107)] [⟨false,addr (a.room+16),8⟩]
        ((nil.add (Or.inr (Or.inl ⟨a.room+16,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)
  have bound83 : Safe e a (path83 e a) (41+bytes a) := by
    unfold path83
    split
    · exact (bad.extend [(e.base+addr 83,i83),(e.base+addr 86,i86)] []
        (nil)).raise (by simp only [List.length_cons,List.length_nil];omega)
    · exact (bound92.extend [(e.base+addr 83,i83),(e.base+addr 86,i86)] []
        (nil)).raise (by simp only [List.length_cons,List.length_nil];omega)
  have bound65 : Safe e a (path65 e a) (45+bytes a) := by
    unfold path65
    split
    · exact (bad.extend [(e.base+addr 65,i65),(e.base+addr 69,i69),(e.base+addr 74,i74),(e.base+addr 77,i77)] [⟨false,addr (a.room+8),8⟩]
        ((nil.add (Or.inr (Or.inl ⟨a.room+8,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)
    · exact (bound83.extend [(e.base+addr 65,i65),(e.base+addr 69,i69),(e.base+addr 74,i74),(e.base+addr 77,i77)] [⟨false,addr (a.room+8),8⟩]
        ((nil.add (Or.inr (Or.inl ⟨a.room+8,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)
  have bound55 : Safe e a (path55 e a) (48+bytes a) := by
    unfold path55
    exact (bound65.extend [(e.base+addr 55,i55),(e.base+addr 58,i58),(e.base+addr 62,i62)] [⟨false,addr (a.room),8⟩]
        ((nil.add (Or.inr (Or.inl ⟨a.room,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)
  have bound40 : Safe e a (path40 e a) (51+bytes a) := by
    unfold path40
    exact (bound55.extend [(e.base+addr 40,i40),(e.base+addr 43,i43),(e.base+addr 51,i51)] []
        (nil)).raise (by simp only [List.length_cons,List.length_nil];omega)
  have scanBound (i : Nat) : Safe e a (scan e (path40 e a) i) (53+bytes a+4*i) := by
    induction i with
    | zero =>
      exact (bound40.extend [(e.base+addr 30,i30),(e.base+addr 33,i33)] []
        (nil)).raise (by simp only [List.length_cons,List.length_nil];omega)
    | succ i ih =>
      exact (ih.extend [(e.base+addr 30,i30),(e.base+addr 33,i33),(e.base+addr 35,i35),(e.base+addr 38,i38)] []
        (nil)).raise (by simp only [List.length_cons,List.length_nil];omega)
  unfold stepBound itinerary path0
  split
  · exact (bad.extend [(e.base+addr 0,i0),(e.base+addr 3,i3),(e.base+addr 13,i13),(e.base+addr 16,i16)] [⟨false,addr (a.room),8⟩]
        ((nil.add (Or.inr (Or.inl ⟨a.room,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)
  · have tail := scanBound (loopCount a.keys)
    have ok : Safe e a (prefixPath [(e.base+addr 22,i22),(e.base+addr 25,i25)] [] (scan e (path40 e a) (loopCount a.keys))) (55+bytes a+4*loopCount a.keys) :=
      (tail.extend [(e.base+addr 22,i22),(e.base+addr 25,i25)] []
        (nil)).raise (by simp only [List.length_cons,List.length_nil];omega)
    exact (ok.extend [(e.base+addr 0,i0),(e.base+addr 3,i3),(e.base+addr 13,i13),(e.base+addr 16,i16)] [⟨false,addr (a.room),8⟩]
        ((nil.add (Or.inr (Or.inl ⟨a.room,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)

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
    have loop (i n : Nat) : wipe e₁ a i n = wipe e₂ a i n := by
      induction n generalizing i with
      | zero => simp only [wipe,returnData,hp.1,hp.2.2.2.2.2.1]
      | succ n ih =>
        rw [wipe,wipe,ih]
        simp only [hp.1]
    have scanEq (r : Path) (n : Nat) : scan e₁ r n = scan e₂ r n := by
      induction n with
      | zero => simp only [scan,hp.1]
      | succ n ih => rw [scan,scan,ih];simp only [hp.1]
    simp only [itinerary,path0,path40,path55,path65,path83,path92,path113,path122,path138,path147,
      path156,fail,success,returnData,loop,scanEq,hp.1,hp.2.2.2.2.2.1]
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

abbrev ControlTrace : Prop := Lantern.Reference.SeenInit.ControlTrace machine controlExecution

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

  let args : Args := ⟨.minimal,0x20000,0x31000,121,0,0,0,0,0⟩
  let mem : Mem := (mkCodeMem base (imageBytes .minimal)).write 0x31000 121
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((Regs.set default .rdi (addr args.room)).set .rsi (addr args.seen)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .minimal).size, fetchAt (imageBytes .minimal) (instrAt .minimal) base, bytesLoaded (imageBytes .minimal) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (intro i hi;change i < 0 at hi;omega)
      | (decide +kernel)
  have written {p : Val} (hw : Writable args p) : Within 0x31000 121 p := hw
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
      rcases hi with rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
      rcases h with rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
        rw [bodySize,show lengthOf .minimal = 263 by decide]; bv_omega
      · change ¬(Within 0x20000 40 p ∨ Within 0x31000 8 p)
        unfold Within
        omega
      · intro w;have hw := written w; change Within 0x31000 121 p at hw;unfold Within at hw;omega
    · intro p hp
      have hw := written hp
      change Within 0x31000 121 p at hw
      unfold Within at hw
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
      rw [bodySize,show lengthOf .minimal = 263 by decide]; bv_omega

end Lantern.Proofs.X86_64.lantern_seen_init

namespace Lantern.X86_64.lantern_seen_init

abbrev machine := Lantern.Proofs.X86_64.lantern_seen_init.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_seen_init.stepBound

theorem equal : Lantern.Reference.SeenInit.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_seen_init.equal

theorem publicTrace : Lantern.Reference.SeenInit.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_seen_init.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SeenInit.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_seen_init.nonVacuity

theorem controlTrace : Lantern.Proofs.X86_64.lantern_seen_init.ControlTrace :=
  Lantern.Proofs.X86_64.lantern_seen_init.controlTrace

end Lantern.X86_64.lantern_seen_init
