import LanternProofs.X86_64.lantern_db_size.Execution
import LanternProofs.DbInit
import LanternModels.X86_64.lantern_db_initImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.Proofs.X86_64.lantern_db_init

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.DbInit Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

open Lantern.Proofs.DbSize
open lantern_db_size (put next movMemStep movRegStep testRegStep priorRootStep rootBytesStep shiftRootsStep
  movImmStep mulSlotsStep addPartsStep addFixedStep successStep)

abbrev Shape := Preset
abbrev shape (a : Args) := a.preset
def imageBytes (_ : Shape) := lantern_db_init.bytes0
def lengthOf (_ : Shape) := 134
abbrev stepBound (_ : Memory) (a : Args) : Nat := 40+bytes a

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev contract := spec


private abbrev iRep : Instr := ⟨.repstrop .rep .stos .b, 2⟩

private abbrev i0 : Instr := ⟨.mov .q (.reg .r9) (.reg .rdx),3⟩
private abbrev i3 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := 8 }), 4⟩
private abbrev i7 : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
private abbrev i10 : Instr := ⟨.jcc .e 116, 2⟩
private abbrev i12 : Instr := ⟨.lea .q .rcx { base := some .rax, disp := -1 }, 4⟩
private abbrev i16 : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rcx), 3⟩
private abbrev i19 : Instr := ⟨.jcc .ne 107, 2⟩
private abbrev i21 : Instr := ⟨.mov .q (.reg .rcx) (.reg .rax), 3⟩
private abbrev i24 : Instr := ⟨.shift .shr .q (.reg .rcx) (.imm8 61), 4⟩
private abbrev i28 : Instr := ⟨.jcc .ne 98, 2⟩
private abbrev i30 : Instr := ⟨.lea .q .r8 { index := some .rax, scale := .s8 }, 8⟩
private abbrev i38 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi }), 3⟩
private abbrev i41 : Instr := ⟨.mov .d (.reg .rcx) (.imm 104), 5⟩
private abbrev i46 : Instr := ⟨.muldiv .mul .q (.reg .rcx), 3⟩
private abbrev i49 : Instr := ⟨.jcc .b 77, 2⟩
private abbrev i51 : Instr := ⟨.bin .add .q (.reg .r8) (.reg .rax), 3⟩
private abbrev i54 : Instr := ⟨.jcc .b 72, 2⟩
private abbrev i56 : Instr := ⟨.bin .add .q (.reg .r8) (.imm 64), 4⟩
private abbrev i60 : Instr := ⟨.jcc .b 66, 2⟩
private abbrev i62 : Instr := ⟨.bin .cmp .q (.mem { base := some .r9 }) (.reg .r8),3⟩
private abbrev i65 : Instr := ⟨.jcc .b 55,2⟩
private abbrev i67 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi}),3⟩
private abbrev i70 : Instr := ⟨.mov .q (.mem {base := some .r9, disp := 8}) (.reg .rcx),4⟩
private abbrev i74 : Instr := ⟨.mov .q (.mem {base := some .r9, disp := 16}) (.reg .rcx),4⟩
private abbrev i78 : Instr := ⟨.mov .q (.mem {base := some .r9, disp := 24}) (.imm 64),8⟩
private abbrev i86 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi}),3⟩
private abbrev i89 : Instr := ⟨.mov .q (.mem {base := some .r9, disp := 32}) (.reg .rcx),4⟩
private abbrev i93 : Instr := ⟨.bin .add .q (.reg .rax) (.imm 64),4⟩
private abbrev i97 : Instr := ⟨.mov .q (.mem {base := some .r9, disp := 40}) (.reg .rax),4⟩
private abbrev i101 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := 8}),4⟩
private abbrev i105 : Instr := ⟨.mov .q (.mem {base := some .r9, disp := 48}) (.reg .rcx),4⟩
private abbrev i109 : Instr := ⟨.lea .q .rdi {base := some .r9, disp := 56},4⟩
private abbrev i113 : Instr := ⟨.lea .q .rcx {base := some .r8, disp := -56},4⟩
private abbrev i117 : Instr := zeroStatus
private abbrev i119 : Instr := iRep
private abbrev i121 : Instr := returnInstr
private abbrev i122 : Instr := ⟨.mov .d (.reg .rax) (.imm 1),5⟩
private abbrev i127 : Instr := returnInstr
private abbrev i128 : Instr := ⟨.mov .d (.reg .rax) (.imm 4),5⟩
private abbrev i133 : Instr := returnInstr
def program (_ : Shape) : List (Nat × Instr × List UInt8) :=
  [(0,i0,[0x49, 0x89, 0xd1]),
   (3,i3,[0x48, 0x8b, 0x47, 0x08]),
   (7,i7,[0x48, 0x85, 0xc0]),
   (10,i10,[0x74, 0x74]),
   (12,i12,[0x48, 0x8d, 0x48, 0xff]),
   (16,i16,[0x48, 0x85, 0xc8]),
   (19,i19,[0x75, 0x6b]),
   (21,i21,[0x48, 0x89, 0xc1]),
   (24,i24,[0x48, 0xc1, 0xe9, 0x3d]),
   (28,i28,[0x75, 0x62]),
   (30,i30,[0x4c, 0x8d, 0x04, 0xc5, 0x00, 0x00, 0x00, 0x00]),
   (38,i38,[0x48, 0x8b, 0x07]),
   (41,i41,[0xb9, 0x68, 0x00, 0x00, 0x00]),
   (46,i46,[0x48, 0xf7, 0xe1]),
   (49,i49,[0x72, 0x4d]),
   (51,i51,[0x49, 0x01, 0xc0]),
   (54,i54,[0x72, 0x48]),
   (56,i56,[0x49, 0x83, 0xc0, 0x40]),
   (60,i60,[0x72, 0x42]),
   (62,i62,[0x4d, 0x39, 0x01]),
   (65,i65,[0x72, 0x37]),
   (67,i67,[0x48, 0x8b, 0x0e]),
   (70,i70,[0x49, 0x89, 0x49, 0x08]),
   (74,i74,[0x49, 0x89, 0x49, 0x10]),
   (78,i78,[0x49, 0xc7, 0x41, 0x18, 0x40, 0x00, 0x00, 0x00]),
   (86,i86,[0x48, 0x8b, 0x0f]),
   (89,i89,[0x49, 0x89, 0x49, 0x20]),
   (93,i93,[0x48, 0x83, 0xc0, 0x40]),
   (97,i97,[0x49, 0x89, 0x41, 0x28]),
   (101,i101,[0x48, 0x8b, 0x4f, 0x08]),
   (105,i105,[0x49, 0x89, 0x49, 0x30]),
   (109,i109,[0x49, 0x8d, 0x79, 0x38]),
   (113,i113,[0x49, 0x8d, 0x48, 0xc8]),
   (117,i117,[0x31, 0xc0]),
   (119,i119,[0xf3, 0xaa]),
   (121,i121,[0xc3]),
   (122,i122,[0xb8, 0x01, 0x00, 0x00, 0x00]),
   (127,i127,[0xc3]),
   (128,i128,[0xb8, 0x04, 0x00, 0x00, 0x00]),
   (133,i133,[0xc3])]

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


private theorem zfLogic (x : Val) (u : Bool) (f : Flags) :
    (Flags.logic .q x u f).zf = decide (x = 0) := by
  simp only [Flags.logic, Flags.fromResult, Value.isZero, trunc_q]
  by_cases h : x = 0#64 <;> simp [h]

private theorem zfShr (x : Val) (u v w : Bool) (f : Flags) :
    (Flags.shiftFlags .shr .q x (x >>> 61) 61 u v w f).zf = decide (x >>> 61 = 0) := by
  change (Flags.fromResult .q (x >>> 61) f).zf = _
  simp only [Flags.fromResult, Value.isZero, trunc_q]
  by_cases h : x >>> 61 = 0#64 <;> simp [h]

private theorem mulLow {n : Nat} (hn : n < 2 ^ 64) :
    (Value.mulPair .q (addr n) 104).1 = addr (n * 104) := by
  rw [BitVec.toNat_eq]
  simp [Value.mulPair, uval_q, Size.bits, addr_exact hn, BitVec.toNat_ofNat]

private theorem mulCarry {n : Nat} (hn : n < 2 ^ 64) :
    Value.mulOverflow .q (addr n) 104 = decide (2 ^ 64 ≤ n * 104) := by
  change ((addr ((Value.uval .q (addr n) * Value.uval .q 104) / 2 ^ 64) : Val) != 0) = _
  simp only [uval_q, addr_exact hn, show (104#64).toNat = 104 by decide, bne_iff_ne]
  by_cases h : 2 ^ 64 ≤ n * 104
  · have hz : addr (n * 104 / 2 ^ 64) ≠ 0#64 :=
      fun hh => by have := (addr_zero_iff (by omega)).mp hh; omega
    simp [h, hz]
  · have hz : addr (n * 104 / 2 ^ 64) = 0#64 :=
      (addr_zero_iff (by omega)).mpr (by omega)
    simp [h, hz]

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
    (hload : bytesLoaded lantern_db_init.bytes0 base mem) {p : Val} (v : BitVec 8)
    (hnot : ¬((p - base).toNat < lantern_db_init.bytes0.size)) :
    bytesLoaded lantern_db_init.bytes0 base (mem.write p v) := by
  refine ⟨hload.1, fun k => ?_⟩
  have hkb := hload.2 k
  refine ⟨hkb.1, ?_⟩
  have hne : base + BitVec.ofNat 64 k.val ≠ p := by
    intro heq
    apply hnot
    have hklt : k.val < lantern_db_init.bytes0.size := k.isLt
    have hklt64 : k.val < 2 ^ 64 := by have hsz : lantern_db_init.bytes0.size = 134 := rfl; omega
    rw [← heq, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hklt64]
    exact hklt
  rw [Mem.read_write_ne _ _ _ _ hne]
  exact hkb.2


private theorem saveDb (s : Cpu) (h : Live s) :
    step i0 s = next (put s .r9 (s.regs.get .rdx)) 3 := by
  rw [step_mov_reg_reg .q .r9 .rdx h]
  simp [Value.writeView,getReg_q]

private theorem compare (s : Cpu) (h : Live s) :
    step i62 s = next {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.get .r9)) (s.regs.get .r8) s.flags} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.setFlags,Cpu.setRip,getReg_q,Ea.addr,Ea.offset,trunc_q] <;> rfl

private theorem getWord (s : Cpu) (h : Live s) (g : GPR) (x n : Nat) :
    step ⟨.mov .q (.reg .rcx) (.mem {base := some g,disp := addr x}),n⟩ s =
      next (put s .rcx (s.mem.readSize .q (s.regs.get g + addr x))) (addr n) := by
  rw [step_mov_reg_mem .q .rcx _ h rfl]
  simp [Ea.addr,Ea.offset,Value.writeView]

private theorem addHeader (s : Cpu) (h : Live s) :
    step i93 s = next {put s .rax (s.regs.get .rax+64) with
      flags := Flags.add .q (s.regs.get .rax) 64 s.flags} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.writeOperand,
    Cpu.setReg,Cpu.setFlags,Cpu.setRip,getReg_q,Value.writeView,Flags.addResult]

private theorem lea (s : Cpu) (h : Live s) (r g : GPR) (v : Val) :
    step ⟨.lea .q r {base := some g,disp := v},4⟩ s = next (put s r (s.regs.get g + v)) 4 := by
  rw [step_lea .q r _ h rfl]
  simp [Ea.offset,Value.writeView]

private theorem store70 (s : Cpu) (h : Live s) :
    step i70 s = next {s with mem := s.mem.writeSize .q (s.regs.get .r9 + addr 8) (s.regs.get .rcx)} 4 := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [step,i70,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.writeMem,Cpu.setRip,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl

private theorem store74 (s : Cpu) (h : Live s) :
    step i74 s = next {s with mem := s.mem.writeSize .q (s.regs.get .r9 + addr 16) (s.regs.get .rcx)} 4 := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [step,i74,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.writeMem,Cpu.setRip,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl

private theorem store78 (s : Cpu) (h : Live s) :
    step i78 s = next {s with mem := s.mem.writeSize .q (s.regs.get .r9 + addr 24) (64)} 8 := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [step,i78,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.writeMem,Cpu.setRip,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl

private theorem store89 (s : Cpu) (h : Live s) :
    step i89 s = next {s with mem := s.mem.writeSize .q (s.regs.get .r9 + addr 32) (s.regs.get .rcx)} 4 := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [step,i89,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.writeMem,Cpu.setRip,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl

private theorem store97 (s : Cpu) (h : Live s) :
    step i97 s = next {s with mem := s.mem.writeSize .q (s.regs.get .r9 + addr 40) (s.regs.get .rax)} 4 := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [step,i97,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.writeMem,Cpu.setRip,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl

private theorem store105 (s : Cpu) (h : Live s) :
    step i105 s = next {s with mem := s.mem.writeSize .q (s.regs.get .r9 + addr 48) (s.regs.get .rcx)} 4 := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [step,i105,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.writeMem,Cpu.setRip,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl


def wipe (e : Env) (a : Args) (i : Nat) : Nat → Path
  | 0 => ⟨[(e.base+addr 119,i119),(e.base+addr 121,i121)],returnData e⟩
  | n+1 => prefixPath [(e.base+addr 119,i119)] [⟨true,addr (base a+i),1⟩] (wipe e a (i+1) n)

def fail (e : Env) : Path := ⟨[(e.base+addr 128,i128),(e.base+addr 133,i133)],returnData e⟩
def shortPath (e : Env) : Path := ⟨[(e.base+addr 122,i122),(e.base+addr 127,i127)],returnData e⟩
def success (e : Env) (a : Args) := prefixPath [(e.base+addr 67,i67),(e.base+addr 70,i70),(e.base+addr 74,i74),(e.base+addr 78,i78),(e.base+addr 86,i86),(e.base+addr 89,i89),(e.base+addr 93,i93),(e.base+addr 97,i97),(e.base+addr 101,i101),(e.base+addr 105,i105),(e.base+addr 109,i109),(e.base+addr 113,i113),(e.base+addr 117,i117)] [⟨false,addr (a.slot),8⟩,⟨true,addr (a.db+8),8⟩,⟨true,addr (a.db+16),8⟩,⟨true,addr (a.db+24),8⟩,⟨false,addr (a.room),8⟩,⟨true,addr (a.db+32),8⟩,⟨true,addr (a.db+40),8⟩,⟨false,addr (a.room+8),8⟩,⟨true,addr (a.db+48),8⟩] (wipe e a 0 (bytes a))
def check (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 62,i62),(e.base+addr 65,i65)] [⟨false,addr (a.db),8⟩] (if a.extent < need a then shortPath e else success e a)
def route (e : Env) (a : Args) : Exit → Path
  | .zeroRoots => prefixPath [(e.base+addr 0,i0),(e.base+addr 3,i3),(e.base+addr 7,i7),(e.base+addr 10,i10)] [⟨false,addr (a.room+8),8⟩] (fail e)
  | .invalidRoots => prefixPath [(e.base+addr 0,i0),(e.base+addr 3,i3),(e.base+addr 7,i7),(e.base+addr 10,i10),(e.base+addr 12,i12),(e.base+addr 16,i16),(e.base+addr 19,i19)] [⟨false,addr (a.room+8),8⟩] (fail e)
  | .rootOverflow => prefixPath [(e.base+addr 0,i0),(e.base+addr 3,i3),(e.base+addr 7,i7),(e.base+addr 10,i10),(e.base+addr 12,i12),(e.base+addr 16,i16),(e.base+addr 19,i19),(e.base+addr 21,i21),(e.base+addr 24,i24),(e.base+addr 28,i28)] [⟨false,addr (a.room+8),8⟩] (fail e)
  | .slotOverflow => prefixPath [(e.base+addr 0,i0),(e.base+addr 3,i3),(e.base+addr 7,i7),(e.base+addr 10,i10),(e.base+addr 12,i12),(e.base+addr 16,i16),(e.base+addr 19,i19),(e.base+addr 21,i21),(e.base+addr 24,i24),(e.base+addr 28,i28),(e.base+addr 30,i30),(e.base+addr 38,i38),(e.base+addr 41,i41),(e.base+addr 46,i46),(e.base+addr 49,i49)] [⟨false,addr (a.room+8),8⟩,⟨false,addr (a.room),8⟩] (fail e)
  | .partsOverflow => prefixPath [(e.base+addr 0,i0),(e.base+addr 3,i3),(e.base+addr 7,i7),(e.base+addr 10,i10),(e.base+addr 12,i12),(e.base+addr 16,i16),(e.base+addr 19,i19),(e.base+addr 21,i21),(e.base+addr 24,i24),(e.base+addr 28,i28),(e.base+addr 30,i30),(e.base+addr 38,i38),(e.base+addr 41,i41),(e.base+addr 46,i46),(e.base+addr 49,i49),(e.base+addr 51,i51),(e.base+addr 54,i54)] [⟨false,addr (a.room+8),8⟩,⟨false,addr (a.room),8⟩] (fail e)
  | .fixedOverflow => prefixPath [(e.base+addr 0,i0),(e.base+addr 3,i3),(e.base+addr 7,i7),(e.base+addr 10,i10),(e.base+addr 12,i12),(e.base+addr 16,i16),(e.base+addr 19,i19),(e.base+addr 21,i21),(e.base+addr 24,i24),(e.base+addr 28,i28),(e.base+addr 30,i30),(e.base+addr 38,i38),(e.base+addr 41,i41),(e.base+addr 46,i46),(e.base+addr 49,i49),(e.base+addr 51,i51),(e.base+addr 54,i54),(e.base+addr 56,i56),(e.base+addr 60,i60)] [⟨false,addr (a.room+8),8⟩,⟨false,addr (a.room),8⟩] (fail e)
  | .success => prefixPath [(e.base+addr 0,i0),(e.base+addr 3,i3),(e.base+addr 7,i7),(e.base+addr 10,i10),(e.base+addr 12,i12),(e.base+addr 16,i16),(e.base+addr 19,i19),(e.base+addr 21,i21),(e.base+addr 24,i24),(e.base+addr 28,i28),(e.base+addr 30,i30),(e.base+addr 38,i38),(e.base+addr 41,i41),(e.base+addr 46,i46),(e.base+addr 49,i49),(e.base+addr 51,i51),(e.base+addr 54,i54),(e.base+addr 56,i56),(e.base+addr 60,i60)] [⟨false,addr (a.room+8),8⟩,⟨false,addr (a.room),8⟩] (check e a)
def itinerary (e : Env) (a : Args) := route e a (exitFor a.slots a.roots)
def trace (e : Env) (_m : Memory) (a : Args) := (itinerary e a).log
def accesses (e : Env) (_m : Memory) (a : Args) := (itinerary e a).data


private theorem bounded (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    Safe e a (itinerary e a) (stepBound m a) := by
  have hb := he.bounds
  have hz := sizes a
  have nil : Allowed e a [] := by intro _ h;contradiction
  have ret : Allowed e a (returnData e) := nil.add (Or.inl rfl)
  have bad : Safe e a (fail e) 2 := ⟨Nat.le_refl _,ret⟩
  have small : Safe e a (shortPath e) 2 := ⟨Nat.le_refl _,ret⟩
  have loop (i n : Nat) (len : i+n = bytes a) (fit : need a ≤ a.extent) :
      Safe e a (wipe e a i n) (2+n) := by
    induction n generalizing i with
    | zero => exact ⟨Nat.le_refl _,ret⟩
    | succ n ih =>
      have tail := ih (i+1) (by omega)
      exact (tail.extend [(e.base+addr 119,i119)] [⟨true,addr (base a+i),1⟩]
      ((nil.add (Or.inr (Or.inr ⟨base a+i,1,by unfold Fits;unfold base;omega,
      by intro q h;unfold Within at h;unfold base at h;unfold Writable Within;omega,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)
  have cap : Safe e a (check e a) (20+bytes a) := by
    unfold check
    split
    · exact (small.extend [(e.base+addr 62,i62),(e.base+addr 65,i65)] [⟨false,addr (a.db),8⟩]
      ((nil.add (Or.inr (Or.inl ⟨a.db,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)
    · have tail := loop 0 (bytes a) (by omega) (by omega)
      have ok : Safe e a (success e a) (17+bytes a) := by
        exact (tail.extend [(e.base+addr 67,i67),(e.base+addr 70,i70),(e.base+addr 74,i74),(e.base+addr 78,i78),(e.base+addr 86,i86),(e.base+addr 89,i89),(e.base+addr 93,i93),(e.base+addr 97,i97),(e.base+addr 101,i101),(e.base+addr 105,i105),(e.base+addr 109,i109),(e.base+addr 113,i113),(e.base+addr 117,i117)] [⟨false,addr (a.slot),8⟩,⟨true,addr (a.db+8),8⟩,⟨true,addr (a.db+16),8⟩,⟨true,addr (a.db+24),8⟩,⟨false,addr (a.room),8⟩,⟨true,addr (a.db+32),8⟩,⟨true,addr (a.db+40),8⟩,⟨false,addr (a.room+8),8⟩,⟨true,addr (a.db+48),8⟩]
      ((((((((((nil.add (Or.inr (Or.inr ⟨a.db+48,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Writable Within;omega,rfl⟩))).add (Or.inr (Or.inl ⟨a.room+8,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))).add (Or.inr (Or.inr ⟨a.db+40,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Writable Within;omega,rfl⟩))).add (Or.inr (Or.inr ⟨a.db+32,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Writable Within;omega,rfl⟩))).add (Or.inr (Or.inl ⟨a.room,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))).add (Or.inr (Or.inr ⟨a.db+24,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Writable Within;omega,rfl⟩))).add (Or.inr (Or.inr ⟨a.db+16,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Writable Within;omega,rfl⟩))).add (Or.inr (Or.inr ⟨a.db+8,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Writable Within;omega,rfl⟩))).add (Or.inr (Or.inl ⟨a.slot,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)
      exact (ok.extend [(e.base+addr 62,i62),(e.base+addr 65,i65)] [⟨false,addr (a.db),8⟩]
      ((nil.add (Or.inr (Or.inl ⟨a.db,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)
  unfold itinerary stepBound
  cases exitFor a.slots a.roots with
  | zeroRoots => exact (bad.extend [(e.base+addr 0,i0),(e.base+addr 3,i3),(e.base+addr 7,i7),(e.base+addr 10,i10)] [⟨false,addr (a.room+8),8⟩]
      ((nil.add (Or.inr (Or.inl ⟨a.room+8,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)
  | invalidRoots => exact (bad.extend [(e.base+addr 0,i0),(e.base+addr 3,i3),(e.base+addr 7,i7),(e.base+addr 10,i10),(e.base+addr 12,i12),(e.base+addr 16,i16),(e.base+addr 19,i19)] [⟨false,addr (a.room+8),8⟩]
      ((nil.add (Or.inr (Or.inl ⟨a.room+8,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)
  | rootOverflow => exact (bad.extend [(e.base+addr 0,i0),(e.base+addr 3,i3),(e.base+addr 7,i7),(e.base+addr 10,i10),(e.base+addr 12,i12),(e.base+addr 16,i16),(e.base+addr 19,i19),(e.base+addr 21,i21),(e.base+addr 24,i24),(e.base+addr 28,i28)] [⟨false,addr (a.room+8),8⟩]
      ((nil.add (Or.inr (Or.inl ⟨a.room+8,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)
  | slotOverflow => exact (bad.extend [(e.base+addr 0,i0),(e.base+addr 3,i3),(e.base+addr 7,i7),(e.base+addr 10,i10),(e.base+addr 12,i12),(e.base+addr 16,i16),(e.base+addr 19,i19),(e.base+addr 21,i21),(e.base+addr 24,i24),(e.base+addr 28,i28),(e.base+addr 30,i30),(e.base+addr 38,i38),(e.base+addr 41,i41),(e.base+addr 46,i46),(e.base+addr 49,i49)] [⟨false,addr (a.room+8),8⟩,⟨false,addr (a.room),8⟩]
      (((nil.add (Or.inr (Or.inl ⟨a.room,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))).add (Or.inr (Or.inl ⟨a.room+8,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)
  | partsOverflow => exact (bad.extend [(e.base+addr 0,i0),(e.base+addr 3,i3),(e.base+addr 7,i7),(e.base+addr 10,i10),(e.base+addr 12,i12),(e.base+addr 16,i16),(e.base+addr 19,i19),(e.base+addr 21,i21),(e.base+addr 24,i24),(e.base+addr 28,i28),(e.base+addr 30,i30),(e.base+addr 38,i38),(e.base+addr 41,i41),(e.base+addr 46,i46),(e.base+addr 49,i49),(e.base+addr 51,i51),(e.base+addr 54,i54)] [⟨false,addr (a.room+8),8⟩,⟨false,addr (a.room),8⟩]
      (((nil.add (Or.inr (Or.inl ⟨a.room,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))).add (Or.inr (Or.inl ⟨a.room+8,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)
  | fixedOverflow => exact (bad.extend [(e.base+addr 0,i0),(e.base+addr 3,i3),(e.base+addr 7,i7),(e.base+addr 10,i10),(e.base+addr 12,i12),(e.base+addr 16,i16),(e.base+addr 19,i19),(e.base+addr 21,i21),(e.base+addr 24,i24),(e.base+addr 28,i28),(e.base+addr 30,i30),(e.base+addr 38,i38),(e.base+addr 41,i41),(e.base+addr 46,i46),(e.base+addr 49,i49),(e.base+addr 51,i51),(e.base+addr 54,i54),(e.base+addr 56,i56),(e.base+addr 60,i60)] [⟨false,addr (a.room+8),8⟩,⟨false,addr (a.room),8⟩]
      (((nil.add (Or.inr (Or.inl ⟨a.room,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))).add (Or.inr (Or.inl ⟨a.room+8,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)
  | success => exact (cap.extend [(e.base+addr 0,i0),(e.base+addr 3,i3),(e.base+addr 7,i7),(e.base+addr 10,i10),(e.base+addr 12,i12),(e.base+addr 16,i16),(e.base+addr 19,i19),(e.base+addr 21,i21),(e.base+addr 24,i24),(e.base+addr 28,i28),(e.base+addr 30,i30),(e.base+addr 38,i38),(e.base+addr 41,i41),(e.base+addr 46,i46),(e.base+addr 49,i49),(e.base+addr 51,i51),(e.base+addr 54,i54),(e.base+addr 56,i56),(e.base+addr 60,i60)] [⟨false,addr (a.room+8),8⟩,⟨false,addr (a.room),8⟩]
      (((nil.add (Or.inr (Or.inl ⟨a.room,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))).add (Or.inr (Or.inl ⟨a.room+8,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)

private theorem erase {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (ok : valid a) (fit : need a ≤ a.extent) (n i : Nat) (len : i+n = bytes a)
    (s : Cpu) (h : At e s 119 s.mem) (img : bytesLoaded (imageBytes (shape a)) e.base s.mem)
    (clear : Cleared m a i s.mem.read) (dst : s.regs.get .rdi = addr (base a+i))
    (count : s.regs.get .rcx = addr n) (zero : s.regs.get .rax = 0) :
    Tracks e m a s (wipe e a i n) := by
  have hb := he.bounds
  have hz := sizes a
  induction n generalizing s i with
  | zero =>
    let t := {s with rip := s.rip+2#64}
    have z : s.regs.get .rcx = 0#64 := count
    have st : step i119 s = t := step_iRep_zero s h.live z
    have ac : accessOf i119 s = [] := by simp [accessOf,dataAccesses,z]
    have ht : At e t 121 t.mem :=
      ⟨h.live,by change s.rip + 2#64 = _;rw [h.pc,BitVec.add_assoc];rfl,rfl,h.regs,h.direction,h.fp⟩
    have post : Post m a (t.regs.get .rax).toNat t.mem.read := by
      rw [show t.regs.get .rax = 0 from zero]
      rw [show i = bytes a by omega] at clear
      exact clear.done he ok fit
    exact prepend ha h img (op := i119) rfl (by unfold lengthOf;decide) st.symm rfl rfl rfl ac
      (done he ha 121 rfl (by unfold lengthOf;decide) t ht img post)
  | succ n ih =>
    have nz : s.regs.get .rcx ≠ 0#64 := by rw [count,ne_eq,addr_zero_iff (by omega)];omega
    let t := {s with mem := s.mem.write (s.regs.get .rdi) 0#8
                     regs := ((s.regs.set .rdi (s.regs.get .rdi+1#64)).set .rcx (s.regs.get .rcx-1#64))}
    have st : step i119 s = t := step_iRep_nonzero s h.live nz h.direction zero
    have ac : accessOf i119 s = [⟨true,addr (base a+i),1⟩] := by simp [accessOf,dataAccesses,nz,dst]
    have ht : At e t 119 t.mem := by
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
      rw [← show e.textSize = lantern_db_init.bytes0.size from ha.1.size]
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
    exact prepend ha h img (op := i119) rfl (by unfold lengthOf;decide) st.symm rfl rfl rfl ac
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

private theorem smallEnd (he : Entry m a) (ha : admitted e m a)
    (s122 : Cpu) (H122 : At e s122 122 s122.mem) (img122 : bytesLoaded (imageBytes (shape a)) e.base s122.mem)
    (ok : Post m a 1 s122.mem.read) : Tracks e m a s122 (shortPath e) := by
  let s127 := next (put s122 .rax 1) 5
  have st122 : step i122 s122 = s127 := by
    exact movImmStep s122 .rax 1 H122.live
  have f122 : Link e m a s122 s127 122 i122 [] :=
    link ha (s := s122) H122 img122 rfl (by unfold lengthOf;decide) st122 rfl rfl rfl (rfl)
  have H127 : At e s127 127 s127.mem := by
    refine ⟨H122.live,?_,rfl,?_,H122.direction,H122.fp⟩
    · change s122.rip + addr 5 = _;rw [H122.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H122.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s127 s122 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img127 : bytesLoaded (imageBytes (shape a)) e.base s127.mem := img122
  exact f122 (done he ha 127 rfl (by unfold lengthOf;decide) s127 H127 img127 ok)

private theorem badEnd (he : Entry m a) (ha : admitted e m a)
    (s128 : Cpu) (H128 : At e s128 128 s128.mem) (img128 : bytesLoaded (imageBytes (shape a)) e.base s128.mem)
    (ok : Post m a 4 s128.mem.read) : Tracks e m a s128 (fail e) := by
  let s133 := next (put s128 .rax 4) 5
  have st128 : step i128 s128 = s133 := by
    exact movImmStep s128 .rax 4 H128.live
  have f128 : Link e m a s128 s133 128 i128 [] :=
    link ha (s := s128) H128 img128 rfl (by unfold lengthOf;decide) st128 rfl rfl rfl (rfl)
  have H133 : At e s133 133 s133.mem := by
    refine ⟨H128.live,?_,rfl,?_,H128.direction,H128.fp⟩
    · change s128.rip + addr 5 = _;rw [H128.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H128.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s133 s128 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img133 : bytesLoaded (imageBytes (shape a)) e.base s133.mem := img128
  exact f128 (done he ha 133 rfl (by unfold lengthOf;decide) s133 H133 img133 ok)

private theorem populate101 (he : Entry m a) (ha : admitted e m a)
    (ok : valid a) (fit : need a ≤ a.extent)
    (s101 : Cpu) (H101 : At e s101 101 s101.mem)
    (img101 : bytesLoaded (imageBytes (shape a)) e.base s101.mem)
    (h48 : Filled m a 48 s101.mem.read) (room101 : s101.regs.get .rdi = addr a.room)
    (db101 : s101.regs.get .r9 = addr a.db) (sz101 : s101.regs.get .r8 = addr (need a)) :
    Tracks e m a s101 (prefixPath [(e.base+addr 101,i101),(e.base+addr 105,i105),(e.base+addr 109,i109),(e.base+addr 113,i113),(e.base+addr 117,i117)] [⟨false,addr (a.room+8),8⟩,⟨true,addr (a.db+48),8⟩] (wipe e a 0 (bytes a))) := by
  have hb := he.bounds
  have hz := sizes a
  have ptr101 : s101.regs.get .rdi = addr a.room := room101
  have val101 : s101.mem.readSize .q (addr (a.room+8)) = addr (a.roots) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    exact congrArg addr ((roomRead he (h48.unchanged fit (by decide))).2)
  let s105 := next (put s101 .rcx (addr (a.roots))) 4
  have st101 : step i101 s101 = s105 := by
    refine Eq.trans (getWord s101 H101.live .rdi 8 4) ?_
    change next (put s101 .rcx (s101.mem.readSize .q (s101.regs.get .rdi + addr 8))) _ = _
    rw [ptr101,← BitVec.ofNat_add,val101] <;> rfl
  have f101 : Link e m a s101 s105 101 i101 [⟨false,addr (a.room+8),8⟩] :=
    link ha (s := s101) H101 img101 rfl (by unfold lengthOf;decide) st101 rfl rfl rfl (by
      change [DataAccess.mk false (s101.regs.get .rdi + 0#64 + addr 8) 8] = _
      rw [ptr101,BitVec.add_zero,← BitVec.ofNat_add] <;> rfl)
  have H105 : At e s105 105 s105.mem := by
    refine ⟨H101.live,?_,rfl,?_,H101.direction,H101.fp⟩
    · change s101.rip + addr 4 = _;rw [H101.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H101.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s105 s101 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img105 : bytesLoaded (imageBytes (shape a)) e.base s105.mem := img101
  have sz105 : s105.regs.get .r8 = addr (need a) := sz101
  have db105 : s105.regs.get .r9 = addr a.db := db101
  obtain ⟨image109,w105⟩ := write ha img105 (a.db+48) (a.roots)
    (by unfold Fits;omega) (by omega) (by intro q hq;unfold Within at hq;unfold Writable Within;omega)
  have h56 := h48.write he fit (by decide) (by decide) (by decide) w105
  let s109 := next {s105 with mem := s105.mem.writeSize .q (addr (a.db+48)) (addr (a.roots))} 4
  have st105 : step i105 s105 = s109 := by
    rw [store105 _ H105.live,show s105.regs.get .r9 = addr a.db from db105,← BitVec.ofNat_add] <;> rfl
  have f105 : Link e m a s105 s109 105 i105 [⟨true,addr (a.db+48),8⟩] :=
    link ha (s := s105) H105 img105 rfl (by unfold lengthOf;decide) st105 rfl rfl rfl (by
      change [DataAccess.mk true (s105.regs.get .r9 + 0#64 + addr 48) 8] = _
      rw [show s105.regs.get .r9 = addr a.db from db105,BitVec.add_zero,← BitVec.ofNat_add])
  have H109 : At e s109 109 s109.mem := by
    refine ⟨H105.live,?_,rfl,H105.regs,H105.direction,H105.fp⟩
    change s105.rip + addr 4 = _;rw [H105.pc,BitVec.add_assoc];rfl
  have img109 : bytesLoaded (imageBytes (shape a)) e.base s109.mem := image109
  have sz109 : s109.regs.get .r8 = addr (need a) := sz105
  have db109 : s109.regs.get .r9 = addr a.db := db105
  let s113 := next (put s109 .rdi (addr (base a))) 4
  have st109 : step i109 s109 = s113 := by
    refine Eq.trans (lea s109 H109.live .rdi .r9 (addr 56)) ?_
    rw [show s109.regs.get .r9 = addr a.db from db109,← BitVec.ofNat_add];rfl
  have f109 : Link e m a s109 s113 109 i109 [] :=
    link ha (s := s109) H109 img109 rfl (by unfold lengthOf;decide) st109 rfl rfl rfl (rfl)
  have H113 : At e s113 113 s113.mem := by
    refine ⟨H109.live,?_,rfl,?_,H109.direction,H109.fp⟩
    · change s109.rip + addr 4 = _;rw [H109.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H109.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s113 s109 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img113 : bytesLoaded (imageBytes (shape a)) e.base s113.mem := img109
  have sz113 : s113.regs.get .r8 = addr (need a) := sz109
  let s117 := next (put s113 .rcx (addr (bytes a))) 4
  have st113 : step i113 s113 = s117 := by
    refine Eq.trans (lea s113 H113.live .rcx .r8 (-56)) ?_
    rw [show s113.regs.get .r8 = addr (need a) from sz113,
      show need a = bytes a+56 by omega]
    unfold addr;rw [BitVec.ofNat_add,BitVec.add_assoc];simp <;> rfl
  have f113 : Link e m a s113 s117 113 i113 [] :=
    link ha (s := s113) H113 img113 rfl (by unfold lengthOf;decide) st113 rfl rfl rfl (rfl)
  have H117 : At e s117 117 s117.mem := by
    refine ⟨H113.live,?_,rfl,?_,H113.direction,H113.fp⟩
    · change s113.rip + addr 4 = _;rw [H113.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H113.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s117 s113 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img117 : bytesLoaded (imageBytes (shape a)) e.base s117.mem := img113
  let s119 := next {put s117 .rax 0 with flags := Flags.logic .d 0 (s117.oracle.bits s117.oracle.cursor) s117.flags, oracle := { s117.oracle with cursor := s117.oracle.cursor + 1 }} 2
  have st117 : step i117 s117 = s119 := by
    exact successStep s117 H117.live
  have f117 : Link e m a s117 s119 117 i117 [] :=
    link ha (s := s117) H117 img117 rfl (by unfold lengthOf;decide) st117 rfl rfl rfl (rfl)
  have H119 : At e s119 119 s119.mem := by
    refine ⟨H117.live,?_,rfl,?_,H117.direction,H117.fp⟩
    · change s117.rip + addr 2 = _;rw [H117.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H117.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s119 s117 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img119 : bytesLoaded (imageBytes (shape a)) e.base s119.mem := img117
  have run := erase he ha ok fit (bytes a) 0 (by omega) s119 H119 img119 (h56.ready he) rfl rfl rfl
  exact f101 (f105 (f109 (f113 (f117 (run)))))

private theorem populate86 (he : Entry m a) (ha : admitted e m a)
    (ok : valid a) (fit : need a ≤ a.extent)
    (s86 : Cpu) (H86 : At e s86 86 s86.mem)
    (img86 : bytesLoaded (imageBytes (shape a)) e.base s86.mem)
    (h32 : Filled m a 32 s86.mem.read) (room86 : s86.regs.get .rdi = addr a.room)
    (db86 : s86.regs.get .r9 = addr a.db) (sz86 : s86.regs.get .r8 = addr (need a)) (part86 : s86.regs.get .rax = addr (a.slots*104)) :
    Tracks e m a s86 (prefixPath [(e.base+addr 86,i86),(e.base+addr 89,i89),(e.base+addr 93,i93),(e.base+addr 97,i97),(e.base+addr 101,i101),(e.base+addr 105,i105),(e.base+addr 109,i109),(e.base+addr 113,i113),(e.base+addr 117,i117)] [⟨false,addr (a.room),8⟩,⟨true,addr (a.db+32),8⟩,⟨true,addr (a.db+40),8⟩,⟨false,addr (a.room+8),8⟩,⟨true,addr (a.db+48),8⟩] (wipe e a 0 (bytes a))) := by
  have hb := he.bounds
  have hz := sizes a
  have ptr86 : s86.regs.get .rdi = addr a.room := room86
  have val86 : s86.mem.readSize .q (addr (a.room+0)) = addr (a.slots) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    exact congrArg addr ((roomRead he (h32.unchanged fit (by decide))).1)
  let s89 := next (put s86 .rcx (addr (a.slots))) 3
  have st86 : step i86 s86 = s89 := by
    refine Eq.trans (getWord s86 H86.live .rdi 0 3) ?_
    change next (put s86 .rcx (s86.mem.readSize .q (s86.regs.get .rdi + addr 0))) _ = _
    rw [ptr86,← BitVec.ofNat_add,val86] <;> rfl
  have f86 : Link e m a s86 s89 86 i86 [⟨false,addr (a.room),8⟩] :=
    link ha (s := s86) H86 img86 rfl (by unfold lengthOf;decide) st86 rfl rfl rfl (by
      change [DataAccess.mk false (s86.regs.get .rdi + 0#64 + addr 0) 8] = _
      rw [ptr86,BitVec.add_zero,← BitVec.ofNat_add] <;> rfl)
  have H89 : At e s89 89 s89.mem := by
    refine ⟨H86.live,?_,rfl,?_,H86.direction,H86.fp⟩
    · change s86.rip + addr 3 = _;rw [H86.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H86.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s89 s86 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img89 : bytesLoaded (imageBytes (shape a)) e.base s89.mem := img86
  have part89 : s89.regs.get .rax = addr (a.slots*104) := part86
  have sz89 : s89.regs.get .r8 = addr (need a) := sz86
  have room89 : s89.regs.get .rdi = addr a.room := room86
  have db89 : s89.regs.get .r9 = addr a.db := db86
  obtain ⟨image93,w89⟩ := write ha img89 (a.db+32) (a.slots)
    (by unfold Fits;omega) (by omega) (by intro q hq;unfold Within at hq;unfold Writable Within;omega)
  have h40 := h32.write he fit (by decide) (by decide) (by decide) w89
  let s93 := next {s89 with mem := s89.mem.writeSize .q (addr (a.db+32)) (addr (a.slots))} 4
  have st89 : step i89 s89 = s93 := by
    rw [store89 _ H89.live,show s89.regs.get .r9 = addr a.db from db89,← BitVec.ofNat_add] <;> rfl
  have f89 : Link e m a s89 s93 89 i89 [⟨true,addr (a.db+32),8⟩] :=
    link ha (s := s89) H89 img89 rfl (by unfold lengthOf;decide) st89 rfl rfl rfl (by
      change [DataAccess.mk true (s89.regs.get .r9 + 0#64 + addr 32) 8] = _
      rw [show s89.regs.get .r9 = addr a.db from db89,BitVec.add_zero,← BitVec.ofNat_add])
  have H93 : At e s93 93 s93.mem := by
    refine ⟨H89.live,?_,rfl,H89.regs,H89.direction,H89.fp⟩
    change s89.rip + addr 4 = _;rw [H89.pc,BitVec.add_assoc];rfl
  have img93 : bytesLoaded (imageBytes (shape a)) e.base s93.mem := image93
  have part93 : s93.regs.get .rax = addr (a.slots*104) := part89
  have sz93 : s93.regs.get .r8 = addr (need a) := sz89
  have room93 : s93.regs.get .rdi = addr a.room := room89
  have db93 : s93.regs.get .r9 = addr a.db := db89
  let s97 := next {put s93 .rax (addr (rootAt a)) with flags := Flags.add .q (addr (a.slots*104)) 64 s93.flags} 4
  have st93 : step i93 s93 = s97 := by
    rw [addHeader _ H93.live]
    change next {put s93 .rax (s93.regs.get .rax+addr 64) with flags := _} _ = _
    rw [show s93.regs.get .rax = addr (a.slots*104) from part93,← BitVec.ofNat_add] <;> rfl
  have f93 : Link e m a s93 s97 93 i93 [] :=
    link ha (s := s93) H93 img93 rfl (by unfold lengthOf;decide) st93 rfl rfl rfl (rfl)
  have H97 : At e s97 97 s97.mem := by
    refine ⟨H93.live,?_,rfl,?_,H93.direction,H93.fp⟩
    · change s93.rip + addr 4 = _;rw [H93.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H93.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s97 s93 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img97 : bytesLoaded (imageBytes (shape a)) e.base s97.mem := img93
  have sz97 : s97.regs.get .r8 = addr (need a) := sz93
  have room97 : s97.regs.get .rdi = addr a.room := room93
  have db97 : s97.regs.get .r9 = addr a.db := db93
  obtain ⟨image101,w97⟩ := write ha img97 (a.db+40) (rootAt a)
    (by unfold Fits;omega) (by omega) (by intro q hq;unfold Within at hq;unfold Writable Within;omega)
  have h48 := h40.write he fit (by decide) (by decide) (by decide) w97
  let s101 := next {s97 with mem := s97.mem.writeSize .q (addr (a.db+40)) (addr (rootAt a))} 4
  have st97 : step i97 s97 = s101 := by
    rw [store97 _ H97.live,show s97.regs.get .r9 = addr a.db from db97,← BitVec.ofNat_add] <;> rfl
  have f97 : Link e m a s97 s101 97 i97 [⟨true,addr (a.db+40),8⟩] :=
    link ha (s := s97) H97 img97 rfl (by unfold lengthOf;decide) st97 rfl rfl rfl (by
      change [DataAccess.mk true (s97.regs.get .r9 + 0#64 + addr 40) 8] = _
      rw [show s97.regs.get .r9 = addr a.db from db97,BitVec.add_zero,← BitVec.ofNat_add])
  have H101 : At e s101 101 s101.mem := by
    refine ⟨H97.live,?_,rfl,H97.regs,H97.direction,H97.fp⟩
    change s97.rip + addr 4 = _;rw [H97.pc,BitVec.add_assoc];rfl
  have img101 : bytesLoaded (imageBytes (shape a)) e.base s101.mem := image101
  have sz101 : s101.regs.get .r8 = addr (need a) := sz97
  have room101 : s101.regs.get .rdi = addr a.room := room97
  have db101 : s101.regs.get .r9 = addr a.db := db97
  exact f86 (f89 (f93 (f97 (populate101 he ha ok fit s101 H101 img101 h48 room101 db101 sz101))))

private theorem populate (he : Entry m a) (ha : admitted e m a)
    (ok : valid a) (fit : need a ≤ a.extent)
    (s67 : Cpu) (H67 : At e s67 67 s67.mem) (img67 : bytesLoaded (imageBytes (shape a)) e.base s67.mem)
    (mem : s67.mem.read = m) (room : s67.regs.get .rdi = addr a.room)
    (slot : s67.regs.get .rsi = addr a.slot) (db : s67.regs.get .r9 = addr a.db)
    (sz : s67.regs.get .r8 = addr (need a)) (part : s67.regs.get .rax = addr (a.slots*104)) :
    Tracks e m a s67 (success e a) := by
  have hb := he.bounds
  have hz := sizes a
  have db67 := db
  have room67 := room
  have sz67 := sz
  have part67 := part
  have h8 : Filled m a 8 s67.mem.read := by rw [mem];exact DbInit.initial m a
  have ptr67 : s67.regs.get .rsi = addr a.slot := slot
  have val67 : s67.mem.readSize .q (addr (a.slot+0)) = addr (a.first) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    exact congrArg addr (by rw [mem];exact he.firstEq)
  let s70 := next (put s67 .rcx (addr (a.first))) 3
  have st67 : step i67 s67 = s70 := by
    refine Eq.trans (getWord s67 H67.live .rsi 0 3) ?_
    change next (put s67 .rcx (s67.mem.readSize .q (s67.regs.get .rsi + addr 0))) _ = _
    rw [ptr67,← BitVec.ofNat_add,val67] <;> rfl
  have f67 : Link e m a s67 s70 67 i67 [⟨false,addr (a.slot),8⟩] :=
    link ha (s := s67) H67 img67 rfl (by unfold lengthOf;decide) st67 rfl rfl rfl (by
      change [DataAccess.mk false (s67.regs.get .rsi + 0#64 + addr 0) 8] = _
      rw [ptr67,BitVec.add_zero,← BitVec.ofNat_add] <;> rfl)
  have H70 : At e s70 70 s70.mem := by
    refine ⟨H67.live,?_,rfl,?_,H67.direction,H67.fp⟩
    · change s67.rip + addr 3 = _;rw [H67.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H67.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s70 s67 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img70 : bytesLoaded (imageBytes (shape a)) e.base s70.mem := img67
  have part70 : s70.regs.get .rax = addr (a.slots*104) := part67
  have sz70 : s70.regs.get .r8 = addr (need a) := sz67
  have room70 : s70.regs.get .rdi = addr a.room := room67
  have db70 : s70.regs.get .r9 = addr a.db := db67
  obtain ⟨image74,w70⟩ := write ha img70 (a.db+8) (a.first)
    (by unfold Fits;omega) (by omega) (by intro q hq;unfold Within at hq;unfold Writable Within;omega)
  have h16 := h8.write he fit (by decide) (by decide) (by decide) w70
  let s74 := next {s70 with mem := s70.mem.writeSize .q (addr (a.db+8)) (addr (a.first))} 4
  have st70 : step i70 s70 = s74 := by
    rw [store70 _ H70.live,show s70.regs.get .r9 = addr a.db from db70,← BitVec.ofNat_add] <;> rfl
  have f70 : Link e m a s70 s74 70 i70 [⟨true,addr (a.db+8),8⟩] :=
    link ha (s := s70) H70 img70 rfl (by unfold lengthOf;decide) st70 rfl rfl rfl (by
      change [DataAccess.mk true (s70.regs.get .r9 + 0#64 + addr 8) 8] = _
      rw [show s70.regs.get .r9 = addr a.db from db70,BitVec.add_zero,← BitVec.ofNat_add])
  have H74 : At e s74 74 s74.mem := by
    refine ⟨H70.live,?_,rfl,H70.regs,H70.direction,H70.fp⟩
    change s70.rip + addr 4 = _;rw [H70.pc,BitVec.add_assoc];rfl
  have img74 : bytesLoaded (imageBytes (shape a)) e.base s74.mem := image74
  have part74 : s74.regs.get .rax = addr (a.slots*104) := part70
  have sz74 : s74.regs.get .r8 = addr (need a) := sz70
  have room74 : s74.regs.get .rdi = addr a.room := room70
  have db74 : s74.regs.get .r9 = addr a.db := db70
  obtain ⟨image78,w74⟩ := write ha img74 (a.db+16) (a.first)
    (by unfold Fits;omega) (by omega) (by intro q hq;unfold Within at hq;unfold Writable Within;omega)
  have h24 := h16.write he fit (by decide) (by decide) (by decide) w74
  let s78 := next {s74 with mem := s74.mem.writeSize .q (addr (a.db+16)) (addr (a.first))} 4
  have st74 : step i74 s74 = s78 := by
    rw [store74 _ H74.live,show s74.regs.get .r9 = addr a.db from db74,← BitVec.ofNat_add] <;> rfl
  have f74 : Link e m a s74 s78 74 i74 [⟨true,addr (a.db+16),8⟩] :=
    link ha (s := s74) H74 img74 rfl (by unfold lengthOf;decide) st74 rfl rfl rfl (by
      change [DataAccess.mk true (s74.regs.get .r9 + 0#64 + addr 16) 8] = _
      rw [show s74.regs.get .r9 = addr a.db from db74,BitVec.add_zero,← BitVec.ofNat_add])
  have H78 : At e s78 78 s78.mem := by
    refine ⟨H74.live,?_,rfl,H74.regs,H74.direction,H74.fp⟩
    change s74.rip + addr 4 = _;rw [H74.pc,BitVec.add_assoc];rfl
  have img78 : bytesLoaded (imageBytes (shape a)) e.base s78.mem := image78
  have part78 : s78.regs.get .rax = addr (a.slots*104) := part74
  have sz78 : s78.regs.get .r8 = addr (need a) := sz74
  have room78 : s78.regs.get .rdi = addr a.room := room74
  have db78 : s78.regs.get .r9 = addr a.db := db74
  obtain ⟨image86,w78⟩ := write ha img78 (a.db+24) (64)
    (by unfold Fits;omega) (by omega) (by intro q hq;unfold Within at hq;unfold Writable Within;omega)
  have h32 := h24.write he fit (by decide) (by decide) (by decide) w78
  let s86 := next {s78 with mem := s78.mem.writeSize .q (addr (a.db+24)) (addr (64))} 8
  have st78 : step i78 s78 = s86 := by
    rw [store78 _ H78.live,show s78.regs.get .r9 = addr a.db from db78,← BitVec.ofNat_add] <;> rfl
  have f78 : Link e m a s78 s86 78 i78 [⟨true,addr (a.db+24),8⟩] :=
    link ha (s := s78) H78 img78 rfl (by unfold lengthOf;decide) st78 rfl rfl rfl (by
      change [DataAccess.mk true (s78.regs.get .r9 + 0#64 + addr 24) 8] = _
      rw [show s78.regs.get .r9 = addr a.db from db78,BitVec.add_zero,← BitVec.ofNat_add])
  have H86 : At e s86 86 s86.mem := by
    refine ⟨H78.live,?_,rfl,H78.regs,H78.direction,H78.fp⟩
    change s78.rip + addr 8 = _;rw [H78.pc,BitVec.add_assoc];rfl
  have img86 : bytesLoaded (imageBytes (shape a)) e.base s86.mem := image86
  have part86 : s86.regs.get .rax = addr (a.slots*104) := part78
  have sz86 : s86.regs.get .r8 = addr (need a) := sz78
  have room86 : s86.regs.get .rdi = addr a.room := room78
  have db86 : s86.regs.get .r9 = addr a.db := db78
  exact f67 (f70 (f74 (f78 (populate86 he ha ok fit s86 H86 img86 h32 room86 db86 sz86 part86))))


private theorem branchStep {s : Cpu} {off d dst : Nat} (c : Cc) (e : Env)
    (hpc : s.rip = e.base + addr off) (h : Live s)
    (hc : canonical (e.base + addr dst) = true) (hd : off + 2 + d = dst) (take : Bool)
    (htake : c.eval s.flags = take) :
    step ⟨.jcc c (addr d), 2⟩ s =
      { s with rip := e.base + addr (if take then dst else off + 2) } := by
  have hdest : s.rip + addr 2 + addr d = e.base + addr dst := by
    rw [hpc, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← Nat.add_assoc, hd]
  rw [step_jcc c (addr d) h (fun _ => by rwa [hdest]), htake]
  cases take
  · simp [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
  · simpa using hdest


private theorem capacityCheck (he : Entry m a) (ha : admitted e m a)
    (ok : valid a) (s62 : Cpu) (H62 : At e s62 62 s62.mem)
    (img62 : bytesLoaded (imageBytes (shape a)) e.base s62.mem)
    (mem : s62.mem.read = m) (room : s62.regs.get .rdi = addr a.room)
    (slot : s62.regs.get .rsi = addr a.slot) (db : s62.regs.get .r9 = addr a.db)
    (sz : s62.regs.get .r8 = addr (need a)) (part : s62.regs.get .rax = addr (a.slots*104)) :
    Tracks e m a s62 (check e a) := by
  have hb := he.bounds
  have hn : need a < 2^64 := ok.2
  have v : s62.mem.readSize .q (addr a.db) = addr a.extent := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    rw [mem,he.sizeEq]
  let s65 := next {s62 with flags := Flags.sub .q (addr a.extent) (addr (need a)) s62.flags} 3
  have st62 : step i62 s62 = s65 := by
    rw [compare s62 H62.live,db,sz,v]
  have f62 : Link e m a s62 s65 62 i62 [⟨false,addr (a.db),8⟩] :=
    link ha (s := s62) H62 img62 rfl (by unfold lengthOf;decide) st62 rfl rfl rfl (by
      change [DataAccess.mk false (s62.regs.get .r9 + 0#64 + 0#64) 8] = _
      rw [db,BitVec.add_zero,BitVec.add_zero])
  have H65 : At e s65 65 s65.mem := by
    refine ⟨H62.live,?_,rfl,?_,H62.direction,H62.fp⟩
    · change s62.rip + addr 3 = _;rw [H62.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H62.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s65 s62 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img65 : bytesLoaded (imageBytes (shape a)) e.base s65.mem := img62
  have flag65 : Cc.eval .b s65.flags = decide (a.extent < need a) := by
    change Cc.eval .b (Flags.sub .q (addr a.extent) (addr (need a)) _) = _
    rw [below,addr_exact hn,addr_exact (by omega : a.extent < 2^64)]
  let s67 := {s65 with rip := e.base + addr (if decide (a.extent < need a) then 122 else 67)}
  have st65 : step i65 s65 = s67 :=
    branchStep (off := 65) (d := 55) (dst := 122) .b e H65.pc H65.live
      (bytesLoaded_canonical_at img65 122 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag65
  have f65 : Link e m a s65 s67 65 i65 [] :=
    link ha (s := s65) H65 img65 rfl (by unfold lengthOf;decide) st65 rfl rfl rfl (rfl)
  have img67 : bytesLoaded (imageBytes (shape a)) e.base s67.mem := img65
  by_cases bad65 : a.extent < need a
  · have h : At e s67 122 s67.mem :=
      ⟨H65.live,by unfold s67;simp [bad65],rfl,H65.regs,H65.direction,H65.fp⟩
    have post : Post m a 1 s67.mem.read := by
      change Post m a 1 s62.mem.read;rw [mem];exact tooSmall he ok bad65
    have last := smallEnd he ha s67 h img67 post
    unfold check;rw [ite_eq_left bad65]
    exact f62 (f65 (last))
  have H67 : At e s67 67 s67.mem :=
    ⟨H65.live,by unfold s67;simp [bad65],rfl,H65.regs,H65.direction,H65.fp⟩
  have last := populate he ha ok (by omega) s67 H67 img67 mem room slot db sz part
  unfold check;rw [ite_eq_right bad65]
  exact f62 (f65 (last))
def route30 (e : Env) (a : Args) : Exit → Path
  | .slotOverflow => prefixPath [(e.base+addr 30,i30),(e.base+addr 38,i38),(e.base+addr 41,i41),(e.base+addr 46,i46),(e.base+addr 49,i49)] [⟨false,addr (a.room),8⟩] (fail e)
  | .partsOverflow => prefixPath [(e.base+addr 30,i30),(e.base+addr 38,i38),(e.base+addr 41,i41),(e.base+addr 46,i46),(e.base+addr 49,i49),(e.base+addr 51,i51),(e.base+addr 54,i54)] [⟨false,addr (a.room),8⟩] (fail e)
  | .fixedOverflow => prefixPath [(e.base+addr 30,i30),(e.base+addr 38,i38),(e.base+addr 41,i41),(e.base+addr 46,i46),(e.base+addr 49,i49),(e.base+addr 51,i51),(e.base+addr 54,i54),(e.base+addr 56,i56),(e.base+addr 60,i60)] [⟨false,addr (a.room),8⟩] (fail e)
  | _ => prefixPath [(e.base+addr 30,i30),(e.base+addr 38,i38),(e.base+addr 41,i41),(e.base+addr 46,i46),(e.base+addr 49,i49),(e.base+addr 51,i51),(e.base+addr 54,i54),(e.base+addr 56,i56),(e.base+addr 60,i60)] [⟨false,addr (a.room),8⟩] (check e a)

def route51 (e : Env) (a : Args) : Exit → Path
  | .partsOverflow => prefixPath [(e.base+addr 51,i51),(e.base+addr 54,i54)] [] (fail e)
  | .fixedOverflow => prefixPath [(e.base+addr 51,i51),(e.base+addr 54,i54),(e.base+addr 56,i56),(e.base+addr 60,i60)] [] (fail e)
  | _ => prefixPath [(e.base+addr 51,i51),(e.base+addr 54,i54),(e.base+addr 56,i56),(e.base+addr 60,i60)] [] (check e a)

private theorem size51 (he : Entry m a) (ha : admitted e m a)
    (s51 : Cpu) (H51 : At e s51 51 s51.mem)
    (img51 : bytesLoaded (imageBytes (shape a)) e.base s51.mem)
    (mem : s51.mem.read = m) (room : s51.regs.get .rdi = addr a.room)
    (slot : s51.regs.get .rsi = addr a.slot) (db : s51.regs.get .r9 = addr a.db)
    (root : s51.regs.get .r8 = addr (a.roots*8)) (part : s51.regs.get .rax = addr (a.slots*104))
    (bad10 : ¬(a.roots = 0))
    (bad19 : ¬(¬a.roots.isPowerOfTwo))
    (bad28 : ¬(2^64 ≤ a.roots*8))
    (bad49 : ¬(2^64 ≤ a.slots*104))
    : Tracks e m a s51 (route51 e a (exitFor a.slots a.roots)) := by
  have hb := he.bounds
  have hs : a.slots < 2^64 := by omega
  have hr : a.roots < 2^64 := by omega
  let s54 := next {put s51 .r8 (addr (a.roots*8+a.slots*104)) with flags := Flags.add .q (addr (a.roots*8)) (addr (a.slots*104)) s51.flags} 3
  have st51 : step i51 s51 = s54 := by
    rw [addPartsStep s51 H51.live,root,part,← BitVec.ofNat_add]
  have f51 : Link e m a s51 s54 51 i51 [] :=
    link ha (s := s51) H51 img51 rfl (by unfold lengthOf;decide) st51 rfl rfl rfl (rfl)
  have H54 : At e s54 54 s54.mem := by
    refine ⟨H51.live,?_,rfl,?_,H51.direction,H51.fp⟩
    · change s51.rip + addr 3 = _;rw [H51.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H51.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s54 s51 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img54 : bytesLoaded (imageBytes (shape a)) e.base s54.mem := img51
  have flag54 : Cc.eval .b s54.flags = decide (2^64 ≤ a.roots*8+a.slots*104) := by
    change (Flags.add .q (addr (a.roots*8)) (addr (a.slots*104)) _).cf = _
    exact addCarryFlag (Nat.lt_of_not_ge bad28) (Nat.lt_of_not_ge bad49) _
  let s56 := {s54 with rip := e.base + addr (if decide (2^64 ≤ a.roots*8+a.slots*104) then 128 else 56)}
  have st54 : step i54 s54 = s56 :=
    branchStep (off := 54) (d := 72) (dst := 128) .b e H54.pc H54.live
      (bytesLoaded_canonical_at img54 128 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag54
  have f54 : Link e m a s54 s56 54 i54 [] :=
    link ha (s := s54) H54 img54 rfl (by unfold lengthOf;decide) st54 rfl rfl rfl (rfl)
  have img56 : bytesLoaded (imageBytes (shape a)) e.base s56.mem := img54
  by_cases bad54 : 2^64 ≤ a.roots*8+a.slots*104
  · have h : At e s56 128 s56.mem :=
      ⟨H54.live,by unfold s56;simp [bad54],rfl,H54.regs,H54.direction,H54.fp⟩
    have ex : exitFor a.slots a.roots = .partsOverflow := by
      simp [exitFor,bad10,bad19,bad28,bad49,bad54]
    have invalid : ¬valid a := by
      intro ok
      have ht := (exitSuccess_iff _ _).2 ok
      rw [ex] at ht
      contradiction
    have post : Post m a 4 s56.mem.read := by
      change Post m a 4 s51.mem.read;rw [mem];exact overflow he invalid
    have last := badEnd he ha s56 h img56 post
    rw [ex]
    exact f51 (f54 (last))
  have H56 : At e s56 56 s56.mem :=
    ⟨H54.live,by unfold s56;simp [bad54],rfl,H54.regs,H54.direction,H54.fp⟩
  let s60 := next {put s56 .r8 (addr (need a)) with flags := Flags.add .q (addr (a.roots*8+a.slots*104)) (addr 64) s56.flags} 4
  have st56 : step i56 s56 = s60 := by
    rw [addFixedStep s56 H56.live]
    change next {put s56 .r8 (addr (a.roots*8+a.slots*104)+addr 64) with flags := _} 4 = _
    rw [← BitVec.ofNat_add];rfl
  have f56 : Link e m a s56 s60 56 i56 [] :=
    link ha (s := s56) H56 img56 rfl (by unfold lengthOf;decide) st56 rfl rfl rfl (rfl)
  have H60 : At e s60 60 s60.mem := by
    refine ⟨H56.live,?_,rfl,?_,H56.direction,H56.fp⟩
    · change s56.rip + addr 4 = _;rw [H56.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H56.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s60 s56 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img60 : bytesLoaded (imageBytes (shape a)) e.base s60.mem := img56
  have flag60 : Cc.eval .b s60.flags = decide (2^64 ≤ DbSize.exactSize a.slots a.roots) := by
    change (Flags.add .q (addr (a.roots*8+a.slots*104)) (addr 64) _).cf = _
    exact addCarryFlag (Nat.lt_of_not_ge bad54) (by decide : 64 < 2^64) _
  let s62 := {s60 with rip := e.base + addr (if decide (2^64 ≤ DbSize.exactSize a.slots a.roots) then 128 else 62)}
  have st60 : step i60 s60 = s62 :=
    branchStep (off := 60) (d := 66) (dst := 128) .b e H60.pc H60.live
      (bytesLoaded_canonical_at img60 128 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag60
  have f60 : Link e m a s60 s62 60 i60 [] :=
    link ha (s := s60) H60 img60 rfl (by unfold lengthOf;decide) st60 rfl rfl rfl (rfl)
  have img62 : bytesLoaded (imageBytes (shape a)) e.base s62.mem := img60
  by_cases bad60 : 2^64 ≤ DbSize.exactSize a.slots a.roots
  · have h : At e s62 128 s62.mem :=
      ⟨H60.live,by unfold s62;simp [bad60],rfl,H60.regs,H60.direction,H60.fp⟩
    have ex : exitFor a.slots a.roots = .fixedOverflow := by
      simp [exitFor,bad10,bad19,bad28,bad49,bad54,bad60]
    have invalid : ¬valid a := by
      intro ok
      have ht := (exitSuccess_iff _ _).2 ok
      rw [ex] at ht
      contradiction
    have post : Post m a 4 s62.mem.read := by
      change Post m a 4 s51.mem.read;rw [mem];exact overflow he invalid
    have last := badEnd he ha s62 h img62 post
    rw [ex]
    exact f51 (f54 (f56 (f60 (last))))
  have H62 : At e s62 62 s62.mem :=
    ⟨H60.live,by unfold s62;simp [bad60],rfl,H60.regs,H60.direction,H60.fp⟩
  have ex : exitFor a.slots a.roots = .success := by
    simp [exitFor,bad10,bad19,bad28,bad49,bad54,bad60]
  have last := capacityCheck he ha ((exitSuccess_iff _ _).1 ex) s62 H62 img62 mem room slot db rfl part
  rw [ex]
  exact f51 (f54 (f56 (f60 (last))))

private theorem size30 (he : Entry m a) (ha : admitted e m a)
    (s30 : Cpu) (H30 : At e s30 30 s30.mem)
    (img30 : bytesLoaded (imageBytes (shape a)) e.base s30.mem)
    (mem : s30.mem.read = m) (room : s30.regs.get .rdi = addr a.room)
    (slot : s30.regs.get .rsi = addr a.slot) (db : s30.regs.get .r9 = addr a.db)
    (root : s30.regs.get .rax = addr a.roots)
    (bad10 : ¬(a.roots = 0))
    (bad19 : ¬(¬a.roots.isPowerOfTwo))
    (bad28 : ¬(2^64 ≤ a.roots*8))
    : Tracks e m a s30 (route30 e a (exitFor a.slots a.roots)) := by
  have hb := he.bounds
  have hs : a.slots < 2^64 := by omega
  have hr : a.roots < 2^64 := by omega
  let s38 := next (put s30 .r8 (addr (a.roots*8))) 8
  have st30 : step i30 s30 = s38 := by
    rw [rootBytesStep s30 H30.live,root]
    change next (put s30 .r8 (addr a.roots*addr 8)) 8 = _
    rw [← BitVec.ofNat_mul]
  have f30 : Link e m a s30 s38 30 i30 [] :=
    link ha (s := s30) H30 img30 rfl (by unfold lengthOf;decide) st30 rfl rfl rfl (rfl)
  have H38 : At e s38 38 s38.mem := by
    refine ⟨H30.live,?_,rfl,?_,H30.direction,H30.fp⟩
    · change s30.rip + addr 8 = _;rw [H30.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H30.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s38 s30 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img38 : bytesLoaded (imageBytes (shape a)) e.base s38.mem := img30
  have ptr38 : s38.regs.get .rdi = addr a.room := room
  have val38 : s38.mem.readSize .q (addr (a.room+0)) = addr (a.slots) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    exact congrArg addr (by change u64At s30.mem.read a.room = _;rw [mem,he.slotsEq])
  let s41 := next (put s38 .rax (addr (a.slots))) 3
  have st38 : step i38 s38 = s41 := by
    refine Eq.trans (movMemStep s38 0 3 H38.live) ?_
    change next (put s38 .rax (s38.mem.readSize .q (s38.regs.get .rdi + addr 0))) _ = _
    rw [ptr38,← BitVec.ofNat_add,val38] <;> rfl
  have f38 : Link e m a s38 s41 38 i38 [⟨false,addr (a.room),8⟩] :=
    link ha (s := s38) H38 img38 rfl (by unfold lengthOf;decide) st38 rfl rfl rfl (by
      change [DataAccess.mk false (s38.regs.get .rdi + 0#64 + addr 0) 8] = _
      rw [ptr38,BitVec.add_zero,← BitVec.ofNat_add] <;> rfl)
  have H41 : At e s41 41 s41.mem := by
    refine ⟨H38.live,?_,rfl,?_,H38.direction,H38.fp⟩
    · change s38.rip + addr 3 = _;rw [H38.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H38.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s41 s38 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img41 : bytesLoaded (imageBytes (shape a)) e.base s41.mem := img38
  let s46 := next (put s41 .rcx 104) 5
  have st41 : step i41 s41 = s46 := by
    exact movImmStep s41 .rcx 104 H41.live
  have f41 : Link e m a s41 s46 41 i41 [] :=
    link ha (s := s41) H41 img41 rfl (by unfold lengthOf;decide) st41 rfl rfl rfl (rfl)
  have H46 : At e s46 46 s46.mem := by
    refine ⟨H41.live,?_,rfl,?_,H41.direction,H41.fp⟩
    · change s41.rip + addr 5 = _;rw [H41.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H41.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s46 s41 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img46 : bytesLoaded (imageBytes (shape a)) e.base s46.mem := img41
  let s49 := next { put (put s46 .rax (addr (a.slots * 104))) .rdx
      (Value.mulPair .q (addr a.slots) 104).2 with
    flags := Flags.mulFlags (decide (2 ^ 64 ≤ a.slots * 104))
      (s46.oracle.bits s46.oracle.cursor) (s46.oracle.bits (s46.oracle.cursor + 1))
      (s46.oracle.bits (s46.oracle.cursor + 2)) (s46.oracle.bits (s46.oracle.cursor + 3)) s46.flags
    oracle := { s46.oracle with cursor := s46.oracle.cursor + 4 } } 3
  have st46 : step i46 s46 = s49 := by
    rw [mulSlotsStep s46 H46.live]
    change next { put (put s46 .rax (Value.mulPair .q (addr a.slots) 104).1) .rdx
      (Value.mulPair .q (addr a.slots) 104).2 with
      flags := Flags.mulFlags (Value.mulOverflow .q (addr a.slots) 104) _ _ _ _ _
      oracle := _ } 3 = _
    rw [mulLow hs,mulCarry hs]
  have f46 : Link e m a s46 s49 46 i46 [] :=
    link ha (s := s46) H46 img46 rfl (by unfold lengthOf;decide) st46 rfl rfl rfl (rfl)
  have H49 : At e s49 49 s49.mem := by
    refine ⟨H46.live,?_,rfl,?_,H46.direction,H46.fp⟩
    · change s46.rip + addr 3 = _;rw [H46.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H46.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s49 s46 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img49 : bytesLoaded (imageBytes (shape a)) e.base s49.mem := img46
  have flag49 : Cc.eval .b s49.flags = decide (2^64 ≤ a.slots*104) := by
    rfl
  let s51 := {s49 with rip := e.base + addr (if decide (2^64 ≤ a.slots*104) then 128 else 51)}
  have st49 : step i49 s49 = s51 :=
    branchStep (off := 49) (d := 77) (dst := 128) .b e H49.pc H49.live
      (bytesLoaded_canonical_at img49 128 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag49
  have f49 : Link e m a s49 s51 49 i49 [] :=
    link ha (s := s49) H49 img49 rfl (by unfold lengthOf;decide) st49 rfl rfl rfl (rfl)
  have img51 : bytesLoaded (imageBytes (shape a)) e.base s51.mem := img49
  by_cases bad49 : 2^64 ≤ a.slots*104
  · have h : At e s51 128 s51.mem :=
      ⟨H49.live,by unfold s51;simp [bad49],rfl,H49.regs,H49.direction,H49.fp⟩
    have ex : exitFor a.slots a.roots = .slotOverflow := by
      simp [exitFor,bad10,bad19,bad28,bad49]
    have invalid : ¬valid a := by
      intro ok
      have ht := (exitSuccess_iff _ _).2 ok
      rw [ex] at ht
      contradiction
    have post : Post m a 4 s51.mem.read := by
      change Post m a 4 s30.mem.read;rw [mem];exact overflow he invalid
    have last := badEnd he ha s51 h img51 post
    rw [ex]
    exact f30 (f38 (f41 (f46 (f49 (last)))))
  have H51 : At e s51 51 s51.mem :=
    ⟨H49.live,by unfold s51;simp [bad49],rfl,H49.regs,H49.direction,H49.fp⟩
  have last := size51 he ha s51 H51 img51 mem room slot db rfl rfl bad10 bad19 bad28 bad49
  generalize hx : exitFor a.slots a.roots = x at last ⊢
  cases x with
  | zeroRoots =>
    simp [exitFor,bad10,bad19,bad28,bad49] at hx
    repeat (first | contradiction | split at hx)
  | invalidRoots =>
    simp [exitFor,bad10,bad19,bad28,bad49] at hx
    repeat (first | contradiction | split at hx)
  | rootOverflow =>
    simp [exitFor,bad10,bad19,bad28,bad49] at hx
    repeat (first | contradiction | split at hx)
  | slotOverflow =>
    simp [exitFor,bad10,bad19,bad28,bad49] at hx
    repeat (first | contradiction | split at hx)
  | partsOverflow => exact f30 (f38 (f41 (f46 (f49 (last)))))
  | fixedOverflow => exact f30 (f38 (f41 (f46 (f49 (last)))))
  | success => exact f30 (f38 (f41 (f46 (f49 (last)))))

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  change Tracks e m a e.cpu (itinerary e a)
  let s0 := e.cpu
  have H0 : At e s0 0 s0.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  have img0 := loaded ha H0
  have mem : s0.mem.read = m := funext ha.2.memory
  have room : s0.regs.get .rdi = addr a.room := ha.2.argValues 0 (by simp [argsList])
  have slot : s0.regs.get .rsi = addr a.slot := ha.2.argValues 1 (by simp [argsList])
  have db : s0.regs.get .rdx = addr a.db := ha.2.argValues 2 (by simp [argsList])
  have hb := he.bounds
  have hr : a.roots < 2^64 := by omega
  let rootsWord := addr a.roots
  let s3 := next (put s0 .r9 (s0.regs.get .rdx)) 3
  have st0 : step i0 s0 = s3 := by
    exact saveDb s0 H0.live
  have f0 : Link e m a s0 s3 0 i0 [] :=
    link ha (s := s0) H0 img0 rfl (by unfold lengthOf;decide) st0 rfl rfl rfl (rfl)
  have H3 : At e s3 3 s3.mem := by
    refine ⟨H0.live,?_,rfl,?_,H0.direction,H0.fp⟩
    · change s0.rip + addr 3 = _;rw [H0.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H0.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s3 s0 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img3 : bytesLoaded (imageBytes (shape a)) e.base s3.mem := img0
  have ptr3 : s3.regs.get .rdi = addr a.room := room
  have val3 : s3.mem.readSize .q (addr (a.room+8)) = addr (a.roots) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    exact congrArg addr (by change u64At s0.mem.read (a.room+8) = _;rw [mem,he.rootsEq])
  let s7 := next (put s3 .rax (addr (a.roots))) 4
  have st3 : step i3 s3 = s7 := by
    refine Eq.trans (movMemStep s3 8 4 H3.live) ?_
    change next (put s3 .rax (s3.mem.readSize .q (s3.regs.get .rdi + addr 8))) _ = _
    rw [ptr3,← BitVec.ofNat_add,val3] <;> rfl
  have f3 : Link e m a s3 s7 3 i3 [⟨false,addr (a.room+8),8⟩] :=
    link ha (s := s3) H3 img3 rfl (by unfold lengthOf;decide) st3 rfl rfl rfl (by
      change [DataAccess.mk false (s3.regs.get .rdi + 0#64 + addr 8) 8] = _
      rw [ptr3,BitVec.add_zero,← BitVec.ofNat_add] <;> rfl)
  have H7 : At e s7 7 s7.mem := by
    refine ⟨H3.live,?_,rfl,?_,H3.direction,H3.fp⟩
    · change s3.rip + addr 4 = _;rw [H3.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H3.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s7 s3 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img7 : bytesLoaded (imageBytes (shape a)) e.base s7.mem := img3
  let s10 := next { s7 with
    flags := Flags.logic .q rootsWord (s7.oracle.bits s7.oracle.cursor) s7.flags
    oracle := { s7.oracle with cursor := s7.oracle.cursor + 1 } } 3
  have st7 : step i7 s7 = s10 := by
    rw [testRegStep s7 .rax H7.live]
    change next { s7 with
      flags := Flags.logic .q (rootsWord &&& rootsWord) _ _
      oracle := _ } 3 = _
    rw [BitVec.and_self]
  have f7 : Link e m a s7 s10 7 i7 [] :=
    link ha (s := s7) H7 img7 rfl (by unfold lengthOf;decide) st7 rfl rfl rfl (rfl)
  have H10 : At e s10 10 s10.mem := by
    refine ⟨H7.live,?_,rfl,?_,H7.direction,H7.fp⟩
    · change s7.rip + addr 3 = _;rw [H7.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H7.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s10 s7 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img10 : bytesLoaded (imageBytes (shape a)) e.base s10.mem := img7
  have flag10 : Cc.eval .e s10.flags = decide (a.roots = 0) := by
    change (Flags.logic .q rootsWord _ _).zf = _
    rw [zfLogic];simp [rootsWord,addr_zero_iff hr]
  let s12 := {s10 with rip := e.base + addr (if decide (a.roots = 0) then 128 else 12)}
  have st10 : step i10 s10 = s12 :=
    branchStep (off := 10) (d := 116) (dst := 128) .e e H10.pc H10.live
      (bytesLoaded_canonical_at img10 128 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag10
  have f10 : Link e m a s10 s12 10 i10 [] :=
    link ha (s := s10) H10 img10 rfl (by unfold lengthOf;decide) st10 rfl rfl rfl (rfl)
  have img12 : bytesLoaded (imageBytes (shape a)) e.base s12.mem := img10
  by_cases bad10 : a.roots = 0
  · have h : At e s12 128 s12.mem :=
      ⟨H10.live,by unfold s12;simp [bad10],rfl,H10.regs,H10.direction,H10.fp⟩
    have ex : exitFor a.slots a.roots = .zeroRoots := by
      simp [exitFor,bad10]
    have invalid : ¬valid a := by
      intro ok
      have ht := (exitSuccess_iff _ _).2 ok
      rw [ex] at ht
      contradiction
    have post : Post m a 4 s12.mem.read := by
      change Post m a 4 s0.mem.read;rw [mem];exact overflow he invalid
    have last := badEnd he ha s12 h img12 post
    unfold itinerary;rw [ex]
    exact f0 (f3 (f7 (f10 (last))))
  have H12 : At e s12 12 s12.mem :=
    ⟨H10.live,by unfold s12;simp [bad10],rfl,H10.regs,H10.direction,H10.fp⟩
  let s16 := next (put s12 .rcx (rootsWord - 1#64)) 4
  have st12 : step i12 s12 = s16 := by
    rw [priorRootStep s12 H12.live,show s12.regs.get .rax = rootsWord from rfl,← BitVec.sub_eq_add_neg]
  have f12 : Link e m a s12 s16 12 i12 [] :=
    link ha (s := s12) H12 img12 rfl (by unfold lengthOf;decide) st12 rfl rfl rfl (rfl)
  have H16 : At e s16 16 s16.mem := by
    refine ⟨H12.live,?_,rfl,?_,H12.direction,H12.fp⟩
    · change s12.rip + addr 4 = _;rw [H12.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H12.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s16 s12 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img16 : bytesLoaded (imageBytes (shape a)) e.base s16.mem := img12
  let s19 := next {s16 with
    flags := Flags.logic .q (rootsWord &&& (rootsWord - 1)) (s16.oracle.bits s16.oracle.cursor) s16.flags
    oracle := { s16.oracle with cursor := s16.oracle.cursor + 1 } } 3
  have st16 : step i16 s16 = s19 := by
    exact testRegStep s16 .rcx H16.live
  have f16 : Link e m a s16 s19 16 i16 [] :=
    link ha (s := s16) H16 img16 rfl (by unfold lengthOf;decide) st16 rfl rfl rfl (rfl)
  have H19 : At e s19 19 s19.mem := by
    refine ⟨H16.live,?_,rfl,?_,H16.direction,H16.fp⟩
    · change s16.rip + addr 3 = _;rw [H16.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H16.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s19 s16 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img19 : bytesLoaded (imageBytes (shape a)) e.base s19.mem := img16
  have flag19 : Cc.eval .ne s19.flags = decide (¬a.roots.isPowerOfTwo) := by
    change (!(Flags.logic .q (rootsWord &&& (rootsWord - 1)) _ _).zf) = _
    rw [zfLogic];simp [rootsWord,rootsTest hr bad10]
  let s21 := {s19 with rip := e.base + addr (if decide (¬a.roots.isPowerOfTwo) then 128 else 21)}
  have st19 : step i19 s19 = s21 :=
    branchStep (off := 19) (d := 107) (dst := 128) .ne e H19.pc H19.live
      (bytesLoaded_canonical_at img19 128 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag19
  have f19 : Link e m a s19 s21 19 i19 [] :=
    link ha (s := s19) H19 img19 rfl (by unfold lengthOf;decide) st19 rfl rfl rfl (rfl)
  have img21 : bytesLoaded (imageBytes (shape a)) e.base s21.mem := img19
  by_cases bad19 : ¬a.roots.isPowerOfTwo
  · have h : At e s21 128 s21.mem :=
      ⟨H19.live,by unfold s21;simp [bad19],rfl,H19.regs,H19.direction,H19.fp⟩
    have ex : exitFor a.slots a.roots = .invalidRoots := by
      simp [exitFor,bad10,bad19]
    have invalid : ¬valid a := by
      intro ok
      have ht := (exitSuccess_iff _ _).2 ok
      rw [ex] at ht
      contradiction
    have post : Post m a 4 s21.mem.read := by
      change Post m a 4 s0.mem.read;rw [mem];exact overflow he invalid
    have last := badEnd he ha s21 h img21 post
    unfold itinerary;rw [ex]
    exact f0 (f3 (f7 (f10 (f12 (f16 (f19 (last)))))))
  have H21 : At e s21 21 s21.mem :=
    ⟨H19.live,by unfold s21;simp [bad19],rfl,H19.regs,H19.direction,H19.fp⟩
  let s24 := next (put s21 .rcx rootsWord) 3
  have st21 : step i21 s21 = s24 := by
    exact movRegStep s21 H21.live
  have f21 : Link e m a s21 s24 21 i21 [] :=
    link ha (s := s21) H21 img21 rfl (by unfold lengthOf;decide) st21 rfl rfl rfl (rfl)
  have H24 : At e s24 24 s24.mem := by
    refine ⟨H21.live,?_,rfl,?_,H21.direction,H21.fp⟩
    · change s21.rip + addr 3 = _;rw [H21.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H21.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s24 s21 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img24 : bytesLoaded (imageBytes (shape a)) e.base s24.mem := img21
  let s28 := next {put s24 .rcx (rootsWord >>> 61) with
    flags := Flags.shiftFlags .shr .q rootsWord (rootsWord >>> 61) 61
      (s24.oracle.bits s24.oracle.cursor) (s24.oracle.bits (s24.oracle.cursor + 1))
      (s24.oracle.bits (s24.oracle.cursor + 2)) s24.flags
    oracle := {s24.oracle with cursor := s24.oracle.cursor + 3}} 4
  have st24 : step i24 s24 = s28 := by
    exact shiftRootsStep s24 H24.live
  have f24 : Link e m a s24 s28 24 i24 [] :=
    link ha (s := s24) H24 img24 rfl (by unfold lengthOf;decide) st24 rfl rfl rfl (rfl)
  have H28 : At e s28 28 s28.mem := by
    refine ⟨H24.live,?_,rfl,?_,H24.direction,H24.fp⟩
    · change s24.rip + addr 4 = _;rw [H24.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H24.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s28 s24 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img28 : bytesLoaded (imageBytes (shape a)) e.base s28.mem := img24
  have flag28 : Cc.eval .ne s28.flags = decide (2^64 ≤ a.roots*8) := by
    change (!(Flags.shiftFlags .shr .q rootsWord (rootsWord >>> 61) 61 _ _ _ _).zf) = _
    rw [zfShr];apply Bool.eq_iff_iff.mpr;simp [rootsWord,rootBytesHigh hr,Nat.not_lt]
  let s30 := {s28 with rip := e.base + addr (if decide (2^64 ≤ a.roots*8) then 128 else 30)}
  have st28 : step i28 s28 = s30 :=
    branchStep (off := 28) (d := 98) (dst := 128) .ne e H28.pc H28.live
      (bytesLoaded_canonical_at img28 128 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag28
  have f28 : Link e m a s28 s30 28 i28 [] :=
    link ha (s := s28) H28 img28 rfl (by unfold lengthOf;decide) st28 rfl rfl rfl (rfl)
  have img30 : bytesLoaded (imageBytes (shape a)) e.base s30.mem := img28
  by_cases bad28 : 2^64 ≤ a.roots*8
  · have h : At e s30 128 s30.mem :=
      ⟨H28.live,by unfold s30;simp [bad28],rfl,H28.regs,H28.direction,H28.fp⟩
    have ex : exitFor a.slots a.roots = .rootOverflow := by
      simp [exitFor,bad10,bad19,bad28]
    have invalid : ¬valid a := by
      intro ok
      have ht := (exitSuccess_iff _ _).2 ok
      rw [ex] at ht
      contradiction
    have post : Post m a 4 s30.mem.read := by
      change Post m a 4 s0.mem.read;rw [mem];exact overflow he invalid
    have last := badEnd he ha s30 h img30 post
    unfold itinerary;rw [ex]
    exact f0 (f3 (f7 (f10 (f12 (f16 (f19 (f21 (f24 (f28 (last))))))))))
  have H30 : At e s30 30 s30.mem :=
    ⟨H28.live,by unfold s30;simp [bad28],rfl,H28.regs,H28.direction,H28.fp⟩
  have last := size30 he ha s30 H30 img30 mem room slot db rfl bad10 bad19 bad28
  unfold itinerary
  generalize hx : exitFor a.slots a.roots = x at last ⊢
  cases x with
  | zeroRoots =>
    simp [exitFor,bad10,bad19,bad28] at hx
    repeat (first | contradiction | split at hx)
  | invalidRoots =>
    simp [exitFor,bad10,bad19,bad28] at hx
    repeat (first | contradiction | split at hx)
  | rootOverflow =>
    simp [exitFor,bad10,bad19,bad28] at hx
    repeat (first | contradiction | split at hx)
  | slotOverflow => exact f0 (f3 (f7 (f10 (f12 (f16 (f19 (f21 (f24 (f28 (last))))))))))
  | partsOverflow => exact f0 (f3 (f7 (f10 (f12 (f16 (f19 (f21 (f24 (f28 (last))))))))))
  | fixedOverflow => exact f0 (f3 (f7 (f10 (f12 (f16 (f19 (f21 (f24 (f28 (last))))))))))
  | success => exact f0 (f3 (f7 (f10 (f12 (f16 (f19 (f21 (f24 (f28 (last))))))))))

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
  unfold trace itinerary;cases exitFor a.slots a.roots <;> exact List.cons_ne_nil _ _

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
    unfold itinerary
    cases exitFor a.slots a.roots <;>
      simp only [route,fail,check,success,shortPath,returnData,loop,hp.1,hp.2.2.2.2.2.1]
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

abbrev ControlTrace : Prop := Lantern.Reference.DbInit.ControlTrace machine controlExecution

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

  let args : Args := ⟨.minimal,0x20000,0x30000,0x31000,72,0,1,0⟩
  let mem : Mem := ((mkCodeMem base (imageBytes .minimal)).write 0x20008 1).write 0x31000 72
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((Regs.set default .rdi (addr args.room)).set .rsi (addr args.slot)).set .rdx
      (addr args.db)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .minimal).size, fetchAt (imageBytes .minimal) (instrAt .minimal) base, bytesLoaded (imageBytes .minimal) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (intro i hi;change i < 0 at hi;omega)
      | (decide +kernel)
  have written {p : Val} (hw : Writable args p) : Within 0x31000 72 p := hw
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
        rw [bodySize,show lengthOf .minimal = 134 by decide]; bv_omega
      · change ¬(Within 0x20000 16 p ∨ Within 0x30000 8 p ∨ Within 0x31000 8 p)
        unfold Within
        omega
      · intro w;have hw := written w; change Within 0x31000 72 p at hw;unfold Within at hw;omega
    · intro p hp
      have hw := written hp
      change Within 0x31000 72 p at hw
      unfold Within at hw
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
      rw [bodySize,show lengthOf .minimal = 134 by decide]; bv_omega

end Lantern.Proofs.X86_64.lantern_db_init

namespace Lantern.X86_64.lantern_db_init

abbrev machine := Lantern.Proofs.X86_64.lantern_db_init.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_db_init.stepBound

theorem equal : Lantern.Reference.DbInit.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_db_init.equal

theorem publicTrace : Lantern.Reference.DbInit.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_db_init.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.DbInit.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_db_init.nonVacuity

theorem controlTrace : Lantern.Proofs.X86_64.lantern_db_init.ControlTrace :=
  Lantern.Proofs.X86_64.lantern_db_init.controlTrace

end Lantern.X86_64.lantern_db_init
