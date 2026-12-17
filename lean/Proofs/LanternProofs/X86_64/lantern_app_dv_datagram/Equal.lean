import LanternProofs.X86_64.AppLineIp4.Ops
import LanternReference.EpochReset
import LanternProofs.X86_64.lantern_seen_size.Tail
import LanternProofs.X86_64.lantern_db_size.Execution
import LanternProofs.AppDvDatagram
import LanternModels.X86_64.lantern_app_dv_datagramImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.Proofs.X86_64.lantern_app_dv_datagram

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppDvDatagram Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 30000
set_option maxHeartbeats 1300000

open Lantern.Proofs.SeenSize (addr_exact)
open Lantern.Reference.EpochReset (Write)
open Lantern.Proofs.AppDvDatagram
open lantern_db_size (put next movMemStep movImmStep successStep)

abbrev Shape := Preset
abbrev shape (a : Args) := a.preset
def imageBytes (_ : Shape) := lantern_app_dv_datagram.bytes0
def lengthOf (_ : Shape) := 141
abbrev stepBound (_ : Memory) (a : Args) : Nat := 64+8*a.bytes

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev contract := spec


open lantern_seen_size (load imm32)

private abbrev i0 : Instr := ⟨.bin .cmp .q (.mem {base := some .rdi,disp := 8}) (.imm 24),5⟩
private abbrev i5 : Instr := ⟨.jcc .ne 118,2⟩
private abbrev i7 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi,disp := 16}),4⟩
private abbrev i11 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsi}),3⟩
private abbrev i14 : Instr := ⟨.jcc .ne 109,2⟩
private abbrev i16 : Instr := ⟨.bin .cmp .q (.mem {base := some .rdi,disp := 56}) (.imm 1280),8⟩
private abbrev i24 : Instr := ⟨.jcc .a 89,2⟩
private abbrev i26 : Instr := ⟨.mov .q (.reg .r11) (.mem {base := some .rdi}),3⟩
private abbrev i29 : Instr := ⟨.bin .sub .q (.reg .r11) (.imm 8),4⟩
private abbrev i33 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rdx,disp := 16}),4⟩
private abbrev i37 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdx}),3⟩
private abbrev i40 : Instr := ⟨.bin .sub .q (.reg .rax) (.imm 24),4⟩
private abbrev i44 : Instr := ⟨.bin .sub .q (.reg .rax) (.reg .r9),3⟩
private abbrev i47 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r11),3⟩
private abbrev i50 : Instr := ⟨.jcc .b 83,2⟩
private abbrev i52 : Instr := ⟨.lea .q .r10 {base := some .rdx,index := some .r9,disp := 24},5⟩
private abbrev i57 : Instr := ⟨.mov .q (.mem {base := some .r10}) (.reg .r11),3⟩
private abbrev i60 : Instr := ⟨.mov .q (.mem {base := some .r10,disp := 8}) (.imm 1),8⟩
private abbrev i68 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi,disp := 32}),4⟩
private abbrev i72 : Instr := ⟨.mov .q (.mem {base := some .r10,disp := 16}) (.reg .rax),4⟩
private abbrev i76 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi,disp := 24}),4⟩
private abbrev i80 : Instr := ⟨.mov .q (.mem {base := some .r10,disp := 24}) (.reg .rax),4⟩
private abbrev i84 : Instr := ⟨.mov .d (.reg .r8) (.imm (addr 32)),6⟩
private abbrev i90 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi,index := some .r8,disp := 8}),5⟩
private abbrev i95 : Instr := ⟨.mov .q (.mem {base := some .r10,index := some .r8}) (.reg .rax),4⟩
private abbrev i99 : Instr := ⟨.bin .add .q (.reg .r8) (.imm 8),4⟩
private abbrev i103 : Instr := ⟨.bin .cmp .q (.reg .r8) (.reg .r11),3⟩
private abbrev i106 : Instr := ⟨.jcc .ne (-18),2⟩
private abbrev i108 : Instr := ⟨.bin .add .q (.reg .r9) (.reg .r11),3⟩
private abbrev i111 : Instr := ⟨.mov .q (.mem {base := some .rdx,disp := 16}) (.reg .r9),4⟩
private abbrev i115 : Instr := ⟨.mov .q (.mem {base := some .rcx}) (.imm 1),7⟩
private abbrev i122 : Instr := zeroStatus
private abbrev i124 : Instr := returnInstr
private abbrev i125 : Instr := ⟨.mov .q (.mem {base := some .rcx}) (.imm 0),7⟩
private abbrev i132 : Instr := zeroStatus
private abbrev i134 : Instr := returnInstr
private abbrev i135 : Instr := imm32 .rax 1
private abbrev i140 : Instr := returnInstr
def program (_ : Shape) : List (Nat × Instr × List UInt8) :=
  [(0,i0,[0x48, 0x83, 0x7f, 0x8, 0x18]),
   (5,i5,[0x75, 0x76]),
   (7,i7,[0x48, 0x8b, 0x47, 0x10]),
   (11,i11,[0x48, 0x3b, 0x6]),
   (14,i14,[0x75, 0x6d]),
   (16,i16,[0x48, 0x81, 0x7f, 0x38, 0x0, 0x5, 0x0, 0x0]),
   (24,i24,[0x77, 0x59]),
   (26,i26,[0x4c, 0x8b, 0x1f]),
   (29,i29,[0x49, 0x83, 0xeb, 0x8]),
   (33,i33,[0x4c, 0x8b, 0x4a, 0x10]),
   (37,i37,[0x48, 0x8b, 0x2]),
   (40,i40,[0x48, 0x83, 0xe8, 0x18]),
   (44,i44,[0x4c, 0x29, 0xc8]),
   (47,i47,[0x4c, 0x39, 0xd8]),
   (50,i50,[0x72, 0x53]),
   (52,i52,[0x4e, 0x8d, 0x54, 0xa, 0x18]),
   (57,i57,[0x4d, 0x89, 0x1a]),
   (60,i60,[0x49, 0xc7, 0x42, 0x8, 0x1, 0x0, 0x0, 0x0]),
   (68,i68,[0x48, 0x8b, 0x47, 0x20]),
   (72,i72,[0x49, 0x89, 0x42, 0x10]),
   (76,i76,[0x48, 0x8b, 0x47, 0x18]),
   (80,i80,[0x49, 0x89, 0x42, 0x18]),
   (84,i84,[0x41, 0xb8, 0x20, 0x0, 0x0, 0x0]),
   (90,i90,[0x4a, 0x8b, 0x44, 0x7, 0x8]),
   (95,i95,[0x4b, 0x89, 0x4, 0x2]),
   (99,i99,[0x49, 0x83, 0xc0, 0x8]),
   (103,i103,[0x4d, 0x39, 0xd8]),
   (106,i106,[0x75, 0xee]),
   (108,i108,[0x4d, 0x1, 0xd9]),
   (111,i111,[0x4c, 0x89, 0x4a, 0x10]),
   (115,i115,[0x48, 0xc7, 0x1, 0x1, 0x0, 0x0, 0x0]),
   (122,i122,[0x31, 0xc0]),
   (124,i124,[0xc3]),
   (125,i125,[0x48, 0xc7, 0x1, 0x0, 0x0, 0x0, 0x0]),
   (132,i132,[0x31, 0xc0]),
   (134,i134,[0xc3]),
   (135,i135,[0xb8, 0x1, 0x0, 0x0, 0x0]),
   (140,i140,[0xc3])]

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


private theorem eqTest (x y : Val) (f : Flags) :
    Cc.eval .e (Flags.sub .q x y f) = decide (x = y) := by
  simp only [Cc.eval,Flags.sub,Flags.subResult,Flags.fromResult,Value.isZero,trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,decide_eq_true_eq]
  bv_omega

private theorem step0 (s : Cpu) (h : Live s) :
    step i0 s = next {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.get .rdi + addr 8)) 24 s.flags} 5 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step11 (s : Cpu) (h : Live s) :
    step i11 s = next {s with flags := Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rsi)) s.flags} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step16 (s : Cpu) (h : Live s) :
    step i16 s = next {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.get .rdi + addr 56)) 1280 s.flags} 8 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step29 (s : Cpu) (h : Live s) :
    step i29 s = next {put s .r11 ((s.regs.get .r11) - 8) with flags := Flags.sub .q (s.regs.get .r11) 8 s.flags} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step40 (s : Cpu) (h : Live s) :
    step i40 s = next {put s .rax ((s.regs.get .rax) - 24) with flags := Flags.sub .q (s.regs.get .rax) 24 s.flags} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step44 (s : Cpu) (h : Live s) :
    step i44 s = next {put s .rax ((s.regs.get .rax) - (s.regs.get .r9)) with flags := Flags.sub .q (s.regs.get .rax) (s.regs.get .r9) s.flags} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step47 (s : Cpu) (h : Live s) :
    step i47 s = next {s with flags := Flags.sub .q (s.regs.get .rax) (s.regs.get .r11) s.flags} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step52 (s : Cpu) (h : Live s) :
    step i52 s = next (put s .r10 (s.regs.get .rdx + s.regs.get .r9 + addr 24)) 5 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step57 (s : Cpu) (h : Live s) :
    step i57 s = next {s with mem := s.mem.writeSize .q (s.regs.get .r10) (s.regs.get .r11)} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step60 (s : Cpu) (h : Live s) :
    step i60 s = next {s with mem := s.mem.writeSize .q (s.regs.get .r10 + addr 8) 1} 8 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step72 (s : Cpu) (h : Live s) :
    step i72 s = next {s with mem := s.mem.writeSize .q (s.regs.get .r10 + addr 16) (s.regs.get .rax)} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step80 (s : Cpu) (h : Live s) :
    step i80 s = next {s with mem := s.mem.writeSize .q (s.regs.get .r10 + addr 24) (s.regs.get .rax)} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step90 (s : Cpu) (h : Live s) :
    step i90 s = next (put s .rax (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r8 + addr 8))) 5 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step95 (s : Cpu) (h : Live s) :
    step i95 s = next {s with mem := s.mem.writeSize .q (s.regs.get .r10 + s.regs.get .r8) (s.regs.get .rax)} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step99 (s : Cpu) (h : Live s) :
    step i99 s = next {put s .r8 ((s.regs.get .r8) + 8) with flags := Flags.add .q (s.regs.get .r8) 8 s.flags} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step103 (s : Cpu) (h : Live s) :
    step i103 s = next {s with flags := Flags.sub .q (s.regs.get .r8) (s.regs.get .r11) s.flags} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step108 (s : Cpu) (h : Live s) :
    step i108 s = next {put s .r9 ((s.regs.get .r9) + (s.regs.get .r11)) with flags := Flags.add .q (s.regs.get .r9) (s.regs.get .r11) s.flags} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step111 (s : Cpu) (h : Live s) :
    step i111 s = next {s with mem := s.mem.writeSize .q (s.regs.get .rdx + addr 16) (s.regs.get .r9)} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step115 (s : Cpu) (h : Live s) :
    step i115 s = next {s with mem := s.mem.writeSize .q (s.regs.get .rcx) 1} 7 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step125 (s : Cpu) (h : Live s) :
    step i125 s = next {s with mem := s.mem.writeSize .q (s.regs.get .rcx) 0} 7 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem above (x y : Val) (f : Flags) :
    Cc.eval .a (Flags.sub .q x y f) = decide (y.toNat < x.toNat) := by
  simp only [Cc.eval,Flags.sub,Flags.subCF,uval_q,Flags.fromResult,Value.isZero,Flags.subResult,trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp
  bv_omega

variable {i j n : Nat}

def hit (e : Env) (a : Args) : Path := ⟨[(e.base+addr 115,i115),(e.base+addr 122,i122),(e.base+addr 124,i124)],[⟨true,addr (a.flag),8⟩] ++ returnData e⟩
def miss (e : Env) (a : Args) : Path := ⟨[(e.base+addr 125,i125),(e.base+addr 132,i132),(e.base+addr 134,i134)],[⟨true,addr (a.flag),8⟩] ++ returnData e⟩
def shortPath (e : Env) : Path := ⟨[(e.base+addr 135,i135),(e.base+addr 140,i140)],returnData e⟩

def copyLog (e : Env) (a : Args) : Nat → Nat → Path
  | _, 0 => prefixPath [(e.base+addr 108,i108),(e.base+addr 111,i111)] [⟨true,addr (a.out+16),8⟩] (hit e a)
  | i, n+1 => prefixPath [(e.base+addr 90,i90),(e.base+addr 95,i95),(e.base+addr 99,i99),(e.base+addr 103,i103),(e.base+addr 106,i106)] [⟨false,addr (src a i),8⟩,⟨true,addr (dest a i),8⟩] (copyLog e a (i+1) n)

def endpointLog (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 68,i68),(e.base+addr 72,i72),(e.base+addr 76,i76),(e.base+addr 80,i80),(e.base+addr 84,i84)] [⟨false,addr (a.event+32),8⟩,⟨true,addr (dest a 2),8⟩,⟨false,addr (a.event+24),8⟩,⟨true,addr (dest a 3),8⟩] (copyLog e a 4 (words a-4))

def appendLog (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 52,i52),(e.base+addr 57,i57),(e.base+addr 60,i60)] [⟨true,addr (dest a 0),8⟩,⟨true,addr (dest a 1),8⟩] (endpointLog e a)

def roomLog (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 26,i26),(e.base+addr 29,i29),(e.base+addr 33,i33),(e.base+addr 37,i37),(e.base+addr 40,i40),(e.base+addr 44,i44),(e.base+addr 47,i47),(e.base+addr 50,i50)] [⟨false,addr (a.event+0),8⟩,⟨false,addr (a.out+16),8⟩,⟨false,addr (a.out+0),8⟩] (if ¬Room a then shortPath e else appendLog e a)

def sizeLog (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 16,i16),(e.base+addr 24,i24)] [⟨false,addr (a.event+56),8⟩] (if 1280 < a.size then hit e a else roomLog e a)

def socketLog (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 7,i7),(e.base+addr 11,i11),(e.base+addr 14,i14)] [⟨false,addr (a.event+16),8⟩,⟨false,addr (a.socket),8⟩] (if a.source ≠ a.target then miss e a else sizeLog e a)

def itinerary (e : Env) (a : Args) :=
  prefixPath [(e.base+addr 0,i0),(e.base+addr 5,i5)] [⟨false,addr (a.event+8),8⟩] (if a.kind ≠ 24 then miss e a else socketLog e a)
def trace (e : Env) (_m : Memory) (a : Args) := (itinerary e a).log
def accesses (e : Env) (_m : Memory) (a : Args) := (itinerary e a).data

section
attribute [local irreducible] u64At record padded

private theorem consume (ha : admitted e m a) (he : Entry m a)
    (s115 : Cpu) (H115 : At e s115 115 s115.mem) (img115 : bytesLoaded (imageBytes (shape a)) e.base s115.mem)
    (flag : s115.regs.get .rcx = addr a.flag)
    (post : ∀ f, Write s115.mem.read a.flag 1 f → Post m a 0 f) :
    Tracks e m a s115 (hit e a) := by
  have W115 : Output a (a.flag) := flagCell he
  have ptr115 : s115.regs.get .rcx = addr (a.flag) := by exact flag
  obtain ⟨img122,w115⟩ := write ha img115 (a.flag) (1) W115.fit (by decide) W115.allow
  let s122 := lantern_db_size.next {s115 with mem := s115.mem.writeSize .q (addr (a.flag)) (addr (1))} 7
  have st115 : step i115 s115 = s122 := by
    unfold s122
    rw [step115 _ H115.live,ptr115] <;> rfl
  have f115 : Link e m a s115 s122 115 i115 [⟨true,addr (a.flag),8⟩] :=
    link ha (s := s115) H115 img115 rfl (by unfold lengthOf;decide) st115 rfl rfl rfl (by
      change [DataAccess.mk true (s115.regs.get .rcx + 0#64 + addr 0) 8] = _
      rw [BitVec.add_zero,BitVec.add_zero,ptr115])
  have H122 : At e s122 122 s122.mem := by
    refine ⟨H115.live,?_,rfl,H115.regs,H115.direction,H115.fp⟩
    change s115.rip + addr 7 = _;rw [H115.pc,BitVec.add_assoc];rfl
  let s124 := lantern_db_size.next {put s122 .rax 0 with flags := Flags.logic .d 0 (s122.oracle.bits s122.oracle.cursor) s122.flags, oracle := { s122.oracle with cursor := s122.oracle.cursor + 1 }} 2
  have st122 : step i122 s122 = s124 := by
    unfold s124
    exact successStep s122 H122.live
  have f122 : Link e m a s122 s124 122 i122 [] :=
    link ha (s := s122) H122 img122 rfl (by unfold lengthOf;decide) st122 rfl rfl rfl (rfl)
  have H124 : At e s124 124 s124.mem := by
    refine ⟨H122.live,?_,rfl,?_,H122.direction,H122.fp⟩
    · change s122.rip + addr 2 = _;rw [H122.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H122.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s124 s122 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img124 : bytesLoaded (imageBytes (shape a)) e.base s124.mem := img122
  exact f115 (f122 (done he ha 124 rfl (by unfold lengthOf;decide) s124 H124 img124 (post _ w115)))

private theorem ignoreEvent (ha : admitted e m a) (he : Entry m a)
    (s125 : Cpu) (H125 : At e s125 125 s125.mem) (img125 : bytesLoaded (imageBytes (shape a)) e.base s125.mem)
    (flag : s125.regs.get .rcx = addr a.flag)
    (post : ∀ f, Write s125.mem.read a.flag 0 f → Post m a 0 f) :
    Tracks e m a s125 (miss e a) := by
  have W125 : Output a (a.flag) := flagCell he
  have ptr125 : s125.regs.get .rcx = addr (a.flag) := by exact flag
  obtain ⟨img132,w125⟩ := write ha img125 (a.flag) (0) W125.fit (by decide) W125.allow
  let s132 := lantern_db_size.next {s125 with mem := s125.mem.writeSize .q (addr (a.flag)) (addr (0))} 7
  have st125 : step i125 s125 = s132 := by
    unfold s132
    rw [step125 _ H125.live,ptr125] <;> rfl
  have f125 : Link e m a s125 s132 125 i125 [⟨true,addr (a.flag),8⟩] :=
    link ha (s := s125) H125 img125 rfl (by unfold lengthOf;decide) st125 rfl rfl rfl (by
      change [DataAccess.mk true (s125.regs.get .rcx + 0#64 + addr 0) 8] = _
      rw [BitVec.add_zero,BitVec.add_zero,ptr125])
  have H132 : At e s132 132 s132.mem := by
    refine ⟨H125.live,?_,rfl,H125.regs,H125.direction,H125.fp⟩
    change s125.rip + addr 7 = _;rw [H125.pc,BitVec.add_assoc];rfl
  let s134 := lantern_db_size.next {put s132 .rax 0 with flags := Flags.logic .d 0 (s132.oracle.bits s132.oracle.cursor) s132.flags, oracle := { s132.oracle with cursor := s132.oracle.cursor + 1 }} 2
  have st132 : step i132 s132 = s134 := by
    unfold s134
    exact successStep s132 H132.live
  have f132 : Link e m a s132 s134 132 i132 [] :=
    link ha (s := s132) H132 img132 rfl (by unfold lengthOf;decide) st132 rfl rfl rfl (rfl)
  have H134 : At e s134 134 s134.mem := by
    refine ⟨H132.live,?_,rfl,?_,H132.direction,H132.fp⟩
    · change s132.rip + addr 2 = _;rw [H132.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H132.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s134 s132 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img134 : bytesLoaded (imageBytes (shape a)) e.base s134.mem := img132
  exact f125 (f132 (done he ha 134 rfl (by unfold lengthOf;decide) s134 H134 img134 (post _ w125)))

private theorem publishSize (ha : admitted e m a) (he : Entry m a) (yes : Wanted a) (ok : Room a)
    (s108 : Cpu) (H108 : At e s108 108 s108.mem) (img108 : bytesLoaded (imageBytes (shape a)) e.base s108.mem)
    (c : Copied m s108.mem.read a (words a))
    (out : s108.regs.get .rdx = addr a.out) (flag : s108.regs.get .rcx = addr a.flag)
    (used : s108.regs.get .r9 = addr a.used) (len : s108.regs.get .r11 = addr (record a)) :
    Tracks e m a s108 (copyLog e a i 0) := by
  let s111 := lantern_db_size.next {put s108 .r9 (addr (a.used+record a)) with flags := Flags.add .q (addr a.used) (addr (record a)) s108.flags} 3
  have st108 : step i108 s108 = s111 := by
    unfold s111
    rw [step108 _ H108.live,used,len,← BitVec.ofNat_add]
  have f108 : Link e m a s108 s111 108 i108 [] :=
    link ha (s := s108) H108 img108 rfl (by unfold lengthOf;decide) st108 rfl rfl rfl (rfl)
  have H111 : At e s111 111 s111.mem := by
    refine ⟨H108.live,?_,rfl,?_,H108.direction,H108.fp⟩
    · change s108.rip + addr 3 = _;rw [H108.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H108.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s111 s108 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img111 : bytesLoaded (imageBytes (shape a)) e.base s111.mem := img108
  have W111 : Output a (a.out+16) := usedCell he yes ok
  have ptr111 : s111.regs.get .rdx + addr 16 = addr (a.out+16) := by rw [show s111.regs.get .rdx = _ from out,← BitVec.ofNat_add]
  obtain ⟨img115,w111⟩ := write ha img111 (a.out+16) (a.used+record a) W111.fit (he.usedBound ok) W111.allow
  have val111 : s111.regs.get .r9 = addr (a.used+record a) := rfl
  let s115 := lantern_db_size.next {s111 with mem := s111.mem.writeSize .q (addr (a.out+16)) (addr (a.used+record a))} 4
  have st111 : step i111 s111 = s115 := by
    unfold s115
    rw [step111 _ H111.live,ptr111,val111] <;> rfl
  have f111 : Link e m a s111 s115 111 i111 [⟨true,addr (a.out+16),8⟩] :=
    link ha (s := s111) H111 img111 rfl (by unfold lengthOf;decide) st111 rfl rfl rfl (by
      change [DataAccess.mk true (s111.regs.get .rdx + 0#64 + addr 16) 8] = _
      rw [BitVec.add_zero,ptr111])
  have H115 : At e s115 115 s115.mem := by
    refine ⟨H111.live,?_,rfl,H111.regs,H111.direction,H111.fp⟩
    change s111.rip + addr 4 = _;rw [H111.pc,BitVec.add_assoc];rfl
  exact f108 (f111 (consume ha he s115 H115 img115 flag (fun _ w => c.finish he yes ok w111 w)))

private theorem copy (ha : admitted e m a) (he : Entry m a) (yes : Wanted a) (ok : Room a)
    (n : Nat) (sum : i+(n+1) = words a) (lo : 4 ≤ i)
    (s90 : Cpu) (H90 : At e s90 90 s90.mem) (img90 : bytesLoaded (imageBytes (shape a)) e.base s90.mem)
    (c : Copied m s90.mem.read a i)
    (event : s90.regs.get .rdi = addr a.event) (out : s90.regs.get .rdx = addr a.out)
    (flag : s90.regs.get .rcx = addr a.flag) (used : s90.regs.get .r9 = addr a.used)
    (len : s90.regs.get .r11 = addr (record a)) (start : s90.regs.get .r10 = addr (dst a))
    (idx : s90.regs.get .r8 = addr (i*8)) :
    Tracks e m a s90 (copyLog e a i (n+1)) := by
  have k := yes.1.1
  induction n using Nat.strongRecOn generalizing i s90 with
  | ind n ih =>
  have hi : i < words a := by omega
  have ptr90 : s90.regs.get .rdi + s90.regs.get .r8 + addr 8 = addr (src a i) := by
    rw [event,idx,← BitVec.ofNat_add,← BitVec.ofNat_add];rfl
  have val90 : s90.mem.readSize .q (addr (src a i)) = addr (u64At m (src a i)) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (srcCell he k hi).fit]
    exact congrArg addr (loadSource c he k ok hi)
  let s95 := lantern_db_size.next (put s90 .rax (addr (u64At m (src a i)))) 5
  have st90 : step i90 s90 = s95 := by
    unfold s95
    rw [step90 _ H90.live,ptr90,val90]
  have f90 : Link e m a s90 s95 90 i90 [⟨false,addr (src a i),8⟩] :=
    link ha (s := s90) H90 img90 rfl (by unfold lengthOf;decide) st90 rfl rfl rfl (by
      change [DataAccess.mk false (s90.regs.get .rdi + s90.regs.get .r8 * 1#64 + addr 8) 8] = _
      rw [BitVec.mul_one,ptr90])
  have H95 : At e s95 95 s95.mem := by
    refine ⟨H90.live,?_,rfl,?_,H90.direction,H90.fp⟩
    · change s90.rip + addr 5 = _;rw [H90.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H90.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s95 s90 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img95 : bytesLoaded (imageBytes (shape a)) e.base s95.mem := img90
  have W95 : Output a (dest a i) := destCell he yes ok hi
  have ptr95 : s95.regs.get .r10 + s95.regs.get .r8 = addr (dest a i) := by rw [show s95.regs.get .r10 = _ from start,show s95.regs.get .r8 = _ from idx,← BitVec.ofNat_add];rfl
  obtain ⟨img99,w95⟩ := write ha img95 (dest a i) (u64At m (src a i)) W95.fit (SeenSize.u64At_lt _ _) W95.allow
  have val95 : s95.regs.get .rax = addr (u64At m (src a i)) := rfl
  let s99 := lantern_db_size.next {s95 with mem := s95.mem.writeSize .q (addr (dest a i)) (addr (u64At m (src a i)))} 4
  have st95 : step i95 s95 = s99 := by
    unfold s99
    rw [step95 _ H95.live,ptr95,val95] <;> rfl
  have f95 : Link e m a s95 s99 95 i95 [⟨true,addr (dest a i),8⟩] :=
    link ha (s := s95) H95 img95 rfl (by unfold lengthOf;decide) st95 rfl rfl rfl (by
      change [DataAccess.mk true (s95.regs.get .r10 + s95.regs.get .r8 * 1#64 + addr 0) 8] = _
      rw [BitVec.mul_one,show addr 0 = 0#64 from rfl,BitVec.add_zero,ptr95])
  have H99 : At e s99 99 s99.mem := by
    refine ⟨H95.live,?_,rfl,H95.regs,H95.direction,H95.fp⟩
    change s95.rip + addr 4 = _;rw [H95.pc,BitVec.add_assoc];rfl
  let s103 := lantern_db_size.next {put s99 .r8 (addr ((i+1)*8)) with flags := Flags.add .q (addr (i*8)) 8 s99.flags} 4
  have st99 : step i99 s99 = s103 := by
    unfold s103
    rw [step99 _ H99.live,show s99.regs.get .r8 = _ from idx,show (8 : Val) = addr 8 from rfl,addEight]
  have f99 : Link e m a s99 s103 99 i99 [] :=
    link ha (s := s99) H99 img99 rfl (by unfold lengthOf;decide) st99 rfl rfl rfl (rfl)
  have H103 : At e s103 103 s103.mem := by
    refine ⟨H99.live,?_,rfl,?_,H99.direction,H99.fp⟩
    · change s99.rip + addr 4 = _;rw [H99.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H99.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s103 s99 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img103 : bytesLoaded (imageBytes (shape a)) e.base s103.mem := img99
  let s106 := lantern_db_size.next {s103 with flags := Flags.sub .q (addr ((i+1)*8)) (addr (record a)) s103.flags} 3
  have st103 : step i103 s103 = s106 := by
    unfold s106
    rw [step103 _ H103.live,show s103.regs.get .r11 = _ from len];rfl
  have f103 : Link e m a s103 s106 103 i103 [] :=
    link ha (s := s103) H103 img103 rfl (by unfold lengthOf;decide) st103 rfl rfl rfl (rfl)
  have H106 : At e s106 106 s106.mem := by
    refine ⟨H103.live,?_,rfl,?_,H103.direction,H103.fp⟩
    · change s103.rip + addr 3 = _;rw [H103.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H103.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s106 s103 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img106 : bytesLoaded (imageBytes (shape a)) e.base s106.mem := img103
  have flag106 : Cc.eval .ne s106.flags = decide (i+1 < words a) := by
    change Cc.eval .ne (Flags.sub .q (addr ((i+1)*8)) (addr (record a)) s103.flags) = _
    rw [neq];apply decide_eq_decide.mpr;exact limitEq he k (Nat.succ_le_of_lt hi)
  let s108 := {s106 with rip := e.base + addr (if decide (i+1 < words a) then 90 else 108)}
  have st106 : step i106 s106 = s108 :=
    branchStep (len := 2) (off := 106) (d := (-18)) (dst := 90) .ne e H106.pc H106.live
      (bytesLoaded_canonical_at img106 90 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag106
  have f106 : Link e m a s106 s108 106 i106 [] :=
    link ha (s := s106) H106 img106 rfl (by unfold lengthOf;decide) st106 rfl rfl rfl (rfl)
  have img108 : bytesLoaded (imageBytes (shape a)) e.base s108.mem := img106
  refine f90 (f95 (f99 (f103 (f106 (?_)))))
  have c' : Copied m s108.mem.read a (i+1) := c.push he ok hi (payload m a lo) w95
  cases n with
  | zero =>
    have stop : i+1 = words a := sum
    have no : ¬i+1 < words a := by omega
    have H108 : At e s108 108 s108.mem :=
      ⟨H106.live,by unfold s108;rw [decide_eq_false no];rfl,rfl,H106.regs,H106.direction,H106.fp⟩
    rw [stop] at c'
    exact publishSize (i := i+1) ha he yes ok s108 H108 img108 c' out flag used len
  | succ r =>
    have more : i+1 < words a := by omega
    have H108 : At e s108 90 s108.mem :=
      ⟨H106.live,by unfold s108;rw [decide_eq_true more];rfl,rfl,H106.regs,H106.direction,H106.fp⟩
    exact ih r (by omega) (i := i+1) (by omega) (by omega) s108 H108 img108 c' event out flag used len start rfl

private theorem endpoint (ha : admitted e m a) (he : Entry m a) (yes : Wanted a) (ok : Room a)
    (s68 : Cpu) (H68 : At e s68 68 s68.mem) (img68 : bytesLoaded (imageBytes (shape a)) e.base s68.mem)
    (c2 : Copied m s68.mem.read a 2)
    (event : s68.regs.get .rdi = addr a.event) (out : s68.regs.get .rdx = addr a.out)
    (flag : s68.regs.get .rcx = addr a.flag) (used : s68.regs.get .r9 = addr a.used)
    (len : s68.regs.get .r11 = addr (record a)) (start : s68.regs.get .r10 = addr (dst a)) :
    Tracks e m a s68 (endpointLog e a) := by
  have k := yes.1.1
  have ptr68 : s68.regs.get .rdi + addr 32 = addr (a.event+32) := by rw [show s68.regs.get .rdi = _ from event,← BitVec.ofNat_add]
  have val68 : s68.mem.readSize .q (addr (a.event+32)) = addr (u64At m (a.event+32)) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (eventCell he 32 (by decide) (by have := bodyRoom he k;omega)).fit]
    exact congrArg addr (by exact c2.load he ok (by unfold words;omega) (d := 32) (by have := bodyRoom he k;omega))
  let s72 := lantern_db_size.next (put s68 .rax (addr (u64At m (a.event+32)))) 4
  have st68 : step i68 s68 = s72 := by
    unfold s72
    refine Eq.trans (movRead s68 .rax .rdi (addr 32) 4 H68.live) ?_
    rw [ptr68,val68] <;> rfl
  have f68 : Link e m a s68 s72 68 i68 [⟨false,addr (a.event+32),8⟩] :=
    link ha (s := s68) H68 img68 rfl (by unfold lengthOf;decide) st68 rfl rfl rfl (by
      change [DataAccess.mk false (s68.regs.get .rdi + 0#64 + addr 32) 8] = _
      rw [BitVec.add_zero,ptr68])
  have H72 : At e s72 72 s72.mem := by
    refine ⟨H68.live,?_,rfl,?_,H68.direction,H68.fp⟩
    · change s68.rip + addr 4 = _;rw [H68.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H68.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s72 s68 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img72 : bytesLoaded (imageBytes (shape a)) e.base s72.mem := img68
  have W72 : Output a (dest a 2) := destCell he yes ok (by unfold words;omega)
  have ptr72 : s72.regs.get .r10 + addr 16 = addr (dest a 2) := by rw [show s72.regs.get .r10 = _ from start,← BitVec.ofNat_add];rfl
  obtain ⟨img76,w72⟩ := write ha img72 (dest a 2) (u64At m (a.event+32)) W72.fit (SeenSize.u64At_lt _ _) W72.allow
  have val72 : s72.regs.get .rax = addr (u64At m (a.event+32)) := rfl
  let s76 := lantern_db_size.next {s72 with mem := s72.mem.writeSize .q (addr (dest a 2)) (addr (u64At m (a.event+32)))} 4
  have st72 : step i72 s72 = s76 := by
    unfold s76
    rw [step72 _ H72.live,ptr72,val72] <;> rfl
  have f72 : Link e m a s72 s76 72 i72 [⟨true,addr (dest a 2),8⟩] :=
    link ha (s := s72) H72 img72 rfl (by unfold lengthOf;decide) st72 rfl rfl rfl (by
      change [DataAccess.mk true (s72.regs.get .r10 + 0#64 + addr 16) 8] = _
      rw [BitVec.add_zero,ptr72])
  have H76 : At e s76 76 s76.mem := by
    refine ⟨H72.live,?_,rfl,H72.regs,H72.direction,H72.fp⟩
    change s72.rip + addr 4 = _;rw [H72.pc,BitVec.add_assoc];rfl
  have c3 : Copied m s76.mem.read a 3 := c2.push he ok (by unfold words;omega) (port m a) w72
  have ptr76 : s76.regs.get .rdi + addr 24 = addr (a.event+24) := by rw [show s76.regs.get .rdi = _ from event,← BitVec.ofNat_add]
  have val76 : s76.mem.readSize .q (addr (a.event+24)) = addr (u64At m (a.event+24)) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (eventCell he 24 (by decide) (by have := bodyRoom he k;omega)).fit]
    exact congrArg addr (by exact c3.load he ok (by unfold words;omega) (d := 24) (by have := bodyRoom he k;omega))
  let s80 := lantern_db_size.next (put s76 .rax (addr (u64At m (a.event+24)))) 4
  have st76 : step i76 s76 = s80 := by
    unfold s80
    refine Eq.trans (movRead s76 .rax .rdi (addr 24) 4 H76.live) ?_
    rw [ptr76,val76] <;> rfl
  have f76 : Link e m a s76 s80 76 i76 [⟨false,addr (a.event+24),8⟩] :=
    link ha (s := s76) H76 img76 rfl (by unfold lengthOf;decide) st76 rfl rfl rfl (by
      change [DataAccess.mk false (s76.regs.get .rdi + 0#64 + addr 24) 8] = _
      rw [BitVec.add_zero,ptr76])
  have H80 : At e s80 80 s80.mem := by
    refine ⟨H76.live,?_,rfl,?_,H76.direction,H76.fp⟩
    · change s76.rip + addr 4 = _;rw [H76.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H76.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s80 s76 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img80 : bytesLoaded (imageBytes (shape a)) e.base s80.mem := img76
  have W80 : Output a (dest a 3) := destCell he yes ok (by unfold words;omega)
  have ptr80 : s80.regs.get .r10 + addr 24 = addr (dest a 3) := by rw [show s80.regs.get .r10 = _ from start,← BitVec.ofNat_add];rfl
  obtain ⟨img84,w80⟩ := write ha img80 (dest a 3) (u64At m (a.event+24)) W80.fit (SeenSize.u64At_lt _ _) W80.allow
  have val80 : s80.regs.get .rax = addr (u64At m (a.event+24)) := rfl
  let s84 := lantern_db_size.next {s80 with mem := s80.mem.writeSize .q (addr (dest a 3)) (addr (u64At m (a.event+24)))} 4
  have st80 : step i80 s80 = s84 := by
    unfold s84
    rw [step80 _ H80.live,ptr80,val80] <;> rfl
  have f80 : Link e m a s80 s84 80 i80 [⟨true,addr (dest a 3),8⟩] :=
    link ha (s := s80) H80 img80 rfl (by unfold lengthOf;decide) st80 rfl rfl rfl (by
      change [DataAccess.mk true (s80.regs.get .r10 + 0#64 + addr 24) 8] = _
      rw [BitVec.add_zero,ptr80])
  have H84 : At e s84 84 s84.mem := by
    refine ⟨H80.live,?_,rfl,H80.regs,H80.direction,H80.fp⟩
    change s80.rip + addr 4 = _;rw [H80.pc,BitVec.add_assoc];rfl
  have c4 : Copied m s84.mem.read a 4 := c3.push he ok (by unfold words;omega) (family m a) w80
  let s90 := lantern_db_size.next (put s84 .r8 (addr 32)) 6
  have st84 : step i84 s84 = s90 := by
    unfold s90
    rw [i84,step_mov_reg_imm .d .r8 _ H84.live];rfl
  have f84 : Link e m a s84 s90 84 i84 [] :=
    link ha (s := s84) H84 img84 rfl (by unfold lengthOf;decide) st84 rfl rfl rfl (rfl)
  have H90 : At e s90 90 s90.mem := by
    refine ⟨H84.live,?_,rfl,?_,H84.direction,H84.fp⟩
    · change s84.rip + addr 6 = _;rw [H84.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H84.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s90 s84 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img90 : bytesLoaded (imageBytes (shape a)) e.base s90.mem := img84
  refine f68 (f72 (f76 (f80 (f84 (?_)))))
  rw [show words a-4 = words a-5+1 by unfold words;omega]
  exact copy ha he yes ok (words a-5) (i := 4) (by unfold words;omega) (by decide)
    s90 H90 img90 c4 event out flag used len start rfl

private theorem appendEvent (ha : admitted e m a) (he : Entry m a) (yes : Wanted a) (ok : Room a)
    (s52 : Cpu) (H52 : At e s52 52 s52.mem) (img52 : bytesLoaded (imageBytes (shape a)) e.base s52.mem)
    (mem : s52.mem.read = m)
    (event : s52.regs.get .rdi = addr a.event) (out : s52.regs.get .rdx = addr a.out)
    (flag : s52.regs.get .rcx = addr a.flag) (used : s52.regs.get .r9 = addr a.used)
    (len : s52.regs.get .r11 = addr (record a)) :
    Tracks e m a s52 (appendLog e a) := by
  have k := yes.1.1
  have c0 : Copied m s52.mem.read a 0 := by rw [mem];exact AppDvDatagram.empty m a
  let s57 := lantern_db_size.next (put s52 .r10 (addr (dst a))) 5
  have st52 : step i52 s52 = s57 := by
    unfold s57
    rw [step52 _ H52.live,out,used,← BitVec.ofNat_add,← BitVec.ofNat_add];rfl
  have f52 : Link e m a s52 s57 52 i52 [] :=
    link ha (s := s52) H52 img52 rfl (by unfold lengthOf;decide) st52 rfl rfl rfl (rfl)
  have H57 : At e s57 57 s57.mem := by
    refine ⟨H52.live,?_,rfl,?_,H52.direction,H52.fp⟩
    · change s52.rip + addr 5 = _;rw [H52.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H52.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s57 s52 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img57 : bytesLoaded (imageBytes (shape a)) e.base s57.mem := img52
  have W57 : Output a (dest a 0) := destCell he yes ok (by unfold words;omega)
  have ptr57 : s57.regs.get .r10 = addr (dest a 0) := by rfl
  obtain ⟨img60,w57⟩ := write ha img57 (dest a 0) (record a) W57.fit (recordBound he k) W57.allow
  have val57 : s57.regs.get .r11 = addr (record a) := len
  let s60 := lantern_db_size.next {s57 with mem := s57.mem.writeSize .q (addr (dest a 0)) (addr (record a))} 3
  have st57 : step i57 s57 = s60 := by
    unfold s60
    rw [step57 _ H57.live,ptr57,val57] <;> rfl
  have f57 : Link e m a s57 s60 57 i57 [⟨true,addr (dest a 0),8⟩] :=
    link ha (s := s57) H57 img57 rfl (by unfold lengthOf;decide) st57 rfl rfl rfl (by
      change [DataAccess.mk true (s57.regs.get .r10 + 0#64 + addr 0) 8] = _
      rw [BitVec.add_zero,BitVec.add_zero,ptr57])
  have H60 : At e s60 60 s60.mem := by
    refine ⟨H57.live,?_,rfl,H57.regs,H57.direction,H57.fp⟩
    change s57.rip + addr 3 = _;rw [H57.pc,BitVec.add_assoc];rfl
  have c1 : Copied m s60.mem.read a 1 := c0.push he ok (by unfold words;omega) rfl w57
  have W60 : Output a (dest a 1) := destCell he yes ok (by unfold words;omega)
  have ptr60 : s60.regs.get .r10 + addr 8 = addr (dest a 1) := by rw [show s60.regs.get .r10 = addr (dst a) from rfl,← BitVec.ofNat_add];rfl
  obtain ⟨img68,w60⟩ := write ha img60 (dest a 1) (1) W60.fit (by decide) W60.allow
  let s68 := lantern_db_size.next {s60 with mem := s60.mem.writeSize .q (addr (dest a 1)) (addr (1))} 8
  have st60 : step i60 s60 = s68 := by
    unfold s68
    rw [step60 _ H60.live,ptr60] <;> rfl
  have f60 : Link e m a s60 s68 60 i60 [⟨true,addr (dest a 1),8⟩] :=
    link ha (s := s60) H60 img60 rfl (by unfold lengthOf;decide) st60 rfl rfl rfl (by
      change [DataAccess.mk true (s60.regs.get .r10 + 0#64 + addr 8) 8] = _
      rw [BitVec.add_zero,ptr60])
  have H68 : At e s68 68 s68.mem := by
    refine ⟨H60.live,?_,rfl,H60.regs,H60.direction,H60.fp⟩
    change s60.rip + addr 8 = _;rw [H60.pc,BitVec.add_assoc];rfl
  have c2 : Copied m s68.mem.read a 2 := c1.push he ok (by unfold words;omega) rfl w60
  exact f52 (f57 (f60 (endpoint ha he yes ok s68 H68 img68 c2 event out flag used len rfl)))

private theorem fail (ha : admitted e m a) (he : Entry m a) (yes : Wanted a) (bad : ¬Room a)
    (s135 : Cpu) (H135 : At e s135 135 s135.mem) (img135 : bytesLoaded (imageBytes (shape a)) e.base s135.mem)
    (mem : s135.mem.read = m) : Tracks e m a s135 (shortPath e) := by
  let s140 := lantern_db_size.next (put s135 .rax (addr 1)) 5
  have st135 : step i135 s135 = s140 := by
    unfold s140
    exact movImmStep s135 .rax (addr 1) H135.live
  have f135 : Link e m a s135 s140 135 i135 [] :=
    link ha (s := s135) H135 img135 rfl (by unfold lengthOf;decide) st135 rfl rfl rfl (rfl)
  have H140 : At e s140 140 s140.mem := by
    refine ⟨H135.live,?_,rfl,?_,H135.direction,H135.fp⟩
    · change s135.rip + addr 5 = _;rw [H135.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H135.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s140 s135 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img140 : bytesLoaded (imageBytes (shape a)) e.base s140.mem := img135
  exact f135 (done he ha 140 rfl (by unfold lengthOf;decide) s140 H140 img140
    (show Post m a 1 s135.mem.read by rw [mem];exact reject m a yes bad))

set_option maxHeartbeats 4000000 in
private theorem checkRoom (ha : admitted e m a) (he : Entry m a) (yes : Wanted a)
    (s26 : Cpu) (H26 : At e s26 26 s26.mem) (img26 : bytesLoaded (imageBytes (shape a)) e.base s26.mem)
    (mem : s26.mem.read = m)
    (event : s26.regs.get .rdi = addr a.event) (out : s26.regs.get .rdx = addr a.out)
    (flag : s26.regs.get .rcx = addr a.flag) :
    Tracks e m a s26 (roomLog e a) := by
  have k := yes.1.1
  have ptr26 : s26.regs.get .rdi + addr 0 = addr (a.event+0) := by rw [show s26.regs.get .rdi = _ from event,← BitVec.ofNat_add] <;> rfl
  have val26 : s26.mem.readSize .q (addr (a.event+0)) = addr (a.bytes) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (eventCell he 0 (by decide) (by have := he.extent;omega)).fit]
    exact congrArg addr (by change u64At s26.mem.read _ = _;rw [mem];exact he.bytesEq)
  let s29 := lantern_db_size.next (put s26 .r11 (addr (a.bytes))) 3
  have st26 : step i26 s26 = s29 := by
    unfold s29
    refine Eq.trans (movRead s26 .r11 .rdi (addr 0) 3 H26.live) ?_
    rw [ptr26,val26] <;> rfl
  have f26 : Link e m a s26 s29 26 i26 [⟨false,addr (a.event+0),8⟩] :=
    link ha (s := s26) H26 img26 rfl (by unfold lengthOf;decide) st26 rfl rfl rfl (by
      change [DataAccess.mk false (s26.regs.get .rdi + 0#64 + addr 0) 8] = _
      rw [BitVec.add_zero,ptr26])
  have H29 : At e s29 29 s29.mem := by
    refine ⟨H26.live,?_,rfl,?_,H26.direction,H26.fp⟩
    · change s26.rip + addr 3 = _;rw [H26.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H26.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s29 s26 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img29 : bytesLoaded (imageBytes (shape a)) e.base s29.mem := img26
  let s33 := lantern_db_size.next {put s29 .r11 (addr (record a)) with flags := Flags.sub .q (addr a.bytes) 8 s29.flags} 4
  have st29 : step i29 s29 = s33 := by
    unfold s33
    rw [step29 _ H29.live,show s29.regs.get .r11 = addr a.bytes from rfl,show (8 : Val) = 8#64 from rfl,sizeEq he k]
  have f29 : Link e m a s29 s33 29 i29 [] :=
    link ha (s := s29) H29 img29 rfl (by unfold lengthOf;decide) st29 rfl rfl rfl (rfl)
  have H33 : At e s33 33 s33.mem := by
    refine ⟨H29.live,?_,rfl,?_,H29.direction,H29.fp⟩
    · change s29.rip + addr 4 = _;rw [H29.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H29.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s33 s29 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img33 : bytesLoaded (imageBytes (shape a)) e.base s33.mem := img29
  have ptr33 : s33.regs.get .rdx + addr 16 = addr (a.out+16) := by rw [show s33.regs.get .rdx = _ from out,← BitVec.ofNat_add] <;> rfl
  have val33 : s33.mem.readSize .q (addr (a.out+16)) = addr (a.used) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (header he 16 (by decide)).fit]
    exact congrArg addr (by change u64At s26.mem.read _ = _;rw [mem];exact he.usedEq)
  let s37 := lantern_db_size.next (put s33 .r9 (addr (a.used))) 4
  have st33 : step i33 s33 = s37 := by
    unfold s37
    refine Eq.trans (movRead s33 .r9 .rdx (addr 16) 4 H33.live) ?_
    rw [ptr33,val33] <;> rfl
  have f33 : Link e m a s33 s37 33 i33 [⟨false,addr (a.out+16),8⟩] :=
    link ha (s := s33) H33 img33 rfl (by unfold lengthOf;decide) st33 rfl rfl rfl (by
      change [DataAccess.mk false (s33.regs.get .rdx + 0#64 + addr 16) 8] = _
      rw [BitVec.add_zero,ptr33])
  have H37 : At e s37 37 s37.mem := by
    refine ⟨H33.live,?_,rfl,?_,H33.direction,H33.fp⟩
    · change s33.rip + addr 4 = _;rw [H33.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H33.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s37 s33 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img37 : bytesLoaded (imageBytes (shape a)) e.base s37.mem := img33
  have ptr37 : s37.regs.get .rdx + addr 0 = addr (a.out+0) := by rw [show s37.regs.get .rdx = _ from out,← BitVec.ofNat_add] <;> rfl
  have val37 : s37.mem.readSize .q (addr (a.out+0)) = addr (a.capacity) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (header he 0 (by decide)).fit]
    exact congrArg addr (by change u64At s26.mem.read _ = _;rw [mem];exact he.capacityEq)
  let s40 := lantern_db_size.next (put s37 .rax (addr (a.capacity))) 3
  have st37 : step i37 s37 = s40 := by
    unfold s40
    refine Eq.trans (movRead s37 .rax .rdx (addr 0) 3 H37.live) ?_
    rw [ptr37,val37] <;> rfl
  have f37 : Link e m a s37 s40 37 i37 [⟨false,addr (a.out+0),8⟩] :=
    link ha (s := s37) H37 img37 rfl (by unfold lengthOf;decide) st37 rfl rfl rfl (by
      change [DataAccess.mk false (s37.regs.get .rdx + 0#64 + addr 0) 8] = _
      rw [BitVec.add_zero,ptr37])
  have H40 : At e s40 40 s40.mem := by
    refine ⟨H37.live,?_,rfl,?_,H37.direction,H37.fp⟩
    · change s37.rip + addr 3 = _;rw [H37.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H37.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s40 s37 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img40 : bytesLoaded (imageBytes (shape a)) e.base s40.mem := img37
  let s44 := lantern_db_size.next {put s40 .rax (s40.regs.get .rax - 24) with flags := Flags.sub .q (s40.regs.get .rax) 24 s40.flags} 4
  have st40 : step i40 s40 = s44 := by
    unfold s44
    exact step40 _ H40.live
  have f40 : Link e m a s40 s44 40 i40 [] :=
    link ha (s := s40) H40 img40 rfl (by unfold lengthOf;decide) st40 rfl rfl rfl (rfl)
  have H44 : At e s44 44 s44.mem := by
    refine ⟨H40.live,?_,rfl,?_,H40.direction,H40.fp⟩
    · change s40.rip + addr 4 = _;rw [H40.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H40.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s44 s40 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img44 : bytesLoaded (imageBytes (shape a)) e.base s44.mem := img40
  let s47 := lantern_db_size.next {put s44 .rax (addr (a.capacity-24-a.used)) with flags := Flags.sub .q (addr a.capacity - 24#64) (addr a.used) s44.flags} 3
  have st44 : step i44 s44 = s47 := by
    unfold s47
    rw [step44 _ H44.live,show s44.regs.get .rax = addr a.capacity - 24#64 from rfl,show s44.regs.get .r9 = addr a.used from rfl,freeEq he]
  have f44 : Link e m a s44 s47 44 i44 [] :=
    link ha (s := s44) H44 img44 rfl (by unfold lengthOf;decide) st44 rfl rfl rfl (rfl)
  have H47 : At e s47 47 s47.mem := by
    refine ⟨H44.live,?_,rfl,?_,H44.direction,H44.fp⟩
    · change s44.rip + addr 3 = _;rw [H44.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H44.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s47 s44 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img47 : bytesLoaded (imageBytes (shape a)) e.base s47.mem := img44
  let s50 := lantern_db_size.next {s47 with flags := Flags.sub .q (addr (a.capacity-24-a.used)) (addr (record a)) s47.flags} 3
  have st47 : step i47 s47 = s50 := by
    unfold s50
    rw [step47 _ H47.live];rfl
  have f47 : Link e m a s47 s50 47 i47 [] :=
    link ha (s := s47) H47 img47 rfl (by unfold lengthOf;decide) st47 rfl rfl rfl (rfl)
  have H50 : At e s50 50 s50.mem := by
    refine ⟨H47.live,?_,rfl,?_,H47.direction,H47.fp⟩
    · change s47.rip + addr 3 = _;rw [H47.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H47.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s50 s47 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img50 : bytesLoaded (imageBytes (shape a)) e.base s50.mem := img47
  have flag50 : Cc.eval .b s50.flags = decide (¬Room a) := by
    change Cc.eval .b (Flags.sub .q (addr (a.capacity-24-a.used)) (addr (record a)) s47.flags) = _
    have := he.outFits
    unfold Fits at *
    rw [isLower (by omega) (recordBound he k)]
    apply decide_eq_decide.mpr
    unfold Room;omega
  let s52 := {s50 with rip := e.base + addr (if decide (¬Room a) then 135 else 52)}
  have st50 : step i50 s50 = s52 :=
    branchStep (len := 2) (off := 50) (d := 83) (dst := 135) .b e H50.pc H50.live
      (bytesLoaded_canonical_at img50 135 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag50
  have f50 : Link e m a s50 s52 50 i50 [] :=
    link ha (s := s50) H50 img50 rfl (by unfold lengthOf;decide) st50 rfl rfl rfl (rfl)
  have img52 : bytesLoaded (imageBytes (shape a)) e.base s52.mem := img50
  refine f26 (f29 (f33 (f37 (f40 (f44 (f47 (f50 (?_))))))))
  by_cases bad : ¬Room a
  · have H52 : At e s52 135 s52.mem :=
      ⟨H50.live,by unfold s52;rw [decide_eq_true bad];rfl,rfl,H50.regs,H50.direction,H50.fp⟩
    rw [ite_eq_left bad]
    exact fail ha he yes bad s52 H52 img52 mem
  have H52 : At e s52 52 s52.mem :=
      ⟨H50.live,by unfold s52;rw [decide_eq_false bad];rfl,rfl,H50.regs,H50.direction,H50.fp⟩
  rw [ite_eq_right bad]
  exact appendEvent ha he yes (Classical.byContradiction bad) s52 H52 img52 mem event out flag rfl rfl

private theorem checkSize (ha : admitted e m a) (he : Entry m a) (route : Routed a)
    (s16 : Cpu) (H16 : At e s16 16 s16.mem) (img16 : bytesLoaded (imageBytes (shape a)) e.base s16.mem)
    (mem : s16.mem.read = m)
    (event : s16.regs.get .rdi = addr a.event) (out : s16.regs.get .rdx = addr a.out)
    (flag : s16.regs.get .rcx = addr a.flag) :
    Tracks e m a s16 (sizeLog e a) := by
  have k := route.1
  have ptr16 : s16.regs.get .rdi + addr 56 = addr (a.event+56) := by rw [show s16.regs.get .rdi = _ from event,← BitVec.ofNat_add] <;> rfl
  have val16 : s16.mem.readSize .q (addr (a.event+56)) = addr (a.size) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (eventCell he 56 (by decide) (bodyRoom he k)).fit]
    exact congrArg addr (by change u64At s16.mem.read _ = _;rw [mem];exact (he.datagram k).2.1)
  let s24 := lantern_db_size.next {s16 with flags := Flags.sub .q (addr a.size) 1280 s16.flags} 8
  have st16 : step i16 s16 = s24 := by
    unfold s24
    rw [step16 _ H16.live,ptr16,val16]
  have f16 : Link e m a s16 s24 16 i16 [⟨false,addr (a.event+56),8⟩] :=
    link ha (s := s16) H16 img16 rfl (by unfold lengthOf;decide) st16 rfl rfl rfl (by
      change [DataAccess.mk false (s16.regs.get .rdi + 0#64 + addr 56) 8] = _
      rw [BitVec.add_zero,ptr16])
  have H24 : At e s24 24 s24.mem := by
    refine ⟨H16.live,?_,rfl,?_,H16.direction,H16.fp⟩
    · change s16.rip + addr 8 = _;rw [H16.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H16.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s24 s16 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img24 : bytesLoaded (imageBytes (shape a)) e.base s24.mem := img16
  have flag24 : Cc.eval .a s24.flags = decide (1280 < a.size) := by
    change Cc.eval .a (Flags.sub .q (addr a.size) 1280 s16.flags) = _
    rw [above,addr_exact (countBound he k)];rfl
  let s26 := {s24 with rip := e.base + addr (if decide (1280 < a.size) then 115 else 26)}
  have st24 : step i24 s24 = s26 :=
    branchStep (len := 2) (off := 24) (d := 89) (dst := 115) .a e H24.pc H24.live
      (bytesLoaded_canonical_at img24 115 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag24
  have f24 : Link e m a s24 s26 24 i24 [] :=
    link ha (s := s24) H24 img24 rfl (by unfold lengthOf;decide) st24 rfl rfl rfl (rfl)
  have img26 : bytesLoaded (imageBytes (shape a)) e.base s26.mem := img24
  refine f16 (f24 (?_))
  by_cases large : 1280 < a.size
  · have H26 : At e s26 115 s26.mem :=
      ⟨H24.live,by unfold s26;rw [decide_eq_true large];rfl,rfl,H24.regs,H24.direction,H24.fp⟩
    rw [ite_eq_left large]
    apply consume ha he s26 H26 img26 flag
    intro f w;apply dropped route large;rw [← mem];exact w
  have H26 : At e s26 26 s26.mem :=
      ⟨H24.live,by unfold s26;rw [decide_eq_false large];rfl,rfl,H24.regs,H24.direction,H24.fp⟩
  rw [ite_eq_right large]
  exact checkRoom ha he ⟨route,Nat.le_of_not_lt large⟩ s26 H26 img26 mem event out flag

private theorem checkSocket (ha : admitted e m a) (he : Entry m a) (k : a.kind = 24)
    (s7 : Cpu) (H7 : At e s7 7 s7.mem) (img7 : bytesLoaded (imageBytes (shape a)) e.base s7.mem)
    (mem : s7.mem.read = m)
    (event : s7.regs.get .rdi = addr a.event) (out : s7.regs.get .rdx = addr a.out)
    (flag : s7.regs.get .rcx = addr a.flag) (socket : s7.regs.get .rsi = addr a.socket) :
    Tracks e m a s7 (socketLog e a) := by
  have ptr7 : s7.regs.get .rdi + addr 16 = addr (a.event+16) := by rw [show s7.regs.get .rdi = _ from event,← BitVec.ofNat_add] <;> rfl
  have val7 : s7.mem.readSize .q (addr (a.event+16)) = addr (a.source) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (eventCell he 16 (by decide) (by have := bodyRoom he k;omega)).fit]
    exact congrArg addr (by change u64At s7.mem.read _ = _;rw [mem];exact (he.datagram k).1)
  let s11 := lantern_db_size.next (put s7 .rax (addr (a.source))) 4
  have st7 : step i7 s7 = s11 := by
    unfold s11
    refine Eq.trans (movRead s7 .rax .rdi (addr 16) 4 H7.live) ?_
    rw [ptr7,val7] <;> rfl
  have f7 : Link e m a s7 s11 7 i7 [⟨false,addr (a.event+16),8⟩] :=
    link ha (s := s7) H7 img7 rfl (by unfold lengthOf;decide) st7 rfl rfl rfl (by
      change [DataAccess.mk false (s7.regs.get .rdi + 0#64 + addr 16) 8] = _
      rw [BitVec.add_zero,ptr7])
  have H11 : At e s11 11 s11.mem := by
    refine ⟨H7.live,?_,rfl,?_,H7.direction,H7.fp⟩
    · change s7.rip + addr 4 = _;rw [H7.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H7.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s11 s7 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img11 : bytesLoaded (imageBytes (shape a)) e.base s11.mem := img7
  have ptr11 : s11.regs.get .rsi + addr 0 = addr (a.socket) := by rw [show s11.regs.get .rsi = _ from socket,← BitVec.ofNat_add] <;> rfl
  have val11 : s11.mem.readSize .q (addr (a.socket)) = addr (a.target) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (socketCell he).fit]
    exact congrArg addr (by change u64At s7.mem.read _ = _;rw [mem];exact he.targetEq)
  let s14 := lantern_db_size.next {s11 with flags := Flags.sub .q (addr a.source) (addr a.target) s11.flags} 3
  have st11 : step i11 s11 = s14 := by
    unfold s14
    rw [step11 _ H11.live,show s11.regs.get .rsi = _ from socket,val11];rfl
  have f11 : Link e m a s11 s14 11 i11 [⟨false,addr (a.socket),8⟩] :=
    link ha (s := s11) H11 img11 rfl (by unfold lengthOf;decide) st11 rfl rfl rfl (by
      change [DataAccess.mk false (s11.regs.get .rsi + 0#64 + addr 0) 8] = _
      rw [BitVec.add_zero,ptr11])
  have H14 : At e s14 14 s14.mem := by
    refine ⟨H11.live,?_,rfl,?_,H11.direction,H11.fp⟩
    · change s11.rip + addr 3 = _;rw [H11.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H11.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s14 s11 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img14 : bytesLoaded (imageBytes (shape a)) e.base s14.mem := img11
  have flag14 : Cc.eval .ne s14.flags = decide (a.source ≠ a.target) := by
    change Cc.eval .ne (Flags.sub .q (addr a.source) (addr a.target) s11.flags) = _
    rw [neq];apply decide_eq_decide.mpr;exact not_congr (eqSocket he k)
  let s16 := {s14 with rip := e.base + addr (if decide (a.source ≠ a.target) then 125 else 16)}
  have st14 : step i14 s14 = s16 :=
    branchStep (len := 2) (off := 14) (d := 109) (dst := 125) .ne e H14.pc H14.live
      (bytesLoaded_canonical_at img14 125 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag14
  have f14 : Link e m a s14 s16 14 i14 [] :=
    link ha (s := s14) H14 img14 rfl (by unfold lengthOf;decide) st14 rfl rfl rfl (rfl)
  have img16 : bytesLoaded (imageBytes (shape a)) e.base s16.mem := img14
  refine f7 (f11 (f14 (?_)))
  by_cases no : a.source ≠ a.target
  · have H16 : At e s16 125 s16.mem :=
      ⟨H14.live,by unfold s16;rw [decide_eq_true no];rfl,rfl,H14.regs,H14.direction,H14.fp⟩
    rw [ite_eq_left no]
    apply ignoreEvent ha he s16 H16 img16 flag
    intro f w;apply skipped (fun h => no h.2);rw [← mem];exact w
  have H16 : At e s16 16 s16.mem :=
      ⟨H14.live,by unfold s16;rw [decide_eq_false no];rfl,rfl,H14.regs,H14.direction,H14.fp⟩
  rw [ite_eq_right no]
  exact checkSize ha he ⟨k,Classical.byContradiction no⟩ s16 H16 img16 mem event out flag

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  change Tracks e m a e.cpu (itinerary e a)
  let s0 := e.cpu
  have H0 : At e s0 0 s0.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  have img0 := loaded ha H0
  have mem : s0.mem.read = m := funext ha.2.memory
  have event : s0.regs.get .rdi = addr a.event := ha.2.argValues 0 (by simp [argsList])
  have socket : s0.regs.get .rsi = addr a.socket := ha.2.argValues 1 (by simp [argsList])
  have out : s0.regs.get .rdx = addr a.out := ha.2.argValues 2 (by simp [argsList])
  have flag : s0.regs.get .rcx = addr a.flag := ha.2.argValues 3 (by simp [argsList])
  have ptr0 : s0.regs.get .rdi + addr 8 = addr (a.event+8) := by rw [show s0.regs.get .rdi = _ from event,← BitVec.ofNat_add] <;> rfl
  have val0 : s0.mem.readSize .q (addr (a.event+8)) = addr (a.kind) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (eventCell he 8 (by decide) he.extent).fit]
    exact congrArg addr (by change u64At s0.mem.read _ = _;rw [mem];exact he.kindEq)
  let s5 := lantern_db_size.next {s0 with flags := Flags.sub .q (addr a.kind) 24 s0.flags} 5
  have st0 : step i0 s0 = s5 := by
    unfold s5
    rw [step0 _ H0.live,ptr0,val0]
  have f0 : Link e m a s0 s5 0 i0 [⟨false,addr (a.event+8),8⟩] :=
    link ha (s := s0) H0 img0 rfl (by unfold lengthOf;decide) st0 rfl rfl rfl (by
      change [DataAccess.mk false (s0.regs.get .rdi + 0#64 + addr 8) 8] = _
      rw [BitVec.add_zero,ptr0])
  have H5 : At e s5 5 s5.mem := by
    refine ⟨H0.live,?_,rfl,?_,H0.direction,H0.fp⟩
    · change s0.rip + addr 5 = _;rw [H0.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H0.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s5 s0 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img5 : bytesLoaded (imageBytes (shape a)) e.base s5.mem := img0
  have flag5 : Cc.eval .ne s5.flags = decide (a.kind ≠ 24) := by
    change Cc.eval .ne (Flags.sub .q (addr a.kind) 24 s0.flags) = _
    rw [neq];apply decide_eq_decide.mpr;exact not_congr (eqKind he)
  let s7 := {s5 with rip := e.base + addr (if decide (a.kind ≠ 24) then 125 else 7)}
  have st5 : step i5 s5 = s7 :=
    branchStep (len := 2) (off := 5) (d := 118) (dst := 125) .ne e H5.pc H5.live
      (bytesLoaded_canonical_at img5 125 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag5
  have f5 : Link e m a s5 s7 5 i5 [] :=
    link ha (s := s5) H5 img5 rfl (by unfold lengthOf;decide) st5 rfl rfl rfl (rfl)
  have img7 : bytesLoaded (imageBytes (shape a)) e.base s7.mem := img5
  refine f0 (f5 (?_))
  by_cases no : a.kind ≠ 24
  · have H7 : At e s7 125 s7.mem :=
      ⟨H5.live,by unfold s7;rw [decide_eq_true no];rfl,rfl,H5.regs,H5.direction,H5.fp⟩
    rw [ite_eq_left no]
    apply ignoreEvent ha he s7 H7 img7 flag
    intro f w;apply skipped (fun h => no h.1);rw [← mem];exact w
  have H7 : At e s7 7 s7.mem :=
      ⟨H5.live,by unfold s7;rw [decide_eq_false no];rfl,rfl,H5.regs,H5.direction,H5.fp⟩
  rw [ite_eq_right no]
  exact checkSocket ha he (Classical.byContradiction no) s7 H7 img7 mem event out flag socket

private theorem safeHit (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    Safe e a (hit e a) 3 := by
  have nil : Allowed e a [] := by intro _ h;contradiction
  have ret : Allowed e a (returnData e) := nil.add (Or.inl rfl)
  exact ⟨Nat.le_refl _,ret.add (Or.inr (Or.inr ⟨_,8,(flagCell he).fit,(flagCell he).allow,rfl⟩))⟩

private theorem safeCopy (e : Env) (m : Memory) (a : Args)
    (he : Entry m a) (yes : Wanted a) (ok : Room a)
    {i n : Nat} (sum : i+n = words a) :
    Safe e a (copyLog e a i n) (5+5*n) := by
  have nil : Allowed e a [] := by intro _ h;contradiction
  have k := yes.1.1
  induction n generalizing i with
  | zero =>
    have finish := safeHit e m a he
    exact (finish.extend [(e.base+addr 108,i108),(e.base+addr 111,i111)] [⟨true,addr (a.out+16),8⟩]
        ((nil.add (Or.inr (Or.inr ⟨a.out+16,8,(usedCell he yes ok).fit,(usedCell he yes ok).allow,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)
  | succ n ih =>
    have hi : i < words a := by omega
    have rest := ih (i := i+1) (by omega)
    exact (rest.extend [(e.base+addr 90,i90),(e.base+addr 95,i95),(e.base+addr 99,i99),(e.base+addr 103,i103),(e.base+addr 106,i106)] [⟨false,addr (src a i),8⟩,⟨true,addr (dest a i),8⟩]
        (((nil.add (Or.inr (Or.inr ⟨dest a i,8,(destCell he yes ok hi).fit,(destCell he yes ok hi).allow,rfl⟩))).add (Or.inr (Or.inl ⟨src a i,8,(srcCell he k hi).fit,(srcCell he k hi).allow,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)

private theorem bounded (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    Safe e a (itinerary e a) (stepBound m a) := by
  have nil : Allowed e a [] := by intro _ h;contradiction
  have ret : Allowed e a (returnData e) := nil.add (Or.inl rfl)
  have missProof : Safe e a (miss e a) 3 :=
    ⟨Nat.le_refl _,ret.add (Or.inr (Or.inr ⟨_,8,(flagCell he).fit,(flagCell he).allow,rfl⟩))⟩
  unfold itinerary stepBound
  by_cases no : a.kind ≠ 24
  · rw [ite_eq_left no]
    exact (missProof.extend [(e.base+addr 0,i0),(e.base+addr 5,i5)] [⟨false,addr (a.event+8),8⟩]
        ((nil.add (Or.inr (Or.inl ⟨a.event+8,8,(eventCell he 8 (by decide) he.extent).fit,(eventCell he 8 (by decide) he.extent).allow,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)
  rw [ite_eq_right no,socketLog]
  have k : a.kind = 24 := Classical.byContradiction no
  by_cases diff : a.source ≠ a.target
  · rw [ite_eq_left diff]
    exact (missProof.extend [(e.base+addr 0,i0),(e.base+addr 5,i5),(e.base+addr 7,i7),(e.base+addr 11,i11),(e.base+addr 14,i14)] [⟨false,addr (a.event+8),8⟩,⟨false,addr (a.event+16),8⟩,⟨false,addr (a.socket),8⟩]
        ((((nil.add (Or.inr (Or.inl ⟨a.socket,8,(socketCell he).fit,(socketCell he).allow,rfl⟩))).add (Or.inr (Or.inl ⟨a.event+16,8,(eventCell he 16 (by decide) (by have := bodyRoom he k;omega)).fit,(eventCell he 16 (by decide) (by have := bodyRoom he k;omega)).allow,rfl⟩))).add (Or.inr (Or.inl ⟨a.event+8,8,(eventCell he 8 (by decide) he.extent).fit,(eventCell he 8 (by decide) he.extent).allow,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)
  rw [ite_eq_right diff,sizeLog]
  by_cases large : 1280 < a.size
  · rw [ite_eq_left large]
    have hitProof := safeHit e m a he
    exact (hitProof.extend [(e.base+addr 0,i0),(e.base+addr 5,i5),(e.base+addr 7,i7),(e.base+addr 11,i11),(e.base+addr 14,i14),(e.base+addr 16,i16),(e.base+addr 24,i24)] [⟨false,addr (a.event+8),8⟩,⟨false,addr (a.event+16),8⟩,⟨false,addr (a.socket),8⟩,⟨false,addr (a.event+56),8⟩]
        (((((nil.add (Or.inr (Or.inl ⟨a.event+56,8,(eventCell he 56 (by decide) (bodyRoom he k)).fit,(eventCell he 56 (by decide) (bodyRoom he k)).allow,rfl⟩))).add (Or.inr (Or.inl ⟨a.socket,8,(socketCell he).fit,(socketCell he).allow,rfl⟩))).add (Or.inr (Or.inl ⟨a.event+16,8,(eventCell he 16 (by decide) (by have := bodyRoom he k;omega)).fit,(eventCell he 16 (by decide) (by have := bodyRoom he k;omega)).allow,rfl⟩))).add (Or.inr (Or.inl ⟨a.event+8,8,(eventCell he 8 (by decide) he.extent).fit,(eventCell he 8 (by decide) he.extent).allow,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)
  rw [ite_eq_right large,roomLog]
  by_cases bad : ¬Room a
  · rw [ite_eq_left bad]
    have rejectProof : Safe e a (shortPath e) 2 := ⟨Nat.le_refl _,ret⟩
    exact (rejectProof.extend [(e.base+addr 0,i0),(e.base+addr 5,i5),(e.base+addr 7,i7),(e.base+addr 11,i11),(e.base+addr 14,i14),(e.base+addr 16,i16),(e.base+addr 24,i24),(e.base+addr 26,i26),(e.base+addr 29,i29),(e.base+addr 33,i33),(e.base+addr 37,i37),(e.base+addr 40,i40),(e.base+addr 44,i44),(e.base+addr 47,i47),(e.base+addr 50,i50)] [⟨false,addr (a.event+8),8⟩,⟨false,addr (a.event+16),8⟩,⟨false,addr (a.socket),8⟩,⟨false,addr (a.event+56),8⟩,⟨false,addr (a.event+0),8⟩,⟨false,addr (a.out+16),8⟩,⟨false,addr (a.out+0),8⟩]
        ((((((((nil.add (Or.inr (Or.inl ⟨a.out+0,8,(header he 0 (by decide)).fit,(header he 0 (by decide)).allow,rfl⟩))).add (Or.inr (Or.inl ⟨a.out+16,8,(header he 16 (by decide)).fit,(header he 16 (by decide)).allow,rfl⟩))).add (Or.inr (Or.inl ⟨a.event+0,8,(eventCell he 0 (by decide) (by have := he.extent;omega)).fit,(eventCell he 0 (by decide) (by have := he.extent;omega)).allow,rfl⟩))).add (Or.inr (Or.inl ⟨a.event+56,8,(eventCell he 56 (by decide) (bodyRoom he k)).fit,(eventCell he 56 (by decide) (bodyRoom he k)).allow,rfl⟩))).add (Or.inr (Or.inl ⟨a.socket,8,(socketCell he).fit,(socketCell he).allow,rfl⟩))).add (Or.inr (Or.inl ⟨a.event+16,8,(eventCell he 16 (by decide) (by have := bodyRoom he k;omega)).fit,(eventCell he 16 (by decide) (by have := bodyRoom he k;omega)).allow,rfl⟩))).add (Or.inr (Or.inl ⟨a.event+8,8,(eventCell he 8 (by decide) he.extent).fit,(eventCell he 8 (by decide) he.extent).allow,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)
  rw [ite_eq_right bad,appendLog,endpointLog]
  have yes : Wanted a := ⟨⟨k,Classical.byContradiction diff⟩,Nat.le_of_not_lt large⟩
  have ok : Room a := Classical.byContradiction bad
  have span := he.span k
  have len := width a
  have rest := safeCopy e m a he yes ok (i := 4) (n := words a-4) (by unfold words;omega)
  exact (rest.extend [(e.base+addr 0,i0),(e.base+addr 5,i5),(e.base+addr 7,i7),(e.base+addr 11,i11),(e.base+addr 14,i14),(e.base+addr 16,i16),(e.base+addr 24,i24),(e.base+addr 26,i26),(e.base+addr 29,i29),(e.base+addr 33,i33),(e.base+addr 37,i37),(e.base+addr 40,i40),(e.base+addr 44,i44),(e.base+addr 47,i47),(e.base+addr 50,i50),(e.base+addr 52,i52),(e.base+addr 57,i57),(e.base+addr 60,i60),(e.base+addr 68,i68),(e.base+addr 72,i72),(e.base+addr 76,i76),(e.base+addr 80,i80),(e.base+addr 84,i84)] [⟨false,addr (a.event+8),8⟩,⟨false,addr (a.event+16),8⟩,⟨false,addr (a.socket),8⟩,⟨false,addr (a.event+56),8⟩,⟨false,addr (a.event+0),8⟩,⟨false,addr (a.out+16),8⟩,⟨false,addr (a.out+0),8⟩,⟨true,addr (dest a 0),8⟩,⟨true,addr (dest a 1),8⟩,⟨false,addr (a.event+32),8⟩,⟨true,addr (dest a 2),8⟩,⟨false,addr (a.event+24),8⟩,⟨true,addr (dest a 3),8⟩]
        ((((((((((((((nil.add (Or.inr (Or.inr ⟨dest a 3,8,(destCell he yes ok (by unfold words;omega)).fit,(destCell he yes ok (by unfold words;omega)).allow,rfl⟩))).add (Or.inr (Or.inl ⟨a.event+24,8,(eventCell he 24 (by decide) (by have := bodyRoom he k;omega)).fit,(eventCell he 24 (by decide) (by have := bodyRoom he k;omega)).allow,rfl⟩))).add (Or.inr (Or.inr ⟨dest a 2,8,(destCell he yes ok (by unfold words;omega)).fit,(destCell he yes ok (by unfold words;omega)).allow,rfl⟩))).add (Or.inr (Or.inl ⟨a.event+32,8,(eventCell he 32 (by decide) (by have := bodyRoom he k;omega)).fit,(eventCell he 32 (by decide) (by have := bodyRoom he k;omega)).allow,rfl⟩))).add (Or.inr (Or.inr ⟨dest a 1,8,(destCell he yes ok (by unfold words;omega)).fit,(destCell he yes ok (by unfold words;omega)).allow,rfl⟩))).add (Or.inr (Or.inr ⟨dest a 0,8,(destCell he yes ok (by unfold words;omega)).fit,(destCell he yes ok (by unfold words;omega)).allow,rfl⟩))).add (Or.inr (Or.inl ⟨a.out+0,8,(header he 0 (by decide)).fit,(header he 0 (by decide)).allow,rfl⟩))).add (Or.inr (Or.inl ⟨a.out+16,8,(header he 16 (by decide)).fit,(header he 16 (by decide)).allow,rfl⟩))).add (Or.inr (Or.inl ⟨a.event+0,8,(eventCell he 0 (by decide) (by have := he.extent;omega)).fit,(eventCell he 0 (by decide) (by have := he.extent;omega)).allow,rfl⟩))).add (Or.inr (Or.inl ⟨a.event+56,8,(eventCell he 56 (by decide) (bodyRoom he k)).fit,(eventCell he 56 (by decide) (bodyRoom he k)).allow,rfl⟩))).add (Or.inr (Or.inl ⟨a.socket,8,(socketCell he).fit,(socketCell he).allow,rfl⟩))).add (Or.inr (Or.inl ⟨a.event+16,8,(eventCell he 16 (by decide) (by have := bodyRoom he k;omega)).fit,(eventCell he 16 (by decide) (by have := bodyRoom he k;omega)).allow,rfl⟩))).add (Or.inr (Or.inl ⟨a.event+8,8,(eventCell he 8 (by decide) he.extent).fit,(eventCell he 8 (by decide) he.extent).allow,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)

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
    fun q hq _ _ => hs.2 q hq, fun hn q _ => rollback hs.1 hn q, fun _ => rfl, ?_, Nat.le_of_eq hh, hlen,rfl⟩,habi.1⟩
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

  have copies (i n : Nat) : copyLog e₁ a i n = copyLog e₂ a i n := by
    induction n generalizing i with
    | zero => simp only [copyLog,hit,returnData,hp.1,hp.2.2.2.2.2.1]
    | succ n ih => rw [copyLog,copyLog,ih];simp only [hp.1]
  have eq : itinerary e₁ a = itinerary e₂ a := by
    simp only [itinerary,socketLog,sizeLog,roomLog,shortPath,appendLog,endpointLog,copies,
      miss,hit,returnData,hp.1,hp.2.2.2.2.2.1]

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

abbrev ControlTrace : Prop := Lantern.Reference.AppDvDatagram.ControlTrace machine controlExecution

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
end

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000

  let args : Args := ⟨.minimal,0x20000,0x20010,0x31000,0x31018,16,0,0,0,0,24,0⟩
  let mem : Mem := ((mkCodeMem base (imageBytes .minimal)).write 0x20000 16).write 0x31000 24
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((((Regs.set default .rdi (addr args.event)).set .rsi (addr args.socket)).set .rdx (addr args.out)).set .rcx (addr args.flag)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .minimal).size, fetchAt (imageBytes .minimal) (instrAt .minimal) base, bytesLoaded (imageBytes .minimal) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (intro h;change 0 = 24 at h;omega)
      | (decide +kernel)
  have written {p : Val} (hw : Writable args p) : Within 0x31018 8 p := hw.elim id (fun h => by have := h.1.1.1;change 0 = 24 at this;omega)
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
      rcases hi with rfl | rfl | rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by change i < 4 at hi; omega
      rcases h with rfl | rfl | rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
        rw [bodySize,show lengthOf .minimal = 141 by decide]; bv_omega
      · change ¬(Within 0x20000 16 p ∨ Within 0x20010 8 p ∨ Within 0x31000 24 p)
        unfold Within
        omega
      · intro w;have hw := written w; change Within 0x31018 8 p at hw;unfold Within at hw;omega
    · intro p hp
      have hw := written hp
      change Within 0x31018 8 p at hw
      unfold Within at hw
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
      rw [bodySize,show lengthOf .minimal = 141 by decide]; bv_omega

end Lantern.Proofs.X86_64.lantern_app_dv_datagram

namespace Lantern.X86_64.lantern_app_dv_datagram

abbrev machine := Lantern.Proofs.X86_64.lantern_app_dv_datagram.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_app_dv_datagram.stepBound

theorem equal : Lantern.Reference.AppDvDatagram.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_app_dv_datagram.equal

theorem publicTrace : Lantern.Reference.AppDvDatagram.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_app_dv_datagram.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AppDvDatagram.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_app_dv_datagram.nonVacuity

theorem controlTrace : Lantern.Proofs.X86_64.lantern_app_dv_datagram.ControlTrace :=
  Lantern.Proofs.X86_64.lantern_app_dv_datagram.controlTrace

end Lantern.X86_64.lantern_app_dv_datagram
