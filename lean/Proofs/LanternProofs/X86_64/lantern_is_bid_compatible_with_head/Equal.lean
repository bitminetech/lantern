import LanternReference.EpochReset
import LanternProofs.X86_64.lantern_seen_size.Tail
import LanternProofs.X86_64.lantern_db_size.Execution
import LanternProofs.IsBidCompatibleWithHead
import LanternModels.X86_64.lantern_is_bid_compatible_with_headImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.Proofs.X86_64.lantern_is_bid_compatible_with_head

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.IsBidCompatibleWithHead Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

open Lantern.Proofs.SeenSize (addr_exact)
open Lantern.Reference.EpochReset (Write)
open Lantern.Proofs.IsBidCompatibleWithHead
open lantern_db_size (put next movMemStep movImmStep successStep)

abbrev Shape := Preset
abbrev shape (a : Args) := a.preset
def imageBytes (_ : Shape) := lantern_is_bid_compatible_with_head.bytes0
def lengthOf (_ : Shape) := 71
abbrev stepBound (_ : Memory) (_ : Args) : Nat := 22

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev contract := spec


open lantern_seen_size (load imm32)
private abbrev i0 : Instr := load .rax 0 3
private abbrev i3 : Instr := load .rcx 8 4
private abbrev i7 : Instr := ⟨.bin .and .q (.reg .rax) (.reg .rcx),3⟩
private abbrev i10 : Instr := load .rdx 24 4
private abbrev i14 : Instr := load .r8 32 4
private abbrev i18 : Instr := ⟨.bin .or .q (.reg .rdx) (.reg .r8),3⟩
private abbrev i21 : Instr := load .r9 16 4
private abbrev i25 : Instr := ⟨.bin .and .q (.reg .rdx) (.reg .r9),3⟩
private abbrev i28 : Instr := ⟨.bin .and .q (.reg .rdx) (.reg .rax),3⟩
private abbrev i31 : Instr := load .r8 56 4
private abbrev i35 : Instr := ⟨.bin .xor .q (.reg .r8) (.reg .rcx),3⟩
private abbrev i38 : Instr := load .r9 48 4
private abbrev i42 : Instr := ⟨.bin .and .q (.reg .r8) (.reg .r9),3⟩
private abbrev i45 : Instr := ⟨.bin .xor .q (.reg .r8) (.reg .rcx),3⟩
private abbrev i48 : Instr := load .r9 40 4
private abbrev i52 : Instr := ⟨.bin .and .q (.reg .r8) (.reg .r9),3⟩
private abbrev i55 : Instr := ⟨.bin .xor .q (.reg .rax) (.imm 1),4⟩
private abbrev i59 : Instr := ⟨.bin .and .q (.reg .r8) (.reg .rax),3⟩
private abbrev i62 : Instr := ⟨.bin .or .q (.reg .rdx) (.reg .r8),3⟩
private abbrev i65 : Instr := ⟨.mov .q (.mem {base := some .rsi}) (.reg .rdx),3⟩
private abbrev i68 : Instr := zeroStatus
private abbrev i70 : Instr := returnInstr
def program (_ : Shape) : List (Nat × Instr × List UInt8) :=
  [(0,i0,[0x48, 0x8b, 0x7]),
   (3,i3,[0x48, 0x8b, 0x4f, 0x8]),
   (7,i7,[0x48, 0x21, 0xc8]),
   (10,i10,[0x48, 0x8b, 0x57, 0x18]),
   (14,i14,[0x4c, 0x8b, 0x47, 0x20]),
   (18,i18,[0x4c, 0x9, 0xc2]),
   (21,i21,[0x4c, 0x8b, 0x4f, 0x10]),
   (25,i25,[0x4c, 0x21, 0xca]),
   (28,i28,[0x48, 0x21, 0xc2]),
   (31,i31,[0x4c, 0x8b, 0x47, 0x38]),
   (35,i35,[0x49, 0x31, 0xc8]),
   (38,i38,[0x4c, 0x8b, 0x4f, 0x30]),
   (42,i42,[0x4d, 0x21, 0xc8]),
   (45,i45,[0x49, 0x31, 0xc8]),
   (48,i48,[0x4c, 0x8b, 0x4f, 0x28]),
   (52,i52,[0x4d, 0x21, 0xc8]),
   (55,i55,[0x48, 0x83, 0xf0, 0x1]),
   (59,i59,[0x49, 0x21, 0xc0]),
   (62,i62,[0x4c, 0x9, 0xc2]),
   (65,i65,[0x48, 0x89, 0x16]),
   (68,i68,[0x31, 0xc0]),
   (70,i70,[0xc3])]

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




private theorem step7 (s : Cpu) (h : Live s) :
    step i7 s = next {put s .rax ((s.regs.get .rax &&& s.regs.get .rcx)) with
      flags := Flags.logic .q ((s.regs.get .rax &&& s.regs.get .rcx)) (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor+1}} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,trunc_q] <;> rfl

private theorem step18 (s : Cpu) (h : Live s) :
    step i18 s = next {put s .rdx ((s.regs.get .rdx ||| s.regs.get .r8)) with
      flags := Flags.logic .q ((s.regs.get .rdx ||| s.regs.get .r8)) (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor+1}} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,trunc_q] <;> rfl

private theorem step25 (s : Cpu) (h : Live s) :
    step i25 s = next {put s .rdx ((s.regs.get .rdx &&& s.regs.get .r9)) with
      flags := Flags.logic .q ((s.regs.get .rdx &&& s.regs.get .r9)) (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor+1}} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,trunc_q] <;> rfl

private theorem step28 (s : Cpu) (h : Live s) :
    step i28 s = next {put s .rdx ((s.regs.get .rdx &&& s.regs.get .rax)) with
      flags := Flags.logic .q ((s.regs.get .rdx &&& s.regs.get .rax)) (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor+1}} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,trunc_q] <;> rfl

private theorem step35 (s : Cpu) (h : Live s) :
    step i35 s = next {put s .r8 ((s.regs.get .r8 ^^^ s.regs.get .rcx)) with
      flags := Flags.logic .q ((s.regs.get .r8 ^^^ s.regs.get .rcx)) (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor+1}} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,trunc_q] <;> rfl

private theorem step42 (s : Cpu) (h : Live s) :
    step i42 s = next {put s .r8 ((s.regs.get .r8 &&& s.regs.get .r9)) with
      flags := Flags.logic .q ((s.regs.get .r8 &&& s.regs.get .r9)) (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor+1}} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,trunc_q] <;> rfl

private theorem step45 (s : Cpu) (h : Live s) :
    step i45 s = next {put s .r8 ((s.regs.get .r8 ^^^ s.regs.get .rcx)) with
      flags := Flags.logic .q ((s.regs.get .r8 ^^^ s.regs.get .rcx)) (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor+1}} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,trunc_q] <;> rfl

private theorem step52 (s : Cpu) (h : Live s) :
    step i52 s = next {put s .r8 ((s.regs.get .r8 &&& s.regs.get .r9)) with
      flags := Flags.logic .q ((s.regs.get .r8 &&& s.regs.get .r9)) (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor+1}} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,trunc_q] <;> rfl

private theorem step55 (s : Cpu) (h : Live s) :
    step i55 s = next {put s .rax ((s.regs.get .rax ^^^ 1)) with
      flags := Flags.logic .q ((s.regs.get .rax ^^^ 1)) (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor+1}} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,trunc_q] <;> rfl

private theorem step59 (s : Cpu) (h : Live s) :
    step i59 s = next {put s .r8 ((s.regs.get .r8 &&& s.regs.get .rax)) with
      flags := Flags.logic .q ((s.regs.get .r8 &&& s.regs.get .rax)) (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor+1}} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,trunc_q] <;> rfl

private theorem step62 (s : Cpu) (h : Live s) :
    step i62 s = next {put s .rdx ((s.regs.get .rdx ||| s.regs.get .r8)) with
      flags := Flags.logic .q ((s.regs.get .rdx ||| s.regs.get .r8)) (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor+1}} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,trunc_q] <;> rfl

private theorem step65 (s : Cpu) (h : Live s) :
    step i65 s = next {s with mem := s.mem.writeSize .q (s.regs.get .rsi) (s.regs.get .rdx)} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,trunc_q] <;> rfl

def answer (e : Env) (a : Args) : Path := ⟨[(e.base+addr 65,i65),(e.base+addr 68,i68),(e.base+addr 70,i70)],[⟨true,addr (a.out),8⟩] ++ returnData e⟩
def path14 (e : Env) (a : Args) := prefixPath [(e.base+addr 48,i48),(e.base+addr 52,i52),(e.base+addr 55,i55),(e.base+addr 59,i59),(e.base+addr 62,i62)] [⟨false,addr (a.view+40),8⟩] (answer e a)
def path9 (e : Env) (a : Args) := prefixPath [(e.base+addr 31,i31),(e.base+addr 35,i35),(e.base+addr 38,i38),(e.base+addr 42,i42),(e.base+addr 45,i45)] [⟨false,addr (a.view+56),8⟩,⟨false,addr (a.view+48),8⟩] (path14 e a)
def path5 (e : Env) (a : Args) := prefixPath [(e.base+addr 18,i18),(e.base+addr 21,i21),(e.base+addr 25,i25),(e.base+addr 28,i28)] [⟨false,addr (a.view+16),8⟩] (path9 e a)
def itinerary (e : Env) (a : Args) := prefixPath [(e.base+addr 0,i0),(e.base+addr 3,i3),(e.base+addr 7,i7),(e.base+addr 10,i10),(e.base+addr 14,i14)] [⟨false,addr (a.view),8⟩,⟨false,addr (a.view+8),8⟩,⟨false,addr (a.view+24),8⟩,⟨false,addr (a.view+32),8⟩] (path5 e a)
def trace (e : Env) (_m : Memory) (a : Args) := (itinerary e a).log
def accesses (e : Env) (_m : Memory) (a : Args) := (itinerary e a).data

private theorem publish (he : Entry m a) (ha : admitted e m a)
    (s65 : Cpu) (H65 : At e s65 65 s65.mem) (img65 : bytesLoaded (imageBytes (shape a)) e.base s65.mem)
    (mem : s65.mem.read = m) (out : s65.regs.get .rsi = addr a.out)
    (v : s65.regs.get .rdx = addr (flag a).toNat) : Tracks e m a s65 (answer e a) := by
  obtain ⟨img68,w⟩ := write ha img65 a.out (flag a).toNat he.outFit (flag_lt a) (fun _ hw => hw)
  let s68 := next {s65 with mem := s65.mem.writeSize .q (addr a.out) (addr (flag a).toNat)} 3
  have st65 : step i65 s65 = s68 := by
    rw [step65 _ H65.live,out,v]
  have f65 : Link e m a s65 s68 65 i65 [⟨true,addr (a.out),8⟩] :=
    link ha (s := s65) H65 img65 rfl (by unfold lengthOf;decide) st65 rfl rfl rfl (by
      change [DataAccess.mk true (s65.regs.get .rsi + 0#64 + 0#64) 8] = _
      rw [out,BitVec.add_zero,BitVec.add_zero])
  have H68 : At e s68 68 s68.mem := by
    refine ⟨H65.live,?_,rfl,H65.regs,H65.direction,H65.fp⟩
    change s65.rip + addr 3 = _;rw [H65.pc,BitVec.add_assoc];rfl
  let s70 := next {put s68 .rax 0 with flags := Flags.logic .d 0 (s68.oracle.bits s68.oracle.cursor) s68.flags, oracle := { s68.oracle with cursor := s68.oracle.cursor + 1 }} 2
  have st68 : step i68 s68 = s70 := by
    exact successStep s68 H68.live
  have f68 : Link e m a s68 s70 68 i68 [] :=
    link ha (s := s68) H68 img68 rfl (by unfold lengthOf;decide) st68 rfl rfl rfl (rfl)
  have H70 : At e s70 70 s70.mem := by
    refine ⟨H68.live,?_,rfl,?_,H68.direction,H68.fp⟩
    · change s68.rip + addr 2 = _;rw [H68.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H68.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s70 s68 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img70 : bytesLoaded (imageBytes (shape a)) e.base s70.mem := img68
  have post : Post m a 0 s70.mem.read := by
    refine accepted w.holds.2 ?_
    rw [← mem];exact w.frame
  exact f65 (f68 (done he ha 70 rfl (by unfold lengthOf;decide) s70 H70 img70 post))

private theorem stage48 (he : Entry m a) (ha : admitted e m a)
    (s48 : Cpu) (H48 : At e s48 48 s48.mem) (img48 : bytesLoaded (imageBytes (shape a)) e.base s48.mem)
    (mem : s48.mem.read = m) (view : s48.regs.get .rdi = addr a.view)
    (out : s48.regs.get .rsi = addr a.out)
    (r0 : s48.regs.get .rax = (addr a.parent.toNat &&& addr a.payload.toNat))
    (r2 : s48.regs.get .rdx = (((addr a.late.toNat ||| addr a.equiv.toNat) &&& addr a.adjacent.toNat) &&& (addr a.parent.toNat &&& addr a.payload.toNat)))
    (r3 : s48.regs.get .r8 = (((addr a.block.toNat ^^^ addr a.payload.toNat) &&& addr a.full.toNat) ^^^ addr a.payload.toNat))
    : Tracks e m a s48 (path14 e a) := by
  have hb : a.view+64 ≤ 2^64 := he.viewFit
  have ptr48 : s48.regs.get .rdi = addr a.view := view
  have val48 : s48.mem.readSize .q (addr (a.view+40)) = addr a.head.toNat := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    rw [show s48.mem.read = m from mem];exact congrArg addr he.headEq
  let s52 := next (put s48 .r9 (addr a.head.toNat)) 4
  have st48 : step i48 s48 = s52 := by
    refine Eq.trans (lantern_seen_size.movMemStep s48 .r9 40 4 H48.live) ?_
    change next (put s48 .r9 (s48.mem.readSize .q (s48.regs.get .rdi + addr 40))) _ = _
    rw [ptr48,← BitVec.ofNat_add,val48] <;> rfl
  have f48 : Link e m a s48 s52 48 i48 [⟨false,addr (a.view+40),8⟩] :=
    link ha (s := s48) H48 img48 rfl (by unfold lengthOf;decide) st48 rfl rfl rfl (by
      change [DataAccess.mk false (s48.regs.get .rdi + 0#64 + addr 40) 8] = _
      rw [ptr48,BitVec.add_zero,← BitVec.ofNat_add] <;> rfl)
  have H52 : At e s52 52 s52.mem := by
    refine ⟨H48.live,?_,rfl,?_,H48.direction,H48.fp⟩
    · change s48.rip + addr 4 = _;rw [H48.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H48.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s52 s48 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img52 : bytesLoaded (imageBytes (shape a)) e.base s52.mem := img48
  let s55 := next {put s52 .r8 (((((addr a.block.toNat ^^^ addr a.payload.toNat) &&& addr a.full.toNat) ^^^ addr a.payload.toNat) &&& addr a.head.toNat)) with
      flags := Flags.logic .q (((((addr a.block.toNat ^^^ addr a.payload.toNat) &&& addr a.full.toNat) ^^^ addr a.payload.toNat) &&& addr a.head.toNat)) (s52.oracle.bits s52.oracle.cursor) s52.flags
      oracle := {s52.oracle with cursor := s52.oracle.cursor+1}} 3
  have st52 : step i52 s52 = s55 := by
    rw [step52 _ H52.live,
      show s52.regs.get .r8 = (((addr a.block.toNat ^^^ addr a.payload.toNat) &&& addr a.full.toNat) ^^^ addr a.payload.toNat) from r3,
      show s52.regs.get .r9 = addr a.head.toNat from rfl]
  have f52 : Link e m a s52 s55 52 i52 [] :=
    link ha (s := s52) H52 img52 rfl (by unfold lengthOf;decide) st52 rfl rfl rfl (rfl)
  have H55 : At e s55 55 s55.mem := by
    refine ⟨H52.live,?_,rfl,?_,H52.direction,H52.fp⟩
    · change s52.rip + addr 3 = _;rw [H52.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H52.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s55 s52 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img55 : bytesLoaded (imageBytes (shape a)) e.base s55.mem := img52
  let s59 := next {put s55 .rax (((addr a.parent.toNat &&& addr a.payload.toNat) ^^^ 1#64)) with
      flags := Flags.logic .q (((addr a.parent.toNat &&& addr a.payload.toNat) ^^^ 1#64)) (s55.oracle.bits s55.oracle.cursor) s55.flags
      oracle := {s55.oracle with cursor := s55.oracle.cursor+1}} 4
  have st55 : step i55 s55 = s59 := by
    rw [step55 _ H55.live,
      show s55.regs.get .rax = (addr a.parent.toNat &&& addr a.payload.toNat) from r0];rfl
  have f55 : Link e m a s55 s59 55 i55 [] :=
    link ha (s := s55) H55 img55 rfl (by unfold lengthOf;decide) st55 rfl rfl rfl (rfl)
  have H59 : At e s59 59 s59.mem := by
    refine ⟨H55.live,?_,rfl,?_,H55.direction,H55.fp⟩
    · change s55.rip + addr 4 = _;rw [H55.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H55.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s59 s55 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img59 : bytesLoaded (imageBytes (shape a)) e.base s59.mem := img55
  let s62 := next {put s59 .r8 ((((((addr a.block.toNat ^^^ addr a.payload.toNat) &&& addr a.full.toNat) ^^^ addr a.payload.toNat) &&& addr a.head.toNat) &&& ((addr a.parent.toNat &&& addr a.payload.toNat) ^^^ 1#64))) with
      flags := Flags.logic .q ((((((addr a.block.toNat ^^^ addr a.payload.toNat) &&& addr a.full.toNat) ^^^ addr a.payload.toNat) &&& addr a.head.toNat) &&& ((addr a.parent.toNat &&& addr a.payload.toNat) ^^^ 1#64))) (s59.oracle.bits s59.oracle.cursor) s59.flags
      oracle := {s59.oracle with cursor := s59.oracle.cursor+1}} 3
  have st59 : step i59 s59 = s62 := by
    rw [step59 _ H59.live,
      show s59.regs.get .r8 = ((((addr a.block.toNat ^^^ addr a.payload.toNat) &&& addr a.full.toNat) ^^^ addr a.payload.toNat) &&& addr a.head.toNat) from rfl,
      show s59.regs.get .rax = ((addr a.parent.toNat &&& addr a.payload.toNat) ^^^ 1#64) from rfl]
  have f59 : Link e m a s59 s62 59 i59 [] :=
    link ha (s := s59) H59 img59 rfl (by unfold lengthOf;decide) st59 rfl rfl rfl (rfl)
  have H62 : At e s62 62 s62.mem := by
    refine ⟨H59.live,?_,rfl,?_,H59.direction,H59.fp⟩
    · change s59.rip + addr 3 = _;rw [H59.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H59.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s62 s59 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img62 : bytesLoaded (imageBytes (shape a)) e.base s62.mem := img59
  let s65 := next {put s62 .rdx (((((addr a.late.toNat ||| addr a.equiv.toNat) &&& addr a.adjacent.toNat) &&& (addr a.parent.toNat &&& addr a.payload.toNat)) ||| (((((addr a.block.toNat ^^^ addr a.payload.toNat) &&& addr a.full.toNat) ^^^ addr a.payload.toNat) &&& addr a.head.toNat) &&& ((addr a.parent.toNat &&& addr a.payload.toNat) ^^^ 1#64)))) with
      flags := Flags.logic .q (((((addr a.late.toNat ||| addr a.equiv.toNat) &&& addr a.adjacent.toNat) &&& (addr a.parent.toNat &&& addr a.payload.toNat)) ||| (((((addr a.block.toNat ^^^ addr a.payload.toNat) &&& addr a.full.toNat) ^^^ addr a.payload.toNat) &&& addr a.head.toNat) &&& ((addr a.parent.toNat &&& addr a.payload.toNat) ^^^ 1#64)))) (s62.oracle.bits s62.oracle.cursor) s62.flags
      oracle := {s62.oracle with cursor := s62.oracle.cursor+1}} 3
  have st62 : step i62 s62 = s65 := by
    rw [step62 _ H62.live,
      show s62.regs.get .rdx = (((addr a.late.toNat ||| addr a.equiv.toNat) &&& addr a.adjacent.toNat) &&& (addr a.parent.toNat &&& addr a.payload.toNat)) from r2,
      show s62.regs.get .r8 = (((((addr a.block.toNat ^^^ addr a.payload.toNat) &&& addr a.full.toNat) ^^^ addr a.payload.toNat) &&& addr a.head.toNat) &&& ((addr a.parent.toNat &&& addr a.payload.toNat) ^^^ 1#64)) from rfl]
  have f62 : Link e m a s62 s65 62 i62 [] :=
    link ha (s := s62) H62 img62 rfl (by unfold lengthOf;decide) st62 rfl rfl rfl (rfl)
  have H65 : At e s65 65 s65.mem := by
    refine ⟨H62.live,?_,rfl,?_,H62.direction,H62.fp⟩
    · change s62.rip + addr 3 = _;rw [H62.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H62.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s65 s62 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img65 : bytesLoaded (imageBytes (shape a)) e.base s65.mem := img62
  exact f48 (f52 (f55 (f59 (f62 (publish he ha s65 H65 img65 mem out (IsBidCompatibleWithHead.bits a))))))

private theorem stage31 (he : Entry m a) (ha : admitted e m a)
    (s31 : Cpu) (H31 : At e s31 31 s31.mem) (img31 : bytesLoaded (imageBytes (shape a)) e.base s31.mem)
    (mem : s31.mem.read = m) (view : s31.regs.get .rdi = addr a.view)
    (out : s31.regs.get .rsi = addr a.out)
    (r0 : s31.regs.get .rax = (addr a.parent.toNat &&& addr a.payload.toNat))
    (r1 : s31.regs.get .rcx = addr a.payload.toNat)
    (r2 : s31.regs.get .rdx = (((addr a.late.toNat ||| addr a.equiv.toNat) &&& addr a.adjacent.toNat) &&& (addr a.parent.toNat &&& addr a.payload.toNat)))
    : Tracks e m a s31 (path9 e a) := by
  have hb : a.view+64 ≤ 2^64 := he.viewFit
  have ptr31 : s31.regs.get .rdi = addr a.view := view
  have val31 : s31.mem.readSize .q (addr (a.view+56)) = addr a.block.toNat := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    rw [show s31.mem.read = m from mem];exact congrArg addr he.blockEq
  let s35 := next (put s31 .r8 (addr a.block.toNat)) 4
  have st31 : step i31 s31 = s35 := by
    refine Eq.trans (lantern_seen_size.movMemStep s31 .r8 56 4 H31.live) ?_
    change next (put s31 .r8 (s31.mem.readSize .q (s31.regs.get .rdi + addr 56))) _ = _
    rw [ptr31,← BitVec.ofNat_add,val31] <;> rfl
  have f31 : Link e m a s31 s35 31 i31 [⟨false,addr (a.view+56),8⟩] :=
    link ha (s := s31) H31 img31 rfl (by unfold lengthOf;decide) st31 rfl rfl rfl (by
      change [DataAccess.mk false (s31.regs.get .rdi + 0#64 + addr 56) 8] = _
      rw [ptr31,BitVec.add_zero,← BitVec.ofNat_add] <;> rfl)
  have H35 : At e s35 35 s35.mem := by
    refine ⟨H31.live,?_,rfl,?_,H31.direction,H31.fp⟩
    · change s31.rip + addr 4 = _;rw [H31.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H31.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s35 s31 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img35 : bytesLoaded (imageBytes (shape a)) e.base s35.mem := img31
  let s38 := next {put s35 .r8 ((addr a.block.toNat ^^^ addr a.payload.toNat)) with
      flags := Flags.logic .q ((addr a.block.toNat ^^^ addr a.payload.toNat)) (s35.oracle.bits s35.oracle.cursor) s35.flags
      oracle := {s35.oracle with cursor := s35.oracle.cursor+1}} 3
  have st35 : step i35 s35 = s38 := by
    rw [step35 _ H35.live,
      show s35.regs.get .r8 = addr a.block.toNat from rfl,
      show s35.regs.get .rcx = addr a.payload.toNat from r1]
  have f35 : Link e m a s35 s38 35 i35 [] :=
    link ha (s := s35) H35 img35 rfl (by unfold lengthOf;decide) st35 rfl rfl rfl (rfl)
  have H38 : At e s38 38 s38.mem := by
    refine ⟨H35.live,?_,rfl,?_,H35.direction,H35.fp⟩
    · change s35.rip + addr 3 = _;rw [H35.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H35.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s38 s35 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img38 : bytesLoaded (imageBytes (shape a)) e.base s38.mem := img35
  have ptr38 : s38.regs.get .rdi = addr a.view := view
  have val38 : s38.mem.readSize .q (addr (a.view+48)) = addr a.full.toNat := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    rw [show s38.mem.read = m from mem];exact congrArg addr he.fullEq
  let s42 := next (put s38 .r9 (addr a.full.toNat)) 4
  have st38 : step i38 s38 = s42 := by
    refine Eq.trans (lantern_seen_size.movMemStep s38 .r9 48 4 H38.live) ?_
    change next (put s38 .r9 (s38.mem.readSize .q (s38.regs.get .rdi + addr 48))) _ = _
    rw [ptr38,← BitVec.ofNat_add,val38] <;> rfl
  have f38 : Link e m a s38 s42 38 i38 [⟨false,addr (a.view+48),8⟩] :=
    link ha (s := s38) H38 img38 rfl (by unfold lengthOf;decide) st38 rfl rfl rfl (by
      change [DataAccess.mk false (s38.regs.get .rdi + 0#64 + addr 48) 8] = _
      rw [ptr38,BitVec.add_zero,← BitVec.ofNat_add] <;> rfl)
  have H42 : At e s42 42 s42.mem := by
    refine ⟨H38.live,?_,rfl,?_,H38.direction,H38.fp⟩
    · change s38.rip + addr 4 = _;rw [H38.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H38.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s42 s38 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img42 : bytesLoaded (imageBytes (shape a)) e.base s42.mem := img38
  let s45 := next {put s42 .r8 (((addr a.block.toNat ^^^ addr a.payload.toNat) &&& addr a.full.toNat)) with
      flags := Flags.logic .q (((addr a.block.toNat ^^^ addr a.payload.toNat) &&& addr a.full.toNat)) (s42.oracle.bits s42.oracle.cursor) s42.flags
      oracle := {s42.oracle with cursor := s42.oracle.cursor+1}} 3
  have st42 : step i42 s42 = s45 := by
    rw [step42 _ H42.live,
      show s42.regs.get .r8 = (addr a.block.toNat ^^^ addr a.payload.toNat) from rfl,
      show s42.regs.get .r9 = addr a.full.toNat from rfl]
  have f42 : Link e m a s42 s45 42 i42 [] :=
    link ha (s := s42) H42 img42 rfl (by unfold lengthOf;decide) st42 rfl rfl rfl (rfl)
  have H45 : At e s45 45 s45.mem := by
    refine ⟨H42.live,?_,rfl,?_,H42.direction,H42.fp⟩
    · change s42.rip + addr 3 = _;rw [H42.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H42.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s45 s42 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img45 : bytesLoaded (imageBytes (shape a)) e.base s45.mem := img42
  let s48 := next {put s45 .r8 ((((addr a.block.toNat ^^^ addr a.payload.toNat) &&& addr a.full.toNat) ^^^ addr a.payload.toNat)) with
      flags := Flags.logic .q ((((addr a.block.toNat ^^^ addr a.payload.toNat) &&& addr a.full.toNat) ^^^ addr a.payload.toNat)) (s45.oracle.bits s45.oracle.cursor) s45.flags
      oracle := {s45.oracle with cursor := s45.oracle.cursor+1}} 3
  have st45 : step i45 s45 = s48 := by
    rw [step45 _ H45.live,
      show s45.regs.get .r8 = ((addr a.block.toNat ^^^ addr a.payload.toNat) &&& addr a.full.toNat) from rfl,
      show s45.regs.get .rcx = addr a.payload.toNat from r1]
  have f45 : Link e m a s45 s48 45 i45 [] :=
    link ha (s := s45) H45 img45 rfl (by unfold lengthOf;decide) st45 rfl rfl rfl (rfl)
  have H48 : At e s48 48 s48.mem := by
    refine ⟨H45.live,?_,rfl,?_,H45.direction,H45.fp⟩
    · change s45.rip + addr 3 = _;rw [H45.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H45.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s48 s45 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img48 : bytesLoaded (imageBytes (shape a)) e.base s48.mem := img45
  exact f31 (f35 (f38 (f42 (f45 (stage48 he ha s48 H48 img48 mem view out r0 r2 rfl)))))

private theorem stage18 (he : Entry m a) (ha : admitted e m a)
    (s18 : Cpu) (H18 : At e s18 18 s18.mem) (img18 : bytesLoaded (imageBytes (shape a)) e.base s18.mem)
    (mem : s18.mem.read = m) (view : s18.regs.get .rdi = addr a.view)
    (out : s18.regs.get .rsi = addr a.out)
    (r0 : s18.regs.get .rax = (addr a.parent.toNat &&& addr a.payload.toNat))
    (r1 : s18.regs.get .rcx = addr a.payload.toNat)
    (r2 : s18.regs.get .rdx = addr a.late.toNat)
    (r3 : s18.regs.get .r8 = addr a.equiv.toNat)
    : Tracks e m a s18 (path5 e a) := by
  have hb : a.view+64 ≤ 2^64 := he.viewFit
  let s21 := next {put s18 .rdx ((addr a.late.toNat ||| addr a.equiv.toNat)) with
      flags := Flags.logic .q ((addr a.late.toNat ||| addr a.equiv.toNat)) (s18.oracle.bits s18.oracle.cursor) s18.flags
      oracle := {s18.oracle with cursor := s18.oracle.cursor+1}} 3
  have st18 : step i18 s18 = s21 := by
    rw [step18 _ H18.live,
      show s18.regs.get .rdx = addr a.late.toNat from r2,
      show s18.regs.get .r8 = addr a.equiv.toNat from r3]
  have f18 : Link e m a s18 s21 18 i18 [] :=
    link ha (s := s18) H18 img18 rfl (by unfold lengthOf;decide) st18 rfl rfl rfl (rfl)
  have H21 : At e s21 21 s21.mem := by
    refine ⟨H18.live,?_,rfl,?_,H18.direction,H18.fp⟩
    · change s18.rip + addr 3 = _;rw [H18.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H18.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s21 s18 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img21 : bytesLoaded (imageBytes (shape a)) e.base s21.mem := img18
  have ptr21 : s21.regs.get .rdi = addr a.view := view
  have val21 : s21.mem.readSize .q (addr (a.view+16)) = addr a.adjacent.toNat := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    rw [show s21.mem.read = m from mem];exact congrArg addr he.adjacentEq
  let s25 := next (put s21 .r9 (addr a.adjacent.toNat)) 4
  have st21 : step i21 s21 = s25 := by
    refine Eq.trans (lantern_seen_size.movMemStep s21 .r9 16 4 H21.live) ?_
    change next (put s21 .r9 (s21.mem.readSize .q (s21.regs.get .rdi + addr 16))) _ = _
    rw [ptr21,← BitVec.ofNat_add,val21] <;> rfl
  have f21 : Link e m a s21 s25 21 i21 [⟨false,addr (a.view+16),8⟩] :=
    link ha (s := s21) H21 img21 rfl (by unfold lengthOf;decide) st21 rfl rfl rfl (by
      change [DataAccess.mk false (s21.regs.get .rdi + 0#64 + addr 16) 8] = _
      rw [ptr21,BitVec.add_zero,← BitVec.ofNat_add] <;> rfl)
  have H25 : At e s25 25 s25.mem := by
    refine ⟨H21.live,?_,rfl,?_,H21.direction,H21.fp⟩
    · change s21.rip + addr 4 = _;rw [H21.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H21.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s25 s21 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img25 : bytesLoaded (imageBytes (shape a)) e.base s25.mem := img21
  let s28 := next {put s25 .rdx (((addr a.late.toNat ||| addr a.equiv.toNat) &&& addr a.adjacent.toNat)) with
      flags := Flags.logic .q (((addr a.late.toNat ||| addr a.equiv.toNat) &&& addr a.adjacent.toNat)) (s25.oracle.bits s25.oracle.cursor) s25.flags
      oracle := {s25.oracle with cursor := s25.oracle.cursor+1}} 3
  have st25 : step i25 s25 = s28 := by
    rw [step25 _ H25.live,
      show s25.regs.get .rdx = (addr a.late.toNat ||| addr a.equiv.toNat) from rfl,
      show s25.regs.get .r9 = addr a.adjacent.toNat from rfl]
  have f25 : Link e m a s25 s28 25 i25 [] :=
    link ha (s := s25) H25 img25 rfl (by unfold lengthOf;decide) st25 rfl rfl rfl (rfl)
  have H28 : At e s28 28 s28.mem := by
    refine ⟨H25.live,?_,rfl,?_,H25.direction,H25.fp⟩
    · change s25.rip + addr 3 = _;rw [H25.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H25.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s28 s25 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img28 : bytesLoaded (imageBytes (shape a)) e.base s28.mem := img25
  let s31 := next {put s28 .rdx ((((addr a.late.toNat ||| addr a.equiv.toNat) &&& addr a.adjacent.toNat) &&& (addr a.parent.toNat &&& addr a.payload.toNat))) with
      flags := Flags.logic .q ((((addr a.late.toNat ||| addr a.equiv.toNat) &&& addr a.adjacent.toNat) &&& (addr a.parent.toNat &&& addr a.payload.toNat))) (s28.oracle.bits s28.oracle.cursor) s28.flags
      oracle := {s28.oracle with cursor := s28.oracle.cursor+1}} 3
  have st28 : step i28 s28 = s31 := by
    rw [step28 _ H28.live,
      show s28.regs.get .rdx = ((addr a.late.toNat ||| addr a.equiv.toNat) &&& addr a.adjacent.toNat) from rfl,
      show s28.regs.get .rax = (addr a.parent.toNat &&& addr a.payload.toNat) from r0]
  have f28 : Link e m a s28 s31 28 i28 [] :=
    link ha (s := s28) H28 img28 rfl (by unfold lengthOf;decide) st28 rfl rfl rfl (rfl)
  have H31 : At e s31 31 s31.mem := by
    refine ⟨H28.live,?_,rfl,?_,H28.direction,H28.fp⟩
    · change s28.rip + addr 3 = _;rw [H28.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H28.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s31 s28 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img31 : bytesLoaded (imageBytes (shape a)) e.base s31.mem := img28
  exact f18 (f21 (f25 (f28 (stage31 he ha s31 H31 img31 mem view out r0 r1 rfl))))

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  change Tracks e m a e.cpu (itinerary e a)
  let s0 := e.cpu
  have H0 : At e s0 0 s0.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  have img0 := loaded ha H0
  have mem : s0.mem.read = m := funext ha.2.memory
  have view : s0.regs.get .rdi = addr a.view := ha.2.argValues 0 (by simp [argsList])
  have out : s0.regs.get .rsi = addr a.out := ha.2.argValues 1 (by simp [argsList])
  have hb : a.view+64 ≤ 2^64 := he.viewFit


  have ptr0 : s0.regs.get .rdi = addr a.view := view
  have val0 : s0.mem.readSize .q (addr (a.view+0)) = addr a.parent.toNat := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    rw [show s0.mem.read = m from mem];exact congrArg addr he.parentEq
  let s3 := next (put s0 .rax (addr a.parent.toNat)) 3
  have st0 : step i0 s0 = s3 := by
    refine Eq.trans (lantern_seen_size.movMemStep s0 .rax 0 3 H0.live) ?_
    change next (put s0 .rax (s0.mem.readSize .q (s0.regs.get .rdi + addr 0))) _ = _
    rw [ptr0,← BitVec.ofNat_add,val0] <;> rfl
  have f0 : Link e m a s0 s3 0 i0 [⟨false,addr (a.view),8⟩] :=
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
  have ptr3 : s3.regs.get .rdi = addr a.view := view
  have val3 : s3.mem.readSize .q (addr (a.view+8)) = addr a.payload.toNat := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    rw [show s3.mem.read = m from mem];exact congrArg addr he.payloadEq
  let s7 := next (put s3 .rcx (addr a.payload.toNat)) 4
  have st3 : step i3 s3 = s7 := by
    refine Eq.trans (lantern_seen_size.movMemStep s3 .rcx 8 4 H3.live) ?_
    change next (put s3 .rcx (s3.mem.readSize .q (s3.regs.get .rdi + addr 8))) _ = _
    rw [ptr3,← BitVec.ofNat_add,val3] <;> rfl
  have f3 : Link e m a s3 s7 3 i3 [⟨false,addr (a.view+8),8⟩] :=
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
  let s10 := next {put s7 .rax ((addr a.parent.toNat &&& addr a.payload.toNat)) with
      flags := Flags.logic .q ((addr a.parent.toNat &&& addr a.payload.toNat)) (s7.oracle.bits s7.oracle.cursor) s7.flags
      oracle := {s7.oracle with cursor := s7.oracle.cursor+1}} 3
  have st7 : step i7 s7 = s10 := by
    rw [step7 _ H7.live,
      show s7.regs.get .rax = addr a.parent.toNat from rfl,
      show s7.regs.get .rcx = addr a.payload.toNat from rfl]
  have f7 : Link e m a s7 s10 7 i7 [] :=
    link ha (s := s7) H7 img7 rfl (by unfold lengthOf;decide) st7 rfl rfl rfl (rfl)
  have H10 : At e s10 10 s10.mem := by
    refine ⟨H7.live,?_,rfl,?_,H7.direction,H7.fp⟩
    · change s7.rip + addr 3 = _;rw [H7.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H7.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s10 s7 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img10 : bytesLoaded (imageBytes (shape a)) e.base s10.mem := img7
  have ptr10 : s10.regs.get .rdi = addr a.view := view
  have val10 : s10.mem.readSize .q (addr (a.view+24)) = addr a.late.toNat := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    rw [show s10.mem.read = m from mem];exact congrArg addr he.lateEq
  let s14 := next (put s10 .rdx (addr a.late.toNat)) 4
  have st10 : step i10 s10 = s14 := by
    refine Eq.trans (lantern_seen_size.movMemStep s10 .rdx 24 4 H10.live) ?_
    change next (put s10 .rdx (s10.mem.readSize .q (s10.regs.get .rdi + addr 24))) _ = _
    rw [ptr10,← BitVec.ofNat_add,val10] <;> rfl
  have f10 : Link e m a s10 s14 10 i10 [⟨false,addr (a.view+24),8⟩] :=
    link ha (s := s10) H10 img10 rfl (by unfold lengthOf;decide) st10 rfl rfl rfl (by
      change [DataAccess.mk false (s10.regs.get .rdi + 0#64 + addr 24) 8] = _
      rw [ptr10,BitVec.add_zero,← BitVec.ofNat_add] <;> rfl)
  have H14 : At e s14 14 s14.mem := by
    refine ⟨H10.live,?_,rfl,?_,H10.direction,H10.fp⟩
    · change s10.rip + addr 4 = _;rw [H10.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H10.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s14 s10 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img14 : bytesLoaded (imageBytes (shape a)) e.base s14.mem := img10
  have ptr14 : s14.regs.get .rdi = addr a.view := view
  have val14 : s14.mem.readSize .q (addr (a.view+32)) = addr a.equiv.toNat := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    rw [show s14.mem.read = m from mem];exact congrArg addr he.equivEq
  let s18 := next (put s14 .r8 (addr a.equiv.toNat)) 4
  have st14 : step i14 s14 = s18 := by
    refine Eq.trans (lantern_seen_size.movMemStep s14 .r8 32 4 H14.live) ?_
    change next (put s14 .r8 (s14.mem.readSize .q (s14.regs.get .rdi + addr 32))) _ = _
    rw [ptr14,← BitVec.ofNat_add,val14] <;> rfl
  have f14 : Link e m a s14 s18 14 i14 [⟨false,addr (a.view+32),8⟩] :=
    link ha (s := s14) H14 img14 rfl (by unfold lengthOf;decide) st14 rfl rfl rfl (by
      change [DataAccess.mk false (s14.regs.get .rdi + 0#64 + addr 32) 8] = _
      rw [ptr14,BitVec.add_zero,← BitVec.ofNat_add] <;> rfl)
  have H18 : At e s18 18 s18.mem := by
    refine ⟨H14.live,?_,rfl,?_,H14.direction,H14.fp⟩
    · change s14.rip + addr 4 = _;rw [H14.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H14.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s18 s14 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img18 : bytesLoaded (imageBytes (shape a)) e.base s18.mem := img14
  exact f0 (f3 (f7 (f10 (f14 (stage18 he ha s18 H18 img18 mem view out rfl rfl rfl rfl)))))

private theorem bounded (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    Safe e a (itinerary e a) (stepBound m a) := by
  have hb : a.view+64 ≤ 2^64 := he.viewFit
  have nil : Allowed e a [] := by intro _ h;contradiction
  have ret : Allowed e a (returnData e) := nil.add (Or.inl rfl)
  have ok : Safe e a (answer e a) 3 :=
    ⟨Nat.le_refl _,ret.add (Or.inr (Or.inr ⟨a.out,8,he.outFit,fun _ h => h,rfl⟩))⟩

  have safe14 : Safe e a (path14 e a) 8 :=
    (ok.extend [(e.base+addr 48,i48),(e.base+addr 52,i52),(e.base+addr 55,i55),(e.base+addr 59,i59),(e.base+addr 62,i62)] [⟨false,addr (a.view+40),8⟩]
        ((nil.add (Or.inr (Or.inl ⟨a.view+40,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)
  have safe9 : Safe e a (path9 e a) 13 :=
    (safe14.extend [(e.base+addr 31,i31),(e.base+addr 35,i35),(e.base+addr 38,i38),(e.base+addr 42,i42),(e.base+addr 45,i45)] [⟨false,addr (a.view+56),8⟩,⟨false,addr (a.view+48),8⟩]
        (((nil.add (Or.inr (Or.inl ⟨a.view+48,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))).add (Or.inr (Or.inl ⟨a.view+56,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)
  have safe5 : Safe e a (path5 e a) 17 :=
    (safe9.extend [(e.base+addr 18,i18),(e.base+addr 21,i21),(e.base+addr 25,i25),(e.base+addr 28,i28)] [⟨false,addr (a.view+16),8⟩]
        ((nil.add (Or.inr (Or.inl ⟨a.view+16,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)
  have safe0 : Safe e a (itinerary e a) 22 :=
    (safe5.extend [(e.base+addr 0,i0),(e.base+addr 3,i3),(e.base+addr 7,i7),(e.base+addr 10,i10),(e.base+addr 14,i14)] [⟨false,addr (a.view),8⟩,⟨false,addr (a.view+8),8⟩,⟨false,addr (a.view+24),8⟩,⟨false,addr (a.view+32),8⟩]
        (((((nil.add (Or.inr (Or.inl ⟨a.view+32,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))).add (Or.inr (Or.inl ⟨a.view+24,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))).add (Or.inr (Or.inl ⟨a.view+8,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))).add (Or.inr (Or.inl ⟨a.view,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)
  exact safe0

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
    simp only [itinerary,path5,path9,path14,answer,returnData,hp.1,hp.2.2.2.2.2.1]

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

abbrev ControlTrace : Prop := Lantern.Reference.IsBidCompatibleWithHead.ControlTrace machine controlExecution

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

  let args : Args := ⟨.minimal,0x20000,0x31000,false,true,true,false,false,false,false,false⟩
  let mem : Mem := ((mkCodeMem base (imageBytes .minimal)).write 0x20008 1).write 0x20010 1
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((Regs.set default .rdi (addr args.view)).set .rsi (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .minimal).size, fetchAt (imageBytes .minimal) (instrAt .minimal) base, bytesLoaded (imageBytes .minimal) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (intro i hi;change i < 0 at hi;omega)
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
      rcases hi with rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
      rcases h with rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
        rw [bodySize,show lengthOf .minimal = 71 by decide]; bv_omega
      · change ¬(Within 0x20000 64 p)
        unfold Within
        omega
      · intro w;have hw := written w; change Within 0x31000 8 p at hw;unfold Within at hw;omega
    · intro p hp
      have hw := written hp
      change Within 0x31000 8 p at hw
      unfold Within at hw
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
      rw [bodySize,show lengthOf .minimal = 71 by decide]; bv_omega

end Lantern.Proofs.X86_64.lantern_is_bid_compatible_with_head

namespace Lantern.X86_64.lantern_is_bid_compatible_with_head

abbrev machine := Lantern.Proofs.X86_64.lantern_is_bid_compatible_with_head.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_is_bid_compatible_with_head.stepBound

theorem equal : Lantern.Reference.IsBidCompatibleWithHead.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_is_bid_compatible_with_head.equal

theorem publicTrace : Lantern.Reference.IsBidCompatibleWithHead.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_is_bid_compatible_with_head.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.IsBidCompatibleWithHead.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_is_bid_compatible_with_head.nonVacuity

theorem controlTrace : Lantern.Proofs.X86_64.lantern_is_bid_compatible_with_head.ControlTrace :=
  Lantern.Proofs.X86_64.lantern_is_bid_compatible_with_head.controlTrace

end Lantern.X86_64.lantern_is_bid_compatible_with_head
