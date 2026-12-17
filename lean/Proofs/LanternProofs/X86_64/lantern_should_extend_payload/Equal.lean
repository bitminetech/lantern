import LanternReference.EpochReset
import LanternProofs.X86_64.lantern_seen_size.Tail
import LanternProofs.X86_64.lantern_db_size.Execution
import LanternProofs.ShouldExtendPayload
import LanternModels.X86_64.lantern_should_extend_payloadImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.Proofs.X86_64.lantern_should_extend_payload

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ShouldExtendPayload Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

open Lantern.Proofs.SeenSize (addr_exact)
open Lantern.Reference.EpochReset (Write)
open Lantern.Proofs.ShouldExtendPayload
open lantern_db_size (put next movMemStep movImmStep successStep)

abbrev Shape := Preset
abbrev shape (a : Args) := a.preset
def imageBytes (_ : Shape) := lantern_should_extend_payload.bytes0
def lengthOf (_ : Shape) := 32
abbrev stepBound (_ : Memory) (_ : Args) : Nat := 10

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev contract := spec


open lantern_seen_size (load imm32)
private abbrev i0 : Instr := load .rax 8 4
private abbrev i4 : Instr := ⟨.bin .and .q (.reg .rax) (.mem {base := some .rdi,disp := 16}),4⟩
private abbrev i8 : Instr := load .rcx 24 4
private abbrev i12 : Instr := ⟨.bin .xor .q (.reg .rcx) (.imm 1),4⟩
private abbrev i16 : Instr := ⟨.bin .or .q (.reg .rcx) (.mem {base := some .rdi,disp := 32}),4⟩
private abbrev i20 : Instr := ⟨.bin .or .q (.reg .rax) (.reg .rcx),3⟩
private abbrev i23 : Instr := ⟨.bin .and .q (.reg .rax) (.mem {base := some .rdi}),3⟩
private abbrev i26 : Instr := ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax),3⟩
private abbrev i29 : Instr := zeroStatus
private abbrev i31 : Instr := returnInstr
def program (_ : Shape) : List (Nat × Instr × List UInt8) :=
  [(0,i0,[0x48, 0x8b, 0x47, 0x8]),
   (4,i4,[0x48, 0x23, 0x47, 0x10]),
   (8,i8,[0x48, 0x8b, 0x4f, 0x18]),
   (12,i12,[0x48, 0x83, 0xf1, 0x1]),
   (16,i16,[0x48, 0xb, 0x4f, 0x20]),
   (20,i20,[0x48, 0x9, 0xc8]),
   (23,i23,[0x48, 0x23, 0x7]),
   (26,i26,[0x48, 0x89, 0x6]),
   (29,i29,[0x31, 0xc0]),
   (31,i31,[0xc3])]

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



private theorem step4 (s : Cpu) (h : Live s) :
    step i4 s = next {put s .rax (s.regs.get .rax &&& s.mem.readSize .q (s.regs.get .rdi+16)) with
      flags := Flags.logic .q (s.regs.get .rax &&& s.mem.readSize .q (s.regs.get .rdi+16)) (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor+1}} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,trunc_q] <;> rfl

private theorem step12 (s : Cpu) (h : Live s) :
    step i12 s = next {put s .rcx (s.regs.get .rcx ^^^ 1) with
      flags := Flags.logic .q (s.regs.get .rcx ^^^ 1) (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor+1}} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,trunc_q] <;> rfl

private theorem step16 (s : Cpu) (h : Live s) :
    step i16 s = next {put s .rcx (s.regs.get .rcx ||| s.mem.readSize .q (s.regs.get .rdi+32)) with
      flags := Flags.logic .q (s.regs.get .rcx ||| s.mem.readSize .q (s.regs.get .rdi+32)) (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor+1}} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,trunc_q] <;> rfl

private theorem step20 (s : Cpu) (h : Live s) :
    step i20 s = next {put s .rax (s.regs.get .rax ||| s.regs.get .rcx) with
      flags := Flags.logic .q (s.regs.get .rax ||| s.regs.get .rcx) (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor+1}} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,trunc_q] <;> rfl

private theorem step23 (s : Cpu) (h : Live s) :
    step i23 s = next {put s .rax (s.regs.get .rax &&& s.mem.readSize .q (s.regs.get .rdi)) with
      flags := Flags.logic .q (s.regs.get .rax &&& s.mem.readSize .q (s.regs.get .rdi)) (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor+1}} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,trunc_q] <;> rfl

private theorem step26 (s : Cpu) (h : Live s) :
    step i26 s = next {s with mem := s.mem.writeSize .q (s.regs.get .rsi) (s.regs.get .rax)} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,trunc_q] <;> rfl

def answer (e : Env) (a : Args) : Path := ⟨[(e.base+addr 26,i26),(e.base+addr 29,i29),(e.base+addr 31,i31)],[⟨true,addr (a.out),8⟩] ++ returnData e⟩
def itinerary (e : Env) (a : Args) := prefixPath [(e.base+addr 0,i0),(e.base+addr 4,i4),(e.base+addr 8,i8),(e.base+addr 12,i12),(e.base+addr 16,i16),(e.base+addr 20,i20),(e.base+addr 23,i23)] [⟨false,addr (a.view+8),8⟩,⟨false,addr (a.view+16),8⟩,⟨false,addr (a.view+24),8⟩,⟨false,addr (a.view+32),8⟩,⟨false,addr (a.view),8⟩] (answer e a)
def trace (e : Env) (_m : Memory) (a : Args) := (itinerary e a).log
def accesses (e : Env) (_m : Memory) (a : Args) := (itinerary e a).data

private theorem publish (he : Entry m a) (ha : admitted e m a)
    (s26 : Cpu) (H26 : At e s26 26 s26.mem) (img26 : bytesLoaded (imageBytes (shape a)) e.base s26.mem)
    (mem : s26.mem.read = m) (out : s26.regs.get .rsi = addr a.out)
    (v : s26.regs.get .rax = addr (flag a).toNat) : Tracks e m a s26 (answer e a) := by
  obtain ⟨img29,w⟩ := write ha img26 a.out (flag a).toNat he.outFit (flag_lt a) (fun _ hw => hw)
  let s29 := next {s26 with mem := s26.mem.writeSize .q (addr a.out) (addr (flag a).toNat)} 3
  have st26 : step i26 s26 = s29 := by
    rw [step26 _ H26.live,out,v]
  have f26 : Link e m a s26 s29 26 i26 [⟨true,addr (a.out),8⟩] :=
    link ha (s := s26) H26 img26 rfl (by unfold lengthOf;decide) st26 rfl rfl rfl (by
      change [DataAccess.mk true (s26.regs.get .rsi + 0#64 + 0#64) 8] = _
      rw [out,BitVec.add_zero,BitVec.add_zero])
  have H29 : At e s29 29 s29.mem := by
    refine ⟨H26.live,?_,rfl,H26.regs,H26.direction,H26.fp⟩
    change s26.rip + addr 3 = _;rw [H26.pc,BitVec.add_assoc];rfl
  let s31 := next {put s29 .rax 0 with flags := Flags.logic .d 0 (s29.oracle.bits s29.oracle.cursor) s29.flags, oracle := { s29.oracle with cursor := s29.oracle.cursor + 1 }} 2
  have st29 : step i29 s29 = s31 := by
    exact successStep s29 H29.live
  have f29 : Link e m a s29 s31 29 i29 [] :=
    link ha (s := s29) H29 img29 rfl (by unfold lengthOf;decide) st29 rfl rfl rfl (rfl)
  have H31 : At e s31 31 s31.mem := by
    refine ⟨H29.live,?_,rfl,?_,H29.direction,H29.fp⟩
    · change s29.rip + addr 2 = _;rw [H29.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H29.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s31 s29 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img31 : bytesLoaded (imageBytes (shape a)) e.base s31.mem := img29
  have post : Post m a 0 s31.mem.read := by
    refine accepted w.holds.2 ?_
    rw [← mem];exact w.frame
  exact f26 (f29 (done he ha 31 rfl (by unfold lengthOf;decide) s31 H31 img31 post))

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
  have hb : a.view+40 ≤ 2^64 := he.viewFit

  have ptr0 : s0.regs.get .rdi = addr a.view := view
  have val0 : s0.mem.readSize .q (addr (a.view+8)) = addr a.timely.toNat := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    rw [show s0.mem.read = m from mem];exact congrArg addr he.timelyEq
  let s4 := next (put s0 .rax (addr a.timely.toNat)) 4
  have st0 : step i0 s0 = s4 := by
    refine Eq.trans (lantern_seen_size.movMemStep s0 .rax 8 4 H0.live) ?_
    change next (put s0 .rax (s0.mem.readSize .q (s0.regs.get .rdi + addr 8))) _ = _
    rw [ptr0,← BitVec.ofNat_add,val0] <;> rfl
  have f0 : Link e m a s0 s4 0 i0 [⟨false,addr (a.view+8),8⟩] :=
    link ha (s := s0) H0 img0 rfl (by unfold lengthOf;decide) st0 rfl rfl rfl (by
      change [DataAccess.mk false (s0.regs.get .rdi + 0#64 + addr 8) 8] = _
      rw [ptr0,BitVec.add_zero,← BitVec.ofNat_add] <;> rfl)
  have H4 : At e s4 4 s4.mem := by
    refine ⟨H0.live,?_,rfl,?_,H0.direction,H0.fp⟩
    · change s0.rip + addr 4 = _;rw [H0.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H0.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s4 s0 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img4 : bytesLoaded (imageBytes (shape a)) e.base s4.mem := img0
  have ptr4 : s4.regs.get .rdi = addr a.view := view
  have val4 : s4.mem.readSize .q (addr (a.view+16)) = addr a.available.toNat := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    rw [show s4.mem.read = m from mem];exact congrArg addr he.availableEq
  let s8 := next {put s4 .rax (addr a.timely.toNat &&& addr a.available.toNat) with
      flags := Flags.logic .q (addr a.timely.toNat &&& addr a.available.toNat) (s4.oracle.bits s4.oracle.cursor) s4.flags
      oracle := {s4.oracle with cursor := s4.oracle.cursor+1}} 4
  have st4 : step i4 s4 = s8 := by
    rw [step4 _ H4.live,show s4.regs.get .rax = addr a.timely.toNat from rfl,
      ptr4,show (16:Val) = addr 16 from rfl,← BitVec.ofNat_add,val4]
  have f4 : Link e m a s4 s8 4 i4 [⟨false,addr (a.view+16),8⟩] :=
    link ha (s := s4) H4 img4 rfl (by unfold lengthOf;decide) st4 rfl rfl rfl (by
      change [DataAccess.mk false (s4.regs.get .rdi + 0#64 + addr 16) 8] = _
      rw [ptr4,BitVec.add_zero,← BitVec.ofNat_add] <;> rfl)
  have H8 : At e s8 8 s8.mem := by
    refine ⟨H4.live,?_,rfl,?_,H4.direction,H4.fp⟩
    · change s4.rip + addr 4 = _;rw [H4.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H4.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s8 s4 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img8 : bytesLoaded (imageBytes (shape a)) e.base s8.mem := img4
  have ptr8 : s8.regs.get .rdi = addr a.view := view
  have val8 : s8.mem.readSize .q (addr (a.view+24)) = addr a.child.toNat := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    rw [show s8.mem.read = m from mem];exact congrArg addr he.childEq
  let s12 := next (put s8 .rcx (addr a.child.toNat)) 4
  have st8 : step i8 s8 = s12 := by
    refine Eq.trans (lantern_seen_size.movMemStep s8 .rcx 24 4 H8.live) ?_
    change next (put s8 .rcx (s8.mem.readSize .q (s8.regs.get .rdi + addr 24))) _ = _
    rw [ptr8,← BitVec.ofNat_add,val8] <;> rfl
  have f8 : Link e m a s8 s12 8 i8 [⟨false,addr (a.view+24),8⟩] :=
    link ha (s := s8) H8 img8 rfl (by unfold lengthOf;decide) st8 rfl rfl rfl (by
      change [DataAccess.mk false (s8.regs.get .rdi + 0#64 + addr 24) 8] = _
      rw [ptr8,BitVec.add_zero,← BitVec.ofNat_add] <;> rfl)
  have H12 : At e s12 12 s12.mem := by
    refine ⟨H8.live,?_,rfl,?_,H8.direction,H8.fp⟩
    · change s8.rip + addr 4 = _;rw [H8.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H8.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s12 s8 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img12 : bytesLoaded (imageBytes (shape a)) e.base s12.mem := img8
  let s16 := next {put s12 .rcx (addr a.child.toNat ^^^ 1#64) with
      flags := Flags.logic .q (addr a.child.toNat ^^^ 1#64) (s12.oracle.bits s12.oracle.cursor) s12.flags
      oracle := {s12.oracle with cursor := s12.oracle.cursor+1}} 4
  have st12 : step i12 s12 = s16 := by
    exact step12 _ H12.live
  have f12 : Link e m a s12 s16 12 i12 [] :=
    link ha (s := s12) H12 img12 rfl (by unfold lengthOf;decide) st12 rfl rfl rfl (rfl)
  have H16 : At e s16 16 s16.mem := by
    refine ⟨H12.live,?_,rfl,?_,H12.direction,H12.fp⟩
    · change s12.rip + addr 4 = _;rw [H12.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H12.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s16 s12 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img16 : bytesLoaded (imageBytes (shape a)) e.base s16.mem := img12
  have ptr16 : s16.regs.get .rdi = addr a.view := view
  have val16 : s16.mem.readSize .q (addr (a.view+32)) = addr a.full.toNat := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    rw [show s16.mem.read = m from mem];exact congrArg addr he.fullEq
  let s20 := next {put s16 .rcx ((addr a.child.toNat ^^^ 1#64) ||| addr a.full.toNat) with
      flags := Flags.logic .q ((addr a.child.toNat ^^^ 1#64) ||| addr a.full.toNat) (s16.oracle.bits s16.oracle.cursor) s16.flags
      oracle := {s16.oracle with cursor := s16.oracle.cursor+1}} 4
  have st16 : step i16 s16 = s20 := by
    rw [step16 _ H16.live,
      ptr16,show (32:Val) = addr 32 from rfl,← BitVec.ofNat_add,val16];rfl
  have f16 : Link e m a s16 s20 16 i16 [⟨false,addr (a.view+32),8⟩] :=
    link ha (s := s16) H16 img16 rfl (by unfold lengthOf;decide) st16 rfl rfl rfl (by
      change [DataAccess.mk false (s16.regs.get .rdi + 0#64 + addr 32) 8] = _
      rw [ptr16,BitVec.add_zero,← BitVec.ofNat_add] <;> rfl)
  have H20 : At e s20 20 s20.mem := by
    refine ⟨H16.live,?_,rfl,?_,H16.direction,H16.fp⟩
    · change s16.rip + addr 4 = _;rw [H16.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H16.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s20 s16 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img20 : bytesLoaded (imageBytes (shape a)) e.base s20.mem := img16
  let s23 := next {put s20 .rax ((addr a.timely.toNat &&& addr a.available.toNat) ||| ((addr a.child.toNat ^^^ 1#64) ||| addr a.full.toNat)) with
      flags := Flags.logic .q ((addr a.timely.toNat &&& addr a.available.toNat) ||| ((addr a.child.toNat ^^^ 1#64) ||| addr a.full.toNat)) (s20.oracle.bits s20.oracle.cursor) s20.flags
      oracle := {s20.oracle with cursor := s20.oracle.cursor+1}} 3
  have st20 : step i20 s20 = s23 := by
    exact step20 _ H20.live
  have f20 : Link e m a s20 s23 20 i20 [] :=
    link ha (s := s20) H20 img20 rfl (by unfold lengthOf;decide) st20 rfl rfl rfl (rfl)
  have H23 : At e s23 23 s23.mem := by
    refine ⟨H20.live,?_,rfl,?_,H20.direction,H20.fp⟩
    · change s20.rip + addr 3 = _;rw [H20.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H20.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s23 s20 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img23 : bytesLoaded (imageBytes (shape a)) e.base s23.mem := img20
  have ptr23 : s23.regs.get .rdi = addr a.view := view
  have val23 : s23.mem.readSize .q (addr (a.view+0)) = addr a.verified.toNat := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    rw [show s23.mem.read = m from mem];exact congrArg addr he.verifiedEq
  let s26 := next {put s23 .rax (((addr a.timely.toNat &&& addr a.available.toNat) ||| ((addr a.child.toNat ^^^ 1#64) ||| addr a.full.toNat)) &&& addr a.verified.toNat) with
      flags := Flags.logic .q (((addr a.timely.toNat &&& addr a.available.toNat) ||| ((addr a.child.toNat ^^^ 1#64) ||| addr a.full.toNat)) &&& addr a.verified.toNat) (s23.oracle.bits s23.oracle.cursor) s23.flags
      oracle := {s23.oracle with cursor := s23.oracle.cursor+1}} 3
  have st23 : step i23 s23 = s26 := by
    rw [Nat.add_zero] at val23;rw [step23 _ H23.live,ptr23,val23];rfl
  have f23 : Link e m a s23 s26 23 i23 [⟨false,addr (a.view),8⟩] :=
    link ha (s := s23) H23 img23 rfl (by unfold lengthOf;decide) st23 rfl rfl rfl (by
      change [DataAccess.mk false (s23.regs.get .rdi + 0#64 + addr 0) 8] = _
      rw [ptr23,BitVec.add_zero,← BitVec.ofNat_add] <;> rfl)
  have H26 : At e s26 26 s26.mem := by
    refine ⟨H23.live,?_,rfl,?_,H23.direction,H23.fp⟩
    · change s23.rip + addr 3 = _;rw [H23.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H23.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s26 s23 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img26 : bytesLoaded (imageBytes (shape a)) e.base s26.mem := img23
  exact f0 (f4 (f8 (f12 (f16 (f20 (f23 (publish he ha s26 H26 img26 mem out (ShouldExtendPayload.bits a))))))))

private theorem bounded (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    Safe e a (itinerary e a) (stepBound m a) := by
  have hb : a.view+40 ≤ 2^64 := he.viewFit
  have nil : Allowed e a [] := by intro _ h;contradiction
  have ret : Allowed e a (returnData e) := nil.add (Or.inl rfl)
  have ok : Safe e a (answer e a) 3 :=
    ⟨Nat.le_refl _,ret.add (Or.inr (Or.inr ⟨a.out,8,he.outFit,fun _ h => h,rfl⟩))⟩
  unfold stepBound itinerary
  exact (ok.extend [(e.base+addr 0,i0),(e.base+addr 4,i4),(e.base+addr 8,i8),(e.base+addr 12,i12),(e.base+addr 16,i16),(e.base+addr 20,i20),(e.base+addr 23,i23)] [⟨false,addr (a.view+8),8⟩,⟨false,addr (a.view+16),8⟩,⟨false,addr (a.view+24),8⟩,⟨false,addr (a.view+32),8⟩,⟨false,addr (a.view),8⟩]
        ((((((nil.add (Or.inr (Or.inl ⟨a.view,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))).add (Or.inr (Or.inl ⟨a.view+32,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))).add (Or.inr (Or.inl ⟨a.view+24,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))).add (Or.inr (Or.inl ⟨a.view+16,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))).add (Or.inr (Or.inl ⟨a.view+8,8,by unfold Fits;omega,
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
    simp only [itinerary,answer,returnData,hp.1,hp.2.2.2.2.2.1]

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

abbrev ControlTrace : Prop := Lantern.Reference.ShouldExtendPayload.ControlTrace machine controlExecution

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

  let args : Args := ⟨.minimal,0x20000,0x31000,false,true,true,false,false⟩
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
        rw [bodySize,show lengthOf .minimal = 32 by decide]; bv_omega
      · change ¬(Within 0x20000 40 p)
        unfold Within
        omega
      · intro w;have hw := written w; change Within 0x31000 8 p at hw;unfold Within at hw;omega
    · intro p hp
      have hw := written hp
      change Within 0x31000 8 p at hw
      unfold Within at hw
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
      rw [bodySize,show lengthOf .minimal = 32 by decide]; bv_omega

end Lantern.Proofs.X86_64.lantern_should_extend_payload

namespace Lantern.X86_64.lantern_should_extend_payload

abbrev machine := Lantern.Proofs.X86_64.lantern_should_extend_payload.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_should_extend_payload.stepBound

theorem equal : Lantern.Reference.ShouldExtendPayload.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_should_extend_payload.equal

theorem publicTrace : Lantern.Reference.ShouldExtendPayload.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_should_extend_payload.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ShouldExtendPayload.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_should_extend_payload.nonVacuity

theorem controlTrace : Lantern.Proofs.X86_64.lantern_should_extend_payload.ControlTrace :=
  Lantern.Proofs.X86_64.lantern_should_extend_payload.controlTrace

end Lantern.X86_64.lantern_should_extend_payload
