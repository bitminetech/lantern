import LanternReference.EpochReset
import LanternProofs.X86_64.lantern_seen_size.Tail
import LanternProofs.X86_64.lantern_db_size.Execution
import LanternProofs.ShouldBuildOnFull
import LanternModels.X86_64.lantern_should_build_on_fullImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.Proofs.X86_64.lantern_should_build_on_full

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ShouldBuildOnFull Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

open Lantern.Proofs.SeenSize (addr_exact)
open Lantern.Reference.EpochReset (Write)
open Lantern.Proofs.ShouldBuildOnFull
open lantern_db_size (put next movMemStep movImmStep successStep)

abbrev Shape := Preset
abbrev shape (a : Args) := a.preset
def imageBytes (_ : Shape) := lantern_should_build_on_full.bytes0
def lengthOf (_ : Shape) := 46
abbrev stepBound (_ : Memory) (_ : Args) : Nat := 16

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev contract := spec


open lantern_seen_size (load imm32)
private abbrev i0 : Instr := load .rax 0 3
private abbrev i3 : Instr := ⟨.bin .add .q (.reg .rax) (.imm 1),4⟩
private abbrev i7 : Instr := ⟨.jcc .b 31,2⟩
private abbrev i9 : Instr := load .rcx 16 4
private abbrev i13 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rdi,disp := 8}),4⟩
private abbrev i17 : Instr := ⟨.jcc .ne 15,2⟩
private abbrev i19 : Instr := load .rdx 24 4
private abbrev i23 : Instr := ⟨.bin .or .q (.reg .rdx) (.mem {base := some .rdi,disp := 32}),4⟩
private abbrev i27 : Instr := ⟨.bin .xor .q (.reg .rdx) (.imm 1),4⟩
private abbrev i31 : Instr := ⟨.bin .and .q (.reg .rcx) (.reg .rdx),3⟩
private abbrev i34 : Instr := ⟨.mov .q (.mem {base := some .rsi}) (.reg .rcx),3⟩
private abbrev i37 : Instr := zeroStatus
private abbrev i39 : Instr := returnInstr
private abbrev i40 : Instr := imm32 .rax 4
private abbrev i45 : Instr := returnInstr
def program (_ : Shape) : List (Nat × Instr × List UInt8) :=
  [(0,i0,[0x48, 0x8b, 0x7]),
   (3,i3,[0x48, 0x83, 0xc0, 0x1]),
   (7,i7,[0x72, 0x1f]),
   (9,i9,[0x48, 0x8b, 0x4f, 0x10]),
   (13,i13,[0x48, 0x3b, 0x47, 0x8]),
   (17,i17,[0x75, 0xf]),
   (19,i19,[0x48, 0x8b, 0x57, 0x18]),
   (23,i23,[0x48, 0xb, 0x57, 0x20]),
   (27,i27,[0x48, 0x83, 0xf2, 0x1]),
   (31,i31,[0x48, 0x21, 0xd1]),
   (34,i34,[0x48, 0x89, 0xe]),
   (37,i37,[0x31, 0xc0]),
   (39,i39,[0xc3]),
   (40,i40,[0xb8, 0x4, 0x0, 0x0, 0x0]),
   (45,i45,[0xc3])]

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


private theorem addCarryFlag {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (f : Flags) :
    (Flags.add .q (addr x) (addr y) f).cf = decide (2 ^ 64 ≤ x + y) := by
  simp [Flags.add, Flags.addCF, Size.bits, uval_q, addr_exact hx, addr_exact hy]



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



private theorem step3 (s : Cpu) (h : Live s) :
    step i3 s = next {put s .rax (s.regs.get .rax+1) with flags := Flags.add .q (s.regs.get .rax) 1 s.flags} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,trunc_q] <;> rfl

private theorem step13 (s : Cpu) (h : Live s) :
    step i13 s = next {s with flags := Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rdi+8)) s.flags} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,trunc_q] <;> rfl

private theorem step23 (s : Cpu) (h : Live s) :
    step i23 s = next {put s .rdx (s.regs.get .rdx ||| s.mem.readSize .q (s.regs.get .rdi+32)) with
      flags := Flags.logic .q (s.regs.get .rdx ||| s.mem.readSize .q (s.regs.get .rdi+32)) (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor+1}} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,trunc_q] <;> rfl

private theorem step27 (s : Cpu) (h : Live s) :
    step i27 s = next {put s .rdx (s.regs.get .rdx ^^^ 1) with
      flags := Flags.logic .q (s.regs.get .rdx ^^^ 1) (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor+1}} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,trunc_q] <;> rfl

private theorem step31 (s : Cpu) (h : Live s) :
    step i31 s = next {put s .rcx (s.regs.get .rcx &&& s.regs.get .rdx) with
      flags := Flags.logic .q (s.regs.get .rcx &&& s.regs.get .rdx) (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor+1}} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,trunc_q] <;> rfl

private theorem step34 (s : Cpu) (h : Live s) :
    step i34 s = next {s with mem := s.mem.writeSize .q (s.regs.get .rsi) (s.regs.get .rcx)} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,trunc_q] <;> rfl

private theorem neq (x y : Val) (f : Flags) :
    Cc.eval .ne (Flags.sub .q x y f) = decide (x ≠ y) := by
  simp only [Cc.eval,Flags.sub,Flags.subResult,Flags.fromResult,Value.isZero,trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',beq_eq_false_iff_ne,decide_eq_true_eq,ne_eq]
  bv_omega

def fail (e : Env) : Path := ⟨[(e.base+addr 40,i40),(e.base+addr 45,i45)],returnData e⟩
def answer (e : Env) (a : Args) : Path := ⟨[(e.base+addr 34,i34),(e.base+addr 37,i37),(e.base+addr 39,i39)],[⟨true,addr (a.out),8⟩] ++ returnData e⟩
def votes (e : Env) (a : Args) := prefixPath [(e.base+addr 19,i19),(e.base+addr 23,i23),(e.base+addr 27,i27),(e.base+addr 31,i31)] [⟨false,addr (a.view+24),8⟩,⟨false,addr (a.view+32),8⟩] (answer e a)
def request (e : Env) (a : Args) := prefixPath [(e.base+addr 9,i9),(e.base+addr 13,i13),(e.base+addr 17,i17)] [⟨false,addr (a.view+16),8⟩,⟨false,addr (a.view+8),8⟩] (if nextSlot a ≠ a.requested.toNat then answer e a else votes e a)
def itinerary (e : Env) (a : Args) := prefixPath [(e.base+addr 0,i0),(e.base+addr 3,i3),(e.base+addr 7,i7)] [⟨false,addr (a.view),8⟩] (if 2^64 ≤ nextSlot a then fail e else request e a)
def trace (e : Env) (_m : Memory) (a : Args) := (itinerary e a).log
def accesses (e : Env) (_m : Memory) (a : Args) := (itinerary e a).data

private theorem badEnd (he : Entry m a) (ha : admitted e m a)
    (s40 : Cpu) (H40 : At e s40 40 s40.mem) (img40 : bytesLoaded (imageBytes (shape a)) e.base s40.mem)
    (ok : Post m a 4 s40.mem.read) : Tracks e m a s40 (fail e) := by
  let s45 := next (put s40 .rax 4) 5
  have st40 : step i40 s40 = s45 := by
    exact movImmStep s40 .rax 4 H40.live
  have f40 : Link e m a s40 s45 40 i40 [] :=
    link ha (s := s40) H40 img40 rfl (by unfold lengthOf;decide) st40 rfl rfl rfl (rfl)
  have H45 : At e s45 45 s45.mem := by
    refine ⟨H40.live,?_,rfl,?_,H40.direction,H40.fp⟩
    · change s40.rip + addr 5 = _;rw [H40.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H40.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s45 s40 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img45 : bytesLoaded (imageBytes (shape a)) e.base s45.mem := img40
  exact f40 (done he ha 45 rfl (by unfold lengthOf;decide) s45 H45 img45 ok)


private theorem publish (he : Entry m a) (ha : admitted e m a) (good : nextSlot a < 2^64)
    (s34 : Cpu) (H34 : At e s34 34 s34.mem) (img34 : bytesLoaded (imageBytes (shape a)) e.base s34.mem)
    (mem : s34.mem.read = m) (out : s34.regs.get .rsi = addr a.out)
    (v : s34.regs.get .rcx = addr (flag a).toNat) : Tracks e m a s34 (answer e a) := by
  obtain ⟨img37,w⟩ := write ha img34 a.out (flag a).toNat he.outFit (flag_lt a) (fun _ hw => hw)
  let s37 := next {s34 with mem := s34.mem.writeSize .q (addr a.out) (addr (flag a).toNat)} 3
  have st34 : step i34 s34 = s37 := by
    rw [step34 _ H34.live,out,v]
  have f34 : Link e m a s34 s37 34 i34 [⟨true,addr (a.out),8⟩] :=
    link ha (s := s34) H34 img34 rfl (by unfold lengthOf;decide) st34 rfl rfl rfl (by
      change [DataAccess.mk true (s34.regs.get .rsi + 0#64 + 0#64) 8] = _
      rw [out,BitVec.add_zero,BitVec.add_zero])
  have H37 : At e s37 37 s37.mem := by
    refine ⟨H34.live,?_,rfl,H34.regs,H34.direction,H34.fp⟩
    change s34.rip + addr 3 = _;rw [H34.pc,BitVec.add_assoc];rfl
  let s39 := next {put s37 .rax 0 with flags := Flags.logic .d 0 (s37.oracle.bits s37.oracle.cursor) s37.flags, oracle := { s37.oracle with cursor := s37.oracle.cursor + 1 }} 2
  have st37 : step i37 s37 = s39 := by
    exact successStep s37 H37.live
  have f37 : Link e m a s37 s39 37 i37 [] :=
    link ha (s := s37) H37 img37 rfl (by unfold lengthOf;decide) st37 rfl rfl rfl (rfl)
  have H39 : At e s39 39 s39.mem := by
    refine ⟨H37.live,?_,rfl,?_,H37.direction,H37.fp⟩
    · change s37.rip + addr 2 = _;rw [H37.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H37.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s39 s37 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img39 : bytesLoaded (imageBytes (shape a)) e.base s39.mem := img37
  have post : Post m a 0 s39.mem.read := by
    refine accepted good w.holds.2 ?_
    rw [← mem];exact w.frame
  exact f34 (f37 (done he ha 39 rfl (by unfold lengthOf;decide) s39 H39 img39 post))

private theorem stage19 (he : Entry m a) (ha : admitted e m a) (good : nextSlot a < 2^64)
    (s19 : Cpu) (H19 : At e s19 19 s19.mem) (img19 : bytesLoaded (imageBytes (shape a)) e.base s19.mem)
    (mem : s19.mem.read = m) (view : s19.regs.get .rdi = addr a.view)
    (out : s19.regs.get .rsi = addr a.out) (v : s19.regs.get .rcx = addr (a.full.toNat))
    (same : nextSlot a = a.requested.toNat) :
    Tracks e m a s19 (votes e a) := by
  have hb : a.view+40 ≤ 2^64 := he.viewFit
  have ptr19 : s19.regs.get .rdi = addr a.view := view
  have val19 : s19.mem.readSize .q (addr (a.view+24)) = addr a.late.toNat := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    rw [show s19.mem.read = m from mem];exact congrArg addr he.lateEq
  let s23 := next (put s19 .rdx (addr a.late.toNat)) 4
  have st19 : step i19 s19 = s23 := by
    refine Eq.trans (lantern_seen_size.movMemStep s19 .rdx 24 4 H19.live) ?_
    change next (put s19 .rdx (s19.mem.readSize .q (s19.regs.get .rdi + addr 24))) _ = _
    rw [ptr19,← BitVec.ofNat_add,val19] <;> rfl
  have f19 : Link e m a s19 s23 19 i19 [⟨false,addr (a.view+24),8⟩] :=
    link ha (s := s19) H19 img19 rfl (by unfold lengthOf;decide) st19 rfl rfl rfl (by
      change [DataAccess.mk false (s19.regs.get .rdi + 0#64 + addr 24) 8] = _
      rw [ptr19,BitVec.add_zero,← BitVec.ofNat_add] <;> rfl)
  have H23 : At e s23 23 s23.mem := by
    refine ⟨H19.live,?_,rfl,?_,H19.direction,H19.fp⟩
    · change s19.rip + addr 4 = _;rw [H19.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H19.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s23 s19 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img23 : bytesLoaded (imageBytes (shape a)) e.base s23.mem := img19
  have ptr23 : s23.regs.get .rdi = addr a.view := view
  have val23 : s23.mem.readSize .q (addr (a.view+32)) = addr a.missing.toNat := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    rw [show s23.mem.read = m from mem];exact congrArg addr he.missingEq
  let s27 := next {put s23 .rdx (addr a.late.toNat ||| addr a.missing.toNat) with
      flags := Flags.logic .q (addr a.late.toNat ||| addr a.missing.toNat) (s23.oracle.bits s23.oracle.cursor) s23.flags
      oracle := {s23.oracle with cursor := s23.oracle.cursor+1}} 4
  have st23 : step i23 s23 = s27 := by
    rw [step23 _ H23.live,show s23.regs.get .rdx = addr a.late.toNat from rfl,
      ptr23,show (32:Val) = addr 32 from rfl,← BitVec.ofNat_add,val23]
  have f23 : Link e m a s23 s27 23 i23 [⟨false,addr (a.view+32),8⟩] :=
    link ha (s := s23) H23 img23 rfl (by unfold lengthOf;decide) st23 rfl rfl rfl (by
      change [DataAccess.mk false (s23.regs.get .rdi + 0#64 + addr 32) 8] = _
      rw [ptr23,BitVec.add_zero,← BitVec.ofNat_add] <;> rfl)
  have H27 : At e s27 27 s27.mem := by
    refine ⟨H23.live,?_,rfl,?_,H23.direction,H23.fp⟩
    · change s23.rip + addr 4 = _;rw [H23.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H23.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s27 s23 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img27 : bytesLoaded (imageBytes (shape a)) e.base s27.mem := img23
  let s31 := next {put s27 .rdx ((addr a.late.toNat ||| addr a.missing.toNat) ^^^ 1#64) with
      flags := Flags.logic .q ((addr a.late.toNat ||| addr a.missing.toNat) ^^^ 1#64) (s27.oracle.bits s27.oracle.cursor) s27.flags
      oracle := {s27.oracle with cursor := s27.oracle.cursor+1}} 4
  have st27 : step i27 s27 = s31 := by
    rw [step27 _ H27.live,show s27.regs.get .rdx = addr a.late.toNat ||| addr a.missing.toNat from rfl] <;> rfl
  have f27 : Link e m a s27 s31 27 i27 [] :=
    link ha (s := s27) H27 img27 rfl (by unfold lengthOf;decide) st27 rfl rfl rfl (rfl)
  have H31 : At e s31 31 s31.mem := by
    refine ⟨H27.live,?_,rfl,?_,H27.direction,H27.fp⟩
    · change s27.rip + addr 4 = _;rw [H27.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H27.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s31 s27 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img31 : bytesLoaded (imageBytes (shape a)) e.base s31.mem := img27
  let s34 := next {put s31 .rcx (addr (flag a).toNat) with
      flags := Flags.logic .q (addr (flag a).toNat) (s31.oracle.bits s31.oracle.cursor) s31.flags
      oracle := {s31.oracle with cursor := s31.oracle.cursor+1}} 3
  have st31 : step i31 s31 = s34 := by
    rw [step31 _ H31.live,show s31.regs.get .rcx = addr a.full.toNat from v,
      show s31.regs.get .rdx = (addr a.late.toNat ||| addr a.missing.toNat) ^^^ 1#64 from rfl,both a same]
  have f31 : Link e m a s31 s34 31 i31 [] :=
    link ha (s := s31) H31 img31 rfl (by unfold lengthOf;decide) st31 rfl rfl rfl (rfl)
  have H34 : At e s34 34 s34.mem := by
    refine ⟨H31.live,?_,rfl,?_,H31.direction,H31.fp⟩
    · change s31.rip + addr 3 = _;rw [H31.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H31.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s34 s31 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img34 : bytesLoaded (imageBytes (shape a)) e.base s34.mem := img31
  exact f19 (f23 (f27 (f31 (publish he ha good s34 H34 img34 mem out rfl))))

private theorem stage9 (he : Entry m a) (ha : admitted e m a) (good : nextSlot a < 2^64)
    (s9 : Cpu) (H9 : At e s9 9 s9.mem) (img9 : bytesLoaded (imageBytes (shape a)) e.base s9.mem)
    (mem : s9.mem.read = m) (view : s9.regs.get .rdi = addr a.view)
    (out : s9.regs.get .rsi = addr a.out) (v : s9.regs.get .rax = addr (nextSlot a)) :
    Tracks e m a s9 (request e a) := by
  have hb : a.view+40 ≤ 2^64 := he.viewFit
  have ptr9 : s9.regs.get .rdi = addr a.view := view
  have val9 : s9.mem.readSize .q (addr (a.view+16)) = addr a.full.toNat := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    rw [show s9.mem.read = m from mem];exact congrArg addr he.fullEq
  let s13 := next (put s9 .rcx (addr a.full.toNat)) 4
  have st9 : step i9 s9 = s13 := by
    refine Eq.trans (lantern_seen_size.movMemStep s9 .rcx 16 4 H9.live) ?_
    change next (put s9 .rcx (s9.mem.readSize .q (s9.regs.get .rdi + addr 16))) _ = _
    rw [ptr9,← BitVec.ofNat_add,val9] <;> rfl
  have f9 : Link e m a s9 s13 9 i9 [⟨false,addr (a.view+16),8⟩] :=
    link ha (s := s9) H9 img9 rfl (by unfold lengthOf;decide) st9 rfl rfl rfl (by
      change [DataAccess.mk false (s9.regs.get .rdi + 0#64 + addr 16) 8] = _
      rw [ptr9,BitVec.add_zero,← BitVec.ofNat_add] <;> rfl)
  have H13 : At e s13 13 s13.mem := by
    refine ⟨H9.live,?_,rfl,?_,H9.direction,H9.fp⟩
    · change s9.rip + addr 4 = _;rw [H9.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H9.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s13 s9 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img13 : bytesLoaded (imageBytes (shape a)) e.base s13.mem := img9
  have ptr13 : s13.regs.get .rdi = addr a.view := view
  have val13 : s13.mem.readSize .q (addr (a.view+8)) = addr a.requested.toNat := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    rw [show s13.mem.read = m from mem];exact congrArg addr he.requestedEq
  let s17 := next {s13 with flags := Flags.sub .q (addr (nextSlot a)) (addr a.requested.toNat) s13.flags} 4
  have st13 : step i13 s13 = s17 := by
    rw [step13 _ H13.live,show s13.regs.get .rax = addr (nextSlot a) from v,
      ptr13,show (8:Val) = addr 8 from rfl,← BitVec.ofNat_add,val13]
  have f13 : Link e m a s13 s17 13 i13 [⟨false,addr (a.view+8),8⟩] :=
    link ha (s := s13) H13 img13 rfl (by unfold lengthOf;decide) st13 rfl rfl rfl (by
      change [DataAccess.mk false (s13.regs.get .rdi + 0#64 + addr 8) 8] = _
      rw [ptr13,BitVec.add_zero,← BitVec.ofNat_add] <;> rfl)
  have H17 : At e s17 17 s17.mem := by
    refine ⟨H13.live,?_,rfl,?_,H13.direction,H13.fp⟩
    · change s13.rip + addr 4 = _;rw [H13.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H13.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s17 s13 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img17 : bytesLoaded (imageBytes (shape a)) e.base s17.mem := img13
  have flag17 : Cc.eval .ne s17.flags = decide (nextSlot a ≠ a.requested.toNat) := by
    change Cc.eval .ne (Flags.sub .q (addr (nextSlot a)) (addr a.requested.toNat) s13.flags) = _
    have eq : addr (nextSlot a) = addr a.requested.toNat ↔ nextSlot a = a.requested.toNat := by
      rw [← BitVec.toNat_inj,addr_exact good,addr_exact (fits a).2]
    simp only [neq,ne_eq,eq]
  let s19 := {s17 with rip := e.base + addr (if decide (nextSlot a ≠ a.requested.toNat) then 34 else 19)}
  have st17 : step i17 s17 = s19 :=
    branchStep (len := 2) (off := 17) (d := 15) (dst := 34) .ne e H17.pc H17.live
      (bytesLoaded_canonical_at img17 34 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag17
  have f17 : Link e m a s17 s19 17 i17 [] :=
    link ha (s := s17) H17 img17 rfl (by unfold lengthOf;decide) st17 rfl rfl rfl (rfl)
  have img19 : bytesLoaded (imageBytes (shape a)) e.base s19.mem := img17
  by_cases take : nextSlot a ≠ a.requested.toNat
  · have h : At e s19 34 s19.mem :=
      ⟨H17.live,by unfold s19;rw [decide_eq_true take];rfl,rfl,H17.regs,H17.direction,H17.fp⟩
    unfold request;rw [ite_eq_left take]
    exact f9 (f13 (f17 (publish he ha good s19 h img19 mem out (other a take))))
  have h : At e s19 19 s19.mem :=
    ⟨H17.live,by unfold s19;rw [decide_eq_false take];rfl,rfl,H17.regs,H17.direction,H17.fp⟩
  unfold request;rw [ite_eq_right take]
  exact f9 (f13 (f17 (stage19 he ha good s19 h img19 mem view out rfl (by omega))))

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
  have val0 : s0.mem.readSize .q (addr (a.view+0)) = addr a.head.toNat := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    rw [show s0.mem.read = m from mem];exact congrArg addr he.headEq
  let s3 := next (put s0 .rax (addr a.head.toNat)) 3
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
  let s7 := next {put s3 .rax (addr (nextSlot a)) with flags := Flags.add .q (addr a.head.toNat) (addr 1) s3.flags} 4
  have st3 : step i3 s3 = s7 := by
    rw [step3 _ H3.live,show s3.regs.get .rax = addr a.head.toNat from rfl,
      show (1:Val) = addr 1 from rfl,← BitVec.ofNat_add] <;> rfl
  have f3 : Link e m a s3 s7 3 i3 [] :=
    link ha (s := s3) H3 img3 rfl (by unfold lengthOf;decide) st3 rfl rfl rfl (rfl)
  have H7 : At e s7 7 s7.mem := by
    refine ⟨H3.live,?_,rfl,?_,H3.direction,H3.fp⟩
    · change s3.rip + addr 4 = _;rw [H3.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H3.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s7 s3 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img7 : bytesLoaded (imageBytes (shape a)) e.base s7.mem := img3
  have flag7 : Cc.eval .b s7.flags = decide (2^64 ≤ nextSlot a) := by
    exact addCarryFlag (fits a).1 (by decide : 1 < 2^64) s3.flags
  let s9 := {s7 with rip := e.base + addr (if decide (2^64 ≤ nextSlot a) then 40 else 9)}
  have st7 : step i7 s7 = s9 :=
    branchStep (len := 2) (off := 7) (d := 31) (dst := 40) .b e H7.pc H7.live
      (bytesLoaded_canonical_at img7 40 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag7
  have f7 : Link e m a s7 s9 7 i7 [] :=
    link ha (s := s7) H7 img7 rfl (by unfold lengthOf;decide) st7 rfl rfl rfl (rfl)
  have img9 : bytesLoaded (imageBytes (shape a)) e.base s9.mem := img7
  by_cases take : 2^64 ≤ nextSlot a
  · have h : At e s9 40 s9.mem :=
      ⟨H7.live,by unfold s9;rw [decide_eq_true take];rfl,rfl,H7.regs,H7.direction,H7.fp⟩
    have post : Post m a 4 s9.mem.read := by
      rw [show s9.mem.read = m from mem];exact reject m take
    unfold itinerary;rw [ite_eq_left take]
    exact f0 (f3 (f7 (badEnd he ha s9 h img9 post)))
  have h : At e s9 9 s9.mem :=
    ⟨H7.live,by unfold s9;rw [decide_eq_false take];rfl,rfl,H7.regs,H7.direction,H7.fp⟩
  unfold itinerary;rw [ite_eq_right take]
  exact f0 (f3 (f7 (stage9 he ha (by omega) s9 h img9 mem view out rfl)))

private theorem bounded (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    Safe e a (itinerary e a) (stepBound m a) := by
  have hb : a.view+40 ≤ 2^64 := he.viewFit
  have nil : Allowed e a [] := by intro _ h;contradiction
  have ret : Allowed e a (returnData e) := nil.add (Or.inl rfl)
  have bad : Safe e a (fail e) 2 := ⟨Nat.le_refl _,ret⟩
  have ok : Safe e a (answer e a) 3 :=
    ⟨Nat.le_refl _,ret.add (Or.inr (Or.inr ⟨a.out,8,he.outFit,fun _ h => h,rfl⟩))⟩
  have vote : Safe e a (votes e a) 7 := by
    exact (ok.extend [(e.base+addr 19,i19),(e.base+addr 23,i23),(e.base+addr 27,i27),(e.base+addr 31,i31)] [⟨false,addr (a.view+24),8⟩,⟨false,addr (a.view+32),8⟩]
        (((nil.add (Or.inr (Or.inl ⟨a.view+32,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))).add (Or.inr (Or.inl ⟨a.view+24,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)
  have req : Safe e a (request e a) 10 := by
    unfold request
    split
    · exact (ok.extend [(e.base+addr 9,i9),(e.base+addr 13,i13),(e.base+addr 17,i17)] [⟨false,addr (a.view+16),8⟩,⟨false,addr (a.view+8),8⟩]
        (((nil.add (Or.inr (Or.inl ⟨a.view+8,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))).add (Or.inr (Or.inl ⟨a.view+16,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)
    · exact (vote.extend [(e.base+addr 9,i9),(e.base+addr 13,i13),(e.base+addr 17,i17)] [⟨false,addr (a.view+16),8⟩,⟨false,addr (a.view+8),8⟩]
        (((nil.add (Or.inr (Or.inl ⟨a.view+8,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))).add (Or.inr (Or.inl ⟨a.view+16,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)
  unfold stepBound itinerary
  split
  · exact (bad.extend [(e.base+addr 0,i0),(e.base+addr 3,i3),(e.base+addr 7,i7)] [⟨false,addr (a.view),8⟩]
        ((nil.add (Or.inr (Or.inl ⟨a.view,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)
  · exact (req.extend [(e.base+addr 0,i0),(e.base+addr 3,i3),(e.base+addr 7,i7)] [⟨false,addr (a.view),8⟩]
        ((nil.add (Or.inr (Or.inl ⟨a.view,8,by unfold Fits;omega,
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
    simp only [itinerary,request,answer,votes,fail,returnData,hp.1,hp.2.2.2.2.2.1]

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

abbrev ControlTrace : Prop := Lantern.Reference.ShouldBuildOnFull.ControlTrace machine controlExecution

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

  let args : Args := ⟨.minimal,0x20000,0x31000,0,1,true,false,false⟩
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
        rw [bodySize,show lengthOf .minimal = 46 by decide]; bv_omega
      · change ¬(Within 0x20000 40 p)
        unfold Within
        omega
      · intro w;have hw := written w; change Within 0x31000 8 p at hw;unfold Within at hw;omega
    · intro p hp
      have hw := written hp
      change Within 0x31000 8 p at hw
      unfold Within at hw
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
      rw [bodySize,show lengthOf .minimal = 46 by decide]; bv_omega

end Lantern.Proofs.X86_64.lantern_should_build_on_full

namespace Lantern.X86_64.lantern_should_build_on_full

abbrev machine := Lantern.Proofs.X86_64.lantern_should_build_on_full.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_should_build_on_full.stepBound

theorem equal : Lantern.Reference.ShouldBuildOnFull.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_should_build_on_full.equal

theorem publicTrace : Lantern.Reference.ShouldBuildOnFull.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_should_build_on_full.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ShouldBuildOnFull.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_should_build_on_full.nonVacuity

theorem controlTrace : Lantern.Proofs.X86_64.lantern_should_build_on_full.ControlTrace :=
  Lantern.Proofs.X86_64.lantern_should_build_on_full.controlTrace

end Lantern.X86_64.lantern_should_build_on_full
