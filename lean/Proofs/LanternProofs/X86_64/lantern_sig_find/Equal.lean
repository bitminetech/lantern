import LanternProofs.X86_64.lantern_validator_room.Steps
import LanternProofs.X86_64.AppLineIp4.Ops
import LanternReference.EpochReset
import LanternProofs.X86_64.lantern_seen_size.Tail
import LanternProofs.X86_64.lantern_db_size.Execution
import LanternProofs.SigFind
import LanternModels.X86_64.lantern_sig_findImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.Proofs.X86_64.lantern_sig_find

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SigFind Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 30000
set_option maxHeartbeats 4700000

open Lantern.Proofs.SeenSize (addr_exact)
open Lantern.Reference.EpochReset (Write)
open Lantern.Proofs.SigFind
open lantern_db_size (put next movMemStep movImmStep successStep)

abbrev Shape := Preset
abbrev shape (a : Args) := a.preset
def imageBytes : Shape → ByteArray
  | .mainnet => lantern_sig_find.bytes0
  | .minimal => lantern_sig_find.bytes0
def lengthOf (_ : Shape) := 96
abbrev stepBound (_ : Memory) (a : Args) : Nat := 8*(SigFind.bytes a.rows+3)

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev contract := spec


open lantern_seen_size (load imm32)
private abbrev i0 : Instr := load .rcx 0 3
private abbrev i3 : Instr := ⟨.bin .add .q (.reg .rdi) (.imm 16),4⟩
private abbrev i7 : Instr := ⟨.bin .test .q (.reg .rcx) (.reg .rcx),3⟩
private abbrev i10 : Instr := ⟨.jcc .e 71,2⟩
private abbrev i12 : Instr := load .rax 8 4
private abbrev i16 : Instr := ⟨.imulr .q .r8 (.reg .rax) (some (addr 48)),4⟩
private abbrev i20 : Instr := ⟨.bin .add .q (.reg .r8) (.imm 128),7⟩
private abbrev i27 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsi}),3⟩
private abbrev i30 : Instr := ⟨.jcc .ne 39,2⟩
private abbrev i32 : Instr := load .r9 0 3
private abbrev i35 : Instr := ⟨.bin .cmp .q (.reg .r9) (.imm 1),4⟩
private abbrev i39 : Instr := ⟨.jcc .a 30,2⟩
private abbrev i41 : Instr := ⟨.bin .xor .d (.reg .r10) (.reg .r10),3⟩
private abbrev i44 : Instr := ⟨.mov .q (.reg .r11) (.mem {base := some .rdi,index := some .r10,disp := 40}),5⟩
private abbrev i49 : Instr := ⟨.bin .cmp .q (.reg .r11) (.mem {base := some .rsi,index := some .r10,disp := 8}),5⟩
private abbrev i54 : Instr := ⟨.jcc .ne 15,2⟩
private abbrev i56 : Instr := ⟨.bin .add .q (.reg .r10) (.imm 8),4⟩
private abbrev i60 : Instr := ⟨.bin .cmp .q (.reg .r10) (.reg .r8),3⟩
private abbrev i63 : Instr := ⟨.jcc .b (-21),2⟩
private abbrev i65 : Instr := ⟨.mov .q (.mem {base := some .rdx}) (.reg .r9),3⟩
private abbrev i68 : Instr := zeroStatus
private abbrev i70 : Instr := returnInstr
private abbrev i71 : Instr := ⟨.bin .add .q (.reg .r8) (.imm 40),4⟩
private abbrev i75 : Instr := ⟨.bin .add .q (.reg .rdi) (.reg .r8),3⟩
private abbrev i78 : Instr := ⟨.bin .sub .q (.reg .rcx) (.reg .r8),3⟩
private abbrev i81 : Instr := ⟨.jmp (.rel (-76)),2⟩
private abbrev i83 : Instr := ⟨.mov .q (.reg .r9) (.imm (-1)),7⟩
private abbrev i90 : Instr := ⟨.mov .q (.mem {base := some .rdx}) (.reg .r9),3⟩
private abbrev i93 : Instr := zeroStatus
private abbrev i95 : Instr := returnInstr
def program (_p : Shape) : List (Nat × Instr × List UInt8) :=
  [(0,i0,[0x48, 0x8b, 0xf]),
   (3,i3,[0x48, 0x83, 0xc7, 0x10]),
   (7,i7,[0x48, 0x85, 0xc9]),
   (10,i10,[0x74, 0x47]),
   (12,i12,[0x48, 0x8b, 0x47, 0x8]),
   (16,i16,[0x4c, 0x6b, 0xc0, 0x30]),
   (20,i20,[0x49, 0x81, 0xc0, 0x80, 0x0, 0x0, 0x0]),
   (27,i27,[0x48, 0x3b, 0x6]),
   (30,i30,[0x75, 0x27]),
   (32,i32,[0x4c, 0x8b, 0xf]),
   (35,i35,[0x49, 0x83, 0xf9, 0x1]),
   (39,i39,[0x77, 0x1e]),
   (41,i41,[0x45, 0x31, 0xd2]),
   (44,i44,[0x4e, 0x8b, 0x5c, 0x17, 0x28]),
   (49,i49,[0x4e, 0x3b, 0x5c, 0x16, 0x8]),
   (54,i54,[0x75, 0xf]),
   (56,i56,[0x49, 0x83, 0xc2, 0x8]),
   (60,i60,[0x4d, 0x39, 0xc2]),
   (63,i63,[0x72, 0xeb]),
   (65,i65,[0x4c, 0x89, 0xa]),
   (68,i68,[0x31, 0xc0]),
   (70,i70,[0xc3]),
   (71,i71,[0x49, 0x83, 0xc0, 0x28]),
   (75,i75,[0x4c, 0x1, 0xc7]),
   (78,i78,[0x4c, 0x29, 0xc1]),
   (81,i81,[0xeb, 0xb4]),
   (83,i83,[0x49, 0xc7, 0xc1, 0xff, 0xff, 0xff, 0xff]),
   (90,i90,[0x4c, 0x89, 0xa]),
   (93,i93,[0x31, 0xc0]),
   (95,i95,[0xc3])]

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

private theorem step65 (s : Cpu) (h : Live s) :
    step i65 s = next {s with mem := s.mem.writeSize .q (s.regs.get .rdx) (s.regs.get .r9)} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step90 (s : Cpu) (h : Live s) :
    step i90 s = next {s with mem := s.mem.writeSize .q (s.regs.get .rdx) (s.regs.get .r9)} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step3 (s : Cpu) (h : Live s) :
    step i3 s = next {put s .rdi ((s.regs.get .rdi) + 16) with flags := Flags.add .q (s.regs.get .rdi) 16 s.flags} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step20 (s : Cpu) (h : Live s) :
    step i20 s = next {put s .r8 ((s.regs.get .r8) + 128) with flags := Flags.add .q (s.regs.get .r8) 128 s.flags} 7 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step35 (s : Cpu) (h : Live s) :
    step i35 s = next {s with flags := Flags.sub .q (s.regs.get .r9) 1 s.flags} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step56 (s : Cpu) (h : Live s) :
    step i56 s = next {put s .r10 ((s.regs.get .r10) + 8) with flags := Flags.add .q (s.regs.get .r10) 8 s.flags} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step60 (s : Cpu) (h : Live s) :
    step i60 s = next {s with flags := Flags.sub .q (s.regs.get .r10) (s.regs.get .r8) s.flags} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step71 (s : Cpu) (h : Live s) :
    step i71 s = next {put s .r8 ((s.regs.get .r8) + 40) with flags := Flags.add .q (s.regs.get .r8) 40 s.flags} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step75 (s : Cpu) (h : Live s) :
    step i75 s = next {put s .rdi ((s.regs.get .rdi) + (s.regs.get .r8)) with flags := Flags.add .q (s.regs.get .rdi) (s.regs.get .r8) s.flags} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step78 (s : Cpu) (h : Live s) :
    step i78 s = next {put s .rcx ((s.regs.get .rcx) - (s.regs.get .r8)) with flags := Flags.sub .q (s.regs.get .rcx) (s.regs.get .r8) s.flags} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step44 (s : Cpu) (h : Live s) :
    step i44 s = next (put s .r11 (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r10 + addr 40))) 5 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step27 (s : Cpu) (h : Live s) :
    step i27 s = next {s with flags := Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rsi)) s.flags} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step49 (s : Cpu) (h : Live s) :
    step i49 s = next {s with flags := Flags.sub .q (s.regs.get .r11) (s.mem.readSize .q (s.regs.get .rsi + s.regs.get .r10 + addr 8)) s.flags} 5 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step83 (s : Cpu) (h : Live s) :
    step i83 s = next (put s .r9 (-1)) 7 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step7 (s : Cpu) (h : Live s) :
    step i7 s = next {s with flags := Flags.logic .q (s.regs.get .rcx) (s.oracle.bits s.oracle.cursor) s.flags, oracle := {s.oracle with cursor := s.oracle.cursor + 1}} 3 := by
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
    prefixPath [(e.base+addr 12,i12),(e.base+addr 16,i16),(e.base+addr 20,i20),(e.base+addr 27,i27),(e.base+addr 30,i30)] [⟨false,addr (p+8),8⟩,⟨false,addr (a.query),8⟩] (itineraryAux e a l)
  | .valid p :: l =>
    prefixPath [(e.base+addr 32,i32),(e.base+addr 35,i35),(e.base+addr 39,i39)] [⟨false,addr (p),8⟩] (itineraryAux e a l)
  | .reset :: l =>
    prefixPath [(e.base+addr 41,i41)] [] (itineraryAux e a l)
  | .pair p i :: l =>
    prefixPath [(e.base+addr 44,i44),(e.base+addr 49,i49),(e.base+addr 54,i54)] [⟨false,addr (p + i + 40),8⟩,⟨false,addr (a.query + i + 8),8⟩] (itineraryAux e a l)
  | .bump :: l =>
    prefixPath [(e.base+addr 56,i56),(e.base+addr 60,i60),(e.base+addr 63,i63)] [] (itineraryAux e a l)
  | .hit :: l =>
    prefixPath [(e.base+addr 65,i65),(e.base+addr 68,i68),(e.base+addr 70,i70)] [⟨true,addr (a.out),8⟩] (itineraryAux e a l)
  | .skip :: l =>
    prefixPath [(e.base+addr 71,i71),(e.base+addr 75,i75),(e.base+addr 78,i78),(e.base+addr 81,i81)] [] (itineraryAux e a l)
  | .miss :: l =>
    prefixPath [(e.base+addr 83,i83),(e.base+addr 90,i90),(e.base+addr 93,i93),(e.base+addr 95,i95)] [⟨true,addr (a.out),8⟩] (itineraryAux e a l)
def itinerary (e : Env) (a : Args) := itineraryAux e a (plan a)

def trace (e : Env) (_m : Memory) (a : Args) := (itinerary e a).log
def accesses (e : Env) (_m : Memory) (a : Args) := (itinerary e a).data
private theorem boundAux (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    {st : Stage} {l : List Block} (h : Legal m a st l) : Safe e a (itineraryAux e a l) (8*l.length) := by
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
    exact (ih.extend [(e.base+addr 12,i12),(e.base+addr 16,i16),(e.base+addr 20,i20),(e.base+addr 27,i27),(e.base+addr 30,i30)] [⟨false,addr (p+8),8⟩,⟨false,addr (a.query),8⟩]
        (((nil.add (Or.inr (Or.inl ⟨a.query,8,(countCell he).fit,(countCell he).allow,rfl⟩))).add (Or.inr (Or.inl ⟨p+8,8,(cell).fit,(cell).allow,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil]; omega)
  | @valid p n z v l cell readV _ ih =>
    exact (ih.extend [(e.base+addr 32,i32),(e.base+addr 35,i35),(e.base+addr 39,i39)] [⟨false,addr (p),8⟩]
        ((nil.add (Or.inr (Or.inl ⟨p,8,(cell).fit,(cell).allow,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil]; omega)
  | @reset p n z v l _ ih =>
    exact (ih.extend [(e.base+addr 41,i41)] []
        (nil)).raise (by simp only [List.length_cons,List.length_nil]; omega)
  | @pair p n z v i x y l left right rx ry _ ih =>
    exact (ih.extend [(e.base+addr 44,i44),(e.base+addr 49,i49),(e.base+addr 54,i54)] [⟨false,addr (p + i + 40),8⟩,⟨false,addr (a.query + i + 8),8⟩]
        (((nil.add (Or.inr (Or.inl ⟨a.query + i + 8,8,(right).fit,(right).allow,rfl⟩))).add (Or.inr (Or.inl ⟨p + i + 40,8,(left).fit,(left).allow,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil]; omega)
  | @bump p n z v i l le bound _ ih =>
    exact (ih.extend [(e.base+addr 56,i56),(e.base+addr 60,i60),(e.base+addr 63,i63)] []
        (nil)).raise (by simp only [List.length_cons,List.length_nil]; omega)
  | @hit v bound ans =>
    exact (stop.extend [(e.base+addr 65,i65),(e.base+addr 68,i68),(e.base+addr 70,i70)] [⟨true,addr (a.out),8⟩]
        ((nil.add (Or.inr (Or.inr ⟨a.out,8,(outputCell he).fit,(outputCell he).allow,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil]; omega)
  | @skip p n z l le _ ih =>
    exact (ih.extend [(e.base+addr 71,i71),(e.base+addr 75,i75),(e.base+addr 78,i78),(e.base+addr 81,i81)] []
        (nil)).raise (by simp only [List.length_cons,List.length_nil]; omega)
  | @miss ans =>
    exact (stop.extend [(e.base+addr 83,i83),(e.base+addr 90,i90),(e.base+addr 93,i93),(e.base+addr 95,i95)] [⟨true,addr (a.out),8⟩]
        ((nil.add (Or.inr (Or.inr ⟨a.out,8,(outputCell he).fit,(outputCell he).allow,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil]; omega)

theorem bounded (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (itinerary e a) (stepBound m a) :=
  (boundAux e m a he (legal he).1).raise (Nat.mul_le_mul_left _ (legal he).2)

section
attribute [local irreducible] u64At SigFind.bytes SigFind.ref
private def Follow (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : List Block) : Stage → Prop
  | .start =>
    ∀ s0 : Cpu, At e s0 0 s0.mem → bytesLoaded (imageBytes (shape a)) e.base s0.mem →
    s0.mem.read = m →
    s0.regs.get .rdi = addr a.table →
    s0.regs.get .rsi = addr a.query →
    s0.regs.get .rdx = addr a.out →
    Tracks e m a s0 (itineraryAux e a l)
  | .test p n =>
    ∀ s7 : Cpu, At e s7 7 s7.mem → bytesLoaded (imageBytes (shape a)) e.base s7.mem →
    s7.mem.read = m →
    s7.regs.get .rdi = addr p →
    s7.regs.get .rcx = addr n →
    s7.regs.get .rsi = addr a.query →
    s7.regs.get .rdx = addr a.out →
    Tracks e m a s7 (itineraryAux e a l)
  | .count p n =>
    ∀ s12 : Cpu, At e s12 12 s12.mem → bytesLoaded (imageBytes (shape a)) e.base s12.mem →
    s12.mem.read = m →
    s12.regs.get .rdi = addr p →
    s12.regs.get .rcx = addr n →
    s12.regs.get .rsi = addr a.query →
    s12.regs.get .rdx = addr a.out →
    Tracks e m a s12 (itineraryAux e a l)
  | .valid p n z =>
    ∀ s32 : Cpu, At e s32 32 s32.mem → bytesLoaded (imageBytes (shape a)) e.base s32.mem →
    s32.mem.read = m →
    s32.regs.get .rdi = addr p →
    s32.regs.get .rcx = addr n →
    s32.regs.get .r8 = addr z →
    s32.regs.get .rsi = addr a.query →
    s32.regs.get .rdx = addr a.out →
    Tracks e m a s32 (itineraryAux e a l)
  | .reset p n z v =>
    ∀ s41 : Cpu, At e s41 41 s41.mem → bytesLoaded (imageBytes (shape a)) e.base s41.mem →
    s41.mem.read = m →
    s41.regs.get .rdi = addr p →
    s41.regs.get .rcx = addr n →
    s41.regs.get .r8 = addr z →
    s41.regs.get .r9 = addr v →
    s41.regs.get .rsi = addr a.query →
    s41.regs.get .rdx = addr a.out →
    Tracks e m a s41 (itineraryAux e a l)
  | .pair p n z v i =>
    ∀ s44 : Cpu, At e s44 44 s44.mem → bytesLoaded (imageBytes (shape a)) e.base s44.mem →
    s44.mem.read = m →
    s44.regs.get .rdi = addr p →
    s44.regs.get .rcx = addr n →
    s44.regs.get .r8 = addr z →
    s44.regs.get .r9 = addr v →
    s44.regs.get .r10 = addr i →
    s44.regs.get .rsi = addr a.query →
    s44.regs.get .rdx = addr a.out →
    Tracks e m a s44 (itineraryAux e a l)
  | .bump p n z v i =>
    ∀ s56 : Cpu, At e s56 56 s56.mem → bytesLoaded (imageBytes (shape a)) e.base s56.mem →
    s56.mem.read = m →
    s56.regs.get .rdi = addr p →
    s56.regs.get .rcx = addr n →
    s56.regs.get .r8 = addr z →
    s56.regs.get .r9 = addr v →
    s56.regs.get .r10 = addr i →
    s56.regs.get .rsi = addr a.query →
    s56.regs.get .rdx = addr a.out →
    Tracks e m a s56 (itineraryAux e a l)
  | .hit v =>
    ∀ s65 : Cpu, At e s65 65 s65.mem → bytesLoaded (imageBytes (shape a)) e.base s65.mem →
    s65.mem.read = m →
    s65.regs.get .r9 = addr v →
    s65.regs.get .rdx = addr a.out →
    Tracks e m a s65 (itineraryAux e a l)
  | .skip p n z =>
    ∀ s71 : Cpu, At e s71 71 s71.mem → bytesLoaded (imageBytes (shape a)) e.base s71.mem →
    s71.mem.read = m →
    s71.regs.get .rdi = addr p →
    s71.regs.get .rcx = addr n →
    s71.regs.get .r8 = addr z →
    s71.regs.get .rsi = addr a.query →
    s71.regs.get .rdx = addr a.out →
    Tracks e m a s71 (itineraryAux e a l)
  | .miss =>
    ∀ s83 : Cpu, At e s83 83 s83.mem → bytesLoaded (imageBytes (shape a)) e.base s83.mem →
    s83.mem.read = m →
    s83.regs.get .rdx = addr a.out →
    Tracks e m a s83 (itineraryAux e a l)

private theorem removeSize {n z : Nat} (le : 40+z ≤ n) :
    addr n - addr (40+z) = addr (n-(40+z)) := by
  have eq : addr (n-(40+z)) + addr (40+z) = addr n := by
    rw [← BitVec.ofNat_add,Nat.sub_add_cancel le]
  bv_omega

private theorem diffWords {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) :
    (addr x ≠ addr y) ↔ x ≠ y := by
  simp only [ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]

private theorem play_start (ha : admitted e m a) (he : Entry m a) {l : List Block}
    (ih : Follow e m a l (.test (a.table+16) (SigFind.bytes a.rows)))
    : Follow e m a (.start::l) (.start) := by
  intro s0 H0 img0 mem rp rq ro
  have ptr0 : s0.regs.get .rdi + addr 0 = addr (a.table) := by rw [rp,← BitVec.ofNat_add,Nat.add_zero]
  have val0 : s0.mem.readSize .q (addr (a.table)) = addr (SigFind.bytes a.rows) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (usedCell he).fit]
    exact congrArg addr (by rw [mem];exact he.used)
  let s3 := lantern_db_size.next (put s0 .rcx (addr (SigFind.bytes a.rows))) 3
  have st0 : step i0 s0 = s3 := by
    unfold s3
    refine Eq.trans (movRead s0 .rcx .rdi (addr 0) 3 H0.live) ?_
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
  exact f0 (f3 (ih s7 H7 img7 mem (by change s0.regs.get .rdi + addr 16 = _;rw [rp,← BitVec.ofNat_add]) rfl rq ro))
private theorem play_test (ha : admitted e m a) (_he : Entry m a) {p n : Nat} {l : List Block}
    (bound : n < 2^64)
    (ih : Follow e m a l (if n = 0 then .miss else .count p n))
    : Follow e m a (.test::l) (.test p n) := by
  intro s7 H7 img7 mem rp rn rq ro
  let s10 := lantern_db_size.next {s7 with flags := Flags.logic .q (s7.regs.get .rcx) (s7.oracle.bits s7.oracle.cursor) s7.flags, oracle := {s7.oracle with cursor := s7.oracle.cursor + 1}} 3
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
    change Cc.eval .e (Flags.logic .q (s7.regs.get .rcx) _ _) = _
    simp only [rn,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,← BitVec.toNat_inj,addr_exact bound,decide_eq_true_eq]
    rfl
  let s12 := {s10 with rip := e.base + addr (if decide (n = 0) then 83 else 12)}
  have st10 : step i10 s10 = s12 :=
    branchStep (len := 2) (off := 10) (d := 71) (dst := 83) .e e H10.pc H10.live
      (bytesLoaded_canonical_at img10 83 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag10
  have f10 : Link e m a s10 s12 10 i10 [] :=
    link ha (s := s10) H10 img10 rfl (by unfold lengthOf;decide) st10 rfl rfl rfl (rfl)
  have img12 : bytesLoaded (imageBytes (shape a)) e.base s12.mem := img10
  refine f7 (f10 (?_))
  by_cases choice : n = 0
  · rw [ite_eq_left choice] at ih
    have H12 : At e s12 83 s12.mem :=
      ⟨H10.live,by unfold s12;rw [decide_eq_true choice];rfl,rfl,H10.regs,H10.direction,H10.fp⟩
    exact ih s12 H12 img12 mem ro
  rw [ite_eq_right choice] at ih
  have H12 : At e s12 12 s12.mem :=
      ⟨H10.live,by unfold s12;rw [decide_eq_false choice];rfl,rfl,H10.regs,H10.direction,H10.fp⟩
  exact ih s12 H12 img12 mem rp rn rq ro

private theorem play_count (ha : admitted e m a) (he : Entry m a) {p n k : Nat} {l : List Block}
    (cell : Input a (p+8)) (readK : u64At m (p+8) = k)
    (ih : Follow e m a l (if k ≠ a.keys then .skip p n (128+48*k) else .valid p n (128+48*k)))
    : Follow e m a (.count p::l) (.count p n) := by
  intro s12 H12 img12 mem rp rn rq ro
  have hk : k < 2^64 := readK ▸ SeenSize.u64At_lt m (p+8)
  have hq : a.keys < 2^64 := he.count ▸ SeenSize.u64At_lt m a.query
  have ptr12 : s12.regs.get .rdi + addr 8 = addr (p+8) := by rw [rp,← BitVec.ofNat_add]
  have val12 : s12.mem.readSize .q (addr (p+8)) = addr (k) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (cell).fit]
    exact congrArg addr (by rw [mem];exact readK)
  let s16 := lantern_db_size.next (put s12 .rax (addr (k))) 4
  have st12 : step i12 s12 = s16 := by
    unfold s16
    refine Eq.trans (movRead s12 .rax .rdi (addr 8) 4 H12.live) ?_
    rw [ptr12,val12] <;> rfl
  have f12 : Link e m a s12 s16 12 i12 [⟨false,addr (p+8),8⟩] :=
    link ha (s := s12) H12 img12 rfl (by unfold lengthOf;decide) st12 rfl rfl rfl (by
      change [DataAccess.mk false (s12.regs.get .rdi + 0#64 + addr 8) 8] = _
      rw [BitVec.add_zero,ptr12])
  have H16 : At e s16 16 s16.mem := by
    refine ⟨H12.live,?_,rfl,?_,H12.direction,H12.fp⟩
    · change s12.rip + addr 4 = _;rw [H12.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H12.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s16 s12 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img16 : bytesLoaded (imageBytes (shape a)) e.base s16.mem := img12
  let s20 := lantern_db_size.next {put s16 .r8 (addr (48*k)) with
    flags := Flags.mulFlags (Value.imulOverflow .q (addr k) (addr 48)) (s16.oracle.bits s16.oracle.cursor)
      (s16.oracle.bits (s16.oracle.cursor+1)) (s16.oracle.bits (s16.oracle.cursor+2))
      (s16.oracle.bits (s16.oracle.cursor+3)) s16.flags
    oracle := {s16.oracle with cursor := s16.oracle.cursor+4}} 4
  have st16 : step i16 s16 = s20 := by
    unfold s20
    rw [i16,step_imulr .q .r8 _ (some (addr 48)) H16.live rfl rfl]
    simp only [Cpu.readOperand,getReg_q,Value.writeView_q,mulExact,trunc_q,show s16.regs.get .rax = addr k from rfl,← BitVec.ofNat_mul,Nat.mul_comm k 48]
    rfl
  have f16 : Link e m a s16 s20 16 i16 [] :=
    link ha (s := s16) H16 img16 rfl (by unfold lengthOf;decide) st16 rfl rfl rfl (rfl)
  have H20 : At e s20 20 s20.mem := by
    refine ⟨H16.live,?_,rfl,?_,H16.direction,H16.fp⟩
    · change s16.rip + addr 4 = _;rw [H16.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H16.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s20 s16 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img20 : bytesLoaded (imageBytes (shape a)) e.base s20.mem := img16
  let s27 := lantern_db_size.next {put s20 .r8 (s20.regs.get .r8 + 128) with flags := Flags.add .q (s20.regs.get .r8) 128 s20.flags} 7
  have st20 : step i20 s20 = s27 := by
    unfold s27
    exact step20 s20 H20.live
  have f20 : Link e m a s20 s27 20 i20 [] :=
    link ha (s := s20) H20 img20 rfl (by unfold lengthOf;decide) st20 rfl rfl rfl (rfl)
  have H27 : At e s27 27 s27.mem := by
    refine ⟨H20.live,?_,rfl,?_,H20.direction,H20.fp⟩
    · change s20.rip + addr 7 = _;rw [H20.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H20.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s27 s20 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img27 : bytesLoaded (imageBytes (shape a)) e.base s27.mem := img20
  have ptr27 : s27.regs.get .rsi + addr 0 = addr (a.query) := by rw [show s27.regs.get .rsi = _ from rq,← BitVec.ofNat_add,Nat.add_zero]
  have val27 : s27.mem.readSize .q (addr (a.query)) = addr (a.keys) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (countCell he).fit]
    exact congrArg addr (by change u64At s12.mem.read _ = _;rw [mem];exact he.count)
  let s30 := lantern_db_size.next {s27 with flags := Flags.sub .q (addr k) (addr a.keys) s27.flags} 3
  have st27 : step i27 s27 = s30 := by
    unfold s30
    rw [step27 _ H27.live,show s27.regs.get .rsi = _ from rq,val27];rfl
  have f27 : Link e m a s27 s30 27 i27 [⟨false,addr (a.query),8⟩] :=
    link ha (s := s27) H27 img27 rfl (by unfold lengthOf;decide) st27 rfl rfl rfl (by
      change [DataAccess.mk false (s27.regs.get .rsi + 0#64 + addr 0) 8] = _
      rw [BitVec.add_zero,ptr27])
  have H30 : At e s30 30 s30.mem := by
    refine ⟨H27.live,?_,rfl,?_,H27.direction,H27.fp⟩
    · change s27.rip + addr 3 = _;rw [H27.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H27.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s30 s27 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img30 : bytesLoaded (imageBytes (shape a)) e.base s30.mem := img27
  have flag30 : Cc.eval .ne s30.flags = decide (k ≠ a.keys) := by
    change Cc.eval .ne (Flags.sub .q (addr k) (addr a.keys) _) = _;simp only [neq,diffWords hk hq]
  let s32 := {s30 with rip := e.base + addr (if decide (k ≠ a.keys) then 71 else 32)}
  have st30 : step i30 s30 = s32 :=
    branchStep (len := 2) (off := 30) (d := 39) (dst := 71) .ne e H30.pc H30.live
      (bytesLoaded_canonical_at img30 71 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag30
  have f30 : Link e m a s30 s32 30 i30 [] :=
    link ha (s := s30) H30 img30 rfl (by unfold lengthOf;decide) st30 rfl rfl rfl (rfl)
  have img32 : bytesLoaded (imageBytes (shape a)) e.base s32.mem := img30
  refine f12 (f16 (f20 (f27 (f30 (?_)))))
  by_cases choice : k ≠ a.keys
  · rw [ite_eq_left choice] at ih
    have H32 : At e s32 71 s32.mem :=
      ⟨H30.live,by unfold s32;rw [decide_eq_true choice];rfl,rfl,H30.regs,H30.direction,H30.fp⟩
    exact ih s32 H32 img32 mem rp rn (by change addr (48*k) + addr 128 = _;rw [← BitVec.ofNat_add,Nat.add_comm (48*k)]) rq ro
  rw [ite_eq_right choice] at ih
  have H32 : At e s32 32 s32.mem :=
      ⟨H30.live,by unfold s32;rw [decide_eq_false choice];rfl,rfl,H30.regs,H30.direction,H30.fp⟩
  exact ih s32 H32 img32 mem rp rn (by change addr (48*k) + addr 128 = _;rw [← BitVec.ofNat_add,Nat.add_comm (48*k)]) rq ro

private theorem play_valid (ha : admitted e m a) (_he : Entry m a) {p n z v : Nat} {l : List Block}
    (cell : Input a p) (readV : u64At m p = v)
    (ih : Follow e m a l (if 1 < v then .skip p n z else .reset p n z v))
    : Follow e m a (.valid p::l) (.valid p n z) := by
  intro s32 H32 img32 mem rp rn rz rq ro
  have hv : v < 2^64 := readV ▸ SeenSize.u64At_lt m p
  have ptr32 : s32.regs.get .rdi + addr 0 = addr (p) := by rw [rp,← BitVec.ofNat_add,Nat.add_zero]
  have val32 : s32.mem.readSize .q (addr (p)) = addr (v) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (cell).fit]
    exact congrArg addr (by rw [mem];exact readV)
  let s35 := lantern_db_size.next (put s32 .r9 (addr (v))) 3
  have st32 : step i32 s32 = s35 := by
    unfold s35
    refine Eq.trans (movRead s32 .r9 .rdi (addr 0) 3 H32.live) ?_
    rw [ptr32,val32] <;> rfl
  have f32 : Link e m a s32 s35 32 i32 [⟨false,addr (p),8⟩] :=
    link ha (s := s32) H32 img32 rfl (by unfold lengthOf;decide) st32 rfl rfl rfl (by
      change [DataAccess.mk false (s32.regs.get .rdi + 0#64 + addr 0) 8] = _
      rw [BitVec.add_zero,ptr32])
  have H35 : At e s35 35 s35.mem := by
    refine ⟨H32.live,?_,rfl,?_,H32.direction,H32.fp⟩
    · change s32.rip + addr 3 = _;rw [H32.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H32.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s35 s32 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img35 : bytesLoaded (imageBytes (shape a)) e.base s35.mem := img32
  let s39 := lantern_db_size.next {s35 with flags := Flags.sub .q (s35.regs.get .r9) 1 s35.flags} 4
  have st35 : step i35 s35 = s39 := by
    unfold s39
    exact step35 s35 H35.live
  have f35 : Link e m a s35 s39 35 i35 [] :=
    link ha (s := s35) H35 img35 rfl (by unfold lengthOf;decide) st35 rfl rfl rfl (rfl)
  have H39 : At e s39 39 s39.mem := by
    refine ⟨H35.live,?_,rfl,?_,H35.direction,H35.fp⟩
    · change s35.rip + addr 4 = _;rw [H35.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H35.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s39 s35 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img39 : bytesLoaded (imageBytes (shape a)) e.base s39.mem := img35
  have flag39 : Cc.eval .a s39.flags = decide (1 < v) := by
    change Cc.eval .a (Flags.sub .q (addr v) 1 _) = _;rw [higher,addr_exact hv];rfl
  let s41 := {s39 with rip := e.base + addr (if decide (1 < v) then 71 else 41)}
  have st39 : step i39 s39 = s41 :=
    branchStep (len := 2) (off := 39) (d := 30) (dst := 71) .a e H39.pc H39.live
      (bytesLoaded_canonical_at img39 71 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag39
  have f39 : Link e m a s39 s41 39 i39 [] :=
    link ha (s := s39) H39 img39 rfl (by unfold lengthOf;decide) st39 rfl rfl rfl (rfl)
  have img41 : bytesLoaded (imageBytes (shape a)) e.base s41.mem := img39
  refine f32 (f35 (f39 (?_)))
  by_cases choice : 1 < v
  · rw [ite_eq_left choice] at ih
    have H41 : At e s41 71 s41.mem :=
      ⟨H39.live,by unfold s41;rw [decide_eq_true choice];rfl,rfl,H39.regs,H39.direction,H39.fp⟩
    exact ih s41 H41 img41 mem rp rn rz rq ro
  rw [ite_eq_right choice] at ih
  have H41 : At e s41 41 s41.mem :=
      ⟨H39.live,by unfold s41;rw [decide_eq_false choice];rfl,rfl,H39.regs,H39.direction,H39.fp⟩
  exact ih s41 H41 img41 mem rp rn rz rfl rq ro

private theorem play_reset (ha : admitted e m a) (_he : Entry m a) {p n z v : Nat} {l : List Block}
    (ih : Follow e m a l (.pair p n z v 0))
    : Follow e m a (.reset::l) (.reset p n z v) := by
  intro s41 H41 img41 mem rp rn rz rv rq ro
  let s44 := lantern_db_size.next {put s41 .r10 0 with flags := Flags.logic .d 0 (s41.oracle.bits s41.oracle.cursor) s41.flags, oracle := {s41.oracle with cursor := s41.oracle.cursor + 1}} 3
  have st41 : step i41 s41 = s44 := by
    unfold s44
    exact highZero _ _ H41.live
  have f41 : Link e m a s41 s44 41 i41 [] :=
    link ha (s := s41) H41 img41 rfl (by unfold lengthOf;decide) st41 rfl rfl rfl (rfl)
  have H44 : At e s44 44 s44.mem := by
    refine ⟨H41.live,?_,rfl,?_,H41.direction,H41.fp⟩
    · change s41.rip + addr 3 = _;rw [H41.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H41.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s44 s41 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img44 : bytesLoaded (imageBytes (shape a)) e.base s44.mem := img41
  exact f41 (ih s44 H44 img44 mem rp rn rz rv rfl rq ro)
private theorem play_pair (ha : admitted e m a) (_he : Entry m a) {p n z v i x y : Nat} {l : List Block}
    (left : Input a (p + i + 40)) (right : Input a (a.query + i + 8))
    (rx : u64At m (p + i + 40) = x) (ry : u64At m (a.query + i + 8) = y)
    (ih : Follow e m a l (if x ≠ y then .skip p n z else .bump p n z v i))
    : Follow e m a (.pair p i::l) (.pair p n z v i) := by
  intro s44 H44 img44 mem rp rn rz rv ri rq ro
  have hx : x < 2^64 := rx ▸ SeenSize.u64At_lt m (p + i + 40)
  have hy : y < 2^64 := ry ▸ SeenSize.u64At_lt m (a.query + i + 8)
  have ptr44 : s44.regs.get .rdi + s44.regs.get .r10 + addr 40 = addr (p + i + 40) := by
    rw [show s44.regs.get .rdi = _ from rp,show s44.regs.get .r10 = _ from ri,← BitVec.ofNat_add,← BitVec.ofNat_add]
  have val44 : s44.mem.readSize .q (addr (p + i + 40)) = addr x := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) left.fit]
    exact congrArg addr (by change u64At s44.mem.read _ = _;rw [mem];exact rx)
  let s49 := lantern_db_size.next (put s44 .r11 (addr x)) 5
  have st44 : step i44 s44 = s49 := by
    unfold s49
    rw [step44 _ H44.live,ptr44,val44] <;> rfl
  have f44 : Link e m a s44 s49 44 i44 [⟨false,addr (p + i + 40),8⟩] :=
    link ha (s := s44) H44 img44 rfl (by unfold lengthOf;decide) st44 rfl rfl rfl (by change [DataAccess.mk false (s44.regs.get .rdi + s44.regs.get .r10 * 1#64 + addr 40) 8] = _;rw [BitVec.mul_one,ptr44])
  have H49 : At e s49 49 s49.mem := by
    refine ⟨H44.live,?_,rfl,?_,H44.direction,H44.fp⟩
    · change s44.rip + addr 5 = _;rw [H44.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H44.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s49 s44 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img49 : bytesLoaded (imageBytes (shape a)) e.base s49.mem := img44
  have ptr49 : s49.regs.get .rsi + s49.regs.get .r10 + addr 8 = addr (a.query + i + 8) := by
    rw [show s49.regs.get .rsi = _ from rq,show s49.regs.get .r10 = _ from ri,← BitVec.ofNat_add,← BitVec.ofNat_add]
  have val49 : s49.mem.readSize .q (addr (a.query + i + 8)) = addr y := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) right.fit]
    exact congrArg addr (by change u64At s44.mem.read _ = _;rw [mem];exact ry)
  let s54 := lantern_db_size.next {s49 with flags := Flags.sub .q (addr x) (addr y) s49.flags} 5
  have st49 : step i49 s49 = s54 := by
    unfold s54
    rw [step49 _ H49.live,ptr49,val49] <;> rfl
  have f49 : Link e m a s49 s54 49 i49 [⟨false,addr (a.query + i + 8),8⟩] :=
    link ha (s := s49) H49 img49 rfl (by unfold lengthOf;decide) st49 rfl rfl rfl (by change [DataAccess.mk false (s49.regs.get .rsi + s49.regs.get .r10 * 1#64 + addr 8) 8] = _;rw [BitVec.mul_one,ptr49])
  have H54 : At e s54 54 s54.mem := by
    refine ⟨H49.live,?_,rfl,?_,H49.direction,H49.fp⟩
    · change s49.rip + addr 5 = _;rw [H49.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H49.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s54 s49 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img54 : bytesLoaded (imageBytes (shape a)) e.base s54.mem := img49
  have flag54 : Cc.eval .ne s54.flags = decide (x ≠ y) := by
    change Cc.eval .ne (Flags.sub .q (addr x) (addr y) _) = _;simp only [neq,diffWords hx hy]
  let s56 := {s54 with rip := e.base + addr (if decide (x ≠ y) then 71 else 56)}
  have st54 : step i54 s54 = s56 :=
    branchStep (len := 2) (off := 54) (d := 15) (dst := 71) .ne e H54.pc H54.live
      (bytesLoaded_canonical_at img54 71 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag54
  have f54 : Link e m a s54 s56 54 i54 [] :=
    link ha (s := s54) H54 img54 rfl (by unfold lengthOf;decide) st54 rfl rfl rfl (rfl)
  have img56 : bytesLoaded (imageBytes (shape a)) e.base s56.mem := img54
  refine f44 (f49 (f54 (?_)))
  by_cases choice : x ≠ y
  · rw [ite_eq_left choice] at ih
    have H56 : At e s56 71 s56.mem :=
      ⟨H54.live,by unfold s56;rw [decide_eq_true choice];rfl,rfl,H54.regs,H54.direction,H54.fp⟩
    exact ih s56 H56 img56 mem rp rn rz rq ro
  rw [ite_eq_right choice] at ih
  have H56 : At e s56 56 s56.mem :=
      ⟨H54.live,by unfold s56;rw [decide_eq_false choice];rfl,rfl,H54.regs,H54.direction,H54.fp⟩
  exact ih s56 H56 img56 mem rp rn rz rv ri rq ro

private theorem play_bump (ha : admitted e m a) (_he : Entry m a) {p n z v i : Nat} {l : List Block}
    (le : i+8 ≤ z) (bound : z < 2^64)
    (ih : Follow e m a l (if i+8 < z then .pair p n z v (i+8) else .hit v))
    : Follow e m a (.bump::l) (.bump p n z v i) := by
  intro s56 H56 img56 mem rp rn rz rv ri rq ro
  let s60 := lantern_db_size.next {put s56 .r10 (s56.regs.get .r10 + 8) with flags := Flags.add .q (s56.regs.get .r10) 8 s56.flags} 4
  have st56 : step i56 s56 = s60 := by
    unfold s60
    exact step56 s56 H56.live
  have f56 : Link e m a s56 s60 56 i56 [] :=
    link ha (s := s56) H56 img56 rfl (by unfold lengthOf;decide) st56 rfl rfl rfl (rfl)
  have H60 : At e s60 60 s60.mem := by
    refine ⟨H56.live,?_,rfl,?_,H56.direction,H56.fp⟩
    · change s56.rip + addr 4 = _;rw [H56.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H56.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s60 s56 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img60 : bytesLoaded (imageBytes (shape a)) e.base s60.mem := img56
  let s63 := lantern_db_size.next {s60 with flags := Flags.sub .q (s60.regs.get .r10) (s60.regs.get .r8) s60.flags} 3
  have st60 : step i60 s60 = s63 := by
    unfold s63
    exact step60 s60 H60.live
  have f60 : Link e m a s60 s63 60 i60 [] :=
    link ha (s := s60) H60 img60 rfl (by unfold lengthOf;decide) st60 rfl rfl rfl (rfl)
  have H63 : At e s63 63 s63.mem := by
    refine ⟨H60.live,?_,rfl,?_,H60.direction,H60.fp⟩
    · change s60.rip + addr 3 = _;rw [H60.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H60.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s63 s60 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img63 : bytesLoaded (imageBytes (shape a)) e.base s63.mem := img60
  have inc : s60.regs.get .r10 = addr (i+8) := by change s56.regs.get .r10 + addr 8 = _;rw [ri,← BitVec.ofNat_add]
  have flag63 : Cc.eval .b s63.flags = decide (i+8 < z) := by
    change Cc.eval .b (Flags.sub .q (s60.regs.get .r10) (s60.regs.get .r8) _) = _;rw [inc,show s60.regs.get .r8 = _ from rz];exact isLower (by omega) bound _
  let s65 := {s63 with rip := e.base + addr (if decide (i+8 < z) then 44 else 65)}
  have st63 : step i63 s63 = s65 :=
    branchStep (len := 2) (off := 63) (d := (-21)) (dst := 44) .b e H63.pc H63.live
      (bytesLoaded_canonical_at img63 44 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag63
  have f63 : Link e m a s63 s65 63 i63 [] :=
    link ha (s := s63) H63 img63 rfl (by unfold lengthOf;decide) st63 rfl rfl rfl (rfl)
  have img65 : bytesLoaded (imageBytes (shape a)) e.base s65.mem := img63
  refine f56 (f60 (f63 (?_)))
  by_cases choice : i+8 < z
  · rw [ite_eq_left choice] at ih
    have H65 : At e s65 44 s65.mem :=
      ⟨H63.live,by unfold s65;rw [decide_eq_true choice];rfl,rfl,H63.regs,H63.direction,H63.fp⟩
    exact ih s65 H65 img65 mem rp rn rz rv inc rq ro
  rw [ite_eq_right choice] at ih
  have H65 : At e s65 65 s65.mem :=
      ⟨H63.live,by unfold s65;rw [decide_eq_false choice];rfl,rfl,H63.regs,H63.direction,H63.fp⟩
  exact ih s65 H65 img65 mem rv ro

private theorem play_skip (ha : admitted e m a) (_he : Entry m a) {p n z : Nat} {l : List Block}
    (le : 40+z ≤ n)
    (ih : Follow e m a l (.test (p+(40+z)) (n-(40+z))))
    : Follow e m a (.skip::l) (.skip p n z) := by
  intro s71 H71 img71 mem rp rn rz rq ro
  let s75 := lantern_db_size.next {put s71 .r8 (s71.regs.get .r8 + 40) with flags := Flags.add .q (s71.regs.get .r8) 40 s71.flags} 4
  have st71 : step i71 s71 = s75 := by
    unfold s75
    exact step71 s71 H71.live
  have f71 : Link e m a s71 s75 71 i71 [] :=
    link ha (s := s71) H71 img71 rfl (by unfold lengthOf;decide) st71 rfl rfl rfl (rfl)
  have H75 : At e s75 75 s75.mem := by
    refine ⟨H71.live,?_,rfl,?_,H71.direction,H71.fp⟩
    · change s71.rip + addr 4 = _;rw [H71.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H71.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s75 s71 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img75 : bytesLoaded (imageBytes (shape a)) e.base s75.mem := img71
  let s78 := lantern_db_size.next {put s75 .rdi (s75.regs.get .rdi + (s75.regs.get .r8)) with flags := Flags.add .q (s75.regs.get .rdi) (s75.regs.get .r8) s75.flags} 3
  have st75 : step i75 s75 = s78 := by
    unfold s78
    exact step75 s75 H75.live
  have f75 : Link e m a s75 s78 75 i75 [] :=
    link ha (s := s75) H75 img75 rfl (by unfold lengthOf;decide) st75 rfl rfl rfl (rfl)
  have H78 : At e s78 78 s78.mem := by
    refine ⟨H75.live,?_,rfl,?_,H75.direction,H75.fp⟩
    · change s75.rip + addr 3 = _;rw [H75.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H75.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s78 s75 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img78 : bytesLoaded (imageBytes (shape a)) e.base s78.mem := img75
  let s81 := lantern_db_size.next {put s78 .rcx (s78.regs.get .rcx - (s78.regs.get .r8)) with flags := Flags.sub .q (s78.regs.get .rcx) (s78.regs.get .r8) s78.flags} 3
  have st78 : step i78 s78 = s81 := by
    unfold s81
    exact step78 s78 H78.live
  have f78 : Link e m a s78 s81 78 i78 [] :=
    link ha (s := s78) H78 img78 rfl (by unfold lengthOf;decide) st78 rfl rfl rfl (rfl)
  have H81 : At e s81 81 s81.mem := by
    refine ⟨H78.live,?_,rfl,?_,H78.direction,H78.fp⟩
    · change s78.rip + addr 3 = _;rw [H78.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H78.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s81 s78 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img81 : bytesLoaded (imageBytes (shape a)) e.base s81.mem := img78
  let s83 := {s81 with rip := e.base + addr 7}
  have st81 : step i81 s81 = s83 := by
    unfold s83
    have pc : s81.rip + addr 2 + (18446744073709551540#64) = e.base + addr 7 := by
      rw [H81.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
    rw [i81,step_jmp_rel s81 _ _ H81.live (by
      change canonical (s81.rip + addr 2 + (18446744073709551540#64)) = true
      rw [pc];exact bytesLoaded_canonical_at img81 7 (by rw [bodySize];unfold lengthOf;decide))]
    change {s81 with rip := s81.rip + addr 2 + (18446744073709551540#64)} = _
    rw [pc]
  have f81 : Link e m a s81 s83 81 i81 [] :=
    link ha (s := s81) H81 img81 rfl (by unfold lengthOf;decide) st81 rfl rfl rfl (rfl)
  have H83 : At e s83 7 s83.mem :=
    ⟨H81.live,rfl,rfl,H81.regs,H81.direction,H81.fp⟩
  have img83 : bytesLoaded (imageBytes (shape a)) e.base s83.mem := img81
  have size : s75.regs.get .r8 = addr (40+z) := by
    change s71.regs.get .r8 + addr 40 = _
    rw [rz,← BitVec.ofNat_add,Nat.add_comm z]
  have pos : s83.regs.get .rdi = addr (p+(40+z)) := by
    change s71.regs.get .rdi + s75.regs.get .r8 = _
    rw [rp,size,← BitVec.ofNat_add]
  have rem : s83.regs.get .rcx = addr (n-(40+z)) := by
    change s71.regs.get .rcx - s75.regs.get .r8 = _
    rw [rn,size,removeSize le]
  exact f71 (f75 (f78 (f81 (ih s83 H83 img83 mem pos rem rq ro))))
private theorem play_hit (ha : admitted e m a) (he : Entry m a) {v : Nat}
    (bound : v < 2^64) (ans : v = SigFind.ref m a)
    : Follow e m a ([.hit]) (.hit v) := by
  intro s65 H65 img65 mem rv ro
  have W65 := outputCell he
  have ptr65 : s65.regs.get .rdx = addr a.out := ro
  have val65 : s65.regs.get .r9 = addr v := rv
  obtain ⟨img68,w65⟩ := write ha img65 a.out v W65.fit (bound) W65.allow
  let s68 := lantern_db_size.next {s65 with mem := s65.mem.writeSize .q (addr a.out) (addr v)} 3
  have st65 : step i65 s65 = s68 := by
    unfold s68
    rw [step65 _ H65.live,ptr65,val65]
  have f65 : Link e m a s65 s68 65 i65 [⟨true,addr (a.out),8⟩] :=
    link ha (s := s65) H65 img65 rfl (by unfold lengthOf;decide) st65 rfl rfl rfl (by change [DataAccess.mk true (s65.regs.get .rdx + 0#64 + 0#64) 8] = _;rw [BitVec.add_zero,BitVec.add_zero,ptr65])
  have H68 : At e s68 68 s68.mem := by
    refine ⟨H65.live,?_,rfl,H65.regs,H65.direction,H65.fp⟩
    change s65.rip + addr 3 = _;rw [H65.pc,BitVec.add_assoc];rfl
  let s70 := lantern_db_size.next {put s68 .rax 0 with flags := Flags.logic .d 0 (s68.oracle.bits s68.oracle.cursor) s68.flags, oracle := { s68.oracle with cursor := s68.oracle.cursor + 1 }} 2
  have st68 : step i68 s68 = s70 := by
    unfold s70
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
  exact f65 (f68 (done he ha 70 rfl (by unfold lengthOf;decide) s70 H70 img70 (complete mem ans w65)))
private theorem play_miss (ha : admitted e m a) (he : Entry m a)
    (ans : missing = SigFind.ref m a)
    : Follow e m a ([.miss]) (.miss) := by
  intro s83 H83 img83 mem ro
  let s90 := lantern_db_size.next (put s83 .r9 (-1)) 7
  have st83 : step i83 s83 = s90 := by
    unfold s90
    exact step83 _ H83.live
  have f83 : Link e m a s83 s90 83 i83 [] :=
    link ha (s := s83) H83 img83 rfl (by unfold lengthOf;decide) st83 rfl rfl rfl (rfl)
  have H90 : At e s90 90 s90.mem := by
    refine ⟨H83.live,?_,rfl,?_,H83.direction,H83.fp⟩
    · change s83.rip + addr 7 = _;rw [H83.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H83.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s90 s83 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img90 : bytesLoaded (imageBytes (shape a)) e.base s90.mem := img83
  have W90 := outputCell he
  have ptr90 : s90.regs.get .rdx = addr a.out := ro
  have val90 : s90.regs.get .r9 = addr missing := rfl
  obtain ⟨img93,w90⟩ := write ha img90 a.out missing W90.fit (by decide) W90.allow
  let s93 := lantern_db_size.next {s90 with mem := s90.mem.writeSize .q (addr a.out) (addr missing)} 3
  have st90 : step i90 s90 = s93 := by
    unfold s93
    rw [step90 _ H90.live,ptr90,val90]
  have f90 : Link e m a s90 s93 90 i90 [⟨true,addr (a.out),8⟩] :=
    link ha (s := s90) H90 img90 rfl (by unfold lengthOf;decide) st90 rfl rfl rfl (by change [DataAccess.mk true (s90.regs.get .rdx + 0#64 + 0#64) 8] = _;rw [BitVec.add_zero,BitVec.add_zero,ptr90])
  have H93 : At e s93 93 s93.mem := by
    refine ⟨H90.live,?_,rfl,H90.regs,H90.direction,H90.fp⟩
    change s90.rip + addr 3 = _;rw [H90.pc,BitVec.add_assoc];rfl
  let s95 := lantern_db_size.next {put s93 .rax 0 with flags := Flags.logic .d 0 (s93.oracle.bits s93.oracle.cursor) s93.flags, oracle := { s93.oracle with cursor := s93.oracle.cursor + 1 }} 2
  have st93 : step i93 s93 = s95 := by
    unfold s95
    exact successStep s93 H93.live
  have f93 : Link e m a s93 s95 93 i93 [] :=
    link ha (s := s93) H93 img93 rfl (by unfold lengthOf;decide) st93 rfl rfl rfl (rfl)
  have H95 : At e s95 95 s95.mem := by
    refine ⟨H93.live,?_,rfl,?_,H93.direction,H93.fp⟩
    · change s93.rip + addr 2 = _;rw [H93.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H93.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s95 s93 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img95 : bytesLoaded (imageBytes (shape a)) e.base s95.mem := img93
  exact f83 (f90 (f93 (done he ha 95 rfl (by unfold lengthOf;decide) s95 H95 img95 (complete mem ans w90))))
private theorem replay (ha : admitted e m a) (he : Entry m a) {st : Stage} {l : List Block}
    (h : Legal m a st l) : Follow e m a l st := by
  induction h with
  | start _ ih => exact play_start ha he ih
  | test bound _ ih => exact play_test ha he bound ih
  | count cell readK _ ih => exact play_count ha he cell readK ih
  | valid cell readV _ ih => exact play_valid ha he cell readV ih
  | reset _ ih => exact play_reset ha he ih
  | pair left right rx ry _ ih => exact play_pair ha he left right rx ry ih
  | bump le bound _ ih => exact play_bump ha he le bound ih
  | hit bound ans => exact play_hit ha he bound ans
  | skip le _ ih => exact play_skip ha he le ih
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
  have out : s0.regs.get .rdx = addr a.out := ha.2.argValues 2 (by simp [argsList])

  exact replay ha he (legal he).1 s0 H0 img0 mem view epoch out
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

abbrev ControlTrace : Prop := Lantern.Reference.SigFind.ControlTrace machine controlExecution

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

  let args : Args := ⟨.minimal,0x20000,0x22000,0x31000,[],0,List.replicate 16 0⟩
  let mem : Mem := mkCodeMem base (imageBytes .minimal)
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((Regs.set default .rdi (addr args.table)).set .rsi (addr args.query)).set .rdx (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .minimal).size, fetchAt (imageBytes .minimal) (instrAt .minimal) base, bytesLoaded (imageBytes .minimal) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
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
      rcases hi with rfl | rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 ∨ i = 2 := by change i < 3 at hi; omega
      rcases h with rfl | rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
        rw [bodySize,show lengthOf .minimal = 96 by decide]; bv_omega
      · change ¬(Within 0x20000 16 p ∨ Within 0x22000 136 p)
        unfold Within
        omega
      · intro w;have hw := written w; change Within 0x31000 8 p at hw;unfold Within at hw;omega
    · intro p hp
      have hw := written hp
      change Within 0x31000 8 p at hw
      unfold Within at hw
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
      rw [bodySize,show lengthOf .minimal = 96 by decide]; bv_omega

end Lantern.Proofs.X86_64.lantern_sig_find

namespace Lantern.X86_64.lantern_sig_find

abbrev machine := Lantern.Proofs.X86_64.lantern_sig_find.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_sig_find.stepBound

theorem equal : Lantern.Reference.SigFind.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_sig_find.equal

theorem publicTrace : Lantern.Reference.SigFind.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_sig_find.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SigFind.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_sig_find.nonVacuity

theorem controlTrace : Lantern.Proofs.X86_64.lantern_sig_find.ControlTrace :=
  Lantern.Proofs.X86_64.lantern_sig_find.controlTrace

end Lantern.X86_64.lantern_sig_find
