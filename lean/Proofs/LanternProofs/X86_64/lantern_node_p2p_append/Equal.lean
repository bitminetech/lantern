import LanternProofs.X86_64.AppLineIp4.Ops
import LanternReference.EpochReset
import LanternProofs.X86_64.lantern_seen_size.Tail
import LanternProofs.X86_64.lantern_db_size.Execution
import LanternProofs.NodeP2pAppend
import LanternModels.X86_64.lantern_node_p2p_appendImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.Proofs.X86_64.lantern_node_p2p_append

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeP2pAppend Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 30000
set_option maxHeartbeats 850000

open Lantern.Proofs.SeenSize (addr_exact)
open Lantern.Reference.EpochReset (Write)
open Lantern.Proofs.NodeP2pAppend
open lantern_db_size (put next movMemStep movImmStep successStep)

abbrev Shape := Preset
abbrev shape (a : Args) := a.preset
def imageBytes (_ : Shape) := lantern_node_p2p_append.bytes0
def lengthOf (_ : Shape) := 89
abbrev stepBound (_ : Memory) (a : Args) : Nat := 16+24*a.bytes

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev contract := spec


open lantern_seen_size (load imm32)

private abbrev i0 : Instr := ⟨.mov .q (.reg .r9) (.mem {base := some .rdx,disp := 16}),4⟩
private abbrev i4 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdx}),3⟩
private abbrev i7 : Instr := ⟨.bin .sub .q (.reg .rax) (.imm 24),4⟩
private abbrev i11 : Instr := ⟨.bin .sub .q (.reg .rax) (.reg .r9),3⟩
private abbrev i14 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsi,disp := 8}),4⟩
private abbrev i18 : Instr := ⟨.jcc .b 63,2⟩
private abbrev i20 : Instr := ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi}),3⟩
private abbrev i23 : Instr := zeroStatus
private abbrev i25 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .rsi),3⟩
private abbrev i28 : Instr := ⟨.jcc .e 46,2⟩
private abbrev i30 : Instr := ⟨.lea .q .r10 {base := some .rdi,index := some .rax},4⟩
private abbrev i34 : Instr := ⟨.bin .cmp .q (.mem {base := some .r10,disp := 8}) (.imm 8),5⟩
private abbrev i39 : Instr := ⟨.jcc .ne 30,2⟩
private abbrev i41 : Instr := ⟨.mov .q (.reg .r11) (.mem {base := some .r10,disp := 16}),4⟩
private abbrev i45 : Instr := ⟨.lea .q .rcx {base := some .r10,disp := 16},4⟩
private abbrev i49 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rcx}),3⟩
private abbrev i52 : Instr := ⟨.mov .q (.mem {base := some .rdx,index := some .r9,disp := 24}) (.reg .r8),5⟩
private abbrev i57 : Instr := ⟨.bin .add .q (.reg .rcx) (.imm 8),4⟩
private abbrev i61 : Instr := ⟨.bin .add .q (.reg .r9) (.imm 8),4⟩
private abbrev i65 : Instr := ⟨.bin .sub .q (.reg .r11) (.imm 8),4⟩
private abbrev i69 : Instr := ⟨.jcc .ne (-22),2⟩
private abbrev i71 : Instr := ⟨.bin .add .q (.reg .rax) (.mem {base := some .r10}),3⟩
private abbrev i74 : Instr := ⟨.jmp (.rel (-51)),2⟩
private abbrev i76 : Instr := ⟨.mov .q (.mem {base := some .rdx,disp := 16}) (.reg .r9),4⟩
private abbrev i80 : Instr := zeroStatus
private abbrev i82 : Instr := returnInstr
private abbrev i83 : Instr := imm32 .rax 1
private abbrev i88 : Instr := returnInstr
def program (_ : Shape) : List (Nat × Instr × List UInt8) :=
  [(0,i0,[0x4c, 0x8b, 0x4a, 0x10]),
   (4,i4,[0x48, 0x8b, 0x2]),
   (7,i7,[0x48, 0x83, 0xe8, 0x18]),
   (11,i11,[0x4c, 0x29, 0xc8]),
   (14,i14,[0x48, 0x3b, 0x46, 0x8]),
   (18,i18,[0x72, 0x3f]),
   (20,i20,[0x48, 0x8b, 0x36]),
   (23,i23,[0x31, 0xc0]),
   (25,i25,[0x48, 0x39, 0xf0]),
   (28,i28,[0x74, 0x2e]),
   (30,i30,[0x4c, 0x8d, 0x14, 0x7]),
   (34,i34,[0x49, 0x83, 0x7a, 0x8, 0x8]),
   (39,i39,[0x75, 0x1e]),
   (41,i41,[0x4d, 0x8b, 0x5a, 0x10]),
   (45,i45,[0x49, 0x8d, 0x4a, 0x10]),
   (49,i49,[0x4c, 0x8b, 0x1]),
   (52,i52,[0x4e, 0x89, 0x44, 0xa, 0x18]),
   (57,i57,[0x48, 0x83, 0xc1, 0x8]),
   (61,i61,[0x49, 0x83, 0xc1, 0x8]),
   (65,i65,[0x49, 0x83, 0xeb, 0x8]),
   (69,i69,[0x75, 0xea]),
   (71,i71,[0x49, 0x3, 0x2]),
   (74,i74,[0xeb, 0xcd]),
   (76,i76,[0x4c, 0x89, 0x4a, 0x10]),
   (80,i80,[0x31, 0xc0]),
   (82,i82,[0xc3]),
   (83,i83,[0xb8, 0x1, 0x0, 0x0, 0x0]),
   (88,i88,[0xc3])]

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

private theorem step7 (s : Cpu) (h : Live s) :
    step i7 s = next {put s .rax ((s.regs.get .rax) - 24) with flags := Flags.sub .q (s.regs.get .rax) 24 s.flags} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step11 (s : Cpu) (h : Live s) :
    step i11 s = next {put s .rax ((s.regs.get .rax) - (s.regs.get .r9)) with flags := Flags.sub .q (s.regs.get .rax) (s.regs.get .r9) s.flags} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step14 (s : Cpu) (h : Live s) :
    step i14 s = next {s with flags := Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rsi + addr 8)) s.flags} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step25 (s : Cpu) (h : Live s) :
    step i25 s = next {s with flags := Flags.sub .q (s.regs.get .rax) (s.regs.get .rsi) s.flags} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step30 (s : Cpu) (h : Live s) :
    step i30 s = next (put s .r10 (s.regs.get .rdi + s.regs.get .rax)) 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step34 (s : Cpu) (h : Live s) :
    step i34 s = next {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.get .r10 + addr 8)) 8 s.flags} 5 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step45 (s : Cpu) (h : Live s) :
    step i45 s = next (put s .rcx (s.regs.get .r10 + addr 16)) 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step52 (s : Cpu) (h : Live s) :
    step i52 s = next {s with mem := s.mem.writeSize .q (s.regs.get .rdx + s.regs.get .r9 + addr 24) (s.regs.get .r8)} 5 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step57 (s : Cpu) (h : Live s) :
    step i57 s = next {put s .rcx ((s.regs.get .rcx) + 8) with flags := Flags.add .q (s.regs.get .rcx) 8 s.flags} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step61 (s : Cpu) (h : Live s) :
    step i61 s = next {put s .r9 ((s.regs.get .r9) + 8) with flags := Flags.add .q (s.regs.get .r9) 8 s.flags} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step65 (s : Cpu) (h : Live s) :
    step i65 s = next {put s .r11 ((s.regs.get .r11) - 8) with flags := Flags.sub .q (s.regs.get .r11) 8 s.flags} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step71 (s : Cpu) (h : Live s) :
    step i71 s = next {put s .rax ((s.regs.get .rax) + (s.mem.readSize .q (s.regs.get .r10))) with flags := Flags.add .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .r10)) s.flags} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

private theorem step76 (s : Cpu) (h : Live s) :
    step i76 s = next {s with mem := s.mem.writeSize .q (s.regs.get .rdx + addr 16) (s.regs.get .r9)} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,trunc_q] <;> rfl

variable {i j n : Nat} {tail : Path}

def carry (e : Env) (m : Memory) (a : Args) (i : Nat) (tail : Path) :=
  prefixPath [(e.base+addr 71,i71),(e.base+addr 74,i74)] [⟨false,addr (atIndex m a i),8⟩] (tail)

def copyLog (e : Env) (m : Memory) (a : Args) (i : Nat) (tail : Path) : Nat → Nat → Path
  | _, 0 => tail
  | j, n+1 => prefixPath [(e.base+addr 49,i49),(e.base+addr 52,i52),(e.base+addr 57,i57),(e.base+addr 61,i61),(e.base+addr 65,i65),(e.base+addr 69,i69)] [⟨false,addr (src m a i j),8⟩,⟨true,addr (dest m a i j),8⟩] (copyLog e m a i tail (j+1) n)

def packet (e : Env) (m : Memory) (a : Args) (i : Nat) (tail : Path) :=
  prefixPath [(e.base+addr 41,i41),(e.base+addr 45,i45)] [⟨false,addr (atIndex m a i+16),8⟩] (copyLog e m a i tail 0 (pieces m a i))

def classify (e : Env) (m : Memory) (a : Args) (i : Nat) (tail : Path) :=
  prefixPath [(e.base+addr 30,i30),(e.base+addr 34,i34),(e.base+addr 39,i39)] [⟨false,addr (atIndex m a i+8),8⟩] (if kind m a i ≠ 8 then carry e m a i tail else packet e m a i (carry e m a i tail))

def answer (e : Env) (a : Args) : Path := ⟨[(e.base+addr 76,i76),(e.base+addr 80,i80),(e.base+addr 82,i82)],[⟨true,addr (a.out+16),8⟩] ++ returnData e⟩
def failPath (e : Env) : Path := ⟨[(e.base+addr 83,i83),(e.base+addr 88,i88)],returnData e⟩
def scan (e : Env) (m : Memory) (a : Args) : Nat → Nat → Path
  | _, 0 => prefixPath [(e.base+addr 25,i25),(e.base+addr 28,i28)] [] (answer e a)
  | i, n+1 => prefixPath [(e.base+addr 25,i25),(e.base+addr 28,i28)] [] (classify e m a i (scan e m a (i+1) n))

def itinerary (e : Env) (m : Memory) (a : Args) :=
  prefixPath [(e.base+addr 0,i0),(e.base+addr 4,i4),(e.base+addr 7,i7),(e.base+addr 11,i11),(e.base+addr 14,i14),(e.base+addr 18,i18)] [⟨false,addr (a.out+16),8⟩,⟨false,addr (a.out),8⟩,⟨false,addr (a.query+8),8⟩] (if ¬Enough a then failPath e else prefixPath [(e.base+addr 20,i20),(e.base+addr 23,i23)] [⟨false,addr (a.query),8⟩] (scan e m a 0 (count m a)))
def trace (e : Env) (m : Memory) (a : Args) := (itinerary e m a).log
def accesses (e : Env) (m : Memory) (a : Args) := (itinerary e m a).data

private def Chain (e : Env) (m : Memory) (a : Args) (i : Nat) (tail : Path) : Prop :=
  ∀ (s : Cpu), At e s 25 s.mem → bytesLoaded (imageBytes (shape a)) e.base s.mem →
    Copied m s.mem.read a (collect m a (i)) →
    s.regs.get .rdi = addr a.table → s.regs.get .rdx = addr a.out →
    s.regs.get .rax = addr (position m a i) → s.regs.get .rsi = addr a.bytes →
    s.regs.get .r9 = addr (usedAt m a (i) 0) →
    Tracks e m a s (tail)

private def Resume (e : Env) (m : Memory) (a : Args) (i : Nat) (tail : Path) : Prop :=
  ∀ (s : Cpu), At e s 71 s.mem → bytesLoaded (imageBytes (shape a)) e.base s.mem →
    Copied m s.mem.read a (collect m a (i+1)) →
    s.regs.get .rdi = addr a.table → s.regs.get .rdx = addr a.out →
    s.regs.get .rax = addr (position m a i) → s.regs.get .rsi = addr a.bytes →
    s.regs.get .r9 = addr (usedAt m a (i+1) 0) → s.regs.get .r10 = addr (atIndex m a i) →
    Tracks e m a s (carry e m a i tail)

section
attribute [local irreducible] NodeOutCount.position u64At usedAt leftBytes pieces collect

private theorem resume (ha : admitted e m a) (he : Entry m a) (ok : Enough a)
    (hi : i < count m a) (cont : Chain e m a (i+1) tail) :
    Resume e m a i tail := by
  intro s71 H71 img71 c tab out pos len used cur
  have ptr71 : s71.regs.get .r10 + addr 0 = addr (atIndex m a i) := by rw [cur,← BitVec.ofNat_add,Nat.add_zero]
  have val71 : s71.mem.readSize .q (addr (atIndex m a i)) = addr (lengthAt m a i) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (lengthCell he hi).fit]
    exact congrArg addr (by exact c.load he ok (lengthLe he hi) hi (d := 0) (by have := (he.valid hi).1;omega))
  let s74 := lantern_db_size.next {put s71 .rax (addr (position m a (i+1))) with flags := Flags.add .q (addr (position m a i)) (addr (lengthAt m a i)) s71.flags} 3
  have st71 : step i71 s71 = s74 := by
    unfold s74
    rw [step71 _ H71.live,cur,val71,pos,← BitVec.ofNat_add,← NodeP2pAppend.next]
  have f71 : Link e m a s71 s74 71 i71 [⟨false,addr (atIndex m a i),8⟩] :=
    link ha (s := s71) H71 img71 rfl (by unfold lengthOf;decide) st71 rfl rfl rfl (by
      change [DataAccess.mk false (s71.regs.get .r10 + 0#64 + addr 0) 8] = _
      rw [BitVec.add_zero,ptr71])
  have H74 : At e s74 74 s74.mem := by
    refine ⟨H71.live,?_,rfl,?_,H71.direction,H71.fp⟩
    · change s71.rip + addr 3 = _;rw [H71.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H71.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s74 s71 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img74 : bytesLoaded (imageBytes (shape a)) e.base s74.mem := img71
  let s76 := {s74 with rip := e.base + addr 25}
  have loc : s74.rip + addr 2 + (-51) = e.base + addr 25 := by
    rw [H74.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have canon : canonical (s74.rip + addr 2 + (-51)) = true := by
    rw [loc];exact bytesLoaded_canonical_at img74 25 (by rw [bodySize];unfold lengthOf;decide)
  have st74 : step i74 s74 = s76 := by
    unfold s76
    rw [i74,step_jmp_rel (-51) H74.live canon,loc]
  have f74 : Link e m a s74 s76 74 i74 [] :=
    link ha (s := s74) H74 img74 rfl (by unfold lengthOf;decide) st74 rfl rfl rfl (rfl)
  have H76 : At e s76 25 s76.mem := ⟨H74.live,rfl,rfl,H74.regs,H74.direction,H74.fp⟩
  exact f71 (f74 (cont s76 H76 img74 c tab out rfl len used))

private theorem copy (ha : admitted e m a) (he : Entry m a) (ok : Enough a)
    (hi : i < count m a) (k : kind m a i = 8) (cont : Resume e m a i tail)
    (n : Nat) (sum : j+(n+1) = pieces m a i)
    (s49 : Cpu) (H49 : At e s49 49 s49.mem) (img49 : bytesLoaded (imageBytes (shape a)) e.base s49.mem)
    (c : Copied m s49.mem.read a (partialWords m a i j))
    (tab : s49.regs.get .rdi = addr a.table) (out : s49.regs.get .rdx = addr a.out)
    (pos : s49.regs.get .rax = addr (position m a i)) (len : s49.regs.get .rsi = addr a.bytes)
    (used : s49.regs.get .r9 = addr (usedAt m a i j)) (cur : s49.regs.get .r10 = addr (atIndex m a i))
    (ptr : s49.regs.get .rcx = addr (src m a i j)) (left : s49.regs.get .r11 = addr (leftBytes m a i j)) :
    Tracks e m a s49 (copyLog e m a i (carry e m a i tail) j (n+1)) := by
  induction n using Nat.strongRecOn generalizing j s49 with
  | ind n ih =>
  have hj : j < pieces m a i := by omega
  have ptr49 : s49.regs.get .rcx + addr 0 = addr (src m a i j) := by rw [ptr,← BitVec.ofNat_add,Nat.add_zero]
  have val49 : s49.mem.readSize .q (addr (src m a i j)) = addr (u64At m (src m a i j)) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (srcCell he hi k hj).fit]
    exact congrArg addr (by exact c.source he ok hi k hj)
  let s52 := lantern_db_size.next (put s49 .r8 (addr (u64At m (src m a i j)))) 3
  have st49 : step i49 s49 = s52 := by
    unfold s52
    refine Eq.trans (movRead s49 .r8 .rcx (addr 0) 3 H49.live) ?_
    rw [ptr49,val49] <;> rfl
  have f49 : Link e m a s49 s52 49 i49 [⟨false,addr (src m a i j),8⟩] :=
    link ha (s := s49) H49 img49 rfl (by unfold lengthOf;decide) st49 rfl rfl rfl (by
      change [DataAccess.mk false (s49.regs.get .rcx + 0#64 + addr 0) 8] = _
      rw [BitVec.add_zero,ptr49])
  have H52 : At e s52 52 s52.mem := by
    refine ⟨H49.live,?_,rfl,?_,H49.direction,H49.fp⟩
    · change s49.rip + addr 3 = _;rw [H49.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H49.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s52 s49 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img52 : bytesLoaded (imageBytes (shape a)) e.base s52.mem := img49
  have W52 : Output a (dest m a i j) := destCell he ok hi k hj
  have ptr52 : s52.regs.get .rdx + s52.regs.get .r9 + addr 24 = addr (dest m a i j) := by rw [show s52.regs.get .rdx = _ from out,show s52.regs.get .r9 = _ from used,← BitVec.ofNat_add,← BitVec.ofNat_add,dest,Nat.add_right_comm]
  have val52 : s52.regs.get .r8 = addr (u64At m (src m a i j)) := rfl
  obtain ⟨img57,w52⟩ := write ha img52 (dest m a i j) (u64At m (src m a i j)) W52.fit (SeenSize.u64At_lt _ _) W52.allow
  let s57 := lantern_db_size.next {s52 with mem := s52.mem.writeSize .q (addr (dest m a i j)) (addr (u64At m (src m a i j)))} 5
  have st52 : step i52 s52 = s57 := by
    unfold s57
    rw [step52 _ H52.live,ptr52,val52]
  have f52 : Link e m a s52 s57 52 i52 [⟨true,addr (dest m a i j),8⟩] :=
    link ha (s := s52) H52 img52 rfl (by unfold lengthOf;decide) st52 rfl rfl rfl (by
      change [DataAccess.mk true (s52.regs.get .rdx + s52.regs.get .r9 * 1#64 + addr 24) 8] = _
      rw [BitVec.mul_one,ptr52])
  have H57 : At e s57 57 s57.mem := by
    refine ⟨H52.live,?_,rfl,H52.regs,H52.direction,H52.fp⟩
    change s52.rip + addr 5 = _;rw [H52.pc,BitVec.add_assoc];rfl
  let s61 := lantern_db_size.next {put s57 .rcx (addr (src m a i (j+1))) with flags := Flags.add .q (addr (src m a i j)) 8 s57.flags} 4
  have st57 : step i57 s57 = s61 := by
    unfold s61
    rw [step57 _ H57.live,show s57.regs.get .rcx = _ from ptr,show (8 : Val) = addr 8 from rfl,← BitVec.ofNat_add,nextSource]
  have f57 : Link e m a s57 s61 57 i57 [] :=
    link ha (s := s57) H57 img57 rfl (by unfold lengthOf;decide) st57 rfl rfl rfl (rfl)
  have H61 : At e s61 61 s61.mem := by
    refine ⟨H57.live,?_,rfl,?_,H57.direction,H57.fp⟩
    · change s57.rip + addr 4 = _;rw [H57.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H57.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s61 s57 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img61 : bytesLoaded (imageBytes (shape a)) e.base s61.mem := img57
  let s65 := lantern_db_size.next {put s61 .r9 (addr (usedAt m a i (j+1))) with flags := Flags.add .q (addr (usedAt m a i j)) 8 s61.flags} 4
  have st61 : step i61 s61 = s65 := by
    unfold s65
    rw [step61 _ H61.live,show s61.regs.get .r9 = _ from used,show (8 : Val) = addr 8 from rfl,← BitVec.ofNat_add,nextUsed]
  have f61 : Link e m a s61 s65 61 i61 [] :=
    link ha (s := s61) H61 img61 rfl (by unfold lengthOf;decide) st61 rfl rfl rfl (rfl)
  have H65 : At e s65 65 s65.mem := by
    refine ⟨H61.live,?_,rfl,?_,H61.direction,H61.fp⟩
    · change s61.rip + addr 4 = _;rw [H61.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H61.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s65 s61 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img65 : bytesLoaded (imageBytes (shape a)) e.base s65.mem := img61
  let s69 := lantern_db_size.next {put s65 .r11 (addr (leftBytes m a i (j+1))) with flags := Flags.sub .q (addr (leftBytes m a i j)) 8 s65.flags} 4
  have st65 : step i65 s65 = s69 := by
    unfold s69
    rw [step65 _ H65.live,show s65.regs.get .r11 = _ from left,show (8 : Val) = 8#64 from rfl,leftStep hj]
  have f65 : Link e m a s65 s69 65 i65 [] :=
    link ha (s := s65) H65 img65 rfl (by unfold lengthOf;decide) st65 rfl rfl rfl (rfl)
  have H69 : At e s69 69 s69.mem := by
    refine ⟨H65.live,?_,rfl,?_,H65.direction,H65.fp⟩
    · change s65.rip + addr 4 = _;rw [H65.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H65.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s69 s65 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img69 : bytesLoaded (imageBytes (shape a)) e.base s69.mem := img65
  have flag69 : Cc.eval .ne s69.flags = decide (j+1 < pieces m a i) := by
    change Cc.eval .ne (Flags.sub .q (addr (leftBytes m a i j)) 8 s65.flags) = _
    rw [neq]
    apply decide_eq_decide.mpr
    rw [← leftNe he hi k (Nat.succ_le_of_lt hj),← leftStep hj]
    bv_omega
  let s71 := {s69 with rip := e.base + addr (if decide (j+1 < pieces m a i) then 49 else 71)}
  have st69 : step i69 s69 = s71 :=
    branchStep (len := 2) (off := 69) (d := (-22)) (dst := 49) .ne e H69.pc H69.live
      (bytesLoaded_canonical_at img69 49 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag69
  have f69 : Link e m a s69 s71 69 i69 [] :=
    link ha (s := s69) H69 img69 rfl (by unfold lengthOf;decide) st69 rfl rfl rfl (rfl)
  have img71 : bytesLoaded (imageBytes (shape a)) e.base s71.mem := img69
  refine f49 (f52 (f57 (f61 (f65 (f69 (?_))))))
  have c' : Copied m s71.mem.read a (partialWords m a i (j+1)) := c.advance he ok hi k hj w52
  cases n with
  | zero =>
    have stop : j+1 = pieces m a i := sum
    have no : ¬j+1 < pieces m a i := by omega
    have H71 : At e s71 71 s71.mem :=
      ⟨H69.live,by unfold s71;rw [decide_eq_false no];rfl,rfl,H69.regs,H69.direction,H69.fp⟩
    apply cont s71 H71 img71 _ tab out pos len _ cur
    · rw [more,ite_eq_left k,← stop];exact c'
    · rw [taken _ _ _ k,← stop];rfl
  | succ r =>
    have yes : j+1 < pieces m a i := by omega
    have H71 : At e s71 49 s71.mem :=
      ⟨H69.live,by unfold s71;rw [decide_eq_true yes];rfl,rfl,H69.regs,H69.direction,H69.fp⟩
    exact ih r (by omega) (j := j+1) (by omega) s71 H71 img71 c' tab out pos len rfl cur rfl rfl

private theorem inspect (ha : admitted e m a) (he : Entry m a) (ok : Enough a)
    (hi : i < count m a) (cont : Resume e m a i tail)
    (s30 : Cpu) (H30 : At e s30 30 s30.mem) (img30 : bytesLoaded (imageBytes (shape a)) e.base s30.mem)
    (c : Copied m s30.mem.read a (collect m a i))
    (tab : s30.regs.get .rdi = addr a.table) (out : s30.regs.get .rdx = addr a.out)
    (pos : s30.regs.get .rax = addr (position m a i)) (len : s30.regs.get .rsi = addr a.bytes)
    (used : s30.regs.get .r9 = addr (usedAt m a i 0)) :
    Tracks e m a s30 (classify e m a i tail) := by
  let s34 := lantern_db_size.next (put s30 .r10 (addr (atIndex m a i))) 4
  have st30 : step i30 s30 = s34 := by
    unfold s34
    rw [step30 _ H30.live,tab,pos,← BitVec.ofNat_add];rfl
  have f30 : Link e m a s30 s34 30 i30 [] :=
    link ha (s := s30) H30 img30 rfl (by unfold lengthOf;decide) st30 rfl rfl rfl (rfl)
  have H34 : At e s34 34 s34.mem := by
    refine ⟨H30.live,?_,rfl,?_,H30.direction,H30.fp⟩
    · change s30.rip + addr 4 = _;rw [H30.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H30.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s34 s30 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img34 : bytesLoaded (imageBytes (shape a)) e.base s34.mem := img30
  have ptr34 : s34.regs.get .r10 + addr 8 = addr (atIndex m a i+8) := by rw [show s34.regs.get .r10 = addr (atIndex m a i) from rfl,← BitVec.ofNat_add]
  have val34 : s34.mem.readSize .q (addr (atIndex m a i+8)) = addr (kind m a i) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (kindCell he hi).fit]
    exact congrArg addr (by exact c.load he ok (lengthLe he (Nat.le_of_lt hi)) hi (d := 8) (he.valid hi).1)
  let s39 := lantern_db_size.next {s34 with flags := Flags.sub .q (addr (kind m a i)) 8 s34.flags} 5
  have st34 : step i34 s34 = s39 := by
    unfold s39
    rw [step34 _ H34.live,ptr34,val34]
  have f34 : Link e m a s34 s39 34 i34 [⟨false,addr (atIndex m a i+8),8⟩] :=
    link ha (s := s34) H34 img34 rfl (by unfold lengthOf;decide) st34 rfl rfl rfl (by
      change [DataAccess.mk false (s34.regs.get .r10 + 0#64 + addr 8) 8] = _
      rw [BitVec.add_zero,ptr34])
  have H39 : At e s39 39 s39.mem := by
    refine ⟨H34.live,?_,rfl,?_,H34.direction,H34.fp⟩
    · change s34.rip + addr 5 = _;rw [H34.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H34.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s39 s34 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img39 : bytesLoaded (imageBytes (shape a)) e.base s39.mem := img34
  have flag39 : Cc.eval .ne s39.flags = decide (kind m a i ≠ 8) := by
    change Cc.eval .ne (Flags.sub .q (addr (kind m a i)) 8 s34.flags) = _
    rw [neq];apply decide_eq_decide.mpr;exact not_congr (kindEq m a i)
  let s41 := {s39 with rip := e.base + addr (if decide (kind m a i ≠ 8) then 71 else 41)}
  have st39 : step i39 s39 = s41 :=
    branchStep (len := 2) (off := 39) (d := 30) (dst := 71) .ne e H39.pc H39.live
      (bytesLoaded_canonical_at img39 71 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag39
  have f39 : Link e m a s39 s41 39 i39 [] :=
    link ha (s := s39) H39 img39 rfl (by unfold lengthOf;decide) st39 rfl rfl rfl (rfl)
  have img41 : bytesLoaded (imageBytes (shape a)) e.base s41.mem := img39
  refine f30 (f34 (f39 (?_)))
  by_cases no : kind m a i ≠ 8
  · have H41 : At e s41 71 s41.mem :=
      ⟨H39.live,by unfold s41;rw [decide_eq_true no];rfl,rfl,H39.regs,H39.direction,H39.fp⟩
    rw [ite_eq_left no]
    exact cont s41 H41 img41 (by rw [more,ite_eq_right no];exact c) tab out pos len
      (by rw [skip _ _ _ no];exact used) rfl
  have H41 : At e s41 41 s41.mem :=
      ⟨H39.live,by unfold s41;rw [decide_eq_false no];rfl,rfl,H39.regs,H39.direction,H39.fp⟩
  rw [ite_eq_right no]
  have k : kind m a i = 8 := Classical.byContradiction no
  have ptr41 : s41.regs.get .r10 + addr 16 = addr (atIndex m a i+16) := by rw [show s41.regs.get .r10 = addr (atIndex m a i) from rfl,← BitVec.ofNat_add]
  have val41 : s41.mem.readSize .q (addr (atIndex m a i+16)) = addr (inside m a i) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (innerCell he hi k).fit]
    exact congrArg addr (by exact c.load he ok (lengthLe he (Nat.le_of_lt hi)) hi (d := 16) (by have := (he.valid hi).2.2 k;omega))
  let s45 := lantern_db_size.next (put s41 .r11 (addr (inside m a i))) 4
  have st41 : step i41 s41 = s45 := by
    unfold s45
    refine Eq.trans (movRead s41 .r11 .r10 (addr 16) 4 H41.live) ?_
    rw [ptr41,val41] <;> rfl
  have f41 : Link e m a s41 s45 41 i41 [⟨false,addr (atIndex m a i+16),8⟩] :=
    link ha (s := s41) H41 img41 rfl (by unfold lengthOf;decide) st41 rfl rfl rfl (by
      change [DataAccess.mk false (s41.regs.get .r10 + 0#64 + addr 16) 8] = _
      rw [BitVec.add_zero,ptr41])
  have H45 : At e s45 45 s45.mem := by
    refine ⟨H41.live,?_,rfl,?_,H41.direction,H41.fp⟩
    · change s41.rip + addr 4 = _;rw [H41.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H41.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s45 s41 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img45 : bytesLoaded (imageBytes (shape a)) e.base s45.mem := img41
  let s49 := lantern_db_size.next (put s45 .rcx (addr (src m a i 0))) 4
  have st45 : step i45 s45 = s49 := by
    unfold s49
    rw [step45 _ H45.live,show s45.regs.get .r10 = addr (atIndex m a i) from rfl,← BitVec.ofNat_add];rfl
  have f45 : Link e m a s45 s49 45 i45 [] :=
    link ha (s := s45) H45 img45 rfl (by unfold lengthOf;decide) st45 rfl rfl rfl (rfl)
  have H49 : At e s49 49 s49.mem := by
    refine ⟨H45.live,?_,rfl,?_,H45.direction,H45.fp⟩
    · change s45.rip + addr 4 = _;rw [H45.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H45.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s49 s45 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img49 : bytesLoaded (imageBytes (shape a)) e.base s49.mem := img45
  refine f41 (f45 ?_)
  have bound := (pieceBytes he hi k).1
  obtain ⟨n,hn⟩ : ∃ n, pieces m a i = n+1 := ⟨pieces m a i-1,by omega⟩
  rw [hn]
  exact copy ha he ok hi k cont (j := 0) n (by omega) s49 H49 img49 (by rw [NodeP2pAppend.zero];exact c)
    tab out pos len used rfl rfl (by rw [startLength he hi k];rfl)

private theorem publish (ha : admitted e m a) (he : Entry m a) (ok : Enough a)
    (s76 : Cpu) (H76 : At e s76 76 s76.mem) (img76 : bytesLoaded (imageBytes (shape a)) e.base s76.mem)
    (c : Copied m s76.mem.read a (ref m a)) (out : s76.regs.get .rdx = addr a.out)
    (used : s76.regs.get .r9 = addr (usedAt m a (count m a) 0)) :
    Tracks e m a s76 (answer e a) := by
  have W76 : Output a (a.out+16) := usedCell he
  have ptr76 : s76.regs.get .rdx + addr 16 = addr (a.out+16) := by rw [out,← BitVec.ofNat_add]
  have val76 : s76.regs.get .r9 = addr (a.used+a.added) := by rw [used,endUsed he]
  obtain ⟨img80,w76⟩ := write ha img76 (a.out+16) (a.used+a.added) W76.fit (endBound he ok) W76.allow
  let s80 := lantern_db_size.next {s76 with mem := s76.mem.writeSize .q (addr (a.out+16)) (addr (a.used+a.added))} 4
  have st76 : step i76 s76 = s80 := by
    unfold s80
    rw [step76 _ H76.live,ptr76,val76]
  have f76 : Link e m a s76 s80 76 i76 [⟨true,addr (a.out+16),8⟩] :=
    link ha (s := s76) H76 img76 rfl (by unfold lengthOf;decide) st76 rfl rfl rfl (by
      change [DataAccess.mk true (s76.regs.get .rdx + 0#64 + addr 16) 8] = _
      rw [BitVec.add_zero,ptr76])
  have H80 : At e s80 80 s80.mem := by
    refine ⟨H76.live,?_,rfl,H76.regs,H76.direction,H76.fp⟩
    change s76.rip + addr 4 = _;rw [H76.pc,BitVec.add_assoc];rfl
  let s82 := lantern_db_size.next {put s80 .rax 0 with flags := Flags.logic .d 0 (s80.oracle.bits s80.oracle.cursor) s80.flags, oracle := { s80.oracle with cursor := s80.oracle.cursor + 1 }} 2
  have st80 : step i80 s80 = s82 := by
    unfold s82
    exact successStep s80 H80.live
  have f80 : Link e m a s80 s82 80 i80 [] :=
    link ha (s := s80) H80 img80 rfl (by unfold lengthOf;decide) st80 rfl rfl rfl (rfl)
  have H82 : At e s82 82 s82.mem := by
    refine ⟨H80.live,?_,rfl,?_,H80.direction,H80.fp⟩
    · change s80.rip + addr 2 = _;rw [H80.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H80.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s82 s80 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img82 : bytesLoaded (imageBytes (shape a)) e.base s82.mem := img80
  exact f76 (f80 (done he ha 82 rfl (by unfold lengthOf;decide) s82 H82 img82 (c.finish he ok w76)))

private theorem loop (ha : admitted e m a) (he : Entry m a) (ok : Enough a)
    (sum : i+n = count m a) : Chain e m a i (scan e m a i n) := by
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
  intro s25 H25 img25 c tab out pos len used
  let s28 := lantern_db_size.next {s25 with flags := Flags.sub .q (addr (position m a i)) (addr a.bytes) s25.flags} 3
  have st25 : step i25 s25 = s28 := by
    unfold s28
    rw [step25 _ H25.live,pos,len]
  have f25 : Link e m a s25 s28 25 i25 [] :=
    link ha (s := s25) H25 img25 rfl (by unfold lengthOf;decide) st25 rfl rfl rfl (rfl)
  have H28 : At e s28 28 s28.mem := by
    refine ⟨H25.live,?_,rfl,?_,H25.direction,H25.fp⟩
    · change s25.rip + addr 3 = _;rw [H25.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H25.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s28 s25 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img28 : bytesLoaded (imageBytes (shape a)) e.base s28.mem := img25
  have flag28 : Cc.eval .e s28.flags = decide (i = count m a) := by
    change Cc.eval .e (Flags.sub .q (addr (position m a i)) (addr a.bytes) s25.flags) = _
    rw [eqTest];apply decide_eq_decide.mpr;exact he.atEnd (by omega)
  let s30 := {s28 with rip := e.base + addr (if decide (i = count m a) then 76 else 30)}
  have st28 : step i28 s28 = s30 :=
    branchStep (len := 2) (off := 28) (d := 46) (dst := 76) .e e H28.pc H28.live
      (bytesLoaded_canonical_at img28 76 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag28
  have f28 : Link e m a s28 s30 28 i28 [] :=
    link ha (s := s28) H28 img28 rfl (by unfold lengthOf;decide) st28 rfl rfl rfl (rfl)
  have img30 : bytesLoaded (imageBytes (shape a)) e.base s30.mem := img28
  cases n with
  | zero =>
    have stop : i = count m a := sum
    have H30 : At e s30 76 s30.mem :=
      ⟨H28.live,by unfold s30;rw [decide_eq_true stop];rfl,rfl,H28.regs,H28.direction,H28.fp⟩
    subst i
    exact f25 (f28 (publish ha he ok s30 H30 img30 c out used))
  | succ n =>
    have hi : i < count m a := by omega
    have H30 : At e s30 30 s30.mem :=
      ⟨H28.live,by unfold s30;rw [decide_eq_false (Nat.ne_of_lt hi)];rfl,rfl,H28.regs,H28.direction,H28.fp⟩
    exact f25 (f28 (inspect ha he ok hi (resume ha he ok hi (ih n (by omega) (i := i+1) (by omega)))
      s30 H30 img30 c tab out pos len used))

end

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  change Tracks e m a e.cpu (itinerary e m a)
  let s0 := e.cpu
  have H0 : At e s0 0 s0.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  have img0 := loaded ha H0
  have mem0 : s0.mem.read = m := funext ha.2.memory
  have tab : s0.regs.get .rdi = addr a.table := ha.2.argValues 0 (by simp [argsList])
  have qry : s0.regs.get .rsi = addr a.query := ha.2.argValues 1 (by simp [argsList])
  have out : s0.regs.get .rdx = addr a.out := ha.2.argValues 2 (by simp [argsList])
  have ptr0 : s0.regs.get .rdx + addr 16 = addr (a.out+16) := by rw [show s0.regs.get .rdx = _ from out,← BitVec.ofNat_add] <;> rfl
  have val0 : s0.mem.readSize .q (addr (a.out+16)) = addr (a.used) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (header he 16 (by decide)).fit]
    exact congrArg addr (by change u64At s0.mem.read _ = _;rw [mem0];exact he.usedEq)
  let s4 := lantern_db_size.next (put s0 .r9 (addr (a.used))) 4
  have st0 : step i0 s0 = s4 := by
    unfold s4
    refine Eq.trans (movRead s0 .r9 .rdx (addr 16) 4 H0.live) ?_
    rw [ptr0,val0] <;> rfl
  have f0 : Link e m a s0 s4 0 i0 [⟨false,addr (a.out+16),8⟩] :=
    link ha (s := s0) H0 img0 rfl (by unfold lengthOf;decide) st0 rfl rfl rfl (by
      change [DataAccess.mk false (s0.regs.get .rdx + 0#64 + addr 16) 8] = _
      rw [BitVec.add_zero,ptr0])
  have H4 : At e s4 4 s4.mem := by
    refine ⟨H0.live,?_,rfl,?_,H0.direction,H0.fp⟩
    · change s0.rip + addr 4 = _;rw [H0.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H0.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s4 s0 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img4 : bytesLoaded (imageBytes (shape a)) e.base s4.mem := img0
  have ptr4 : s4.regs.get .rdx + addr 0 = addr (a.out) := by rw [show s4.regs.get .rdx = _ from out,← BitVec.ofNat_add] <;> rfl
  have val4 : s4.mem.readSize .q (addr (a.out)) = addr (a.capacity) := by
    change s4.mem.readSize .q (addr (a.out+0)) = _
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (header he 0 (by decide)).fit]
    exact congrArg addr (by change u64At s0.mem.read _ = _;rw [mem0];exact he.capacityEq)
  let s7 := lantern_db_size.next (put s4 .rax (addr (a.capacity))) 3
  have st4 : step i4 s4 = s7 := by
    unfold s7
    refine Eq.trans (movRead s4 .rax .rdx (addr 0) 3 H4.live) ?_
    rw [ptr4,val4] <;> rfl
  have f4 : Link e m a s4 s7 4 i4 [⟨false,addr (a.out),8⟩] :=
    link ha (s := s4) H4 img4 rfl (by unfold lengthOf;decide) st4 rfl rfl rfl (by
      change [DataAccess.mk false (s4.regs.get .rdx + 0#64 + addr 0) 8] = _
      rw [BitVec.add_zero,ptr4])
  have H7 : At e s7 7 s7.mem := by
    refine ⟨H4.live,?_,rfl,?_,H4.direction,H4.fp⟩
    · change s4.rip + addr 3 = _;rw [H4.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H4.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s7 s4 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img7 : bytesLoaded (imageBytes (shape a)) e.base s7.mem := img4
  let s11 := lantern_db_size.next {put s7 .rax (s7.regs.get .rax - 24) with flags := Flags.sub .q (s7.regs.get .rax) 24 s7.flags} 4
  have st7 : step i7 s7 = s11 := by
    unfold s11
    exact step7 _ H7.live
  have f7 : Link e m a s7 s11 7 i7 [] :=
    link ha (s := s7) H7 img7 rfl (by unfold lengthOf;decide) st7 rfl rfl rfl (rfl)
  have H11 : At e s11 11 s11.mem := by
    refine ⟨H7.live,?_,rfl,?_,H7.direction,H7.fp⟩
    · change s7.rip + addr 4 = _;rw [H7.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H7.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s11 s7 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img11 : bytesLoaded (imageBytes (shape a)) e.base s11.mem := img7
  let s14 := lantern_db_size.next {put s11 .rax (addr (a.capacity-24-a.used)) with flags := Flags.sub .q (addr a.capacity - 24#64) (addr a.used) s11.flags} 3
  have st11 : step i11 s11 = s14 := by
    unfold s14
    rw [step11 _ H11.live,show s11.regs.get .rax = addr a.capacity - 24#64 from rfl,show s11.regs.get .r9 = addr a.used from rfl,freeEq he]
  have f11 : Link e m a s11 s14 11 i11 [] :=
    link ha (s := s11) H11 img11 rfl (by unfold lengthOf;decide) st11 rfl rfl rfl (rfl)
  have H14 : At e s14 14 s14.mem := by
    refine ⟨H11.live,?_,rfl,?_,H11.direction,H11.fp⟩
    · change s11.rip + addr 3 = _;rw [H11.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H11.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s14 s11 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img14 : bytesLoaded (imageBytes (shape a)) e.base s14.mem := img11
  have ptr14 : s14.regs.get .rsi + addr 8 = addr (a.query+8) := by rw [show s14.regs.get .rsi = _ from qry,← BitVec.ofNat_add] <;> rfl
  have val14 : s14.mem.readSize .q (addr (a.query+8)) = addr (a.added) := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (query he 8 (by decide)).fit]
    exact congrArg addr (by change u64At s0.mem.read _ = _;rw [mem0];exact he.addedEq)
  let s18 := lantern_db_size.next {s14 with flags := Flags.sub .q (addr (a.capacity-24-a.used)) (addr a.added) s14.flags} 4
  have st14 : step i14 s14 = s18 := by
    unfold s18
    rw [step14 _ H14.live,ptr14,val14];rfl
  have f14 : Link e m a s14 s18 14 i14 [⟨false,addr (a.query+8),8⟩] :=
    link ha (s := s14) H14 img14 rfl (by unfold lengthOf;decide) st14 rfl rfl rfl (by
      change [DataAccess.mk false (s14.regs.get .rsi + 0#64 + addr 8) 8] = _
      rw [BitVec.add_zero,ptr14])
  have H18 : At e s18 18 s18.mem := by
    refine ⟨H14.live,?_,rfl,?_,H14.direction,H14.fp⟩
    · change s14.rip + addr 4 = _;rw [H14.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H14.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s18 s14 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img18 : bytesLoaded (imageBytes (shape a)) e.base s18.mem := img14
  have flag18 : Cc.eval .b s18.flags = decide (¬Enough a) := by
    change Cc.eval .b (Flags.sub .q (addr (a.capacity-24-a.used)) (addr a.added) s14.flags) = _
    have := he.outFits
    unfold Fits at *
    rw [isLower (by omega) (he.addedEq ▸ SeenSize.u64At_lt m _)]
    apply decide_eq_decide.mpr
    unfold Enough;omega
  let s20 := {s18 with rip := e.base + addr (if decide (¬Enough a) then 83 else 20)}
  have st18 : step i18 s18 = s20 :=
    branchStep (len := 2) (off := 18) (d := 63) (dst := 83) .b e H18.pc H18.live
      (bytesLoaded_canonical_at img18 83 (by rw [bodySize];unfold lengthOf;decide)) rfl _ flag18
  have f18 : Link e m a s18 s20 18 i18 [] :=
    link ha (s := s18) H18 img18 rfl (by unfold lengthOf;decide) st18 rfl rfl rfl (rfl)
  have img20 : bytesLoaded (imageBytes (shape a)) e.base s20.mem := img18
  refine f0 (f4 (f7 (f11 (f14 (f18 (?_))))))
  by_cases bad : ¬Enough a
  · have H20 : At e s20 83 s20.mem :=
      ⟨H18.live,by unfold s20;rw [decide_eq_true bad];rfl,rfl,H18.regs,H18.direction,H18.fp⟩
    rw [ite_eq_left bad]
    let s88 := lantern_db_size.next (put s20 .rax (addr 1)) 5
    have st83 : step i83 s20 = s88 := by
      unfold s88
      exact movImmStep s20 .rax (addr 1) H20.live
    have f83 : Link e m a s20 s88 83 i83 [] :=
      link ha (s := s20) H20 img20 rfl (by unfold lengthOf;decide) st83 rfl rfl rfl (rfl)
    have H88 : At e s88 88 s88.mem := by
      refine ⟨H20.live,?_,rfl,?_,H20.direction,H20.fp⟩
      · change s20.rip + addr 5 = _;rw [H20.pc,BitVec.add_assoc];rfl
      · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
        have eq := H20.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
        exact preserve s88 s20 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
    have img88 : bytesLoaded (imageBytes (shape a)) e.base s88.mem := img20
    exact f83 (done he ha 88 rfl (by unfold lengthOf;decide) s88 H88 img88
      (show Post m a 1 s0.mem.read by rw [mem0];exact reject m a bad))
  have H20 : At e s20 20 s20.mem :=
      ⟨H18.live,by unfold s20;rw [decide_eq_false bad];rfl,rfl,H18.regs,H18.direction,H18.fp⟩
  rw [ite_eq_right bad]
  have ptr20 : s20.regs.get .rsi + addr 0 = addr (a.query) := by rw [show s20.regs.get .rsi = _ from qry,← BitVec.ofNat_add] <;> rfl
  have val20 : s20.mem.readSize .q (addr (a.query)) = addr (a.bytes) := by
    change s20.mem.readSize .q (addr (a.query+0)) = _
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (query he 0 (by decide)).fit]
    exact congrArg addr (by change u64At s0.mem.read _ = _;rw [mem0];exact he.bytesEq)
  let s23 := lantern_db_size.next (put s20 .rsi (addr (a.bytes))) 3
  have st20 : step i20 s20 = s23 := by
    unfold s23
    refine Eq.trans (movRead s20 .rsi .rsi (addr 0) 3 H20.live) ?_
    rw [ptr20,val20] <;> rfl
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
  let s25 := lantern_db_size.next {put s23 .rax 0 with flags := Flags.logic .d 0 (s23.oracle.bits s23.oracle.cursor) s23.flags, oracle := { s23.oracle with cursor := s23.oracle.cursor + 1 }} 2
  have st23 : step i23 s23 = s25 := by
    unfold s25
    exact successStep s23 H23.live
  have f23 : Link e m a s23 s25 23 i23 [] :=
    link ha (s := s23) H23 img23 rfl (by unfold lengthOf;decide) st23 rfl rfl rfl (rfl)
  have H25 : At e s25 25 s25.mem := by
    refine ⟨H23.live,?_,rfl,?_,H23.direction,H23.fp⟩
    · change s23.rip + addr 2 = _;rw [H23.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H23.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s25 s23 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img25 : bytesLoaded (imageBytes (shape a)) e.base s25.mem := img23
  have startUsed : usedAt m a 0 0 = a.used := by rw [usedAt,collect];rfl
  exact f20 (f23 (loop ha he (Classical.byContradiction bad) (Nat.zero_add (count m a)) s25 H25 img25
    (by rw [collect];change Copied m s0.mem.read a [];rw [mem0];exact NodeP2pAppend.empty m a) tab out rfl rfl (by rw [startUsed];rfl)))

private theorem safeCopy (he : Entry m a) (ok : Enough a)
    (hi : i < count m a) (k : kind m a i = 8) {fuel : Nat} (h : Safe e a tail fuel)
    (sum : j+n = pieces m a i) :
    Safe e a (copyLog e m a i tail j n) (fuel+6*n) := by
  have nil : Allowed e a [] := by intro _ h;contradiction
  induction n generalizing j with
  | zero => exact h
  | succ n ih =>
    have hj : j < pieces m a i := by omega
    have rest := ih (j := j+1) (by omega)
    exact (rest.extend [(e.base+addr 49,i49),(e.base+addr 52,i52),(e.base+addr 57,i57),(e.base+addr 61,i61),(e.base+addr 65,i65),(e.base+addr 69,i69)] [⟨false,addr (src m a i j),8⟩,⟨true,addr (dest m a i j),8⟩]
        (((nil.add (Or.inr (Or.inr ⟨dest m a i j,8,(destCell he ok hi k hj).fit,(destCell he ok hi k hj).allow,rfl⟩))).add (Or.inr (Or.inl ⟨src m a i j,8,(srcCell he hi k hj).fit,(srcCell he hi k hj).allow,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)

private theorem safeScan (e : Env) (m : Memory) (a : Args)
    (he : Entry m a) (ok : Enough a) (sum : i+n = count m a) :
    Safe e a (scan e m a i n) (6+24*(a.bytes-position m a i)) := by
  have nil : Allowed e a [] := by intro _ h;contradiction
  induction n generalizing i with
  | zero =>
    have ret : Allowed e a (returnData e) := nil.add (Or.inl rfl)
    have done : Safe e a (answer e a) 3 :=
      ⟨Nat.le_refl _,ret.add (Or.inr (Or.inr ⟨_,8,(usedCell he).fit,(usedCell he).allow,rfl⟩))⟩
    exact (done.extend [(e.base+addr 25,i25),(e.base+addr 28,i28)] []
        (nil)).raise (by simp only [List.length_cons,List.length_nil];omega)
  | succ n ih =>
    have hi : i < count m a := by omega
    have room := he.room hi
    have minSize := (he.valid hi).1
    have rest := ih (i := i+1) (by omega)
    rw [NodeP2pAppend.next] at rest
    have advance := (rest.extend [(e.base+addr 71,i71),(e.base+addr 74,i74)] [⟨false,addr (atIndex m a i),8⟩]
        ((nil.add (Or.inr (Or.inl ⟨atIndex m a i,8,(lengthCell he hi).fit,(lengthCell he hi).allow,rfl⟩)))))
    rw [scan,classify]
    by_cases k : kind m a i ≠ 8
    · rw [ite_eq_left k]
      exact (advance.extend [(e.base+addr 25,i25),(e.base+addr 28,i28),(e.base+addr 30,i30),(e.base+addr 34,i34),(e.base+addr 39,i39)] [⟨false,addr (atIndex m a i+8),8⟩]
        ((nil.add (Or.inr (Or.inl ⟨atIndex m a i+8,8,(kindCell he hi).fit,(kindCell he hi).allow,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)
    rw [ite_eq_right k,packet]
    have k : kind m a i = 8 := Classical.byContradiction k
    have len := (pieceBytes he hi k).2
    have lim := (he.valid hi).2.2 k
    have copied := safeCopy he ok hi k advance (Nat.zero_add (pieces m a i))
    exact (copied.extend [(e.base+addr 25,i25),(e.base+addr 28,i28),(e.base+addr 30,i30),(e.base+addr 34,i34),(e.base+addr 39,i39),(e.base+addr 41,i41),(e.base+addr 45,i45)] [⟨false,addr (atIndex m a i+8),8⟩,⟨false,addr (atIndex m a i+16),8⟩]
        (((nil.add (Or.inr (Or.inl ⟨atIndex m a i+16,8,(innerCell he hi k).fit,(innerCell he hi k).allow,rfl⟩))).add (Or.inr (Or.inl ⟨atIndex m a i+8,8,(kindCell he hi).fit,(kindCell he hi).allow,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)

private theorem bounded (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    Safe e a (itinerary e m a) (stepBound m a) := by
  have nil : Allowed e a [] := by intro _ h;contradiction
  unfold itinerary stepBound
  by_cases bad : ¬Enough a
  · rw [ite_eq_left bad]
    have fail : Safe e a (failPath e) 2 := ⟨Nat.le_refl _,nil.add (Or.inl rfl)⟩
    exact (fail.extend [(e.base+addr 0,i0),(e.base+addr 4,i4),(e.base+addr 7,i7),(e.base+addr 11,i11),(e.base+addr 14,i14),(e.base+addr 18,i18)] [⟨false,addr (a.out+16),8⟩,⟨false,addr (a.out),8⟩,⟨false,addr (a.query+8),8⟩]
        ((((nil.add (Or.inr (Or.inl ⟨a.query+8,8,(query he 8 (by decide)).fit,(query he 8 (by decide)).allow,rfl⟩))).add (Or.inr (Or.inl ⟨a.out,8,(header he 0 (by decide)).fit,(header he 0 (by decide)).allow,rfl⟩))).add (Or.inr (Or.inl ⟨a.out+16,8,(header he 16 (by decide)).fit,(header he 16 (by decide)).allow,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)
  rw [ite_eq_right bad]
  have rest := safeScan e m a he (Classical.byContradiction bad) (Nat.zero_add (count m a))
  exact (rest.extend [(e.base+addr 0,i0),(e.base+addr 4,i4),(e.base+addr 7,i7),(e.base+addr 11,i11),(e.base+addr 14,i14),(e.base+addr 18,i18),(e.base+addr 20,i20),(e.base+addr 23,i23)] [⟨false,addr (a.out+16),8⟩,⟨false,addr (a.out),8⟩,⟨false,addr (a.query+8),8⟩,⟨false,addr (a.query),8⟩]
        (((((nil.add (Or.inr (Or.inl ⟨a.query,8,(query he 0 (by decide)).fit,(query he 0 (by decide)).allow,rfl⟩))).add (Or.inr (Or.inl ⟨a.query+8,8,(query he 8 (by decide)).fit,(query he 8 (by decide)).allow,rfl⟩))).add (Or.inr (Or.inl ⟨a.out,8,(header he 0 (by decide)).fit,(header he 0 (by decide)).allow,rfl⟩))).add (Or.inr (Or.inl ⟨a.out+16,8,(header he 16 (by decide)).fit,(header he 16 (by decide)).allow,rfl⟩))))).raise (by simp only [List.length_cons,List.length_nil];omega)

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

private theorem sameTrip {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (he : Entry m₁ a) (he' : Entry m₂ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    itinerary e₁ m₁ a = itinerary e₂ m₂ a := by
  obtain ⟨size,cell,tag⟩ := positionsAgree he he' (fun p h => hm p h (fun h => h.elim))
  have copies (i : Nat) (hi : i < count m₁ a) (l : Path) (j n : Nat) :
      copyLog e₁ m₁ a i l j n = copyLog e₂ m₂ a i l j n := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih =>
      obtain ⟨loc,prev⟩ := cell i (Nat.le_of_lt hi)
      rw [copyLog,copyLog,ih]
      simp only [src,dest,usedAt,loc,prev,answer,failPath,returnData,hp.1,hp.2.2.2.2.2.1]
  have scans (i n : Nat) (sum : i+n = count m₁ a) :
      scan e₁ m₁ a i n = scan e₂ m₂ a i n := by
    induction n generalizing i with
    | zero => simp only [scan,answer,failPath,returnData,hp.1,hp.2.2.2.2.2.1]
    | succ n ih =>
      have hi : i < count m₁ a := by omega
      have loc := (cell i (Nat.le_of_lt hi)).1
      obtain ⟨hk,hp'⟩ := tag i hi
      rw [scan,scan,ih (i+1) (by omega),classify,classify,← hk]
      by_cases k : kind m₁ a i ≠ 8
      · simp only [ite_eq_left k,carry,loc,answer,failPath,returnData,hp.1,hp.2.2.2.2.2.1]
      · rw [ite_eq_right k,ite_eq_right k,packet,packet,copies i hi,hp' (Classical.byContradiction k)]
        simp only [carry,loc,answer,failPath,returnData,hp.1,hp.2.2.2.2.2.1]
  rw [itinerary,itinerary,scans 0 _ (Nat.zero_add _),size]
  simp only [answer,failPath,returnData,hp.1,hp.2.2.2.2.2.1]

private theorem samePath {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (he : Entry m₁ a) (he' : Entry m₂ a) (hp : SamePublic e₁ e₂)
    (_hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a := by


  have eq := sameTrip he he' hp _hm
  exact ⟨congrArg Path.log eq,congrArg Path.data eq⟩
theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂

  have u := execution e₁ m₁ a he₁ ha₁
  have v := execution e₂ m₂ a he₂ ha₂
  obtain ⟨ht,hd⟩ := samePath he₁ he₂ hpub hm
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

abbrev ControlTrace : Prop := Lantern.Reference.NodeP2pAppend.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨q₂, hw₂, hcl₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨l₁, hr₁, hclose₁, rfl⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, rfl⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  exact congrArg (List.map Prod.fst) (samePath he₁ he₂ hpub hm).1

set_option maxHeartbeats 7000000 in
theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000

  let args : Args := ⟨.minimal,0x20000,0x20008,0x31000,0,0,0,24⟩
  let mem : Mem := (mkCodeMem base (imageBytes .minimal)).write 0x31000 24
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
      | (exact ⟨0,⟨rfl,by intro i hi;omega⟩,by intro i hi;omega⟩)
      | (decide +kernel)
  have written {p : Val} (hw : Writable args p) : Within 0x31000 24 p := by
    change Within (0x31000+16) 8 p ∨ Within (0x31000+24) 0 p at hw
    unfold Within at *;omega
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
        rw [bodySize,show lengthOf .minimal = 89 by decide]; bv_omega
      · change ¬(Within 0x20000 0 p ∨ Within 0x20008 16 p ∨ Within 0x31000 24 p)
        unfold Within
        omega
      · intro w;have hw := written w; change Within 0x31000 24 p at hw;unfold Within at hw;omega
    · intro p hp
      have hw := written hp
      change Within 0x31000 24 p at hw
      unfold Within at hw
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
      rw [bodySize,show lengthOf .minimal = 89 by decide]; bv_omega

end Lantern.Proofs.X86_64.lantern_node_p2p_append

namespace Lantern.X86_64.lantern_node_p2p_append

abbrev machine := Lantern.Proofs.X86_64.lantern_node_p2p_append.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_node_p2p_append.stepBound

theorem equal : Lantern.Reference.NodeP2pAppend.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_node_p2p_append.equal

theorem publicTrace : Lantern.Reference.NodeP2pAppend.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_node_p2p_append.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeP2pAppend.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_node_p2p_append.nonVacuity

theorem controlTrace : Lantern.Proofs.X86_64.lantern_node_p2p_append.ControlTrace :=
  Lantern.Proofs.X86_64.lantern_node_p2p_append.controlTrace

end Lantern.X86_64.lantern_node_p2p_append
