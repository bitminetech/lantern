import LanternProofs.X86_64.AppLineIp4.Ops
import LanternReference.EpochReset
import LanternProofs.X86_64.lantern_seen_size.Tail
import LanternProofs.X86_64.lantern_db_size.Execution
import LanternProofs.NodeSyncValues
import LanternModels.X86_64.lantern_node_sync_valuesImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.Proofs.X86_64.lantern_node_sync_values

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeSyncValues Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

open Lantern.Proofs.SeenSize (addr_exact)
open Lantern.Reference.EpochReset (Write)
open Lantern.Proofs.NodeSyncValues
open lantern_db_size (put next movMemStep movImmStep successStep)

abbrev Shape := Preset
abbrev shape (a : Args) := a.preset
def imageBytes : Shape → ByteArray
  | .mainnet => lantern_node_sync_values.bytes0
  | .minimal => lantern_node_sync_values.bytes1
def lengthOf (_ : Shape) := 45
abbrev stepBound (_ : Memory) (_ : Args) : Nat := 14

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev contract := spec


open lantern_seen_size (load imm32)
private abbrev i0 : Instr := load .rax 0 3
private abbrev i3 : Instr := imm32 .rcx 1000000000
private abbrev i8 : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx),2⟩
private abbrev i10 : Instr := Lantern.X86_64.AppLineIp4.i43
private abbrev i13 : Instr := load .rcx 8 4
private abbrev i17 : Instr := ⟨.imulr .q .rax (.reg .rcx) none,4⟩
private abbrev i21 (p : Shape) : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 (if p = .mainnet then 19 else 13)),4⟩
private abbrev i25 : Instr := ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax),3⟩
private abbrev i28 : Instr := imm32 .rcx 7
private abbrev i33 : Instr := i8
private abbrev i35 : Instr := i10
private abbrev i38 : Instr := ⟨.mov .q (.mem {base := some .rsi,disp := 8}) (.reg .rax),4⟩
private abbrev i42 : Instr := zeroStatus
private abbrev i44 : Instr := returnInstr
def program (p : Shape) : List (Nat × Instr × List UInt8) :=
  [(0,i0,[0x48, 0x8b, 0x7]),
   (3,i3,[0xb9, 0x0, 0xca, 0x9a, 0x3b]),
   (8,i8,[0x31, 0xd2]),
   (10,i10,[0x48, 0xf7, 0xf1]),
   (13,i13,[0x48, 0x8b, 0x4f, 0x8]),
   (17,i17,[0x48, 0xf, 0xaf, 0xc1]),
   (21,i21 p,[0x48, 0xc1, 0xe8, if p = .mainnet then 19 else 13]),
   (25,i25,[0x48, 0x89, 0x6]),
   (28,i28,[0xb9, 0x7, 0x0, 0x0, 0x0]),
   (33,i33,[0x31, 0xd2]),
   (35,i35,[0x48, 0xf7, 0xf1]),
   (38,i38,[0x48, 0x89, 0x46, 0x8]),
   (42,i42,[0x31, 0xc0]),
   (44,i44,[0xc3])]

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




theorem clearStep (s : Cpu) (h : Live s) :
    step i8 s =
      next { put s .rdx 0 with
        flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 } } 2 := by
  simp [step, Cpu.stopped, h, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Oracle.draw, Value.writeView, Value.trunc]


private theorem step25 (s : Cpu) (h : Live s) :
    step i25 s = next {s with mem := s.mem.writeSize .q (s.regs.get .rsi) (s.regs.get .rax)} 3 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,trunc_q] <;> rfl

private theorem step38 (s : Cpu) (h : Live s) :
    step i38 s = next {s with mem := s.mem.writeSize .q (s.regs.get .rsi + addr 8) (s.regs.get .rax)} 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Oracle.draw,
    getReg_q,Ea.addr,Ea.offset,Value.writeView,Flags.addResult,trunc_q] <;> rfl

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

private def rightShift (p : Shape) (s : Cpu) :=
  let n := NodeSyncValues.shift p
  next { put s .rax (s.regs.get .rax >>> n) with
    flags := Flags.shiftFlags .shr .q (s.regs.get .rax) (s.regs.get .rax >>> n) n
      (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
      (s.oracle.bits (s.oracle.cursor + 2)) s.flags
    oracle := { s.oracle with cursor := s.oracle.cursor + 3 } } 4

private theorem doShift (p : Shape) (s : Cpu) (h : Live s) :
    step (i21 p) s = rightShift p s := by
  cases p <;> simp only [i21,reduceCtorEq,↓reduceIte]
  · rw [step_shift_reg_nonzero .shr .q .rax 19 h (by decide)]
    simp only [show Flags.shiftCount .q 19 = 19 from rfl, getReg_q, trunc_q];rfl
  · rw [step_shift_reg_nonzero .shr .q .rax 13 h (by decide)]
    simp only [show Flags.shiftCount .q 13 = 13 from rfl, getReg_q, trunc_q];rfl


private theorem divide {s : Cpu} {j : Nat} (h : At e s j s.mem) (n d : Nat)
    (hi : s.regs.get .rdx = 0) (x : s.regs.get .rax = addr n) (y : s.regs.get .rcx = addr d)
    (fn : n < 2^64) (fd : d < 2^64) (nz : d ≠ 0) :
    let t := step i10 s
    At e t (j+3) t.mem ∧ t.mem = s.mem ∧ t.regs.get .rax = addr (n/d) ∧
    t.regs.get .rdi = s.regs.get .rdi ∧ t.regs.get .rsi = s.regs.get .rsi := by
  have d0 : s.regs.get .rcx ≠ 0#64 := by
    rw [y];intro z;apply nz;rw [← addr_exact fd,z];rfl
  obtain ⟨live,mem,pc,df,fp,v,_,other⟩ := Lantern.X86_64.AppLineIp4.stepDiv s h.live hi d0
  refine ⟨⟨live,?_,rfl,?_,df.trans h.direction,fp.trans h.fp⟩,mem,?_,
    other _ (by decide) (by decide),other _ (by decide) (by decide)⟩
  · rw [pc,h.pc,BitVec.add_assoc,show addr (j+3) = addr j + 3#64 from BitVec.ofNat_add ..]
  · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact (other g h1 h8).trans (h.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9)
  · rw [v,x,y,addr_exact fn,addr_exact fd]

private theorem product {s : Cpu} (h : At e s 17 s.mem)
    (x : s.regs.get .rax = addr (increments a)) (y : s.regs.get .rcx = addr a.rate.toNat) :
    let t := step i17 s
    At e t 21 t.mem ∧ t.mem = s.mem ∧ t.regs.get .rax = addr (base a) ∧
    t.regs.get .rsi = s.regs.get .rsi := by
  rw [i17,step_imulr .q .rax _ none (show Live s from h.live) rfl rfl]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_,rfl⟩
  · intro g hg _ _ _ _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp only [Cpu.readOperand,getReg_q,Value.writeView_q,Regs.get_set_same,mulExact,trunc_q,x,y]
    exact (BitVec.ofNat_mul ..).symm

def answer (e : Env) (a : Args) : Path := ⟨[(e.base+addr 38,i38),(e.base+addr 42,i42),(e.base+addr 44,i44)],[⟨true,addr (a.out+8),8⟩] ++ returnData e⟩
def publish (e : Env) (a : Args) := prefixPath [(e.base+addr 25,i25),(e.base+addr 28,i28),(e.base+addr 33,i33),(e.base+addr 35,i35)] [⟨true,addr (a.out),8⟩] (answer e a)
def itinerary (e : Env) (a : Args) := prefixPath [(e.base+addr 0,i0),(e.base+addr 3,i3),(e.base+addr 8,i8),(e.base+addr 10,i10),(e.base+addr 13,i13),(e.base+addr 17,i17),(e.base+addr 21,i21 (shape a))] [⟨false,addr (a.view),8⟩,⟨false,addr (a.view+8),8⟩] (publish e a)
def trace (e : Env) (_m : Memory) (a : Args) := (itinerary e a).log
def accesses (e : Env) (_m : Memory) (a : Args) := (itinerary e a).data

private theorem resultPair (he : Entry m a) (ha : admitted e m a)
    (s25 : Cpu) (H25 : At e s25 25 s25.mem) (img25 : bytesLoaded (imageBytes (shape a)) e.base s25.mem)
    (mem : s25.mem.read = m) (out : s25.regs.get .rsi = addr a.out)
    (v : s25.regs.get .rax = addr (participant a)) : Tracks e m a s25 (publish e a) := by
  have fit := he.outFit
  unfold Fits at fit
  have out25 : s25.regs.get .rsi = addr a.out := out
  have val25 : s25.regs.get .rax = addr (participant a) := v
  obtain ⟨img28,w25⟩ := write ha img25 (a.out) (participant a) (by unfold Fits;omega)
    (part_lt he) (by unfold Writable Within;intros;omega)
  let s28 := next {s25 with mem := s25.mem.writeSize .q (addr (a.out)) (addr (participant a))} 3
  have st25 : step i25 s25 = s28 := by
    rw [step25 _ H25.live,out25,val25]
  have f25 : Link e m a s25 s28 25 i25 [⟨true,addr (a.out),8⟩] :=
    link ha (s := s25) H25 img25 rfl (by unfold lengthOf;decide) st25 rfl rfl rfl (by
      change [DataAccess.mk true (s25.regs.get .rsi + 0#64 + addr 0) 8] = _
      rw [out25,BitVec.add_zero,← BitVec.ofNat_add] <;> rfl)
  have H28 : At e s28 28 s28.mem := by
    refine ⟨H25.live,?_,rfl,H25.regs,H25.direction,H25.fp⟩
    change s25.rip + addr 3 = _;rw [H25.pc,BitVec.add_assoc];rfl
  let s33 := next (put s28 .rcx (addr 7)) 5
  have st28 : step i28 s28 = s33 := by
    exact movImmStep s28 .rcx (addr 7) H28.live
  have f28 : Link e m a s28 s33 28 i28 [] :=
    link ha (s := s28) H28 img28 rfl (by unfold lengthOf;decide) st28 rfl rfl rfl (rfl)
  have H33 : At e s33 33 s33.mem := by
    refine ⟨H28.live,?_,rfl,?_,H28.direction,H28.fp⟩
    · change s28.rip + addr 5 = _;rw [H28.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H28.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s33 s28 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img33 : bytesLoaded (imageBytes (shape a)) e.base s33.mem := img28
  let s35 := next {put s33 .rdx 0 with flags := Flags.logic .d 0 (s33.oracle.bits s33.oracle.cursor) s33.flags, oracle := { s33.oracle with cursor := s33.oracle.cursor + 1 }} 2
  have st33 : step i33 s33 = s35 := by
    exact clearStep s33 H33.live
  have f33 : Link e m a s33 s35 33 i33 [] :=
    link ha (s := s33) H33 img33 rfl (by unfold lengthOf;decide) st33 rfl rfl rfl (rfl)
  have H35 : At e s35 35 s35.mem := by
    refine ⟨H33.live,?_,rfl,?_,H33.direction,H33.fp⟩
    · change s33.rip + addr 2 = _;rw [H33.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H33.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s35 s33 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img35 : bytesLoaded (imageBytes (shape a)) e.base s35.mem := img33
  let s38 := step i35 s35
  have st35 : step i35 s35 = s38 := rfl
  have f35 : Link e m a s35 s38 35 i35 [] :=
    link ha (s := s35) H35 img35 rfl (by unfold lengthOf;decide) st35 rfl rfl rfl (rfl)
  obtain ⟨H38,M38,V38,_,O38⟩ := divide H35 (participant a) 7 rfl v rfl (part_lt he) (by decide) (by decide)
  have img38 : bytesLoaded (imageBytes (shape a)) e.base s38.mem := by
    rw [show s38.mem = s35.mem from M38];exact img35
  have out38 : s38.regs.get .rsi = addr a.out := O38.trans out
  have val38 : s38.regs.get .rax = addr (proposer a) := V38
  obtain ⟨img42,w38⟩ := write ha img38 (a.out+8) (proposer a) (by unfold Fits;omega)
    (prop_lt he) (by unfold Writable Within;intros;omega)
  let s42 := next {s38 with mem := s38.mem.writeSize .q (addr (a.out+8)) (addr (proposer a))} 4
  have st38 : step i38 s38 = s42 := by
    rw [step38 _ H38.live,out38,val38,← BitVec.ofNat_add]
  have f38 : Link e m a s38 s42 38 i38 [⟨true,addr (a.out+8),8⟩] :=
    link ha (s := s38) H38 img38 rfl (by unfold lengthOf;decide) st38 rfl rfl rfl (by
      change [DataAccess.mk true (s38.regs.get .rsi + 0#64 + addr 8) 8] = _
      rw [out38,BitVec.add_zero,← BitVec.ofNat_add] <;> rfl)
  have H42 : At e s42 42 s42.mem := by
    refine ⟨H38.live,?_,rfl,H38.regs,H38.direction,H38.fp⟩
    change s38.rip + addr 4 = _;rw [H38.pc,BitVec.add_assoc];rfl
  let s44 := next {put s42 .rax 0 with flags := Flags.logic .d 0 (s42.oracle.bits s42.oracle.cursor) s42.flags, oracle := { s42.oracle with cursor := s42.oracle.cursor + 1 }} 2
  have st42 : step i42 s42 = s44 := by
    exact successStep s42 H42.live
  have f42 : Link e m a s42 s44 42 i42 [] :=
    link ha (s := s42) H42 img42 rfl (by unfold lengthOf;decide) st42 rfl rfl rfl (rfl)
  have H44 : At e s44 44 s44.mem := by
    refine ⟨H42.live,?_,rfl,?_,H42.direction,H42.fp⟩
    · change s42.rip + addr 2 = _;rw [H42.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H42.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s44 s42 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img44 : bytesLoaded (imageBytes (shape a)) e.base s44.mem := img42
  have post : Post m a 0 s44.mem.read := by
    rw [mem] at w25
    have w : Write m a.out (participant a) s38.mem.read := by
      rw [show s38.mem = s35.mem from M38];exact w25
    exact written he w w38
  exact f25 (f28 (f33 (f35 (f38 (f42 (done he ha 44 rfl (by unfold lengthOf;decide) s44 H44 img44 post))))))

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  change Tracks e m a e.cpu (itinerary e a)
  let s0 := e.cpu
  have H0 : At e s0 0 s0.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  have img0 := loaded ha H0
  have mem0 : s0.mem.read = m := funext ha.2.memory
  have view : s0.regs.get .rdi = addr a.view := ha.2.argValues 0 (by simp [argsList])
  have out : s0.regs.get .rsi = addr a.out := ha.2.argValues 1 (by simp [argsList])
  have hb : a.view+16 ≤ 2^64 := he.viewFit


  have ptr0 : s0.regs.get .rdi = addr a.view := view
  have val0 : s0.mem.readSize .q (addr (a.view+0)) = addr a.total.toNat := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    rw [show s0.mem.read = m from mem0];exact congrArg addr he.totalEq
  let s3 := next (put s0 .rax (addr a.total.toNat)) 3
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
  let s8 := next (put s3 .rcx (addr 1000000000)) 5
  have st3 : step i3 s3 = s8 := by
    exact movImmStep s3 .rcx (addr 1000000000) H3.live
  have f3 : Link e m a s3 s8 3 i3 [] :=
    link ha (s := s3) H3 img3 rfl (by unfold lengthOf;decide) st3 rfl rfl rfl (rfl)
  have H8 : At e s8 8 s8.mem := by
    refine ⟨H3.live,?_,rfl,?_,H3.direction,H3.fp⟩
    · change s3.rip + addr 5 = _;rw [H3.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H3.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s8 s3 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img8 : bytesLoaded (imageBytes (shape a)) e.base s8.mem := img3
  let s10 := next {put s8 .rdx 0 with flags := Flags.logic .d 0 (s8.oracle.bits s8.oracle.cursor) s8.flags, oracle := { s8.oracle with cursor := s8.oracle.cursor + 1 }} 2
  have st8 : step i8 s8 = s10 := by
    exact clearStep s8 H8.live
  have f8 : Link e m a s8 s10 8 i8 [] :=
    link ha (s := s8) H8 img8 rfl (by unfold lengthOf;decide) st8 rfl rfl rfl (rfl)
  have H10 : At e s10 10 s10.mem := by
    refine ⟨H8.live,?_,rfl,?_,H8.direction,H8.fp⟩
    · change s8.rip + addr 2 = _;rw [H8.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H8.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s10 s8 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img10 : bytesLoaded (imageBytes (shape a)) e.base s10.mem := img8
  let s13 := step i10 s10
  have st10 : step i10 s10 = s13 := rfl
  have f10 : Link e m a s10 s13 10 i10 [] :=
    link ha (s := s10) H10 img10 rfl (by unfold lengthOf;decide) st10 rfl rfl rfl (rfl)
  obtain ⟨H13,M13,V13,D13,O13⟩ := divide H10 a.total.toNat 1000000000 rfl rfl rfl a.total.toNat_lt (by decide) (by decide)
  have img13 : bytesLoaded (imageBytes (shape a)) e.base s13.mem := by
    rw [show s13.mem = s10.mem from M13];exact img10
  have mem13 : s13.mem.read = m := by rw [show s13.mem = s10.mem from M13];exact mem0
  have view13 : s13.regs.get .rdi = addr a.view := D13.trans view
  have ptr13 : s13.regs.get .rdi = addr a.view := view13
  have val13 : s13.mem.readSize .q (addr (a.view+8)) = addr a.rate.toNat := by
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    rw [show s13.mem.read = m from mem13];exact congrArg addr he.rateEq
  let s17 := next (put s13 .rcx (addr a.rate.toNat)) 4
  have st13 : step i13 s13 = s17 := by
    refine Eq.trans (lantern_seen_size.movMemStep s13 .rcx 8 4 H13.live) ?_
    change next (put s13 .rcx (s13.mem.readSize .q (s13.regs.get .rdi + addr 8))) _ = _
    rw [ptr13,← BitVec.ofNat_add,val13] <;> rfl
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
  let s21 := step i17 s17
  have st17 : step i17 s17 = s21 := rfl
  have f17 : Link e m a s17 s21 17 i17 [] :=
    link ha (s := s17) H17 img17 rfl (by unfold lengthOf;decide) st17 rfl rfl rfl (rfl)
  obtain ⟨H21,M21,V21,O21⟩ := product (a := a) H17 V13 rfl
  have img21 : bytesLoaded (imageBytes (shape a)) e.base s21.mem := by
    rw [show s21.mem = s17.mem from M21];exact img17
  let s25 := rightShift (shape a) s21
  have st21 : step (i21 (shape a)) s21 = s25 := by
    exact doShift _ _ H21.live
  have f21 : Link e m a s21 s25 21 (i21 (shape a)) [] :=
    link ha (s := s21) H21 img21 rfl (by cases shape a <;> decide) st21 rfl rfl rfl (rfl)
  have H25 : At e s25 25 s25.mem := by
    refine ⟨H21.live,?_,rfl,?_,H21.direction,H21.fp⟩
    · change s21.rip + addr 4 = _;rw [H21.pc,BitVec.add_assoc];rfl
    · intro g h1 h2 h3 h4 h5 h6 h7 h8 h9
      have eq := H21.regs g h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact preserve s25 s21 rfl rfl rfl rfl rfl rfl rfl g h1 h2 h3 h4 h5 h6 h7 h8 h9 |>.trans eq
  have img25 : bytesLoaded (imageBytes (shape a)) e.base s25.mem := img21
  have val : s25.regs.get .rax = addr (participant a) := by
    change s21.regs.get .rax >>> NodeSyncValues.shift a.preset = _
    rw [show s21.regs.get .rax = addr (base a) from V21,shifted he]
  have mem25 : s25.mem.read = m := by
    change s21.mem.read = m
    rw [show s21.mem = s17.mem from M21];exact mem13
  have out25 : s25.regs.get .rsi = addr a.out := O21.trans (O13.trans out)
  exact f0 (f3 (f8 (f10 (f13 (f17 (f21 (resultPair he ha s25 H25 img25 mem25 out25 val)))))))

private theorem bounded (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    Safe e a (itinerary e a) (stepBound m a) := by
  have hb : a.view+16 ≤ 2^64 := he.viewFit
  have ho : a.out+16 ≤ 2^64 := he.outFit
  have nil : Allowed e a [] := by intro _ h;contradiction
  have ret : Allowed e a (returnData e) := nil.add (Or.inl rfl)
  have ok : Safe e a (answer e a) 3 :=
    ⟨Nat.le_refl _,ret.add (Or.inr (Or.inr ⟨a.out+8,8,by unfold Fits;omega,by intro q h;unfold Within at h;unfold Writable Within;omega,rfl⟩))⟩

  have pair : Safe e a (publish e a) 7 :=
    (ok.extend [(e.base+addr 25,i25),(e.base+addr 28,i28),(e.base+addr 33,i33),(e.base+addr 35,i35)] [⟨true,addr (a.out),8⟩]
        ((nil.add (Or.inr (Or.inr ⟨a.out,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Writable Within;omega,rfl⟩))))).raise (by simp only [stepBound,List.length_cons,List.length_nil];omega)
  exact (pair.extend [(e.base+addr 0,i0),(e.base+addr 3,i3),(e.base+addr 8,i8),(e.base+addr 10,i10),(e.base+addr 13,i13),(e.base+addr 17,i17),(e.base+addr 21,i21 (shape a))] [⟨false,addr (a.view),8⟩,⟨false,addr (a.view+8),8⟩]
        (((nil.add (Or.inr (Or.inl ⟨a.view+8,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))).add (Or.inr (Or.inl ⟨a.view,8,by unfold Fits;omega,
      by intro q h;unfold Within at h;unfold Readable Within;omega,rfl⟩))))).raise (by simp only [stepBound,List.length_cons,List.length_nil];omega)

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
    simp only [itinerary,publish,answer,returnData,hp.1,hp.2.2.2.2.2.1]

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

abbrev ControlTrace : Prop := Lantern.Reference.NodeSyncValues.ControlTrace machine controlExecution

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

  let args : Args := ⟨.minimal,0x20000,0x31000,4294967296,1⟩
  let mem : Mem := ((mkCodeMem base (imageBytes .minimal)).write 0x20008 1).write 0x20004 1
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
  have written {p : Val} (hw : Writable args p) : Within 0x31000 16 p := hw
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
        rw [bodySize,show lengthOf .minimal = 45 by decide]; bv_omega
      · change ¬(Within 0x20000 16 p)
        unfold Within
        omega
      · intro w;have hw := written w; change Within 0x31000 16 p at hw;unfold Within at hw;omega
    · intro p hp
      have hw := written hp
      change Within 0x31000 16 p at hw
      unfold Within at hw
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
      rw [bodySize,show lengthOf .minimal = 45 by decide]; bv_omega

end Lantern.Proofs.X86_64.lantern_node_sync_values

namespace Lantern.X86_64.lantern_node_sync_values

abbrev machine := Lantern.Proofs.X86_64.lantern_node_sync_values.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_node_sync_values.stepBound

theorem equal : Lantern.Reference.NodeSyncValues.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_node_sync_values.equal

theorem publicTrace : Lantern.Reference.NodeSyncValues.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_node_sync_values.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeSyncValues.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_node_sync_values.nonVacuity

theorem controlTrace : Lantern.Proofs.X86_64.lantern_node_sync_values.ControlTrace :=
  Lantern.Proofs.X86_64.lantern_node_sync_values.controlTrace

end Lantern.X86_64.lantern_node_sync_values
