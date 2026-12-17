import LanternProofs.X86_64.lantern_db_size.Execution
import LanternProofs.GetMatchingSourceAttestations
import LanternModels.X86_64.lantern_get_matching_source_attestationsImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.Proofs.X86_64.lantern_get_matching_source_attestations

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.GetMatchingSourceAttestations Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

def imageBytes (p : Shape) := match p with
  | .mainnet => lantern_get_matching_source_attestations.bytes0
  | .minimal => lantern_get_matching_source_attestations.bytes1

def lengthOf (_ : Shape) := 108
abbrev stepBound (_ : Memory) (a : Args) : Nat := 32+6*a.count

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev contract := spec

private def i0 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := addr 48}), 4⟩
private def i4 (p : Shape) : Instr := ⟨.shift .shr .q (.reg .rcx) (.imm8 (BitVec.ofNat 8 (log2SlotsPerEpoch p))), 4⟩
private def i8 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩
private def i11 (p : Shape) : Instr := ⟨.lea .q .r8 {base := some .rdi, disp := addr (curRef p)}, 7⟩
private def i18 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .rcx), 3⟩
private def i21 : Instr := ⟨.jcc .e 15, 2⟩
private def i23 : Instr := ⟨.jcc .a 71, 2⟩
private def i25 : Instr := ⟨.bin .sub .q (.reg .rcx) (.imm 1), 4⟩
private def i29 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .rcx), 3⟩
private def i32 : Instr := ⟨.jcc .ne 62, 2⟩
private def i34 : Instr := ⟨.bin .sub .q (.reg .r8) (.imm 16), 4⟩
private def i38 : Instr := ⟨.mov .q (.reg .rsi) (.mem {base := some .r8, disp := addr 8}), 4⟩
private def i42 : Instr := ⟨.lea .q .rax {index := some .rsi, scale := .s8, disp := addr 24}, 8⟩
private def i50 : Instr := ⟨.bin .cmp .q (.mem {base := some .rdx}) (.reg .rax), 3⟩
private def i53 : Instr := ⟨.jcc .b 47, 2⟩
private def i55 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .r8}), 3⟩
private def i58 : Instr := ⟨.mov .q (.mem {base := some .rdx, disp := addr 8}) (.imm 24), 8⟩
private def i66 : Instr := ⟨.mov .q (.mem {base := some .rdx, disp := addr 16}) (.reg .rsi), 4⟩
private def i70 : Instr := ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩
private def i73 : Instr := ⟨.bin .cmp .q (.reg .r9) (.reg .rsi), 3⟩
private def i76 : Instr := ⟨.jcc .ae 15, 2⟩
private def i78 : Instr := ⟨.mov .q (.mem {base := some .rdx, index := some .r9, scale := .s8, disp := addr 24}) (.reg .r8), 5⟩
private def i83 : Instr := ⟨.bin .add .q (.reg .r8) (.mem {base := some .rdi, index := some .r8}), 4⟩
private def i87 : Instr := ⟨.bin .add .q (.reg .r9) (.imm 1), 4⟩
private def i91 : Instr := ⟨.jmp (.rel (-20)), 2⟩
private def i96 : Instr := ⟨.mov .d (.reg .rax) (.imm 3), 5⟩
private def i102 : Instr := ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
def program (p : Shape) : List (Nat × Instr × List UInt8) := match p with
  | .mainnet =>
    [(0, i0, [0x48, 0x8b, 0x4f, 0x30]),
     (4, (i4 p), [0x48, 0xc1, 0xe9, 0x05]),
     (8, i8, [0x48, 0x8b, 0x06]),
     (11, (i11 p), [0x4c, 0x8d, 0x87, 0x58, 0x01, 0x29, 0x00]),
     (18, i18, [0x48, 0x39, 0xc8]),
     (21, i21, [0x74, 0x0f]),
     (23, i23, [0x77, 0x47]),
     (25, i25, [0x48, 0x83, 0xe9, 0x01]),
     (29, i29, [0x48, 0x39, 0xc8]),
     (32, i32, [0x75, 0x3e]),
     (34, i34, [0x49, 0x83, 0xe8, 0x10]),
     (38, i38, [0x49, 0x8b, 0x70, 0x08]),
     (42, i42, [0x48, 0x8d, 0x04, 0xf5, 0x18, 0x00, 0x00, 0x00]),
     (50, i50, [0x48, 0x39, 0x02]),
     (53, i53, [0x72, 0x2f]),
     (55, i55, [0x4d, 0x8b, 0x00]),
     (58, i58, [0x48, 0xc7, 0x42, 0x08, 0x18, 0x00, 0x00, 0x00]),
     (66, i66, [0x48, 0x89, 0x72, 0x10]),
     (70, i70, [0x45, 0x31, 0xc9]),
     (73, i73, [0x49, 0x39, 0xf1]),
     (76, i76, [0x73, 0x0f]),
     (78, i78, [0x4e, 0x89, 0x44, 0xca, 0x18]),
     (83, i83, [0x4e, 0x03, 0x04, 0x07]),
     (87, i87, [0x49, 0x83, 0xc1, 0x01]),
     (91, i91, [0xeb, 0xec]),
     (93, zeroStatus, [0x31, 0xc0]),
     (95, returnInstr, [0xc3]),
     (96, i96, [0xb8, 0x03, 0x00, 0x00, 0x00]),
     (101, returnInstr, [0xc3]),
     (102, i102, [0xb8, 0x01, 0x00, 0x00, 0x00]),
     (107, returnInstr, [0xc3])]
  | .minimal =>
    [(0, i0, [0x48, 0x8b, 0x4f, 0x30]),
     (4, (i4 p), [0x48, 0xc1, 0xe9, 0x03]),
     (8, i8, [0x48, 0x8b, 0x06]),
     (11, (i11 p), [0x4c, 0x8d, 0x87, 0x58, 0x1b, 0x00, 0x00]),
     (18, i18, [0x48, 0x39, 0xc8]),
     (21, i21, [0x74, 0x0f]),
     (23, i23, [0x77, 0x47]),
     (25, i25, [0x48, 0x83, 0xe9, 0x01]),
     (29, i29, [0x48, 0x39, 0xc8]),
     (32, i32, [0x75, 0x3e]),
     (34, i34, [0x49, 0x83, 0xe8, 0x10]),
     (38, i38, [0x49, 0x8b, 0x70, 0x08]),
     (42, i42, [0x48, 0x8d, 0x04, 0xf5, 0x18, 0x00, 0x00, 0x00]),
     (50, i50, [0x48, 0x39, 0x02]),
     (53, i53, [0x72, 0x2f]),
     (55, i55, [0x4d, 0x8b, 0x00]),
     (58, i58, [0x48, 0xc7, 0x42, 0x08, 0x18, 0x00, 0x00, 0x00]),
     (66, i66, [0x48, 0x89, 0x72, 0x10]),
     (70, i70, [0x45, 0x31, 0xc9]),
     (73, i73, [0x49, 0x39, 0xf1]),
     (76, i76, [0x73, 0x0f]),
     (78, i78, [0x4e, 0x89, 0x44, 0xca, 0x18]),
     (83, i83, [0x4e, 0x03, 0x04, 0x07]),
     (87, i87, [0x49, 0x83, 0xc1, 0x01]),
     (91, i91, [0xeb, 0xec]),
     (93, zeroStatus, [0x31, 0xc0]),
     (95, returnInstr, [0xc3]),
     (96, i96, [0xb8, 0x03, 0x00, 0x00, 0x00]),
     (101, returnInstr, [0xc3]),
     (102, i102, [0xb8, 0x01, 0x00, 0x00, 0x00]),
     (107, returnInstr, [0xc3])]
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
private theorem cc_eq (a b : Val) (f : Flags) :
    Cc.eval .e (Flags.sub .q a b f) = decide (a = b) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega
private theorem natEq (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) :
    addr x = addr y ↔ x = y := by
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]
private theorem neFlag (x y : Val) (f : Flags) :
    Cc.eval .ne (Flags.sub .q x y f) = !decide (x = y) := by rw [← cc_eq];rfl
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




private theorem i0Step {s : Cpu} (h : s.ms = none) :
    X86.step i0 s = (s.setReg .q .rcx (s.mem.readSize .q (s.regs.get .rdi + addr 48))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i0Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i0 s) :
    At e b (i+4) mem ∧ b.regs.get .rcx = (s.mem.readSize .q (s.regs.get .rdi + addr 48)) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i0Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hj rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i8Step {s : Cpu} (h : s.ms = none) :
    X86.step i8 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i8,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i8Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i8 s) :
    At e b (i+3) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i8Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i11Step (p : Shape) {s : Cpu} (h : s.ms = none) :
    X86.step (i11 p) s = (s.setReg .q .r8 (s.regs.get .rdi + addr (curRef p))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i11,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i11Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i11 p) s) :
    At e b (i+7) mem ∧ b.regs.get .r8 = (s.regs.get .rdi + addr (curRef p)) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i11Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i38Step {s : Cpu} (h : s.ms = none) :
    X86.step i38 s = (s.setReg .q .rsi (s.mem.readSize .q (s.regs.get .r8 + addr 8))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i38,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i38Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i38 s) :
    At e b (i+4) mem ∧ b.regs.get .rsi = (s.mem.readSize .q (s.regs.get .r8 + addr 8)) ∧
      ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  rw [hb,i38Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrsi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i42Step {s : Cpu} (h : s.ms = none) :
    X86.step i42 s = (s.setReg .q .rax (s.regs.get .rsi * 8 + addr 24)).setRip (s.rip + 8) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i42,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i42Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i42 s) :
    At e b (i+8) mem ∧ b.regs.get .rax = (s.regs.get .rsi * 8 + addr 24) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i42Step h.live]
  refine ⟨h.same (len := 8) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i55Step {s : Cpu} (h : s.ms = none) :
    X86.step i55 s = (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .r8))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i55,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i55Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i55 s) :
    At e b (i+3) mem ∧ b.regs.get .r8 = (s.mem.readSize .q (s.regs.get .r8)) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i55Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i96Step {s : Cpu} (h : s.ms = none) :
    X86.step i96 s = (s.setReg .q .rax (3)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i96,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i96Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i96 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (3) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i96Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i102Step {s : Cpu} (h : s.ms = none) :
    X86.step i102 s = (s.setReg .q .rax (1)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i102,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i102Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i102 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (1) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i102Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i25Step {s : Cpu} (h : s.ms = none) :
    X86.step i25 s = ((s.setFlags (Flags.sub .q (s.regs.get .rcx) (1) s.flags)).setReg .q .rcx (s.regs.get .rcx - (1))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i25,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i25Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i25 s) :
    At e b (i+4) mem ∧ b.regs.get .rcx = (s.regs.get .rcx - (1)) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i25Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hj rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i34Step {s : Cpu} (h : s.ms = none) :
    X86.step i34 s = ((s.setFlags (Flags.sub .q (s.regs.get .r8) (16) s.flags)).setReg .q .r8 (s.regs.get .r8 - (16))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i34Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i34 s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = (s.regs.get .r8 - (16)) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i34Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i83Step {s : Cpu} (h : s.ms = none) :
    X86.step i83 s = ((s.setFlags (Flags.add .q (s.regs.get .r8) (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r8)) s.flags)).setReg .q .r8 (s.regs.get .r8 + (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r8)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i83,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i83Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i83 s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = (s.regs.get .r8 + (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .r8))) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i83Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i87Step {s : Cpu} (h : s.ms = none) :
    X86.step i87 s = ((s.setFlags (Flags.add .q (s.regs.get .r9) (1) s.flags)).setReg .q .r9 (s.regs.get .r9 + (1))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i87,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i87Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i87 s) :
    At e b (i+4) mem ∧ b.regs.get .r9 = (s.regs.get .r9 + (1)) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i87Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim



private theorem i78Step {s : Cpu} (h : s.ms = none) :
    X86.step i78 s = (s.writeMem .q (s.regs.get .rdx + s.regs.get .r9 * 8 + addr 24) (s.regs.get .r8)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i78,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i58Step {s : Cpu} (h : s.ms = none) :
    X86.step i58 s = (s.writeMem .q (s.regs.get .rdx + addr 8) 24).setRip (s.rip + 8) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i58,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i66Step {s : Cpu} (h : s.ms = none) :
    X86.step i66 s = (s.writeMem .q (s.regs.get .rdx + addr 16) (s.regs.get .rsi)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i66,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i18Step {s : Cpu} (h : s.ms = none) :
    X86.step i18 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .rcx) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i18,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i18Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i18 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .rcx) s.flags)).flags := by
  rw [hb,i18Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩


private theorem i29Step {s : Cpu} (h : s.ms = none) :
    X86.step i29 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .rcx) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i29,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i29Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i29 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .rcx) s.flags)).flags := by
  rw [hb,i29Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩


private theorem i50Step {s : Cpu} (h : s.ms = none) :
    X86.step i50 s = (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.get .rdx)) (s.regs.get .rax) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i50,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i50Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i50 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.get .rdx)) (s.regs.get .rax) s.flags)).flags := by
  rw [hb,i50Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩


private theorem i73Step {s : Cpu} (h : s.ms = none) :
    X86.step i73 s = (s.setFlags (Flags.sub .q (s.regs.get .r9) (s.regs.get .rsi) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i73,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i73Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i73 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .r9) (s.regs.get .rsi) s.flags)).flags := by
  rw [hb,i73Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩


private theorem jump21 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 21 mem) (ht : t = step i21 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .e s.flags = decide P) :
    At e t (if P then 38 else 23) mem ∧ t.regs = s.regs ∧ t.flags = s.flags := by
  have fall : s.rip + addr 2 = e.base + addr 23 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (15) = e.base + addr 38 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (15)) = true := by
    rw [jump]
    exact (img.2 ⟨38,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 38 else e.base+addr 23} := by
    rw [ht,i21,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


private theorem jump23 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 23 mem) (ht : t = step i23 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .a s.flags = decide P) :
    At e t (if P then 96 else 25) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 25 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (71) = e.base + addr 96 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (71)) = true := by
    rw [jump]
    exact (img.2 ⟨96,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 96 else e.base+addr 25} := by
    rw [ht,i23,step_jcc .a _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


private theorem jump32 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 32 mem) (ht : t = step i32 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 96 else 34) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 34 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (62) = e.base + addr 96 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (62)) = true := by
    rw [jump]
    exact (img.2 ⟨96,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 96 else e.base+addr 34} := by
    rw [ht,i32,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


private theorem jump53 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 53 mem) (ht : t = step i53 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .b s.flags = decide P) :
    At e t (if P then 102 else 55) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 55 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (47) = e.base + addr 102 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (47)) = true := by
    rw [jump]
    exact (img.2 ⟨102,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 102 else e.base+addr 55} := by
    rw [ht,i53,step_jcc .b _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


private theorem jump76 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (_ha : admitted e m a) {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 76 mem) (ht : t = step i76 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ae s.flags = decide P) :
    At e t (if P then 93 else 78) mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 78 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (15) = e.base + addr 93 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (15)) = true := by
    rw [jump]
    exact (img.2 ⟨93,by rw [bodySize];unfold lengthOf;decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 93 else e.base+addr 78} := by
    rw [ht,i76,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


private theorem jump91 {e : Env} {s t : Cpu} {a : Args} {mem : Mem}
    (img : bytesLoaded (imageBytes (shape a)) e.base mem) (h : At e s 91 mem)
    (ht : t = step i91 s) : At e t 73 mem ∧ t.regs = s.regs := by
  have loc : s.rip + addr 2 + (-20) = e.base + addr 73 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have canon : canonical (s.rip + addr 2 + (-20)) = true := by
    rw [loc];exact (img.2 ⟨73,by rw [bodySize];unfold lengthOf;decide⟩).1
  rw [ht,i91,step_jmp_rel (-20) h.live canon,loc]
  exact ⟨⟨h.live,rfl,h.memory,h.regs,h.direction,h.fp⟩,rfl⟩


private theorem i70Step {s : Cpu} (h : s.ms = none) :
    X86.step i70 s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .r9 (0)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i70,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i70Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i70 s) :
    At e b (i+3) mem ∧ b.regs.get .r9 = (0) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i70Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | contradiction | rfl
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i93Step {s : Cpu} (h : s.ms = none) :
    X86.step zeroStatus s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,zeroStatus,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i93Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = (0) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i93Step h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | contradiction | rfl
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i4Step {s : Cpu} (p : Preset) (h : s.ms = none) :
    let b := step (i4 p) s
    b.ms = none ∧ b.rip = s.rip + 4 ∧ b.mem = s.mem ∧
    (∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g) ∧ b.flags.df = s.flags.df ∧
    floatingState b = floatingState s ∧ b.regs.get .rcx = s.regs.get .rcx >>> log2SlotsPerEpoch p := by
  intro b
  unfold b i4
  rw [step_shift_reg_nonzero .shr .q .rcx _ (show Live s from h) (by cases p <;> decide)]
  refine ⟨h,rfl,rfl,?_,rfl,rfl,?_⟩
  · intro g hg;cases g <;> first | rfl | exact (hg rfl).elim
  · cases p <;> simp [log2SlotsPerEpoch,Value.writeView,trunc_q,getReg_q,
      Regs.get_set_same,show Flags.shiftCount .q 5#8 = 5 from rfl,show Flags.shiftCount .q 3#8 = 3 from rfl]


private theorem i4Write (p : Shape) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i4 p) s) :
    At e b (i+4) mem ∧ b.regs.get .rcx = s.regs.get .rcx >>> log2SlotsPerEpoch p ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb]
  obtain ⟨live,pc,mem,keep,df,fp,set⟩ := i4Step p h.live
  exact ⟨h.same (len := 4) live pc mem (fun g _ _ _ _ _ _ hg _ _ => keep g hg) df fp,set,keep⟩



def doneLog (e : Env) : Log := (e.base+addr 93,zeroStatus) :: (e.base+addr 95,returnInstr) :: []
def badLog (e : Env) : Log := (e.base+addr 102,i102) :: (e.base+addr 107,returnInstr) :: []
def invalidLog (e : Env) : Log := (e.base+addr 96,i96) :: (e.base+addr 101,returnInstr) :: []
def loopLog (e : Env) (a : Args) (i : Nat) : Nat → Log
  | 0 => (e.base+addr 73,i73) :: (e.base+addr 76,i76) :: doneLog e
  | n+1 => (e.base+addr 73,i73) :: (e.base+addr 76,i76) :: (e.base+addr 78,i78) :: (e.base+addr 83,i83) :: (e.base+addr 87,i87) :: (e.base+addr 91,i91) :: loopLog e a (i+1) n
def loopData (e : Env) (a : Args) (i : Nat) : Nat → List DataAccess
  | 0 => returnData e
  | n+1 => ⟨true,addr (cell a i),8⟩ :: ⟨false,addr (cursor a i),8⟩ :: loopData e a (i+1) n
def selectedLog (e : Env) (a : Args) : Log :=
  (e.base+addr 38,i38) :: (e.base+addr 42,i42) :: (e.base+addr 50,i50) :: (e.base+addr 53,i53) :: (if a.room < need a then badLog e else (e.base+addr 55,i55) :: (e.base+addr 58,i58) :: (e.base+addr 66,i66) :: (e.base+addr 70,i70) :: loopLog e a 0 a.count)
def selectedData (e : Env) (a : Args) : List DataAccess :=
  ⟨false,addr (headAt a+8),8⟩ :: ⟨false,addr a.out,8⟩ ::
    (if a.room < need a then returnData e else ⟨false,addr (headAt a),8⟩ ::
      ⟨true,addr (a.out+8),8⟩ :: ⟨true,addr (a.out+16),8⟩ :: loopData e a 0 a.count)
def olderLog (e : Env) (a : Args) : Log :=
  (e.base+addr 23,i23) :: (if current a < a.query.toNat then invalidLog e else
    (e.base+addr 25,i25) :: (e.base+addr 29,i29) :: (e.base+addr 32,i32) :: (if a.query.toNat = prev a then (e.base+addr 34,i34) :: selectedLog e a else invalidLog e))
def trace (e : Env) (a : Args) : Log :=
  (e.base+addr 0,i0) :: (e.base+addr 4,(i4 (shape a))) :: (e.base+addr 8,i8) :: (e.base+addr 11,(i11 (shape a))) :: (e.base+addr 18,i18) :: (e.base+addr 21,i21) :: (if a.query.toNat = current a then selectedLog e a else olderLog e a)
def accesses (e : Env) (a : Args) : List DataAccess :=
  ⟨false,addr (a.state+48),8⟩ :: ⟨false,addr a.epoch,8⟩ ::
    (if a.query.toNat = prev a ∨ a.query.toNat = current a then selectedData e a else returnData e)

private structure Loop (a : Args) (i : Nat) (s : Cpu) : Prop where
  src : s.regs.get .rdi = addr a.state
  dst : s.regs.get .rdx = addr a.out
  count : s.regs.get .rsi = addr a.count
  cur : s.regs.get .r8 = addr (pos a i)
  idx : s.regs.get .r9 = addr i

private theorem recordStep {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (ok : Recent a) (cap : need a ≤ a.room) {i : Nat} (hi : i < a.count) {tail : Log} {xs : List DataAccess}
    (cont : ∀ mem : Mem, bytesLoaded (imageBytes (shape a)) e.base mem → Scanned m a (i+1) mem.read →
      ∀ s, At e s 73 mem → Loop a (i+1) s → Runs e m a s tail xs)
    {mem : Mem} (img : bytesLoaded (imageBytes (shape a)) e.base mem)
    (h : Scanned m a i mem.read)
    (s78 : Cpu) (H78 : At e s78 78 mem) (l : Loop a i s78) :
    Runs e m a s78 ((e.base+addr 78,i78) :: (e.base+addr 83,i83) :: (e.base+addr 87,i87) :: (e.base+addr 91,i91) :: tail) (⟨true,addr (cell a i),8⟩ :: ⟨false,addr (cursor a i),8⟩ :: xs) := by
  have hb := he.bounds
  have hn := he.num
  have hc := he.range hi
  have ps : pos a i < 2^64 := by unfold cursor at hc;omega
  have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
  obtain ⟨s83,eq78⟩ : ∃ t, t = step i78 s78 := ⟨_,rfl⟩
  have loc78 : s78.regs.get .rdx + s78.regs.get .r9 * 8 + addr 24 = addr (cell a i) := by
    rw [l.dst,l.idx,show cell a i = a.out+i*8+24 by unfold cell;omega]
    unfold addr;rw [BitVec.ofNat_add,BitVec.ofNat_add,BitVec.ofNat_mul];rfl
  have obs78 : accessOf i78 s78 = [⟨true,addr (cell a i),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i78,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl]
    <;> simpa [addr] using loc78
  have regs78 : s83.regs = s78.regs := by rw [eq78,i78Step H78.live];rfl
  have H83 : At e s83 83 s83.mem := by
    rw [eq78,i78Step H78.live]
    exact ⟨H78.live,by rw [Cpu.setRip_rip,H78.pc,BitVec.add_assoc];rfl,rfl,H78.regs,H78.direction,H78.fp⟩
  have mem78 : s83.mem = mem.writeSize .q (addr (cell a i)) (addr (pos a i)) := by
    rw [eq78,i78Step H78.live,loc78,l.cur,← H78.memory] <;> rfl
  obtain ⟨img83,w78⟩ := write ha img (cell a i) (pos a i) (by unfold Fits cell;omega)
    (by omega) (fun _ hq => writableCell ok cap hi hq)
  rw [← mem78] at img83 w78
  obtain ⟨s87,eq83⟩ : ∃ t, t = step i83 s83 := ⟨_,rfl⟩
  obtain ⟨H87,set83,keep83⟩ := i83Write H83 eq83
  obtain ⟨s91,eq87⟩ : ∃ t, t = step i87 s87 := ⟨_,rfl⟩
  obtain ⟨H91,set87,keep87⟩ := i87Write H87 eq87
  obtain ⟨s93,eq91⟩ : ∃ t, t = step i91 s91 := ⟨_,rfl⟩
  obtain ⟨H93,regs91⟩ := jump91 img83 H91 eq91
  have hs := h.push he cap hi w78
  have loc83 : s83.regs.get .rdi + s83.regs.get .r8 = addr (cursor a i) := by
    rw [regs78,l.src,l.cur,← BitVec.ofNat_add];rfl
  have obs83 : accessOf i83 s83 = [⟨false,addr (cursor a i),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i83,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]
    <;> simpa [addr] using loc83
  have cur : s93.regs.get .r8 = addr (pos a (i+1)) := by
    rw [regs91,keep87 _ (by decide),set83,loc83,
      readSize_q_eq_ofNat_u64At _ s83.mem.read _ (fun _ => rfl) (by unfold Fits;omega),
      hs.read he cap hi,regs78,l.cur,← BitVec.ofNat_add,hc.2.2]
  have idx : s93.regs.get .r9 = addr (i+1) := by
    rw [regs91,set87,keep83 _ (by decide),regs78,l.idx];unfold addr;rw [BitVec.ofNat_add];rfl
  have rest := cont _ img83 hs _ H93 ⟨by rw [regs91,keep87 .rdi (by decide),keep83 .rdi (by decide),regs78,l.src],by rw [regs91,keep87 .rdx (by decide),keep83 .rdx (by decide),regs78,l.dst],by rw [regs91,keep87 .rsi (by decide),keep83 .rsi (by decide),regs78,l.count],cur,idx⟩
  have run91 := prepend ha H91 (by rw [H91.memory];exact img83) (op := i91) (by cases shape a <;> decide) (by cases shape a <;> decide) eq91 rfl rfl rfl (items := []) rfl rest
  have run87 := prepend ha H87 (by rw [H87.memory];exact img83) (op := i87) (by cases shape a <;> decide) (by cases shape a <;> decide) eq87 rfl rfl rfl (items := []) rfl run91
  have run83 := prepend ha H83 img83 (op := i83) (by cases shape a <;> decide) (by cases shape a <;> decide) eq83 rfl rfl rfl obs83 run87
  have run78 := prepend ha H78 (by rw [H78.memory];exact img) (op := i78) (by cases shape a <;> decide) (by cases shape a <;> decide) eq78 rfl rfl rfl obs78 run83
  exact run78

private theorem scanLoop {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (ok : Recent a) (cap : need a ≤ a.room) (n i : Nat) (count : i+n = a.count)
    (mem : Mem) (img : bytesLoaded (imageBytes (shape a)) e.base mem)
    (h : Scanned m a i mem.read) (s73 : Cpu) (H73 : At e s73 73 mem) (l : Loop a i s73) :
    Runs e m a s73 (loopLog e a i n) (loopData e a i n) := by
  induction n generalizing i mem s73 with
  | zero =>
    have hn := he.num
    obtain ⟨s76,eq73⟩ : ∃ t, t = step i73 s73 := ⟨_,rfl⟩
    obtain ⟨H76,regs73,flags73⟩ := i73Write H73 eq73
    obtain ⟨s78,eq76⟩ : ∃ t, t = step i76 s76 := ⟨_,rfl⟩
    have test : Cc.eval .ae s76.flags = decide (¬(i < a.count)) := by
      rw [flags73]
      apply Bool.eq_iff_iff.mpr
      simp only [Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,l.idx,l.count,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show i < 2^64 by omega),Nat.mod_eq_of_lt (show a.count < 2^64 by omega),Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
    obtain ⟨H78,regs76⟩ := jump76 ha img H76 eq76 _ test
    simp only [ite_not] at H78
    rw [ite_eq_right (by omega)] at H78
    have eq : i = a.count := by omega
    subst i
    let s93 := s78
    have H93 : At e s93 93 mem := H78
    obtain ⟨s95,eq93⟩ : ∃ t, t = step zeroStatus s93 := ⟨_,rfl⟩
    obtain ⟨H95,set93,keep93⟩ := i93Write H93 eq93
    have rest := prepend ha H93 (by rw [H93.memory];exact img) (op := zeroStatus) (by cases shape a <;> decide) (by cases shape a <;> decide) eq93 rfl rfl rfl (items := []) rfl (done he ha 95 (by cases shape a <;> decide) (by cases shape a <;> decide) _ H95 img (by rw [set93];exact h.finish ok cap))
    have run76 := prepend ha H76 (by rw [H76.memory];exact img) (op := i76) (by cases shape a <;> decide) (by cases shape a <;> decide) eq76 rfl rfl rfl (items := []) rfl rest
    have run73 := prepend ha H73 (by rw [H73.memory];exact img) (op := i73) (by cases shape a <;> decide) (by cases shape a <;> decide) eq73 rfl rfl rfl (items := []) rfl run76
    exact run73
  | succ n ih =>
    have hn := he.num
    obtain ⟨s76,eq73⟩ : ∃ t, t = step i73 s73 := ⟨_,rfl⟩
    obtain ⟨H76,regs73,flags73⟩ := i73Write H73 eq73
    obtain ⟨s78,eq76⟩ : ∃ t, t = step i76 s76 := ⟨_,rfl⟩
    have test : Cc.eval .ae s76.flags = decide (¬(i < a.count)) := by
      rw [flags73]
      apply Bool.eq_iff_iff.mpr
      simp only [Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,l.idx,l.count,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show i < 2^64 by omega),Nat.mod_eq_of_lt (show a.count < 2^64 by omega),Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
    obtain ⟨H78,regs76⟩ := jump76 ha img H76 eq76 _ test
    simp only [ite_not] at H78
    have hi : i < a.count := by omega
    rw [ite_eq_left hi] at H78
    have rest := recordStep he ha ok cap hi (ih (i+1) (by omega)) img h _ H78 ⟨by rw [regs76,regs73,l.src],by rw [regs76,regs73,l.dst],by rw [regs76,regs73,l.count],by rw [regs76,regs73,l.cur],by rw [regs76,regs73,l.idx]⟩
    have run76 := prepend ha H76 (by rw [H76.memory];exact img) (op := i76) (by cases shape a <;> decide) (by cases shape a <;> decide) eq76 rfl rfl rfl (items := []) rfl rest
    have run73 := prepend ha H73 (by rw [H73.memory];exact img) (op := i73) (by cases shape a <;> decide) (by cases shape a <;> decide) eq73 rfl rfl rfl (items := []) rfl run76
    exact run73

private theorem selectList {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (ok : Recent a) (s38 : Cpu) (H38 : At e s38 38 e.cpu.mem)
    (src : s38.regs.get .rdi = addr a.state) (dst : s38.regs.get .rdx = addr a.out)
    (ptr : s38.regs.get .r8 = addr (headAt a)) :
    Runs e m a s38 (selectedLog e a) (selectedData e a) := by
  have hb := he.bounds
  have hn := he.num
  obtain ⟨s42,eq38⟩ : ∃ t, t = step i38 s38 := ⟨_,rfl⟩
  obtain ⟨H42,set38,keep38⟩ := i38Write H38 eq38
  obtain ⟨s50,eq42⟩ : ∃ t, t = step i42 s42 := ⟨_,rfl⟩
  obtain ⟨H50,set42,keep42⟩ := i42Write H42 eq42
  obtain ⟨s53,eq50⟩ : ∃ t, t = step i50 s50 := ⟨_,rfl⟩
  obtain ⟨H53,regs50,flags50⟩ := i50Write H50 eq50
  have loc38 : s38.regs.get .r8 + addr 8 = addr (headAt a+8) := by rw [ptr,← BitVec.ofNat_add]
  have obs38 : accessOf i38 s38 = [⟨false,addr (headAt a+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i38,Ea.addr,Ea.offset] <;> simpa [addr] using loc38
  have num : s42.regs.get .rsi = addr a.count := by
    rw [set38,loc38,H38.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega)]
    exact congrArg addr he.layout.countEq
  have val : s50.regs.get .rax = addr (need a) := by
    rw [set42,num];unfold addr need;rw [BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.add_comm,BitVec.mul_comm];rfl
  have loc50 : s50.regs.get .rdx = addr a.out := by rw [keep42 .rdx (by decide),keep38 .rdx (by decide),dst]
  have obs50 : accessOf i50 s50 = [⟨false,addr (a.out),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i50,Ea.addr,Ea.offset] <;> simpa [addr] using loc50
  have roomEq : s50.mem.readSize .q (s50.regs.get .rdx) = addr a.room := by
    rw [loc50,H50.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),he.sizeEq]
  have init : bytesLoaded (imageBytes (shape a)) e.base e.cpu.mem := by rw [← ha.1.loaded];exact ha.2.loaded
  obtain ⟨s55,eq53⟩ : ∃ t, t = step i53 s53 := ⟨_,rfl⟩
  have test : Cc.eval .b s53.flags = decide ((a.room < need a)) := by
    rw [flags50]
    apply Bool.eq_iff_iff.mpr
    simp only [Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,roomEq,val,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show a.room < 2^64 by rw [← he.sizeEq];exact GetCurrentEpoch.u64At_lt ..),Nat.mod_eq_of_lt (show need a < 2^64 by omega),Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
  obtain ⟨H55,regs53⟩ := jump53 ha init H53 eq53 _ test
  have rest : Runs e m a s55 (if a.room < need a then badLog e else (e.base+addr 55,i55) :: (e.base+addr 58,i58) :: (e.base+addr 66,i66) :: (e.base+addr 70,i70) :: loopLog e a 0 a.count)
      (if a.room < need a then returnData e else ⟨false,addr (headAt a),8⟩ ::
        ⟨true,addr (a.out+8),8⟩ :: ⟨true,addr (a.out+16),8⟩ :: loopData e a 0 a.count) := by
    by_cases bad : a.room < need a
    · simp only [ite_eq_left bad] at H55 ⊢
      let s102 := s55
      have H102 : At e s102 102 e.cpu.mem := H55
      obtain ⟨s107,eq102⟩ : ∃ t, t = step i102 s102 := ⟨_,rfl⟩
      obtain ⟨H107,set102,keep102⟩ := i102Write H102 eq102
      have rest := done he ha 107 (by cases shape a <;> decide) (by cases shape a <;> decide) _ H107 init (by rw [set102,show e.cpu.mem.read = m from funext ha.2.memory];exact short m ok bad)
      have run102 := prepend ha H102 (loaded ha H102) (op := i102) (by cases shape a <;> decide) (by cases shape a <;> decide) eq102 rfl rfl rfl (items := []) rfl rest
      exact run102
    simp only [ite_eq_right bad] at H55 ⊢
    have cap : need a ≤ a.room := by omega
    have room : 24+8*a.count ≤ a.room := cap
    obtain ⟨s58,eq55⟩ : ∃ t, t = step i55 s55 := ⟨_,rfl⟩
    obtain ⟨H58,set55,keep55⟩ := i55Write H55 eq55
    have loc55 : s55.regs.get .r8 = addr (headAt a) := by rw [regs53,regs50,keep42 .r8 (by decide),keep38 .r8 (by decide),ptr]
    have obs55 : accessOf i55 s55 = [⟨false,addr (headAt a),8⟩] := by
      simp [accessOf,dataAccesses,operandAccess,i55,Ea.addr,Ea.offset] <;> simpa [addr] using loc55
    have cur : s58.regs.get .r8 = addr (pos a 0) := by
      rw [set55,loc55,H55.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega)]
      exact congrArg addr he.layout.offsetEq
    have dest : s58.regs.get .rdx = addr a.out := by rw [keep55 .rdx (by decide),regs53,regs50,loc50]
    have len : s58.regs.get .rsi = addr a.count := by rw [keep55 .rsi (by decide),regs53,regs50,keep42 .rsi (by decide),num]
    have img58 := loaded ha H58
    obtain ⟨s66,eq58⟩ : ∃ t, t = step i58 s58 := ⟨_,rfl⟩
    have loc58 : s58.regs.get .rdx + addr (8) = addr (a.out+8) := by rw [dest,← BitVec.ofNat_add]
    have obs58 : accessOf i58 s58 = [⟨true,addr (a.out+8),8⟩] := by
      simp [accessOf,dataAccesses,operandAccess,i58,Ea.addr,Ea.offset] <;> simpa [addr] using loc58
    have regs58 : s66.regs = s58.regs := by rw [eq58,i58Step H58.live];rfl
    have H66 : At e s66 66 s66.mem := by
      rw [eq58,i58Step H58.live]
      exact ⟨H58.live,by rw [Cpu.setRip_rip,H58.pc,BitVec.add_assoc];cases a.preset <;> rfl,rfl,H58.regs,H58.direction,H58.fp⟩
    have mem58 : s66.mem = s58.mem.writeSize .q (addr (a.out+8)) (addr (24)) := by
      rw [eq58,i58Step H58.live,loc58] <;> rfl
    obtain ⟨img66,w58⟩ := write ha img58 (a.out+8) (24) (by unfold Fits;omega)
      (by decide) (by intro q hq;refine ⟨⟨ok,cap⟩,?_⟩;unfold Within at *;omega)
    rw [← mem58] at img66 w58
    obtain ⟨s70,eq66⟩ : ∃ t, t = step i66 s66 := ⟨_,rfl⟩
    have loc66 : s66.regs.get .rdx + addr (16) = addr (a.out+16) := by rw [regs58,dest,← BitVec.ofNat_add]
    have obs66 : accessOf i66 s66 = [⟨true,addr (a.out+16),8⟩] := by
      simp [accessOf,dataAccesses,operandAccess,i66,Ea.addr,Ea.offset] <;> simpa [addr] using loc66
    have val66 : s66.regs.get .rsi = addr (a.count) := by rw [regs58,len]
    have regs66 : s70.regs = s66.regs := by rw [eq66,i66Step H66.live];rfl
    have H70 : At e s70 70 s70.mem := by
      rw [eq66,i66Step H66.live]
      exact ⟨H66.live,by rw [Cpu.setRip_rip,H66.pc,BitVec.add_assoc];cases a.preset <;> rfl,rfl,H66.regs,H66.direction,H66.fp⟩
    have mem66 : s70.mem = s66.mem.writeSize .q (addr (a.out+16)) (addr (a.count)) := by
      rw [eq66,i66Step H66.live,loc66,val66] <;> rfl
    obtain ⟨img70,w66⟩ := write ha img66 (a.out+16) (a.count) (by unfold Fits;omega)
      (by omega) (by intro q hq;refine ⟨⟨ok,cap⟩,?_⟩;unfold Within at *;omega)
    rw [← mem66] at img70 w66
    obtain ⟨s73,eq70⟩ : ∃ t, t = step i70 s70 := ⟨_,rfl⟩
    obtain ⟨H73,set70,keep70⟩ := i70Write H70 eq70
    rw [H58.memory,show e.cpu.mem.read = m from funext ha.2.memory] at w58
    have rest := scanLoop he ha ok cap a.count 0 (by omega) _ img70 (start he cap w58 w66) _ H73
      ⟨by rw [keep70 .rdi (by decide),regs66,regs58,keep55 .rdi (by decide),regs53,regs50,keep42 .rdi (by decide),keep38 .rdi (by decide),src],by rw [keep70 .rdx (by decide),regs66,regs58,dest],by rw [keep70 .rsi (by decide),regs66,regs58,len],
        by rw [keep70 .r8 (by decide),regs66,regs58,cur],set70⟩
    have run70 := prepend ha H70 img70 (op := i70) (by cases shape a <;> decide) (by cases shape a <;> decide) eq70 rfl rfl rfl (items := []) rfl rest
    have run66 := prepend ha H66 img66 (op := i66) (by cases shape a <;> decide) (by cases shape a <;> decide) eq66 rfl rfl rfl obs66 run70
    have run58 := prepend ha H58 img58 (op := i58) (by cases shape a <;> decide) (by cases shape a <;> decide) eq58 rfl rfl rfl obs58 run66
    have run55 := prepend ha H55 (loaded ha H55) (op := i55) (by cases shape a <;> decide) (by cases shape a <;> decide) eq55 rfl rfl rfl obs55 run58
    exact run55
  have run53 := prepend ha H53 (loaded ha H53) (op := i53) (by cases shape a <;> decide) (by cases shape a <;> decide) eq53 rfl rfl rfl (items := []) rfl rest
  have run50 := prepend ha H50 (loaded ha H50) (op := i50) (by cases shape a <;> decide) (by cases shape a <;> decide) eq50 rfl rfl rfl obs50 run53
  have run42 := prepend ha H42 (loaded ha H42) (op := i42) (by cases shape a <;> decide) (by cases shape a <;> decide) eq42 rfl rfl rfl (items := []) rfl run50
  have run38 := prepend ha H38 (loaded ha H38) (op := i38) (by cases shape a <;> decide) (by cases shape a <;> decide) eq38 rfl rfl rfl obs38 run42
  exact run38

private theorem reject {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (bad : ¬Recent a) (s96 : Cpu) (H96 : At e s96 96 e.cpu.mem) :
    Runs e m a s96 (invalidLog e) (returnData e) := by
  have init : bytesLoaded (imageBytes (shape a)) e.base e.cpu.mem := by rw [← ha.1.loaded];exact ha.2.loaded
  obtain ⟨s101,eq96⟩ : ∃ t, t = step i96 s96 := ⟨_,rfl⟩
  obtain ⟨H101,set96,keep96⟩ := i96Write H96 eq96
  have rest := done he ha 101 (by cases shape a <;> decide) (by cases shape a <;> decide) _ H101 init (by rw [set96,show e.cpu.mem.read = m from funext ha.2.memory];exact invalid m bad)
  have run96 := prepend ha H96 (loaded ha H96) (op := i96) (by cases shape a <;> decide) (by cases shape a <;> decide) eq96 rfl rfl rfl (items := []) rfl rest
  exact run96

private theorem above (x y : Val) (f : Flags) :
    Cc.eval .a (Flags.sub .q x y f) = decide (y.toNat < x.toNat) := by
  simp only [Cc.eval,Flags.sub,Flags.subCF,uval_q,Flags.fromResult,Value.isZero,Flags.subResult,trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp
  bv_omega

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e a) (accesses e a) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  let s0 := e.cpu
  have state : s0.regs.get .rdi = addr a.state := ha.2.argValues 0 (by simp [argsList])
  have body : s0.regs.get .rsi = addr a.epoch := ha.2.argValues 1 (by simp [argsList])
  have hb := he.bounds

  have dst : s0.regs.get .rdx = addr a.out := ha.2.argValues 2 (by simp [argsList])
  have bq := a.query.toNat_lt
  have be := EpochBounds a
  have init : bytesLoaded (imageBytes (shape a)) e.base e.cpu.mem := by rw [← ha.1.loaded];exact ha.2.loaded
  obtain ⟨s4,eq0⟩ : ∃ t, t = step i0 s0 := ⟨_,rfl⟩
  obtain ⟨H4,set0,keep0⟩ := i0Write H0 eq0
  obtain ⟨s8,eq4⟩ : ∃ t, t = step (i4 (shape a)) s4 := ⟨_,rfl⟩
  obtain ⟨H8,set4,keep4⟩ := i4Write (shape a) H4 eq4
  obtain ⟨s11,eq8⟩ : ∃ t, t = step i8 s8 := ⟨_,rfl⟩
  obtain ⟨H11,set8,keep8⟩ := i8Write H8 eq8
  obtain ⟨s18,eq11⟩ : ∃ t, t = step (i11 (shape a)) s11 := ⟨_,rfl⟩
  obtain ⟨H18,set11,keep11⟩ := i11Write (shape a) H11 eq11
  obtain ⟨s21,eq18⟩ : ∃ t, t = step i18 s18 := ⟨_,rfl⟩
  obtain ⟨H21,regs18,flags18⟩ := i18Write H18 eq18
  have loc0 : s0.regs.get .rdi + addr 48 = addr (a.state+48) := by rw [state,← BitVec.ofNat_add]
  have loc8 : s8.regs.get .rsi = addr a.epoch := by rw [keep4 _ (by decide),keep0 _ (by decide),body]
  have obs0 : accessOf i0 s0 = [⟨false,addr (a.state+48),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset] <;> simpa [addr] using loc0
  have obs8 : accessOf i8 s8 = [⟨false,addr (a.epoch),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i8,Ea.addr,Ea.offset] <;> simpa [addr] using loc8
  have query : s18.regs.get .rax = addr a.query.toNat := by
    rw [keep11 _ (by decide),set8,loc8,H8.memory,readSize_q_eq_ofNat_u64At _ m _ ha.2.memory he.queryFit,he.epochEq]
  have now : s18.regs.get .rcx = addr (current a) := by
    rw [keep11 _ (by decide),keep8 _ (by decide),set4,set0,loc0,H0.memory,
      readSize_q_eq_ofNat_u64At _ m _ ha.2.memory (by unfold Fits;omega),he.slotEq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt a.slot.toNat_lt,Nat.mod_eq_of_lt be.1];rfl
  have ptr : s18.regs.get .r8 = addr (curHead a) := by
    rw [set11,keep8 _ (by decide),keep4 _ (by decide),keep0 _ (by decide),state,← BitVec.ofNat_add];rfl
  obtain ⟨s23,eq21⟩ : ∃ t, t = step i21 s21 := ⟨_,rfl⟩
  have eq : Cc.eval .e s21.flags = decide (a.query.toNat = current a) := by
    rw [flags18];simp only [Cpu.setFlags,cc_eq,query,now,natEq _ _ bq be.1]
  obtain ⟨H23,regs21,flags21⟩ := jump21 ha init H21 eq21 _ eq
  have src : s23.regs.get .rdi = addr a.state := by rw [regs21,regs18,keep11 .rdi (by decide),keep8 .rdi (by decide),keep4 .rdi (by decide),keep0 .rdi (by decide),state]
  have out : s23.regs.get .rdx = addr a.out := by rw [regs21,regs18,keep11 .rdx (by decide),keep8 .rdx (by decide),keep4 .rdx (by decide),keep0 .rdx (by decide),dst]
  have rest : Runs e m a s23 (if a.query.toNat = current a then selectedLog e a else olderLog e a)
      (if a.query.toNat = prev a ∨ a.query.toNat = current a then selectedData e a else returnData e) := by
    by_cases cur : a.query.toNat = current a
    · simp only [ite_eq_left cur,ite_eq_left (Or.inr cur : a.query.toNat = prev a ∨ a.query.toNat = current a)] at H23 ⊢
      exact selectList he ha (.inr cur) _ H23 src out (by unfold headAt;rw [regs21,regs18,ptr,ite_eq_left cur])
    simp only [ite_eq_right cur,olderLog] at H23 ⊢
    obtain ⟨s25,eq23⟩ : ∃ t, t = step i23 s23 := ⟨_,rfl⟩
    have gt : Cc.eval .a s23.flags = decide (current a < a.query.toNat) := by
      rw [flags21,flags18]
      simp only [Cpu.setFlags,above,query,now,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bq,Nat.mod_eq_of_lt be.1]
    obtain ⟨H25,regs23⟩ := jump23 ha init H23 eq23 _ gt
    have rest : Runs e m a s25 (if current a < a.query.toNat then invalidLog e else
        (e.base+addr 25,i25) :: (e.base+addr 29,i29) :: (e.base+addr 32,i32) :: (if a.query.toNat = prev a then (e.base+addr 34,i34) :: selectedLog e a else invalidLog e))
        (if a.query.toNat = prev a ∨ a.query.toNat = current a then selectedData e a else returnData e) := by
      by_cases future : current a < a.query.toNat
      · have bad : ¬(a.query.toNat = prev a ∨ a.query.toNat = current a) := by unfold prev;omega
        simp only [ite_eq_left future,ite_eq_right bad] at H25 ⊢
        exact reject he ha bad _ H25
      simp only [ite_eq_right future] at H25 ⊢
      obtain ⟨s29,eq25⟩ : ∃ t, t = step i25 s25 := ⟨_,rfl⟩
      obtain ⟨H29,set25,keep25⟩ := i25Write H25 eq25
      obtain ⟨s32,eq29⟩ : ∃ t, t = step i29 s29 := ⟨_,rfl⟩
      obtain ⟨H32,regs29,flags29⟩ := i29Write H29 eq29
      obtain ⟨s34,eq32⟩ : ∃ t, t = step i32 s32 := ⟨_,rfl⟩
      have pv : s29.regs.get .rcx = addr (prev a) := by
        rw [set25,regs23,regs21,regs18,now,show current a = prev a+1 by unfold prev;omega]
        unfold addr;rw [BitVec.ofNat_add];simp [BitVec.add_sub_cancel]
      have ne : Cc.eval .ne s32.flags = decide (a.query.toNat ≠ prev a) := by
        rw [flags29];simp only [Cpu.setFlags,neFlag,keep25 .rax (by decide),
          regs23,regs21,regs18,query,pv,natEq _ _ bq (by omega : prev a < 2^64),decide_not]
      obtain ⟨H34,regs32⟩ := jump32 ha init H32 eq32 _ ne
      have rest : Runs e m a s34 (if a.query.toNat = prev a then (e.base+addr 34,i34) :: selectedLog e a else invalidLog e)
          (if a.query.toNat = prev a ∨ a.query.toNat = current a then selectedData e a else returnData e) := by
        by_cases old : a.query.toNat = prev a
        · simp only [ite_eq_right (show ¬a.query.toNat ≠ prev a from fun ne => ne old),ite_eq_left old,ite_eq_left (Or.inl old : a.query.toNat = prev a ∨ a.query.toNat = current a)] at H34 ⊢
          obtain ⟨s38,eq34⟩ : ∃ t, t = step i34 s34 := ⟨_,rfl⟩
          obtain ⟨H38,set34,keep34⟩ := i34Write H34 eq34
          have ptr' : s38.regs.get .r8 = addr (headAt a) := by
            have rel : curHead a = headAt a+16 := by unfold headAt;rw [ite_eq_right cur];omega
            rw [set34,regs32,regs29,keep25 _ (by decide),regs23,regs21,regs18,ptr,rel]
            unfold addr;rw [BitVec.ofNat_add];simp [BitVec.add_sub_cancel]
          have rest := selectList he ha (.inl old) _ H38 (by rw [keep34 .rdi (by decide),regs32,regs29,keep25 .rdi (by decide),regs23,src]) (by rw [keep34 .rdx (by decide),regs32,regs29,keep25 .rdx (by decide),regs23,out]) ptr'
          have run34 := prepend ha H34 (loaded ha H34) (op := i34) (by cases shape a <;> decide) (by cases shape a <;> decide) eq34 rfl rfl rfl (items := []) rfl rest
          exact run34
        · have bad : ¬(a.query.toNat = prev a ∨ a.query.toNat = current a) := by omega
          simp only [ite_eq_left old,ite_eq_right old,ite_eq_right bad] at H34 ⊢
          exact reject he ha bad _ H34
      have run32 := prepend ha H32 (loaded ha H32) (op := i32) (by cases shape a <;> decide) (by cases shape a <;> decide) eq32 rfl rfl rfl (items := []) rfl rest
      have run29 := prepend ha H29 (loaded ha H29) (op := i29) (by cases shape a <;> decide) (by cases shape a <;> decide) eq29 rfl rfl rfl (items := []) rfl run32
      have run25 := prepend ha H25 (loaded ha H25) (op := i25) (by cases shape a <;> decide) (by cases shape a <;> decide) eq25 rfl rfl rfl (items := []) rfl run29
      exact run25
    have run23 := prepend ha H23 (loaded ha H23) (op := i23) (by cases shape a <;> decide) (by cases shape a <;> decide) eq23 rfl rfl rfl (items := []) rfl rest
    exact run23
  have run21 := prepend ha H21 (loaded ha H21) (op := i21) (by cases shape a <;> decide) (by cases shape a <;> decide) eq21 rfl rfl rfl (items := []) rfl rest
  have run18 := prepend ha H18 (loaded ha H18) (op := i18) (by cases shape a <;> decide) (by cases shape a <;> decide) eq18 rfl rfl rfl (items := []) rfl run21
  have run11 := prepend ha H11 (loaded ha H11) (op := (i11 (shape a))) (by cases shape a <;> decide) (by cases shape a <;> decide) eq11 rfl rfl rfl (items := []) rfl run18
  have run8 := prepend ha H8 (loaded ha H8) (op := i8) (by cases shape a <;> decide) (by cases shape a <;> decide) eq8 rfl rfl rfl obs8 run11
  have run4 := prepend ha H4 (loaded ha H4) (op := (i4 (shape a))) (by cases shape a <;> decide) (by cases shape a <;> decide) eq4 rfl rfl rfl (items := []) rfl run8
  have run0 := prepend ha H0 (loaded ha H0) (op := i0) (by cases shape a <;> decide) (by cases shape a <;> decide) eq0 rfl rfl rfl obs0 run4
  exact run0
theorem allowed (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    Allowed e a (accesses e a) := by
  have hb := he.bounds

  have ret : Allowed e a (returnData e) := by
    intro x hx
    exact .inl (List.mem_singleton.mp hx)
  have read (p n : Nat) (lo : a.state ≤ p) (up : p+n ≤ a.state+a.extent) :
      okAccess e a ⟨false,addr p,n⟩ :=
    .inr (.inl ⟨p,n,by unfold Fits;omega,by intro q hq;left;unfold Within at *;omega,rfl⟩)
  have loop (ok : Recent a) (cap : need a ≤ a.room) (n i : Nat) (ct : i+n = a.count) :
      Allowed e a (loopData e a i n) := by
    have room : a.out+24+8*a.count ≤ 2^64 := by unfold need at cap;omega
    induction n generalizing i with

    | zero => exact ret
    | succ n ih =>
      have hi : i < a.count := by omega
      have hc := he.range hi
      have tail := ih (i+1) (by omega)
      apply (tail.add (read (cursor a i) 8 (by omega) (by omega))).add
      exact .inr (.inr ⟨cell a i,8,by unfold Fits cell;omega,
        fun _ hq => writableCell ok cap hi hq,rfl⟩)
  unfold accesses
  refine Allowed.add ?_ (read _ _ (by omega) (by omega))
  refine Allowed.add ?_ (.inr (.inl ⟨a.epoch,8,he.queryFit,fun _ h => .inr (.inl h),rfl⟩))
  split
  · next ok =>
    unfold selectedData
    refine Allowed.add ?_ (read _ _ (by omega) (by omega))
    refine Allowed.add ?_ (.inr (.inl ⟨a.out,8,by unfold Fits;omega,fun _ h => .inr (.inr h),rfl⟩))
    split
    · exact ret
    · next enough =>
      have cap : need a ≤ a.room := by omega
      have room : 24+8*a.count ≤ a.room := cap
      refine Allowed.add ?_ (read _ _ (by omega) (by omega))
      apply Allowed.add
      · apply (loop ok cap a.count 0 (by omega)).add
        exact .inr (.inr ⟨a.out+16,8,by unfold Fits;omega,
          by intro q hq;refine ⟨⟨ok,cap⟩,?_⟩;unfold Within at *;omega,rfl⟩)
      · exact .inr (.inr ⟨a.out+8,8,by unfold Fits;omega,
          by intro q hq;refine ⟨⟨ok,cap⟩,?_⟩;unfold Within at *;omega,rfl⟩)
  · exact ret

private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e (shape a)) (he : Entry m a) (hacc : accessList obs = accesses e a)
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



theorem bounded (e : Env) (m : Memory) (a : Args) :
    (trace e a).length ≤ stepBound m a ∧ observe e.cpu ((trace e a).map Prod.snd) ≠ [] := by
  have loop (n i : Nat) : (loopLog e a i n).length ≤ 4+6*n := by
    induction n generalizing i with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      have := ih (i+1)
      simp only [loopLog,List.length_cons];omega
  constructor
  · have := loop a.count 0
    simp only [trace,badLog,olderLog,invalidLog,selectedLog,List.length_cons,stepBound]
    (repeat' split) <;> simp only [List.length_cons,List.length_nil] <;> omega
  · simp [trace,observe]

attribute [local irreducible] result
private theorem contractAt (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a)
    (tr : Log) (hlen : tr.length ≤ stepBound m a) (hn : observe e.cpu (tr.map Prod.snd) ≠ [])
    (h : Runs e m a e.cpu tr (accesses e a)) :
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
    fun q hq _ _ => hs.2 q hq, fun _ _ h => False.elim h, fun _ => rfl, ?_, Nat.le_of_eq hh, hlen,rfl⟩,habi.1⟩
  · change result m a (f.regs.get .rax).toNat f.mem.read
    exact hs.1
  · intro c hmem
    change c ∈ calls e (observe e.cpu (tr.map Prod.snd)) at hmem
    rw [hc] at hmem
    exact (List.not_mem_nil hmem).elim

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  obtain ⟨hlen,hn⟩ := bounded e m a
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
    trace e₁ a = trace e₂ a ∧ accesses e₁ a = accesses e₂ a := by

  have loop (n i : Nat) : loopLog e₁ a i n = loopLog e₂ a i n ∧ loopData e₁ a i n = loopData e₂ a i n := by
    induction n generalizing i with
    | zero => simp only [loopLog,doneLog,loopData,returnData,hp.1,hp.2.2.2.2.2.1,and_self]
    | succ n ih =>
      rw [loopLog,loopLog,loopData,loopData,(ih (i+1)).1,(ih (i+1)).2]
      simp only [hp.1,and_self]
  simp only [trace,badLog,olderLog,invalidLog,selectedLog,accesses,selectedData,returnData,(loop a.count 0).1,(loop a.count 0).2,
    hp.1,hp.2.2.2.2.2.1,and_self]
theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂

  have u := execution e₁ m₁ a he₁ ha₁
  have v := execution e₂ m₂ a he₂ ha₂
  obtain ⟨ht,hd⟩ := samePath he₁ hpub hm
  generalize trace e₁ a = t₁ at u ht
  generalize trace e₂ a = t₂ at v ht
  generalize accesses e₁ a = x₁ at u hd
  generalize accesses e₂ a = x₂ at v hd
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

abbrev ControlTrace : Prop := Lantern.Reference.GetMatchingSourceAttestations.ControlTrace machine controlExecution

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
  let args : Args := ⟨.minimal,0x20000,0x40000,0x30000,0x8000,24,0,0,⟨#[],fun _ => 0⟩,⟨#[],fun _ => 0⟩⟩
  let mem : Mem := ((((mkCodeMem base (imageBytes .minimal)).write 0x20001 128).write 0x30000 24).write 0x30008 24)
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((Regs.set default .rdi (addr args.state)).set .rsi (addr args.epoch)).set .rdx (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .minimal).size, fetchAt (imageBytes .minimal) (instrAt .minimal) base, bytesLoaded (imageBytes .minimal) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals try apply Layout.mk
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (intro i hi;change i < 0 at hi;omega)
      | (decide +kernel)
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
        rw [bodySize,show lengthOf .minimal = 108 by decide]; bv_omega
      · change ¬(Within 0x20000 0x8000 p ∨ Within 0x40000 8 p ∨ Within 0x30000 8 p)
        unfold Within
        omega
      · intro w;have hw := w.2;rw [show args.count = 0 by decide +kernel,show args.out = 0x30000 from rfl] at hw;unfold Within at hw;omega
    · intro p hp
      have hw := hp.2
      rw [show args.count = 0 by decide +kernel,show args.out = 0x30000 from rfl] at hw
      unfold Within at hw
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
      rw [bodySize,show lengthOf .minimal = 108 by decide]; bv_omega

end Lantern.Proofs.X86_64.lantern_get_matching_source_attestations

namespace Lantern.X86_64.lantern_get_matching_source_attestations

abbrev machine := Lantern.Proofs.X86_64.lantern_get_matching_source_attestations.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_get_matching_source_attestations.stepBound

theorem equal : Lantern.Reference.GetMatchingSourceAttestations.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_get_matching_source_attestations.equal

theorem publicTrace : Lantern.Reference.GetMatchingSourceAttestations.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_get_matching_source_attestations.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.GetMatchingSourceAttestations.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_get_matching_source_attestations.nonVacuity

theorem controlTrace : Lantern.Proofs.X86_64.lantern_get_matching_source_attestations.ControlTrace :=
  Lantern.Proofs.X86_64.lantern_get_matching_source_attestations.controlTrace

end Lantern.X86_64.lantern_get_matching_source_attestations
